"""Memory that the payload bookkeeping keeps for the records a log holds (F-095, F-194).

Resident memory (RSS, read from /proc/self/statm) of logs whose records hold distinct payload objects. Each workload
runs in a fresh child interpreter: RSS depends on what the process allocated and freed before (once a large block is
freed, glibc serves blocks below its size from the heap, and freed ones stay resident for reuse). The mechanism has fast
C tests (bindings/cpython/tests/test_py_handle.c).

Stress tier (a 3M-object pool, 700,000 payloads): the tests run only with TIMELOG_STRESS_TESTS=1, as the other stress
tests (the matrix's full tier, CI's compatibility stress leg), on Linux, and never with a sanitizer runtime in the
process: ASan keeps freed memory in its quarantine and adds shadow memory, so RSS is not the heap's there (CI's
Sanitizers job measured 34.5 MB and 154.1 B; CP6C-B-1). The child inherits the preload, so the parent's check holds
for it.
"""

from __future__ import annotations

import ctypes
import sys
from textwrap import dedent

import pytest

_SANITIZED = sys.platform.startswith("linux") and any(hasattr(ctypes.CDLL(None), s)
                                                       for s in ("__asan_init", "__tsan_init"))

pytestmark = [
    pytest.mark.stress,
    pytest.mark.skipif(not sys.platform.startswith("linux"), reason="RSS is read from /proc/self/statm (Linux only)"),
    pytest.mark.skipif(_SANITIZED, reason="a sanitizer runtime holds freed memory: RSS is not the heap's"),
]

_RSS = dedent(
    """
    import gc, json, os, random, sys
    from array import array
    from timelog import Timelog

    def rss():
        with open("/proc/self/statm") as f:
            return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
    """
)

_WINDOW = _RSS + dedent(
    """
    import ctypes
    assert ctypes.CDLL(None).mallopt(-3, 1 << 17) == 1   # M_MMAP_THRESHOLD fixed at glibc's default: see the test (F-231)
    pool = [object() for _ in range(3_000_000)]
    rnd = random.Random(3)
    log = Timelog(maintenance="disabled", busy_policy="silent")
    gc.collect()
    at20, grown, ts, window, batch = 0, 0, 0, 100_000, 25_000
    for r in range(1, 101):
        start = rnd.randrange(0, len(pool) - batch)
        log.extend([(ts + i, pool[start + i]) for i in range(batch)])
        ts += batch
        log.cutoff(ts - window)
        log.flush()
        log.compact()
        while log.maint_step():
            pass
        if r == 20:
            at20 = rss()
        elif r > 20:
            grown = max(grown, rss() - at20)
            if grown >= 10e6:   # F-095: the mutant peaks at 17 GB by round 49; stop here
                break
    live = len(log)
    log.close()
    print(json.dumps({"live": live, "grown": grown}))
    """
)

_BYTES = _RSS + dedent(
    """
    n = int(sys.argv[1])
    objs = [object() for _ in range(n)]
    ts = array("q", range(n))
    gc.collect()
    gc.disable()
    r0 = rss()
    log = Timelog(maintenance="disabled", memtable_max_bytes=1 << 30)
    log.bulk_append(ts, objs)
    per, stored = (rss() - r0) / n, len(log)
    log.close()
    print(json.dumps({"per": per, "stored": stored}))
    """
)


def test_f095_retention_window_over_wandering_payloads_keeps_rss_flat(run_isolated, compat_runtime):
    """F-095: a 100,000-record retention window whose payloads reference a pool of 3M long-lived objects, a different
    slice each round (review e6b). The payload table was keyed by address and doubled whenever dropped slots filled it,
    and kept every replaced table until close(): RSS grew by 101 MB from round 20 to round 100 (1.4.0: by 76 MB from
    round 10), with the live window constant all along. Rebuilt from the live count and freed at once, the table keeps
    the window's size: RSS stays flat once the window is full.

    The child fixes glibc's mmap threshold (F-231). By default the first freed table raises the threshold, so later
    tables of several MB come from the heap, and a freed one stays resident unless it lies at the heap's top. The
    package's path shifts that layout: RSS moved in steps of about 5 MB, and grew -13.8 to 13.7 MB from round 20 to
    100 across 7 paths on each leg. With the threshold fixed every freed table goes back: -1.3 to 3.7 MB. The child
    samples every round, since 1.4.0's table peaks between rounds, and stops at the bound: such a table reaches 17 GB by
    round 49. The highest peak over round 20 was 4.3 MB across the legs, on debug 3.14t."""
    compat_runtime.require_stress_enabled()
    out = run_isolated(_WINDOW, timeout=300)
    assert out["live"] == 100_000, f"trigger not reached: {out['live']} live records, not 100000"
    assert out["grown"] < 10e6, f"RSS peaked {out['grown'] / 1e6:.1f} MB over round 20 with 100000 live records (F-095)"


def test_f194_bytes_per_distinct_payload(run_isolated, compat_runtime, monkeypatch):
    """F-194, F-095: memory per distinct payload, the RSS delta of a bulk_append of distinct objects with no deletes
    and no maintenance (review probe livetable_mem.py: 1.4.0 124.5 B at 2M, 1.4.1 158.1 B, a 32-byte slot per table
    slot and every replaced table kept). Now 24 B per entry plus 4-byte index slots, and a replaced table is freed: with
    the engine's 16 B per record about 60 B. 700,000 payloads come just after the table's rebuild to 2M index slots,
    where its index per payload is largest and the replaced tables would weigh most (about 59 B). Measured there in a
    fresh process: 59.7 to 60.1 B on 3.12, 3.13, 3.14 and debug 3.14, 66.2 B on 3.14t, 54.9 B on debug 3.14t; the bound
    of 75 B fails a table that touches every entry it reserves (84 B, CP6C-B-4). F-194's own cause, the epoch's 8 more
    bytes per slot, is held exactly by the _Static_assert on the entry's size in py_handle.c.

    F-278: on a free-threaded build PyMem_Malloc is mimalloc, which purges a freed block only after a delay, so
    bulk_append's 16 B per record of input copy could still be resident at the read: 82.2 B on 3.14t in a warm run,
    66.2 B in a cold one. The child purges at once: 68.0 B on 3.14t in five runs; a build without mimalloc ignores it."""
    compat_runtime.require_stress_enabled()
    monkeypatch.setenv("MIMALLOC_PURGE_DELAY", "0")   # F-278: read the table, not a freed block mimalloc keeps
    out = run_isolated(_BYTES, 700_000, timeout=300)
    assert out["stored"] == 700_000, f"trigger not reached: {out['stored']} of 700000 records stored"
    assert out["per"] <= 75, f"{out['per']:.1f} B per distinct payload (F-194)"
