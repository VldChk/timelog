"""Memory that the payload bookkeeping keeps for the records a log holds (F-095, F-194).

Resident memory (RSS, read from /proc/self/statm) of logs whose records hold distinct payload objects. Each workload
runs in a fresh child interpreter: RSS depends on what the process allocated and freed before (once a large block is
freed, glibc serves blocks below its size from the heap, and freed ones stay resident for reuse). Stress tier: a
3M-object pool, 700,000 payloads; the mechanism has a fast C test (bindings/cpython/tests/test_py_handle.c).
"""

from __future__ import annotations

import sys
from textwrap import dedent

import pytest

pytestmark = [
    pytest.mark.stress,
    pytest.mark.skipif(not sys.platform.startswith("linux"), reason="RSS is read from /proc/self/statm (Linux only)"),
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
    pool = [object() for _ in range(3_000_000)]
    rnd = random.Random(3)
    log = Timelog(maintenance="disabled", busy_policy="silent")
    gc.collect()
    at, ts, window, batch = {}, 0, 100_000, 25_000
    for r in range(1, 101):
        start = rnd.randrange(0, len(pool) - batch)
        log.extend([(ts + i, pool[start + i]) for i in range(batch)])
        ts += batch
        log.cutoff(ts - window)
        log.flush()
        log.compact()
        while log.maint_step():
            pass
        if r in (20, 100):
            at[r] = rss()
    live = len(log)
    log.close()
    print(json.dumps({"live": live, "grown": at[100] - at[20]}))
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


def test_f095_retention_window_over_wandering_payloads_keeps_rss_flat(run_isolated):
    """F-095: a 100,000-record retention window whose payloads reference a pool of 3M long-lived objects, a different
    slice each round (review e6b). The payload table was keyed by address and doubled whenever dropped slots filled it,
    and kept every replaced table until close(): RSS grew by 101 MB from round 20 to round 100 (1.4.0: by 76 MB from
    round 10), with the live window constant all along. Rebuilt from the live count and freed at once, the table keeps
    the window's size: RSS stays flat once the window is full."""
    out = run_isolated(_WINDOW, timeout=300)
    assert out["live"] == 100_000, f"trigger not reached: {out['live']} live records, not 100000"
    assert out["grown"] < 10e6, f"RSS grew {out['grown'] / 1e6:.1f} MB from round 20 to 100 with 100000 live records (F-095)"


def test_f194_bytes_per_distinct_payload(run_isolated):
    """F-194, F-095: memory per distinct payload, the RSS delta of a bulk_append of distinct objects with no deletes
    and no maintenance (review probe livetable_mem.py: 1.4.0 124.5 B at 2M, 1.4.1 158.1 B, a 32-byte slot per table
    slot and every replaced table kept). Now 24 B per entry plus 4-byte index slots, and a replaced table is freed: with
    the engine's 16 B per record about 60 B. 700,000 payloads come just after the table's rebuild to 2M index slots,
    where its index per payload is largest and the replaced tables would weigh most (about 59 B)."""
    out = run_isolated(_BYTES, 700_000, timeout=300)
    assert out["stored"] == 700_000, f"trigger not reached: {out['stored']} of 700000 records stored"
    assert out["per"] <= 100, f"{out['per']:.1f} B per distinct payload (F-194)"
