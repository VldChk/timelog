"""Threads that wait for another thread's long engine call (F-002, F-003), and the core_lock holds of a write (F-173).

The long calls come from test seams compiled only with -DTL_PY_MODULE_TEST_HOOKS (matrix leg py-314t-hooks, ratchet
suite py-ft-hooks), never from a slow path that a later fix may remove (F-201): TL_PY_TEST_CALL_HOLD_US stretches
flush(), compact(), maint_step() and stop_maintenance(); TL_PY_TEST_DROP_HOLD_US stretches each drop callback, so the
worker's flush of a deleted record takes that long. Without the seams these tests skip, or fail when
TL_REQUIRE_TEST_HOOKS=1. They run on GIL and free-threaded builds alike; the freethreading marker only puts them in the
hooks leg's selection. Each case runs in a child interpreter under a timeout, and every timing check is a ratio against
the long call the child measured, never a wall-clock bound.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from textwrap import dedent

import pytest
from timelog import _timelog

pytestmark = [pytest.mark.freethreading]

HOLD = 1.0   # seconds a seam stretches the long call


def _require_hooks() -> None:
    if getattr(_timelog, "_TEST_HOOKS", False):
        return
    if os.environ.get("TL_REQUIRE_TEST_HOOKS") == "1":
        pytest.fail("TL_REQUIRE_TEST_HOOKS=1 but _timelog was built without -DTL_PY_MODULE_TEST_HOOKS")
    pytest.skip("needs _timelog built with -DTL_PY_MODULE_TEST_HOOKS (matrix leg py-314t-hooks)")


def _run_child(script: str, package_root: str, seams: dict) -> dict:
    env = {**os.environ, **seams}   # set before the child starts: no setenv races a seam's getenv
    if package_root:
        env["PYTHONPATH"] = package_root + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    try:
        p = subprocess.run([sys.executable, "-c", script], capture_output=True, env=env, text=True, timeout=60,
                           check=False)
    except subprocess.TimeoutExpired:
        pytest.fail("the child hung")
    assert p.returncode == 0, f"crash (rc={p.returncode}); child stderr:\n{p.stderr[-6000:]}"
    return json.loads(p.stdout.strip().splitlines()[-1])


_LONG_CALL = dedent(
    """
    import json, threading, time
    from timelog import Timelog

    log = Timelog(maintenance="disabled", busy_policy="silent")
    log.extend((ts, ts) for ts in range(1000))
    pc, t, lat, gap = time.perf_counter, {}, [], [0.0]
    inside, done = threading.Event(), threading.Event()
    reads = (lambda: len(log), log.min_ts, lambda: log.retired_queue_len, lambda: list(log[0:10]),
             lambda: list(log.views(0, 10)), lambda: 5 in log)

    def reader():                                   # readers and getters: none may wait for the flush
        inside.wait()
        time.sleep(0.05)
        while not done.is_set():
            for f in reads:
                a = pc()
                f()
                lat.append((a, pc() - a))

    def ticker():                                   # an unrelated pure-Python thread
        inside.wait()
        last = pc()
        while not done.is_set():
            now = pc()
            gap[0], last = max(gap[0], now - last), now

    ths = [threading.Thread(target=f) for f in (reader, ticker)]
    for th in ths:
        th.start()
    t["c0"] = pc()
    inside.set()
    log.flush()                                     # one engine call, stretched by the seam, thread state detached
    t["c1"] = pc()
    done.set()
    for th in ths:
        th.join()
    log.close()
    inside_call = [x for a, x in lat if t["c0"] < a < t["c1"]]
    print(json.dumps({"call": t["c1"] - t["c0"], "reads": len(inside_call), "worst": max(inside_call, default=0.0),
                      "gap": gap[0]}))
    """
)


def test_f002_readers_do_not_wait_for_a_long_engine_call(compat_package_root):
    """F-002: while one thread is inside a long flush() (the seam holds it HOLD s, detached), another thread's reads
    and getters (len, min_ts, retired_queue_len, a slice, views(), `in`) and an unrelated pure-Python thread keep
    running. 1.4.0 held core_lock across the detached engine call: every read waited for the whole call, and on GIL
    builds the waiting reader kept the GIL, so the unrelated thread froze too."""
    _require_hooks()
    out = _run_child(_LONG_CALL, compat_package_root, {"TL_PY_TEST_CALL_HOLD_US": str(int(HOLD * 1e6))})
    call = out["call"]
    assert call >= HOLD and out["reads"] > 0, f"trigger not reached: no read started inside the flush {out}"
    assert out["worst"] < call / 4, f"a read waited {out['worst']:.3f} s for the {call:.3f} s flush (F-002) {out}"
    assert out["gap"] < call / 4, f"an unrelated thread stalled {out['gap']:.3f} s in the {call:.3f} s flush {out}"


def test_f173_one_core_lock_hold_per_write():
    """F-173: a write takes core_lock once (test builds count the acquisitions): lock_writable, the F-152 insert epoch,
    the payloads' live-table registration (under live_lock, the edge core_lock -> live_lock) and the engine insert
    share one hold. 1.4.1's F-092 fix registered first, in a hold of its own, and took core_lock again for the insert.
    A write whose payloads do not fit the live table grows it outside core_lock (the rehash is O(live)) and takes the
    lock twice: here the first insert, which creates the table."""
    _require_hooks()
    from array import array

    from timelog import Timelog

    log = Timelog(maintenance="disabled", busy_policy="silent")
    log._lock_stats(True)
    log.append(-1, object())                        # creates the live table, outside core_lock
    first = log._lock_stats(True)["core_lock"][0]
    log.bulk_append(array("q", range(-3000, -1500)), [object() for _ in range(1500)])   # grows it to fit what follows
    log._lock_stats(True)
    counts = {}
    for ts in range(1000):
        log.append(ts, object())
    counts["append"] = log._lock_stats(True)["core_lock"][0]
    for ts in range(1000, 1100):
        log.extend([(ts, object())])
    counts["extend"] = log._lock_stats(True)["core_lock"][0]
    log.bulk_append(array("q", range(2000, 2100)), [object() for _ in range(100)])
    counts["bulk_append"] = log._lock_stats(True)["core_lock"][0]
    log.delete_range(0, 10)
    log.delete_before(-2000)
    counts["deletes"] = log._lock_stats(True)["core_lock"][0]
    log.close()
    assert counts == {"append": 1000, "extend": 100, "bulk_append": 1, "deletes": 2}, counts
    assert first == 2, f"the first insert took core_lock {first} times, not 2 (grow outside, then write)"


@pytest.mark.parametrize("payload", ["shared", "None"])
def test_f208_a_batch_of_one_payload_grows_the_live_table_by_one_entry(payload):
    """F-208: a write reserves live-table room only for the payloads it can add. 1M records of one shared payload, or
    of None, need one entry; bind-u8's registration reserved room for all 1M (a table of 2^21 slots, 64 MiB), and the
    table never shrinks. Counted: the table's capacity (Timelog._lock_stats()["live_cap"], test builds)."""
    _require_hooks()
    from array import array

    from timelog import Timelog

    n, obj = 1_000_000, (object() if payload == "shared" else None)
    log = Timelog(maintenance="disabled", busy_policy="silent")
    log.bulk_append(array("q", range(n)), [obj] * n)
    cap, stored = log._lock_stats()["live_cap"], len(log)
    log.close()
    assert stored == n, f"trigger not reached: {stored} of {n} records stored"
    assert cap < 1024, f"1M records of one payload ({payload}) grew the live table to {cap} slots (F-208)"


def test_f211_a_large_batch_registers_its_payloads_outside_core_lock_a_chunk_per_hold():
    """F-211: a write of more than 4096 payloads registers them before it takes core_lock for the insert, 4096 per
    live_lock hold, so a reader (core_lock) and a drain (live_lock) wait for at most one chunk. bind-u8 registered a
    whole batch inside the insert's core_lock hold, in one live_lock hold: on 3.14t a reader's len() waited 60 ms
    during a 1M-payload bulk_append. A single append still registers inside its one core_lock hold, one live_lock
    hold (F-173). Counted (Timelog._lock_stats(), test builds): the most payloads registered in one core_lock hold and
    in one live_lock hold."""
    _require_hooks()
    import sys
    from array import array

    from timelog import Timelog

    n = 1_000_000
    objs = [object() for _ in range(n)]
    log = Timelog(maintenance="disabled", busy_policy="silent")
    log._lock_stats(True)
    log.bulk_append(array("q", range(n)), objs)
    batch = log._lock_stats(True)
    log.append(n, object())
    one = log._lock_stats(True)
    stored, held = len(log), sys.getrefcount(objs[7])
    log.close()
    released = held - sys.getrefcount(objs[7])     # outside the assert: its rewriting holds a reference
    assert stored == n + 1, f"trigger not reached: {stored} records stored"
    assert released == 1, f"close() released a payload {released} times, not once"
    assert (batch["core_lock"][2], batch["live_lock"][2]) == (0, 4096), (
        f"a 1M-payload bulk_append registered {batch['core_lock'][2]} payloads in one core_lock hold and "
        f"{batch['live_lock'][2]} in one live_lock hold (F-211) {batch}")
    assert (one["core_lock"][0], one["core_lock"][2], one["live_lock"][0]) == (1, 1, 1), one


_BACKPRESSURE = dedent(
    """
    import gc, json, os, threading, time
    from timelog import Timelog

    HOLD = int(os.environ["TL_PY_TEST_DROP_HOLD_US"]) / 1e6
    log = Timelog(busy_policy="silent", sealed_max_runs=1, memtable_max_bytes=64 << 10,
                  sealed_wait_ms=int(4000 * HOLD))      # background maintenance, the default
    log.stop_maintenance()       # set the stage with the worker stopped
    log.append(0, 0)
    ts = 1
    while log.stats()["memtable"]["sealed_runs"] == 0:   # seal one run that holds record 0
        log.extend([(t, t) for t in range(ts, ts + 1000)])
        ts += 1000
    log.delete_range(0, 1)       # the worker's flush of that run drops record 0: the seam holds the worker HOLD s
    log.start_maintenance()
    pc, writes, gap, gcs, lat = time.perf_counter, [], [0.0], [0.0], [0.0]
    done = threading.Event()

    def ticker():                # an unrelated pure-Python thread
        last = pc()
        while not done.is_set():
            now = pc()
            gap[0], last = max(gap[0], now - last), now

    def collector():             # free-threaded builds: a collection stops the world
        while not done.is_set():
            a = pc()
            gc.collect()
            gcs[0] = max(gcs[0], pc() - a)
            time.sleep(0.01)

    def reader():
        while not done.is_set():
            a = pc()
            len(log)
            lat[0] = max(lat[0], pc() - a)
            time.sleep(0.001)

    ths = [threading.Thread(target=f) for f in (ticker, collector, reader)]
    for th in ths:
        th.start()
    end = pc() + 20
    while pc() < end and max(writes, default=0.0) < HOLD / 2:
        rows = [(t, t) for t in range(ts, ts + 1000)]
        ts += 1000
        a = pc()
        log.extend(rows)          # one write; it waits while the sealed queue is full
        writes.append(pc() - a)
    done.set()
    for th in ths:
        th.join()
    waits = log.stats()["operational"]["backpressure_waits"]
    log.close()
    print(json.dumps({"write": max(writes), "writes": len(writes), "waits": waits, "gap": gap[0], "gc": gcs[0],
                      "read": lat[0]}))
    """
)


def test_f003_a_backpressure_wait_stalls_no_other_thread(compat_package_root):
    """F-003: a write that finds the sealed queue full (sealed_max_runs=1; the worker sits HOLD s in the drop callback
    of its flush of a run whose record 0 a later delete covers) waits for relief detached, under the op token, outside
    core_lock: an unrelated thread keeps running (GIL builds), a collection does not wait for it (3.14t) and neither
    does a reader. 1.4.0 waited inside the engine write call, attached and under core_lock."""
    _require_hooks()
    out = _run_child(_BACKPRESSURE, compat_package_root, {"TL_PY_TEST_DROP_HOLD_US": str(int(HOLD * 1e6))})
    w = out["write"]
    assert w >= HOLD / 2 and out["waits"] >= 1, f"trigger not reached: no write waited for the held worker {out}"
    assert out["gap"] < w / 4, f"an unrelated thread stalled {out['gap']:.3f} s in a {w:.3f} s wait (F-003) {out}"
    assert out["gc"] < w / 4, f"a collection waited {out['gc']:.3f} s for a {w:.3f} s wait (F-003) {out}"
    assert out["read"] < w / 4, f"a read waited {out['read']:.3f} s for a {w:.3f} s wait (F-003) {out}"
