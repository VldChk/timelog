"""Threads that wait for another thread's long engine call (F-002, F-003), and the core_lock holds of a write (F-173).

The long calls come from test seams compiled only with -DTL_PY_MODULE_TEST_HOOKS (matrix leg py-314t-hooks, ratchet
suite py-ft-hooks), never from a slow path that a later fix may remove (F-201): TL_PY_TEST_CALL_HOLD_US stretches
flush(), compact(), maint_step() and stop_maintenance(). Without the seams these tests skip, or fail when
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
