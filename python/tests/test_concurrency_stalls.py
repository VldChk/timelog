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
# F-066: a thread that raises ends the child with rc 70, so its test fails (conftest's THREADS_FAIL).
_THREADS_FAIL = ("import os, sys, threading\n"
                 "threading.excepthook = lambda a: (sys.__excepthook__(a.exc_type, a.exc_value, a.exc_traceback), "
                 "sys.stderr.flush(), os._exit(70))\n")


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
        p = subprocess.run([sys.executable, "-c", _THREADS_FAIL + script], capture_output=True, env=env, text=True,
                           timeout=60, check=False)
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


_CTRL_C = dedent(
    """
    import json, signal, threading, time
    from timelog import Timelog

    class D:
        ran = 0
        def __del__(self):
            D.ran += 1

    log = Timelog(maintenance="disabled")
    for i in range(2000):
        log.append(i, D())
    log.delete(0, 2000)                             # the flush drops all 2000: its drain runs each __del__
    main = threading.get_ident()

    def kick():                                     # SIGINT once the flush is in its hold; it ends the hold
        while Timelog._test_holds() < 1:
            time.sleep(0.001)
        time.sleep(0.1)
        signal.pthread_kill(main, signal.SIGINT)

    threading.Thread(target=kick).start()
    raised = False
    try:
        log.flush()
        time.sleep(1)                               # a lost interrupt raises nowhere
    except KeyboardInterrupt:
        raised = True
    in_call = D.ran
    n = len(log)                                    # a read drains what the call left queued
    out = {"raised": raised, "in_call": in_call, "after_read": D.ran, "len": n}
    log.close()
    print(json.dumps(out))
    """
)


def test_f002_a_ctrl_c_in_a_long_call_raises_and_the_drain_waits(compat_package_root):
    """F-002, cp11-c-2: a Ctrl-C that comes while flush() is detached raises KeyboardInterrupt from flush(). Without
    the signal check after reattaching, the drain runs the dropped payloads' __del__ first, and the first of them
    takes the interrupt, which CPython prints and loses. The drain is skipped, not lost: the next read runs every
    __del__."""
    _require_hooks()
    out = _run_child(_CTRL_C, compat_package_root, {"TL_PY_TEST_CALL_HOLD_US": "2000000"})
    assert out["raised"], f"the Ctrl-C was lost in the drain's __del__ (cp11-c-2) {out}"
    assert (out["in_call"], out["after_read"], out["len"]) == (0, 2000, 0), f"a payload was lost or ran early {out}"


_CTRL_C_WRITE = dedent(
    """
    import json, os, signal, threading, time
    from timelog import Timelog

    class D:
        ran = 0
        def __del__(self):
            D.ran += 1

    wait = os.environ["WINDOW"] != "busyflush"
    if wait:                                        # the worker's flush parks; a write waits for it, or times out
        log = Timelog(busy_policy="silent", sealed_max_runs=1, memtable_max_bytes=64 << 10,
                      sealed_wait_ms=1000 if os.environ["WINDOW"] == "waitbusy" else 20000)
        log.stop_maintenance()
    else:                                           # a write's EBUSY runs the flush, which parks, on its own thread
        log = Timelog(maintenance="disabled", busy_policy="flush", sealed_max_runs=1, memtable_max_bytes=64 << 10)
    log.append(0, D())
    ts = 1
    while log.stats()["memtable"]["sealed_runs"] == 0:   # seal one run that holds record 0
        log.extend([(t, None) for t in range(ts, ts + 1000)])
        ts += 1000
    log.delete_range(0, 1)                          # that run's flush drops record 0: the seam parks there
    main, ev = threading.get_ident(), "backpressure_waits" if wait else "busy_events"

    def kick():                                     # SIGINT once the flush parks and the write is in its wait
        while Timelog._test_holds() < 1 or log.stats()["operational"][ev] < 1:
            time.sleep(0.001)
        time.sleep(0.1)
        signal.pthread_kill(main, signal.SIGINT)

    threading.Thread(target=kick).start()
    if wait:
        log.start_maintenance()
    raised, writes, before = False, 0, len(log)
    try:
        while log.stats()["operational"][ev] == 0:  # until one write waited, or ran the flush
            log.append(ts + writes, None)
            writes += 1
        time.sleep(1)                               # a lost interrupt raises nowhere
    except KeyboardInterrupt:
        raised = True
    in_call = D.ran
    stored = len(log) - before                      # a read drains what the write left queued
    out = {"raised": raised, "stored_past_writes": stored - writes, "in_call": in_call, "after_read": D.ran,
           "busy": log.busy_events}
    log.close()
    print(json.dumps(out))
    """
)


@pytest.mark.parametrize("window", ["wait", "busyflush", "waitbusy"])
def test_f002_a_ctrl_c_in_a_writes_wait_raises_from_the_write(compat_package_root, window):
    """F-002, cp11-c-2's other windows: a Ctrl-C that lands while a write waits for backpressure relief, or while its
    EBUSY runs busy_policy="flush", raises KeyboardInterrupt from the write, its record stored, as busy_policy="raise"
    raises. Without the signal check the write's drain runs the dropped payload's __del__ first, which takes the
    interrupt: CPython prints it and loses it, and that __del__ never runs its body. busy_events counts the write's
    busy event once, as without the Ctrl-C: none for a wait that ended relieved, one for a wait that timed out
    (cp12f-a-3) or a busy flush."""
    _require_hooks()
    out = _run_child(_CTRL_C_WRITE, compat_package_root, {"TL_PY_TEST_DROP_HOLD_US": "2000000", "WINDOW": window})
    assert out["raised"], f"the Ctrl-C was lost in the write's drain {out}"
    assert out["stored_past_writes"] == 1, f"the interrupted write did not store its record {out}"
    assert out["busy"] == (0 if window == "wait" else 1), f"busy_events miscounted the interrupted write {out}"
    if window == "waitbusy":
        return   # the parked flush still holds record 0's payload
    assert (out["in_call"], out["after_read"]) == (0, 1), f"the payload ran early or not at all {out}"


def test_f173_one_core_lock_hold_per_write():
    """F-173: a write takes core_lock once (test builds count the acquisitions): lock_writable, the F-152 insert epoch,
    the payloads' live-table registration (under live_lock, the edge core_lock -> live_lock) and the engine insert
    share one hold. 1.4.1's F-092 fix registered first, in a hold of its own, and took core_lock again for the insert.
    A write whose payloads do not fit the live table grows it outside core_lock (the rebuild is O(live)) and takes the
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
    of None, need one entry; bind-u8's registration reserved room for all 1M (a table of 2^21 slots, 64 MiB), and
    1.4.1's table never shrank. Counted: the table's capacity (Timelog._lock_stats()["live_cap"], test builds)."""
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


_ROLLBACK = dedent(
    """
    import gc, json, sys
    from array import array
    from timelog import Timelog

    n = 10_000                                      # three chunks of 4096: the seam fails the second
    objs = [object() for _ in range(n)]
    keep = list(objs)                               # a second reference each: a double release frees none
    base = [sys.getrefcount(o) for o in objs]
    log = Timelog(maintenance="disabled", busy_policy="silent")
    exc = None
    try:
        log.bulk_append(array("q", range(n)), objs)
    except MemoryError:
        exc = "MemoryError"
    ids = {id(o) for o in objs}
    held = [sys.getrefcount(o) for o in objs]      # counted as base was: no zip tuple holds o meanwhile
    out = {"exc": exc, "stored": len(log), "referents": sum(id(r) in ids for r in gc.get_referents(log)),
           "held": sum(h != b for h, b in zip(held, base))}
    log.close()
    after = [sys.getrefcount(o) for o in objs]
    after = [a - b for a, b in zip(after, base)]
    out["after"] = [min(after), max(after)]
    print(json.dumps(out))
    """
)


def test_f211_a_later_chunk_that_fails_rolls_back_the_registered_chunks(compat_package_root):
    """F-211 (CP4-V-2): a write of more than 4096 payloads registers them a chunk at a time before its insert. When a
    later chunk fails (the seam TL_PY_TEST_NOTE_FAIL_CHUNK=2, a table that cannot grow), the chunks already registered
    are rolled back: MemoryError, nothing stored, no payload reported to gc, every refcount at its baseline after the
    write and after close(). Without the rollback the first chunk's 4096 payloads stay in the live table: gc sees them
    and close() releases each one a second time."""
    _require_hooks()
    out = _run_child(_ROLLBACK, compat_package_root, {"TL_PY_TEST_NOTE_FAIL_CHUNK": "2"})
    assert out["exc"] == "MemoryError" and out["stored"] == 0, f"trigger not reached: no failed chunk {out}"
    assert out["referents"] == 0, f"a failed write left {out['referents']} payloads reported to gc (F-211) {out}"
    assert out["held"] == 0 and out["after"] == [0, 0], f"refcounts left their baseline (F-211) {out}"


_BATCH_FAIL = dedent(
    """
    import gc, json, sys
    from timelog import Timelog

    objs = [object() for _ in range(3000)]          # three chunks of 1024: the seam fails the second
    keep = list(objs)
    base = [sys.getrefcount(o) for o in objs]
    log = Timelog(maintenance="disabled", busy_policy="silent")
    exc, notes = None, []
    try:
        log.extend((i, objs[i]) for i in range(3000))
    except BaseException as e:
        exc, notes = type(e).__name__, getattr(e, "__notes__", [])
    held = [sys.getrefcount(o) for o in objs]
    held = [h - b for h, b in zip(held, base)]
    out = {"exc": exc, "notes": notes, "stored": len(log), "first": held[:1024].count(1), "rest": held[1024:].count(0)}
    log.close()
    after = [sys.getrefcount(o) for o in objs]
    out["after"] = sum(a != b for a, b in zip(after, base))
    print(json.dumps(out))
    """
)


def test_f136_a_chunk_the_engine_refuses_raises_and_keeps_the_chunks_before_it(compat_package_root):
    """F-136, F-087 item 8: the engine fails on the second chunk of a stream (the seam TL_PY_TEST_BATCH_FAIL_CHUNK=2):
    MemoryError with the committed count in its note, the first chunk stored, its payloads held once, the rest at their
    baseline, and every refcount at its baseline after close(). 1.4.0 returned NULL here with no exception set."""
    _require_hooks()
    out = _run_child(_BATCH_FAIL, compat_package_root, {"TL_PY_TEST_BATCH_FAIL_CHUNK": "2"})
    assert out["exc"] == "MemoryError", f"a failed chunk raised {out['exc']} {out}"
    assert "1024 record(s)" in out["notes"][0] and out["stored"] == 1024, out
    assert out["first"] == 1024 and out["rest"] == 1976 and out["after"] == 0, f"refcounts left their baseline {out}"


_ROLLBACK_REOPEN = dedent(
    """
    import itertools, json
    from timelog import Timelog, _timelog

    out = {}
    for size, shape, act in itertools.product(("chunk", "short"), ("facade", "raw"), ("reopen", "close")):
        log = Timelog(maintenance="disabled")
        armed = [act]

        class Payload:
            def __del__(self):
                if armed:                       # the first payload the rollback releases
                    Timelog._test_alloc_faults(0, 0)
                    log.close()
                    if armed.pop() == "reopen":
                        log.reopen()

        def rows():
            if size == "chunk":   # the seam refuses the first chunk, 1,024 rows
                yield from ((ts, Payload()) for ts in range(1100))
            else:                 # 10 rows, the stream's last batch: every allocation fails until a payload's release
                yield from ((ts, Payload()) for ts in range(10))
                Timelog._test_alloc_faults(1, 1000)

        if size == "short":       # its payload table exists then, and the 10 rows go below it: the commit fails
            log.append(1000, object())
        try:
            (_timelog.Timelog.extend if shape == "raw" else Timelog.extend)(log, rows())
            got = "returned"
        except Exception as e:
            got = [type(e).__name__, str(e), getattr(e, "__notes__", None), type(e.__cause__).__name__]
        Timelog._test_alloc_faults(0, 0)
        out[f"{size}-{shape}-{act}"] = {"got": got, "armed": armed, "closed": log.closed,
                                        "rows": None if log.closed else len(log)}
        if not log.closed:
            log.close()
    print(json.dumps(out))
    """
)


def test_f450_a_reopen_in_the_rollback_of_a_refused_first_commit_fails_the_extend(compat_package_root):
    """F-450 (cx-verify CXV-1): the engine refuses an extend() stream's first commit, as an engine out of memory does
    (the seam TL_PY_TEST_BATCH_FAIL_CHUNK=1), and the rollback releases the chunk's payloads, the first of whose
    __del__ closes and reopens the log. The stream read the open it took its MemoryError in after that release, so
    the error stood on the reopened, empty log, through the facade and the raw extend(). It takes the open the
    refused commit found now, read under core_lock before the rollback: the lifecycle rule's TimelogError, 0
    records, raised from the MemoryError. A close alone keeps the MemoryError, the log closed. Codex 116.13: the same
    for a first commit of 10 rows, the stream's last batch, which the seam does not reach: Timelog._test_alloc_faults
    fails the engine's allocation for them, out of order below a row stored first, which made the payload table."""
    _require_hooks()
    out = _run_child(_ROLLBACK_REOPEN, compat_package_root, {"TL_PY_TEST_BATCH_FAIL_CHUNK": "1"})
    assert sorted(out) == [f"{size}-{shape}-{act}" for size in ("chunk", "short") for shape in ("facade", "raw")
                           for act in ("close", "reopen")], out
    for case, o in out.items():
        assert o["armed"] == [] and o["got"] != "returned", f"trigger not reached: {case} {o}"
        name, msg, notes, cause = o["got"]
        if case.endswith("close"):
            assert (name, notes, o["closed"]) == ("MemoryError", None, True), f"{case}: {o}"
            continue
        assert msg.startswith("extend(): the log was closed and reopened during this call"), f"{case}: {o}"
        assert " the 0 record(s) this call stored went with the closed log" in msg, f"{case}: {o}"
        assert (name, notes, cause, o["closed"], o["rows"]) == ("TimelogError", None, "MemoryError", False, 0), (
            f"{case}: {o}")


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
    hold = 3 * HOLD   # cp12-a-3: under load the setup ate a 1 s hold, and a collection took 0.342 s
    out = _run_child(_BACKPRESSURE, compat_package_root, {"TL_PY_TEST_DROP_HOLD_US": str(int(hold * 1e6))})
    w = out["write"]
    assert w >= hold / 2 and out["waits"] >= 1, f"trigger not reached: no write waited for the held worker {out}"
    # F-219: the defect stalls each of these for the whole wait (>= w); load alone, under 0.5 s.
    assert out["gap"] < w / 2, f"an unrelated thread stalled {out['gap']:.3f} s in a {w:.3f} s wait (F-003) {out}"
    assert out["gc"] < w / 2, f"a collection waited {out['gc']:.3f} s for a {w:.3f} s wait (F-003) {out}"
    assert out["read"] < w / 2, f"a read waited {out['read']:.3f} s for a {w:.3f} s wait (F-003) {out}"


_BUSY_OUTCOME = dedent(
    """
    import json, os, time
    from timelog import Timelog, TimelogBusyError

    WAIT = int(os.environ["WAIT_MS"])
    log = Timelog(busy_policy="raise", sealed_max_runs=1, memtable_max_bytes=64 << 10, sealed_wait_ms=WAIT)
    log.stop_maintenance()       # set the stage with the worker stopped
    log.append(0, 0)
    ts = 1
    while log.stats()["memtable"]["sealed_runs"] == 0:   # seal one run that holds record 0
        log.extend([(t, t) for t in range(ts, ts + 1000)])
        ts += 1000
    log.delete_range(0, 1)       # the worker's flush of that run drops record 0: the seam holds the worker
    log.start_maintenance()
    pc, out = time.perf_counter, {"raised": False, "write": 0.0}
    end = pc() + 20
    while pc() < end:
        # read before each write, so the counts are the last write's: on one CPU the worker can be late for an
        # earlier seal and relieve its wait, which counts too (F-381)
        w0, b0 = log.stats()["operational"]["backpressure_waits"], log.busy_events
        a = pc()
        try:
            log.append(ts, ts)   # the write that seals into the full queue waits up to WAIT ms
        except TimelogBusyError:
            out["raised"] = True
        out["write"], out["ts"] = pc() - a, ts
        ts += 1
        if out["raised"] or out["write"] >= 0.25:   # the first write that waited for the held worker
            break
    out["stored"] = out["ts"] in log
    out["waits"] = log.stats()["operational"]["backpressure_waits"] - w0
    out["busy"] = log.busy_events - b0
    log.close()
    print(json.dumps(out))
    """
)


@pytest.mark.parametrize("wait_ms", [300, 4000])
def test_f003_a_timed_out_backpressure_wait_is_busy_a_relieved_one_is_not(compat_package_root, wait_ms):
    """F-003 (CP4-B-3): the binding's backpressure wait keeps the engine's outcome. The worker sits 2 s in the drop
    callback of its flush (the seam), so the write that seals into the full queue (sealed_max_runs=1) waits: with
    sealed_wait_ms=300 it times out, raises TimelogBusyError under busy_policy="raise" with its record stored, and
    busy_events and backpressure_waits grow by one each; with sealed_wait_ms=4000 the hold ends first and the write
    returns without raising. A binding that reported a timed-out wait as success passed every suite."""
    _require_hooks()
    out = _run_child(_BUSY_OUTCOME, compat_package_root, {"TL_PY_TEST_DROP_HOLD_US": "2000000",
                                                          "WAIT_MS": str(wait_ms)})
    if wait_ms == 300:
        assert out["raised"] and out["write"] >= 0.3, f"trigger not reached: no write timed out in its wait {out}"
        assert out["stored"] and (out["busy"], out["waits"]) == (1, 1), f"a timed-out wait's outcome is wrong {out}"
    else:
        assert out["write"] >= 1.0 and out["waits"] >= 1, f"trigger not reached: no write waited for the hold {out}"
        assert not out["raised"] and out["busy"] == 0, f"a relieved wait reported busy {out}"


def test_f209_an_insert_side_ebusy_stays_busy_and_counts_no_wait():
    """F-209: a write's TL_EBUSY that came from its insert (an out-of-order head flush refused at the OOO run limit,
    32 runs) with room in the sealed queue stays busy: TimelogBusyError under busy_policy="raise", the record stored,
    no backpressure wait counted. bind-u8's wait turned it into success: tl_wait_backpressure found room, counted a
    wait that never happened and returned TL_OK. No seam: the run limit is reached by the write pattern."""
    import time
    from array import array

    from timelog import Timelog, TimelogBusyError

    chunk = 16384                                   # the OOO chunk for this budget (TL_OOO_CHUNK_MAX_RECORDS)
    log = Timelog(busy_policy="raise", sealed_max_runs=1, sealed_wait_ms=4000, memtable_max_bytes=64 << 20,
                  ooo_budget_bytes=48 << 20)
    log.stop_maintenance()
    top = [10**12]

    def ooo_batch():                                # 16384 records below every earlier one: an OOO head flush
        ts = array("q", range(top[0], top[0] - chunk, -1))
        top[0] -= chunk
        try:
            log.bulk_append(ts, [None] * chunk)
        except TimelogBusyError:                    # stored; the worker is stopped
            pass

    log.append(top[0] + 1, None)                    # the active run's last timestamp: what follows is out of order
    for _ in range(40):                             # 32 runs seal the first memtable into the empty queue
        ooo_batch()
        if log.stats()["memtable"]["sealed_runs"]:
            break
    for _ in range(40):                             # 32 more runs: the run limit, and the queue full
        ooo_batch()
    log.start_maintenance()                         # the worker flushes the queued run: room again
    end = time.monotonic() + 30
    while log.stats()["memtable"]["sealed_runs"] and time.monotonic() < end:
        time.sleep(0.01)
    op, busy = log.stats(), log.busy_events
    raised = False
    try:
        log.append(top[0], None)                    # the head flush is refused at the run limit; the seal succeeds
    except TimelogBusyError:
        raised = True
    after = log.stats()
    stored, events = top[0] in log, log.busy_events
    log.close()
    assert op["memtable"]["sealed_runs"] == 0, f"trigger not reached: the queue never had room {op['memtable']}"
    assert after["operational"]["seals_total"] == op["operational"]["seals_total"] + 1, (
        f"trigger not reached: the write did not seal {op['operational']} {after['operational']}")
    assert raised and stored, f"an insert-side TL_EBUSY was reported as success (F-209); stored={stored}"
    assert after["operational"]["backpressure_waits"] == op["operational"]["backpressure_waits"], (
        f"a wait was counted that never started (F-209) {op['operational']} {after['operational']}")
    assert events == busy + 1, f"busy_events grew by {events - busy}, not 1"


# F-030, a fork while a log opens. CASE "reopen" and "Timelog": the option's own __index__ forks inside the call.
# "thread": a thread of the parent is inside reopen() at the fork. The child answers through a pipe before a deadline.
_F030_OPEN = dedent(
    """
    import json, os, select, signal, threading, time, warnings
    from timelog import Timelog

    warnings.simplefilter("ignore", DeprecationWarning)     # fork() with threads
    st, inside, leave = {}, threading.Event(), threading.Event()

    def fork():
        st["r"], st["w"] = os.pipe()
        st["pid"] = os.fork()

    class ForkIdx:                                           # the option's own code forks inside the call
        def __index__(self):
            if not st:
                fork()
            return 1 << 20

    class WaitIdx:                                           # its thread stays inside reopen() until released
        def __index__(self):
            inside.set()
            leave.wait(60)
            return 1 << 20

    def call(f):
        try:
            return ["ok", repr(f())]
        except Exception as e:
            return [type(e).__name__, str(e)]

    log = Timelog(maintenance="disabled")
    log.close()
    if CASE == "reopen":
        got = call(lambda: log.reopen(memtable_max_bytes=ForkIdx()))
    elif CASE == "Timelog":
        got = call(lambda: Timelog(maintenance="disabled", memtable_max_bytes=ForkIdx()))
    else:
        t = threading.Thread(target=lambda: log.reopen(memtable_max_bytes=WaitIdx()))
        t.start()
        inside.wait(60)
        fork()
        got = call(log.reopen) if st["pid"] == 0 else None
    if not st:
        print(json.dumps({"trigger not reached": got}), flush=True)
        os._exit(0)
    if st["pid"] == 0:
        own = call(lambda: len(Timelog(maintenance="disabled")))
        os.write(st["w"], json.dumps({"call": got, "own log": own}).encode())
        os._exit(0)
    os.close(st["w"])
    leave.set()
    said, deadline = b"", time.monotonic() + 30
    while True:
        left = deadline - time.monotonic()
        if left <= 0 or not select.select([st["r"]], [], [], left)[0]:
            os.kill(st["pid"], signal.SIGKILL)               # this process's own child
            said = b'{"hung": true}'
            break
        chunk = os.read(st["r"], 1 << 16)
        if not chunk:
            break
        said += chunk
    os.waitpid(st["pid"], 0)
    if CASE == "thread":
        t.join()
    print(json.dumps({"child": json.loads(said), "parent": {"call": got and got[0], "closed": log.closed}}), flush=True)
    """
)


@pytest.mark.skipif(not hasattr(os, "fork"), reason="no fork() on this platform")
@pytest.mark.parametrize("case", ["reopen", "Timelog", "thread"])
def test_f030_a_fork_inside_an_open_refuses_in_the_child(compat_package_root, case):
    """F-030: a fork while a log opens. "reopen" and "Timelog": the option's own __index__ forks inside the call, and
    the child's call returned as if it had opened a log, which then refused every call. "thread": a thread of the
    parent is inside reopen() at the fork, and the child's reopen() said "Timelog initialization already in progress".
    Each raises the fork rule now, and the parent's open goes on. The child starts with core dumps off."""
    import resource

    env = {**os.environ, "PYTHONPATH": compat_package_root + os.pathsep + os.environ.get("PYTHONPATH", "")}
    try:
        p = subprocess.run([sys.executable, "-c", _THREADS_FAIL + f"CASE = {case!r}\n" + _F030_OPEN], env=env,
                           capture_output=True, text=True, timeout=120, check=False,
                           preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    except subprocess.TimeoutExpired:
        pytest.fail("the parent hung")
    assert p.returncode == 0, f"crash (rc={p.returncode}); stderr:\n{p.stderr[-6000:]}"
    got = json.loads(p.stdout.strip().splitlines()[-1])
    assert got.get("child") == {"call": ["TimelogError", _F030_MSG], "own log": ["ok", "0"]}, got
    assert got["parent"] == {"call": None if case == "thread" else "ok", "closed": case == "Timelog"}, got


# F-030: a fork() child and the logs its parent opened. HOLD: a thread of the parent is inside log.flush(), held there
# by the seam with the op token taken, at the fork. The child answers through a pipe, read before a deadline, then
# leaves through interpreter exit: a child that hangs is killed, and the test fails.
_F030_FORK = dedent(
    """
    import array, gc, json, os, select, signal, sys, threading, time, warnings, weakref
    from timelog import Timelog

    warnings.simplefilter("ignore", DeprecationWarning)     # fork() with threads

    class P:
        pass

    log = Timelog(busy_policy="silent")                      # the background worker runs
    log.extend([(i, i) for i in range(1000)])
    for i in range(10):
        log.append(2000 + i, P())
    it = log[0:1000]
    next(it)                                                 # a reader the child inherits; it pins the log
    log.delete_range(2000, 2010)
    log.flush()                                              # drops the 10 rows: the older reader keeps them retired
    queued = log.retired_queue_len
    log2, p2 = Timelog(maintenance="disabled"), P()
    log2.append(1, p2)
    log3, m3 = Timelog(maintenance="disabled"), P()
    log3.append(1, (log3, m3))                               # a cycle that only log3's tp_clear breaks
    wr2 = weakref.ref(p2)
    if HOLD:
        log.append(3000, "x")                                # so the flush has work
        held = Timelog._test_holds()
        os.environ["TL_PY_TEST_CALL_HOLD_US"] = "600000000"
        threading.Thread(target=log.flush, daemon=True).start()
        while Timelog._test_holds() == held:                 # until the flush holds the op token
            time.sleep(0.001)
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(r)
        os.environ["TL_PY_TEST_CALL_HOLD_US"] = "0"          # the child's own log is not held
        out = {}

        def call(name, f):
            try:
                out[name] = ["ok", repr(f())]
            except Exception as e:
                out[name] = [type(e).__name__, str(e)]

        call("closed", lambda: log.closed)
        call("retired_queue_len", lambda: log.retired_queue_len)
        call("append", lambda: log.append(5, "x"))
        call("bulk_append", lambda: log.bulk_append(array.array("q", range(4097)), [None] * 4097))
        call("extend", lambda: log.extend([(5, "x")]))
        call("flush", log.flush)
        call("len", lambda: len(log))
        call("slice", lambda: log[0:10])
        call("it.view", it.view)
        call("reopen", log.reopen)
        call("maint_step", log.maint_step)                   # a log with a worker
        call("start_maintenance", log2.start_maintenance)    # and one without
        call("with", log2.__enter__)
        call("next(it)", lambda: next(it)[0])
        call("close", log.close)
        del log2, p2
        call("p2 kept", lambda: wr2() is not None)
        del log3, m3
        alive = sum(type(o) is P for o in gc.get_objects())
        gc.collect()                                         # clears wr3 even when m3 stays: count the objects
        call("m3 kept", lambda: sum(type(o) is P for o in gc.get_objects()) == alive)
        own = Timelog(maintenance="disabled")
        own.append(1, "y")
        own.flush()
        call("own log", lambda: len(own))
        own.close()
        os.write(w, json.dumps(out).encode())
        sys.exit(0)                                          # interpreter exit with the inherited log and reader
    os.close(w)
    said, deadline = b"", time.monotonic() + 30
    while True:
        left = deadline - time.monotonic()
        if left <= 0 or not select.select([r], [], [], left)[0]:
            os.kill(pid, signal.SIGKILL)                     # this process's own child
            os.waitpid(pid, 0)
            print(json.dumps({"hung, after": said.decode()}), flush=True)
            os._exit(0)
        chunk = os.read(r, 1 << 16)
        if not chunk:
            break
        said += chunk
    status = os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1])
    if not HOLD:
        log.append(4000, "z")                                # the parent's log writes on
    print(json.dumps({"queued": queued, "status": status, "child": json.loads(said or b"{}"), "rows": len(log)}), flush=True)
    os._exit(0)                                              # the held flush never returns
    """
)
_F030_MSG = ("this log was inherited through fork(): the child may only close() or drop it; nothing was stored; "
             "open a new Timelog in the child")


@pytest.mark.skipif(not hasattr(os, "fork"), reason="no fork() on this platform")
@pytest.mark.parametrize("hold", [False, True], ids=["idle", "hold"])
def test_f030_a_fork_child_refuses_an_inherited_log_and_opens_its_own(compat_package_root, hold):
    """F-030: in a fork() child, a log its parent opened reads closed. close() returns and frees nothing; a call that
    would lock the log raises TimelogError and stores nothing, reopen() too; maint_step(), start_maintenance() and
    __enter__ raise that fork rule, not their maintenance mode's rule, on a log with a worker or without; the retired
    queue reads 0, as a closed log's does; dropping the log frees nothing, so its payloads stay, in a cycle too; a
    reader made before the fork reads on; a log the child opens works; the parent's log is unchanged. "hold": the same
    while a thread of the parent is inside flush(), holding the op token: 1.4.0's child hung in close(), in every write
    and in flush(). The child starts with core dumps off."""
    import resource

    if hold:
        _require_hooks()
    env = {**os.environ, "PYTHONPATH": compat_package_root + os.pathsep + os.environ.get("PYTHONPATH", "")}
    try:
        p = subprocess.run([sys.executable, "-c", _THREADS_FAIL + f"HOLD = {hold}\n" + _F030_FORK], env=env,
                           capture_output=True, text=True, timeout=120, check=False,
                           preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    except subprocess.TimeoutExpired:
        pytest.fail("the parent hung")
    assert p.returncode == 0, f"crash (rc={p.returncode}); stderr:\n{p.stderr[-6000:]}"
    got = json.loads(p.stdout.strip().splitlines()[-1])
    assert "hung, after" not in got, f"the fork child hung (F-030): {got}"
    assert got["queued"] > 0, f"trigger not reached: nothing retired at the fork {got}"
    fork = ["TimelogError", _F030_MSG]
    assert got["child"] == {
        "closed": ["ok", "True"], "retired_queue_len": ["ok", "0"], "append": fork, "bulk_append": fork, "extend": fork,
        "flush": fork, "len": fork, "slice": fork, "it.view": fork, "reopen": fork, "maint_step": fork,
        "start_maintenance": fork, "with": fork, "next(it)": ["ok", "1"],
        "close": ["ok", "None"], "p2 kept": ["ok", "True"], "m3 kept": ["ok", "True"], "own log": ["ok", "1"]}, got
    assert got["status"] == 0 and got["rows"] == 1001, got


# F-030, a log the parent closed: threads call close() on it, and on a free-threaded build one waits for core_lock
# detached (TL_PY_WAIT_FREE), where TL_PY_TEST_WAIT_HOLD_US keeps it holding the lock at the fork. The child closes the
# inherited log, as the docs advise, and answers through a pipe before a deadline.
_F030_CLOSED = dedent(
    """
    import json, os, select, signal, threading, time, warnings
    from timelog import Timelog

    warnings.simplefilter("ignore", DeprecationWarning)     # fork() with threads
    log = Timelog(maintenance="disabled")
    log.append(1, "a")
    log.close()
    held = Timelog._test_holds()

    def closes():
        while True:
            log.close()                                      # takes core_lock on a closed log too

    for _ in range(4):
        threading.Thread(target=closes, daemon=True).start()
    while Timelog._test_holds() == held:                     # until a waiter holds core_lock, detached
        time.sleep(0.001)
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(r)
        log.close()
        os.write(w, b"returned")
        os._exit(0)
    os.close(w)
    said = os.read(r, 100) if select.select([r], [], [], 30)[0] else b""
    if not said:
        os.kill(pid, signal.SIGKILL)                         # this process's own child
    os.waitpid(pid, 0)
    print(json.dumps({"child": said.decode() or "hung in close()"}), flush=True)
    os._exit(0)                                              # the held waiter never returns
    """
)


@pytest.mark.skipif(not hasattr(os, "fork"), reason="no fork() on this platform")
def test_f030_close_in_a_fork_child_takes_no_lock_of_a_log_the_parent_closed(compat_package_root):
    """F-030: close() of an inherited log that the parent had closed took core_lock, which a parent thread waiting
    for it detached can hold at the fork: the child hung in close(). The child starts with core dumps off."""
    import resource

    _require_hooks()
    if getattr(sys, "_is_gil_enabled", lambda: True)():
        pytest.skip("a GIL build waits for core_lock attached: no thread holds it detached at a fork")
    env = {**os.environ, "TL_PY_TEST_WAIT_HOLD_US": "600000000",
           "PYTHONPATH": compat_package_root + os.pathsep + os.environ.get("PYTHONPATH", "")}
    try:
        p = subprocess.run([sys.executable, "-c", _THREADS_FAIL + _F030_CLOSED], env=env, capture_output=True,
                           text=True, timeout=120, check=False,
                           preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    except subprocess.TimeoutExpired:
        pytest.fail("the parent hung")
    assert p.returncode == 0, f"crash (rc={p.returncode}); stderr:\n{p.stderr[-6000:]}"
    assert json.loads(p.stdout.strip().splitlines()[-1]) == {"child": "returned"}
