"""Deterministic free-threaded deadlock and lifecycle-race tests, driven by the binding's test seams.

The seams exist only in a _timelog built with -DTL_PY_MODULE_TEST_HOOKS (matrix leg py-314t-hooks, ratchet suite
py-ft-hooks); wheels never define it. TL_PY_TEST_DRAIN_HOLD_US makes the drain hold pin_lock that long, the effect of
the drainer being preempted there; TL_PY_TEST_INCREF_HOLD_US makes every handle-context incref wait that long first;
TL_PY_TEST_CALL_HOLD_US stretches flush(), compact(), maint_step() and stop_maintenance() (detached, under the
op token); TL_PY_TEST_WAIT_HOLD_US makes a waiter that just took core_lock or the op token keep it that long, detached.
TL_PY_TEST_DICT_WALK_HOLD_US makes the config-dict walk wait that long after each key. TL_PY_TEST_SHUT_HOLD_US holds an
extend() stream that long, detached, right after a commit found the log closed.
Timelog._test_holds() counts the holds begun, so a test waits for the hold it needs instead of sleeping.
Elsewhere the seam tests skip, or fail when TL_REQUIRE_TEST_HOOKS=1. The cheap no-hook smoke versions of the F-001
tests are in test_free_threading.py.

Each case runs in a child interpreter: a deadlock ends it through faulthandler (every thread's stack on stderr), or
the parent's timeout for a hang at exit, and the parent survives to report it.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import sysconfig
from textwrap import dedent

import pytest

from timelog import _timelog

FT_BUILD = bool(sysconfig.get_config_var("Py_GIL_DISABLED"))


def _require_hooks(compat_runtime, free_threaded: bool = True) -> None:
    if free_threaded:  # with a GIL nothing stops the world: the deadlock cannot exist
        compat_runtime.require_free_threaded_build()
    if getattr(_timelog, "_TEST_HOOKS", False):
        return
    if os.environ.get("TL_REQUIRE_TEST_HOOKS") == "1":
        pytest.fail("TL_REQUIRE_TEST_HOOKS=1 but _timelog was built without -DTL_PY_MODULE_TEST_HOOKS")
    pytest.skip("needs _timelog built with -DTL_PY_MODULE_TEST_HOOKS (matrix leg py-314t-hooks)")


# Every child first reports whether the _timelog it imported has the seams, and the parent checks it (F-225: a child
# could import a module staged in the source tree); a thread that raises ends the child with rc 70 (F-066).
_PRELUDE = ("import json, os, sys, threading\n"
            "threading.excepthook = lambda a: (sys.__excepthook__(a.exc_type, a.exc_value, a.exc_traceback), "
            "sys.stderr.flush(), os._exit(70))\n"
            "from timelog import _timelog\n"
            "print(json.dumps({'hooks': getattr(_timelog, '_TEST_HOOKS', False)}), flush=True)\n")


def _json_lines(p: subprocess.CompletedProcess) -> list:
    """The child's JSON lines after the prelude's report, which must name a build with the seams."""
    lines = [json.loads(ln) for ln in p.stdout.splitlines() if ln.startswith("{")]
    assert lines[:1] in ([], [{"hooks": True}]), f"the child imported a _timelog without the test seams: {lines[0]}"
    return lines[1:]


def _run_child(script: str, package_root: str, *args: str, timeout: int = 60) -> dict:
    env = os.environ.copy()
    env["PYTHONPATH"] = package_root + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    if FT_BUILD:
        env["PYTHON_GIL"] = "0"
    try:
        p = subprocess.run([sys.executable, "-c", _PRELUDE + script, *args], capture_output=True, env=env, text=True,
                           timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        pytest.fail(f"the child outlived its own bound of {timeout} s")
    lines = _json_lines(p)
    assert p.returncode == 0, f"deadlock or crash (rc={p.returncode}); child stderr:\n{p.stderr[-6000:]}"
    return lines[-1]


def test_f001_test_hooks_only_where_asked():
    """The seams are compiled in exactly when the run asks for them (TL_REQUIRE_TEST_HOOKS=1, the hooks leg).
    cibuildwheel runs this suite on every wheel, so a wheel built with the seams fails here."""
    hooks, asked = bool(getattr(_timelog, "_TEST_HOOKS", False)), os.environ.get("TL_REQUIRE_TEST_HOOKS") == "1"
    assert hooks is asked, f"seams compiled in: {hooks}, asked for (TL_REQUIRE_TEST_HOOKS=1): {asked}"


_CORE_LOCK_WAIT = dedent(
    """
    import faulthandler, gc, json, os, threading, time

    HOLD, D = 1.0, 0.25
    faulthandler.dump_traceback_later(30, exit=True)
    from timelog import Timelog

    gc.disable()                                    # the only stop-the-world is the one below
    log = Timelog(maintenance="disabled")
    payload = [1, 2, 3]                             # referenced only by the log
    log.append(0, payload)
    t, seen = {}, []
    g_in, r_in = threading.Event(), threading.Event()

    def getter():                                   # holds core_lock HOLD s, attached: its incref waits (seam)
        t["g0"] = time.monotonic()
        g_in.set()
        _ = log.retired_queue_len
        t["g1"] = time.monotonic()

    def reader():                                   # waits for core_lock, then keeps it HOLD s, detached (seam)
        g_in.wait()
        time.sleep(D)
        t["r0"] = time.monotonic()
        r_in.set()
        log.min_ts()
        t["r1"] = time.monotonic()

    def stopper():                                  # stops the world once the reader holds core_lock
        r_in.wait()
        time.sleep(HOLD)                            # the getter's hold has ended by now
        t["s0"] = time.monotonic()
        seen.append(any(r is payload for r in gc.get_referents(log)))
        t["s1"] = time.monotonic()

    os.environ["TL_PY_TEST_INCREF_HOLD_US"] = str(int(HOLD * 1e6))
    os.environ["TL_PY_TEST_WAIT_HOLD_US"] = str(int(HOLD * 1e6))
    threads = [threading.Thread(target=f) for f in (getter, reader, stopper)]
    for th in threads:
        th.start()
    for th in threads:
        th.join()
    del os.environ["TL_PY_TEST_INCREF_HOLD_US"], os.environ["TL_PY_TEST_WAIT_HOLD_US"]
    log.close()
    faulthandler.cancel_dump_traceback_later()
    print(json.dumps({"t": t, "seen": seen[0], "hold": HOLD}))
    """
)


@pytest.mark.freethreading
def test_f001_stop_the_world_while_a_thread_waits_for_core_lock(compat_runtime, compat_package_root):
    """F-001 (13A), forced: a getter holds core_lock for 1 s (the incref seam); a reader waits for it and, once it has
    it, keeps it 1 s while still detached (the wait seam: as if preempted between taking and releasing it); then
    gc.get_referents(log) stops the world.

    The 13A fix waits for core_lock detached, so the stop completes during the reader's hold, and its tp_traverse
    reads the live table without the lock. Waiting attached, the stop lasts as long as the reader's hold; a try-lock
    tp_traverse skips the payloads while the detached reader holds core_lock. Until the op token (F-002) a flush held
    core_lock across its whole detached engine call; now no binding path holds it across a detach but this wait.

    F-001's proof, rows F-001 and F-001-traverse: since F-167 a reader no longer parks detached on pin_lock under
    core_lock, so bind/U2's parked-reader test caught a revert of 13A only together with one of F-167 (CP3-A-1).
    """
    _require_hooks(compat_runtime)
    out = _run_child(_CORE_LOCK_WAIT, compat_package_root)
    t, hold = out["t"], out["hold"]
    # Trigger state: the getter held core_lock for the hold; the reader waited for it and then held it, detached, for
    # the hold; the stop request came inside the reader's hold (with GC off nothing else stops the world).
    assert t["g1"] - t["g0"] >= hold and t["r0"] < t["g1"], f"trigger not reached: the reader did not wait {out}"
    assert t["g1"] < t["s0"] < t["g1"] + hold <= t["r1"], f"trigger not reached: {out}"
    assert t["s1"] < t["g1"] + hold, f"the stop-the-world waited for the reader: core_lock waited attached {out}"
    assert out["seen"], f"tp_traverse missed the payload while a detached waiter held core_lock {out}"


_LONG_CALL = dedent(
    """
    import faulthandler, gc, json, os, threading, time

    HOLD, D = 1.5, 0.25
    faulthandler.dump_traceback_later(30, exit=True)
    from timelog import Timelog

    gc.disable()                                    # the only stop-the-world is the one below
    log = Timelog(maintenance="disabled")
    log.append(0, None)
    t = {}
    calling, x_in = threading.Event(), threading.Event()

    def writer():                                   # waits for the flush's op token
        calling.wait()
        time.sleep(D)
        t["x0"] = time.monotonic()
        x_in.set()
        log.append(1, None)
        t["x1"] = time.monotonic()

    def stopper():                                  # stops the world while the writer waits
        x_in.wait()
        time.sleep(D)
        t["g0"] = time.monotonic()
        gc.get_referents(log)
        t["g1"] = time.monotonic()

    threads = [threading.Thread(target=f) for f in (writer, stopper)]
    for th in threads:
        th.start()
    os.environ["TL_PY_TEST_CALL_HOLD_US"] = str(int(HOLD * 1e6))   # the flush runs HOLD s longer, detached
    calling.set()
    t["w0"] = time.monotonic()
    log.flush()
    t["w1"] = time.monotonic()
    for th in threads:
        th.join()
    del os.environ["TL_PY_TEST_CALL_HOLD_US"]
    log.close()
    faulthandler.cancel_dump_traceback_later()
    print(json.dumps({"t": t, "hold": HOLD}))
    """
)


@pytest.mark.freethreading
def test_f002_a_writer_waits_for_a_long_call_detached(compat_runtime, compat_package_root):
    """F-002, forced: a flush runs 1.5 s longer (the call-hold seam) under the op token, without core_lock; a second
    thread appends; then gc.get_referents(log) stops the world.

    The append waits for the whole flush (writes and long engine calls never overlap: the engine's single-writer
    rule), on every build. On free-threaded builds it waits detached (F-001's rule), so the stop completes while the
    flush still runs; on GIL builds it waits holding the GIL, so the flush must give the op token back before it
    takes the GIL again (CP4-C-2: reversed, this deadlocks).
    """
    _require_hooks(compat_runtime, free_threaded=False)
    out = _run_child(_LONG_CALL, compat_package_root)
    t, hold = out["t"], out["hold"]
    # Trigger state: the flush lasted the hold; the append (and on 3.14t the stop request) came inside it.
    assert t["w1"] - t["w0"] >= hold, f"trigger not reached: the flush did not last the hold {out}"
    assert t["w0"] < t["x0"] < t["w0"] + hold, f"trigger not reached: {out}"
    assert t["x1"] >= t["w0"] + hold, f"the append did not wait for the flush: a write overlapped a long call {out}"
    if FT_BUILD:
        assert t["x0"] < t["g0"] < t["w0"] + hold, f"trigger not reached: {out}"
        assert t["g1"] < t["w0"] + hold, f"the stop-the-world waited for the flush: the writer waited attached {out}"


_EXIT_STORE = dedent(
    """
    import json, os, sys, time
    from timelog import Timelog

    log = Timelog(maintenance="disabled", busy_policy="silent")


    class Closer:                                   # module teardown: runs after CPython froze the daemon threads
        def __init__(self):                         # keeps all it needs: the module's globals are gone by then
            self.log, self.hook, self.it = log, sys.argv[1], None
            self.w, self.now, self.dumps = os.write, time.monotonic, json.dumps

        def __del__(self):
            h0 = self.now()
            if self.hook == "len":
                r = len(self.log)                   # core_lock, then pin_lock
            else:
                self.it = None                      # the iterator's pin exit takes pin_lock
                r = "dropped"
            self.w(1, (self.dumps({"h0": h0, "r": r}) + "\\n").encode())


    closer = Closer()
    """
)

_EXIT_MAIN = dedent(
    """
    import json, os, sys, threading, time

    HOLD, D = 1.0, 0.25
    os.environ["TL_PY_TEST_DRAIN_HOLD_US"] = str(int(HOLD * 1e6))   # read by Timelog(): its drains hold pin_lock
    import store                                    # the daemons' frames do not hold its globals: torn down at exit

    log = store.log
    log.extend((ts, object()) for ts in range(64))
    log.delete_range(0, 64)                         # the flush drops these 64, so its drain takes pin_lock
    if store.closer.hook == "drop":
        store.closer.it = iter(log[0:1 << 62])      # a live reader, dropped at teardown
    t, holding = {}, threading.Event()

    def drainer():
        t["d0"] = time.monotonic()
        holding.set()
        log.flush()                                 # its drain holds pin_lock for HOLD s

    def reader():                                   # waits for pin_lock, under core_lock, while the drain holds it
        t["r0"] = time.monotonic()
        len(log)

    threading.Thread(target=drainer, daemon=True).start()
    holding.wait()
    time.sleep(D)
    threading.Thread(target=reader, daemon=True).start()
    time.sleep(D)
    t["x0"] = time.monotonic()                      # the interpreter exits while the drain still holds pin_lock
    print(json.dumps({"t": t, "hold": HOLD}), flush=True)
    """
)


@pytest.mark.freethreading
@pytest.mark.parametrize("hook", ["len", "drop"])
def test_f167_teardown_hook_after_a_daemon_waited_for_pin_lock(compat_runtime, compat_package_root, tmp_path, hook):
    """F-167, forced: a daemon's drain holds pin_lock (the seam) and a daemon reader waits for it when the interpreter
    exits; a module-teardown hook then reads len(log) or drops a live iterator.

    v1.4.0 waited for pin_lock (a PyMutex) detached. CPython handed the mutex to that waiter when the drain released
    it, the waiter was frozen when it re-attached (finalization had begun) and kept pin_lock, and core_lock with it,
    so the hook hung for ever. A waiter that stays attached gets the lock, finishes, and is frozen holding nothing.
    """
    _require_hooks(compat_runtime)
    (tmp_path / "store.py").write_text(_EXIT_STORE)
    (tmp_path / "main.py").write_text(_PRELUDE + _EXIT_MAIN)
    env = os.environ.copy()
    env["PYTHONPATH"] = os.pathsep.join(filter(None, [compat_package_root, str(tmp_path), env.get("PYTHONPATH")]))
    env["PYTHON_GIL"] = "0"
    try:
        p = subprocess.run([sys.executable, "main.py", hook], cwd=tmp_path, capture_output=True, env=env, text=True,
                           timeout=30, check=False)
    except subprocess.TimeoutExpired:
        pytest.fail(f"exit hung: the teardown hook ({hook}) waited for a lock a frozen daemon kept (F-167)")
    assert p.returncode == 0, f"crash (rc={p.returncode}); child stderr:\n{p.stderr[-6000:]}"
    lines = _json_lines(p)
    assert len(lines) == 2, f"trigger not reached: the teardown hook did not run {p.stdout!r}"
    (out, done), t = lines, lines[0]["t"]
    # Trigger state: the reader was waiting and the exit began while the drain held pin_lock; the hook ran after the
    # hold ended, so finalization froze the daemons only once the holder had let go.
    assert t["r0"] < t["x0"] < t["d0"] + out["hold"] <= done["h0"], f"trigger not reached: {lines}"
    assert done["r"] == (0 if hook == "len" else "dropped"), lines


_TOKEN_STORE = dedent(
    """
    import json, os, sys, time
    from timelog import Timelog

    log = (Timelog(maintenance="disabled", busy_policy="silent") if sys.argv[1] == "maint_step" else
           Timelog(busy_policy="silent", sealed_max_runs=1, memtable_max_bytes=64 << 10, sealed_wait_ms=30000))


    class Closer:                                   # module teardown: runs after CPython froze the daemon threads
        def __init__(self):                         # keeps all it needs: the module's globals are gone by then
            self.log, self.w, self.now, self.dumps = log, os.write, time.monotonic, json.dumps

        def __del__(self):
            h0 = self.now()
            try:
                self.log.close()                    # a write call: waits for the op token
                r = "closed"
            except Exception as e:                  # an answer too: the parent checks it
                r = type(e).__name__
            self.w(1, (self.dumps({"h0": h0, "h1": self.now(), "r": r}) + "\\n").encode())


    closer = Closer()
    """
)

_TOKEN_MAIN = dedent(
    """
    import json, os, sys, threading, time

    HOLD, CASE = 1.0, sys.argv[1]
    seam = "TL_PY_TEST_CALL_HOLD_US" if CASE == "maint_step" else "TL_PY_TEST_DROP_HOLD_US"
    os.environ[seam] = str(int(HOLD * 1e6))         # set before any thread runs: no setenv races a getenv
    import store                                    # the daemons' frames do not hold its globals: torn down at exit

    log, t, inside = store.log, {}, threading.Event()
    if CASE == "backpressure":                      # the worker's flush of record 0's run sits HOLD s in on_drop
        log.stop_maintenance()
        log.append(0, 0)
        ts = 1
        while log.stats()["memtable"]["sealed_runs"] == 0:
            log.extend([(x, x) for x in range(ts, ts + 1000)])
            ts += 1000
        log.delete_range(0, 1)
        log.start_maintenance()

    def daemon():                                   # holds the op token, detached, when the interpreter exits
        t["c0"] = time.monotonic()
        inside.set()
        if CASE == "maint_step":
            log.maint_step()                        # the call-hold seam keeps it in the engine HOLD s
        else:
            x = 10**9
            while True:                             # the write that finds the queue full waits for the worker
                log.extend([(y, y) for y in range(x, x + 1000)])
                x += 1000

    threading.Thread(target=daemon, daemon=True).start()
    inside.wait()
    end = time.monotonic() + 10
    if CASE == "maint_step":
        time.sleep(0.25)
    else:
        while log.stats()["operational"]["backpressure_waits"] == 0 and time.monotonic() < end:
            time.sleep(0.005)                       # reads go on during the wait
        t["waits"] = log.stats()["operational"]["backpressure_waits"]
    t["x0"] = time.monotonic()                      # the interpreter exits while the daemon holds the op token
    print(json.dumps({"t": t, "hold": HOLD}), flush=True)
    """
)


@pytest.mark.freethreading
@pytest.mark.parametrize("case", ["maint_step", "backpressure"])
def test_f002_teardown_close_after_a_daemon_held_the_op_token(compat_runtime, compat_package_root, tmp_path, case):
    """F-002 (CP4-C-2), forced: a daemon holds the op token, detached, when the interpreter exits: inside maint_step()
    (the call-hold seam) or in a write's backpressure wait (the worker sits in the drop seam); a module-teardown hook
    then calls close(), which waits for the token.

    A long call gives the token back before it re-attaches, so the daemon is frozen at re-attach holding nothing and
    close() finishes. Reversed, the daemon is frozen owning op_lock and close() hangs (free-threaded), or the hook,
    waiting for op_lock with the GIL, deadlocks with the daemon that waits for the GIL (GIL builds).
    """
    _require_hooks(compat_runtime, free_threaded=False)
    (tmp_path / "store.py").write_text(_TOKEN_STORE)
    (tmp_path / "main.py").write_text(_PRELUDE + _TOKEN_MAIN)
    env = os.environ.copy()
    env["PYTHONPATH"] = os.pathsep.join(filter(None, [compat_package_root, str(tmp_path), env.get("PYTHONPATH")]))
    if FT_BUILD:
        env["PYTHON_GIL"] = "0"
    try:
        p = subprocess.run([sys.executable, "main.py", case], cwd=tmp_path, capture_output=True, env=env, text=True,
                           timeout=30, check=False)
    except subprocess.TimeoutExpired:
        pytest.fail(f"exit hung: the teardown close() waited for an op token a frozen daemon kept ({case}, F-002)")
    assert p.returncode == 0, f"crash (rc={p.returncode}); child stderr:\n{p.stderr[-6000:]}"
    lines = _json_lines(p)
    assert len(lines) == 2, f"trigger not reached: the teardown hook did not run {p.stdout!r}"
    (out, done), t = lines, lines[0]["t"]
    if case == "maint_step":                        # the exit came inside the call, the close after it
        assert t["c0"] < t["x0"] < t["c0"] + out["hold"] <= done["h1"], f"trigger not reached: {lines}"
    else:
        assert t["waits"] >= 1, f"trigger not reached: no write waited when the interpreter exited {lines}"
    assert done["r"] == "closed", lines


@pytest.mark.freethreading
def test_f167_lock_operations_per_call(compat_runtime):
    """The work the binding mutexes add to the hot paths, counted by the test build's Timelog._lock_stats() (PLAN 4a:
    count, do not time): an append takes live_lock once; a reader (min_ts) takes pin_lock twice, at entry and exit;
    a drain of n payloads takes live_lock once per payload (the table drop) and once per gate chunk of 4096 (the
    chunk's insert epochs, F-171; CP1 took it per payload), and pin_lock once per chunk. F-167 changed what a waiter
    does, not how often anyone locks."""
    _require_hooks(compat_runtime)
    import array

    from timelog import Timelog

    log = Timelog(maintenance="disabled", busy_policy="silent")
    # Grow the live table for what follows: a write it does not fit grows it outside core_lock first, two more
    # live_lock holds (F-173).
    log.bulk_append(array.array("q", range(-3000, -1500)), [object() for _ in range(1500)])
    log._lock_stats(True)
    for ts in range(1000):
        log.append(ts, object())
    appends = log._lock_stats(True)
    for _ in range(1000):
        log.min_ts()
    readers = log._lock_stats(True)
    n = 10_000
    log.bulk_append(array.array("q", range(10**6, 10**6 + n)), [object() for _ in range(n)])
    log.delete_range(10**6, 10**6 + n)
    log._lock_stats(True)
    log.flush()                                     # drops the n payloads and drains them (no reader is open)
    drain = log._lock_stats(True)
    log.close()
    counts = {k: (v["pin_lock"][0], v["live_lock"][0]) for k, v in
              (("append", appends), ("min_ts", readers), ("drain", drain))}
    chunks = -(-n // 4096)
    assert counts == {"append": (0, 1000), "min_ts": (2000, 0), "drain": (chunks, n + chunks)}, counts


@pytest.mark.freethreading
@pytest.mark.parametrize("limit", [100, 10_000])
def test_f171_a_limited_drain_gates_at_most_max_limit_and_one_chunk(compat_runtime, limit):
    """F-171 (b): with drain_batch_limit=L a drain gates at most max(L, 4096) removed payloads, the first one after a
    mass delete too, and releases at most L; what it did not gate waits for the next calls. CP1's drain claimed and
    gated the whole backlog in its first call (live_lock once per payload, pin_lock once per 4096) and then released L:
    a stall where the limit promises a bound (64 ms for 2M payloads). Counted with Timelog._lock_stats() (PLAN 4a)."""
    _require_hooks(compat_runtime)
    import array

    from timelog import Timelog

    n, chunk = 100_000, 4096
    log = Timelog(maintenance="disabled", busy_policy="silent", drain_batch_limit=limit)
    log.bulk_append(array.array("q", range(n)), [object() for _ in range(n)])
    log.delete_range(0, n)
    log._lock_stats(True)
    log.flush()                                     # drops the n payloads; its drain is the first after the drop
    first, left = log._lock_stats(True), log.retired_queue_len
    for _ in range(n):                              # every reader exit drains: the backlog goes, L at a time
        if not log.retired_queue_len:
            break
        len(log)
    rest = log.retired_queue_len
    log.close()
    assert left == n - limit, f"trigger not reached: the first drain released {n - left} of {n} payloads"
    holds = -(-max(limit, chunk) // chunk)          # one pin_lock hold and one live_lock hold per gated chunk
    assert (first["pin_lock"][0], first["live_lock"][0]) == (holds, holds + limit), (limit, first)
    assert rest == 0, f"{rest} payloads never released"


@pytest.mark.freethreading
def test_f171_a_reader_exit_holds_pin_lock_no_longer_with_more_blocked_payloads(compat_runtime):
    """F-171 (c): a closing reader hands what it blocks back to the drain in O(1), and the drain gates it again in
    chunks of 4096, so pin_lock's longest hold during the close does not grow with the blocked payloads. CP1's exit
    moved its blocked list node by node under pin_lock: about 2 ms of holder CPU per 1M payloads, 95-154x the hold for
    10k (lock_probes.py hold_exit), while other readers waited for it spinning and a stop-the-world waited for them.
    Counted with the test build's Timelog._lock_stats(): the close hands all n back in one retired-stack push. No count
    sees a walk to the list's tail before that push, so the longest hold, the holder's CPU time, must stay far from
    100x: 1.2x to 3.2x under load, 90x to 101x for such a walk."""
    _require_hooks(compat_runtime)
    import array

    from timelog import Timelog

    def close_hold(n):
        log = Timelog(maintenance="disabled", busy_policy="silent")
        log.bulk_append(array.array("q", range(n)), [object() for _ in range(n)])
        reader = iter(log[0:1])                     # opened after the inserts: blocks their release
        log.delete_range(0, n)
        log.flush()                                 # drops the n records; its drain blocks all n on the reader
        pending = log.retired_queue_len
        log._lock_stats(True)
        reader.close()                              # the exit, and its drain: n payloads gated again and released
        st, left = log._lock_stats(True), log.retired_queue_len
        log.close()
        assert pending == n and left == 0, f"trigger not reached: {pending} of {n} blocked, {left} left after the close"
        assert st["pushes"] == 1, f"closing a reader that blocks {n} payloads took {st['pushes']} retired-stack pushes"
        return st["pin_lock"][1]

    small, big = (min(close_hold(n) for _ in range(3)) for n in (5_000, 500_000))
    assert big < 30 * small, (f"closing a reader that blocks 500k payloads holds pin_lock {big / small:.1f}x as long "
                              f"as one that blocks 5k ({big / 1e3:.0f} us of CPU)")


@pytest.mark.freethreading
def test_f095_drains_of_a_mass_delete_hold_live_lock_no_longer_in_a_larger_table(compat_runtime):
    """F-095 (CP6C-A-2): the drains that release a mass delete leave the payload table as it is (a drop is O(1)), and
    the next write shrinks it. bind-u9 shrank it inside the drop, under live_lock: one drain hold walked every entry of
    the old table, on whatever thread drained: a reader's exit, a write, close(). Counted with the test build's
    Timelog._lock_stats() on one table of 2M payloads: the drains' rebuilds, none (one at the same size too, F-432),
    the next write's, one shrink, and the drains' longest hold in CPU time against that shrink, which walks the table,
    builds the new one and frees the old, a munmap of about 84 MB. A drain hold looks up at most 4096 epochs: the
    shrink took 9x to 13x as long here, as low as 5.3x under heavy load. So the line fails a drain that rebuilt or freed
    the table (near 1x); a drain that only read every entry once came to 3x to 4x and passes, as it passed the
    comparison across sizes before (F-392's verifier). Both holds use one table, so its size is the same on both sides.
    Compared across sizes, a hosted runner held 4096 lookups 5.6x as long in a 1M table as in a 100k one, the larger
    out of its cache (CI run 49055785122, F-392)."""
    _require_hooks(compat_runtime, free_threaded=False)
    import array

    from timelog import Timelog

    def holds(n):
        log = Timelog(maintenance="disabled", busy_policy="silent")
        log.bulk_append(array.array("q", range(n)), [object() for _ in range(n)])
        cap = log._lock_stats(True)["live_cap"]
        log.cutoff(n - n // 100)                    # keep 1 %
        log.flush()                                 # each call drains what it removed, with no lock held
        log.compact()
        while log.maint_step():
            pass
        st, left = log._lock_stats(True), log.retired_queue_len
        log.append(n, object())                     # the write after the deletes: its shrink walks the table once
        wr = log._lock_stats()
        log.close()
        assert left == 0 and st["live_lock"][0] >= n - n // 100, f"trigger not reached: {left} undrained, {st}"
        # rebuilds: (tables replaced, of them shrinks, kept for a walker), counted since the reset; one at the same
        # capacity passes a comparison of sizes (F-432)
        assert st["rebuilds"][0] == 0, (f"a drain rebuilt the payload table under live_lock {st['rebuilds'][0]} "
                                        f"time(s): {cap} -> {st['live_cap']} slots")
        assert wr["rebuilds"][:2] == (1, 1) and wr["live_cap"] < cap // 16, (
            f"the write after deleting 99 % of {n} payloads rebuilt the table {wr['rebuilds'][0]} time(s), "
            f"{wr['rebuilds'][1]} of them shrinks, and left it at {wr['live_cap']} of {cap} slots")
        return st["live_lock"][1], wr["live_lock"][1]

    # The shortest of 3 runs each: other processes' memory traffic now and then stretches one 4096-lookup hold (see the
    # F-171 test above).
    drain, shrink = (min(x) for x in zip(*(holds(2_000_000) for _ in range(3))))
    assert 2 * drain < shrink, (f"draining 1.98M removed payloads held live_lock {drain / 1e3:.0f} us of CPU, "
                                f"{drain / shrink:.2f} of the write's shrink of the same table ({shrink / 1e3:.0f} us)")


_TABLE_RACE = dedent(
    """
    import faulthandler, gc, time, weakref
    from array import array
    from timelog import Timelog

    faulthandler.dump_traceback_later(90, exit=True)    # names the stack of a slow run: a parent's 100 s would not

    class P:
        __slots__ = ("k", "__weakref__")

        def __init__(self, k):
            self.k = k

    stop, errors, gcs = threading.Event(), [], [0]

    def collector():                                # 3.14t: each collection stops the world
        while not stop.wait(0.001):                 # back to back one child ran 11060 collections past its bound; 30 to 200 is normal
            gc.collect()
            gcs[0] += 1

    def checker(log, done):                         # gc's view of the log; _lock_stats() walks it as tp_traverse does
        while not done.is_set():
            for o in gc.get_referents(log):         # payloads, or the facade's int, bool and dict slots and its type
                if type(o) is not P and not isinstance(o, (int, dict, type)):
                    errors.append(f"a referent of the log is a {type(o).__name__}")
            try:
                log._lock_stats()
            except Exception:                       # closed
                pass

    gt = threading.Thread(target=collector)
    gt.start()
    totals, rounds, refs = [0, 0, 0], 0, []
    end = time.monotonic() + 3.0
    while (rounds < 3 or time.monotonic() < end) and not errors:
        log = Timelog(maintenance="disabled", busy_policy="silent")
        done = threading.Event()
        th = threading.Thread(target=checker, args=(log, done))
        th.start()
        shared = [P(-1 - i) for i in range(8)]     # stored 4 times each, then once per cycle; never deleted
        refs += [weakref.ref(o) for o in shared]
        log.extend([(-100 + i, shared[i % 8]) for i in range(32)])
        keep, ts = {}, 0
        for cycle in range(4):
            n = (4_000, 12_000, 40_000)[(rounds + cycle) % 3]
            objs = [P(ts + i) for i in range(n)]
            refs += [weakref.ref(o) for o in objs]
            log.bulk_append(array("q", range(ts, ts + n)), objs)   # the table grows
            keep.update((t, t) for t in range(ts, ts + n, n // 50))
            ts += n
            del objs
            lo = 0
            for t in sorted(keep):                  # delete all but the survivors
                if t > lo:
                    log.delete_range(lo, t)
                lo = t + 1
            log.delete_range(lo, ts)
            log.flush()                             # drops them; its drain leaves holes
            if cycle % 2:
                log.compact()
                while log.maint_step():
                    pass
            log.append(-1, shared[cycle])           # the next write shrinks the table
        got = {t: o.k for t, o in log[0:]}
        if got != keep:
            errors.append(f"round {rounds}: {len(got)} records, the model {len(keep)}")
        totals = [a + b for a, b in zip(totals, log._lock_stats()["rebuilds"])]
        log.close()                                 # while the checker and the collector run
        done.set()
        th.join()
        rounds += 1
        del shared, log
    stop.set()
    gt.join()
    gc.collect()
    alive = sum(r() is not None for r in refs)
    print(json.dumps({"rounds": rounds, "gcs": gcs[0], "rebuilds": totals, "alive": alive, "errors": errors[:3]}))
    """
)


@pytest.mark.freethreading
def test_f095_rebuilds_shrinks_and_frees_race_gc_and_close(compat_runtime, compat_package_root):
    """F-095, F-008 (CP6C-C-4): rounds of a log whose payload table grows with fresh payloads, shrinks at the write
    after each mass delete and frees what it replaced, while a thread loops gc.collect() (each a stop-the-world on
    3.14t), another gc.get_referents(log) and Timelog._lock_stats() (whose live_cap read registers as a walker), and
    close() ends each round under them. Checked: the log against the model, referents are payloads, and every payload
    dead after close(), those stored 8 times included. Triggers counted by the test build's _lock_stats()["rebuilds"]:
    rebuilds that replaced a table, shrinks, rebuilds that kept the old table for a walker."""
    _require_hooks(compat_runtime)
    out = _run_child(_TABLE_RACE, compat_package_root, timeout=100)
    rebuilds, shrinks, kept = out["rebuilds"]
    assert out["rounds"] >= 3 and out["gcs"] > 0 and shrinks > 0 and rebuilds > kept, f"trigger not reached: {out}"
    assert not out["errors"], out
    assert out["alive"] == 0, f"{out['alive']} payloads alive after close() (F-095, F-008) {out}"


@pytest.mark.freethreading
def test_f171_a_drain_gate_steps_over_each_open_reader_at_most_once_per_hold(compat_runtime):
    """F-171 (a), F-212: payloads removed by the worker, then 100 readers opened (younger than every removal), then one
    drain: each pin_lock hold of its gate steps over at most readers + 1 pins (the cursor only steps back), counted by
    the test build's Timelog._lock_stats(). CP1's walk searched from the youngest pin for every node: 4096 x 100 steps
    per hold. lock_probes.py's hold_readers takes its verdict from the same count; its time ratio moved with other
    processes' memory traffic (CP4 review c)."""
    _require_hooks(compat_runtime, free_threaded=False)
    import array
    import time

    from timelog import Timelog

    n, readers = 10_000, 100
    log = Timelog(busy_policy="silent")
    log.stop_maintenance()
    log.bulk_append(array.array("q", range(n)), [object() for _ in range(n)])
    log.flush()
    log.delete_range(0, n)
    log.flush()
    log.compact()                                   # requested only: the worker is stopped
    log.start_maintenance()                         # the worker compacts and drops the n records; nobody drains
    end = time.monotonic() + 30
    while log.retired_queue_len < n and time.monotonic() < end:
        time.sleep(0.01)
    pending = log.retired_queue_len
    its = [iter(log[n:n + 1]) for _ in range(readers)]   # younger than every removal: the gate steps past them
    log._lock_stats(True)
    log.append(n + 5, None)                         # one drain gates the n nodes, a chunk per pin_lock hold
    holds, _, steps = log._lock_stats(True)["pin_lock"]
    left = log.retired_queue_len
    for it in its:
        it.close()
    log.close()
    assert pending == n and left == 0 and holds >= 3, f"trigger not reached: {pending} pending, {left} left, {holds} holds"
    assert steps <= readers + 1, f"a gate hold stepped over {steps} pins with {readers} open readers (F-171 a)"


@pytest.mark.freethreading
@pytest.mark.stress
def test_f167_lock_probes(compat_runtime, compat_repo_root):
    """One run of every probe in benchmarks/lock_probes.py, the binding-lock gate of CP4, CP6 and CP11 (20 runs on
    3.13, 3.14 and 3.14t there): exits while daemons use the log, starvation, stalls, stop-the-world progress,
    pin_lock holds against 100x the nodes and 1,000x the readers and at a reader exit, exactly-once release. Here it
    keeps the script working."""
    _require_hooks(compat_runtime)
    compat_runtime.require_stress_enabled()
    script = os.path.join(compat_repo_root, "benchmarks", "lock_probes.py")
    p = subprocess.run([sys.executable, script, "--runs", "1", "--jobs", "2"],
                       capture_output=True, text=True, timeout=600, check=False)
    assert p.returncode == 0 and "RESULT: PASS" in p.stdout, p.stdout + p.stderr[-3000:]


_KEPT_CONTEXT = dedent(
    """
    import faulthandler, gc, json, os, sys, threading, time

    ACTION, HOLD = sys.argv[1], 1.0
    faulthandler.dump_traceback_later(30, exit=True)
    from timelog import Timelog

    keep = []

    class Box:
        def __del__(self):
            keep.append(self)                       # resurrects the box, its reader and the log

    log = Timelog(maintenance="disabled")
    box = Box()
    log.append(1, box)
    box.it, box.log = iter(log[0:10]), log
    del log, box
    gc.collect()                                    # the finalizer closes the log; the live reader defers it
    if not keep or not keep[0].log.closed:
        sys.exit("trigger not reached: the finalizer did not close and resurrect the log")
    log = keep[0].log
    list(keep[0].it)                                # the reader ends: the closed log alone keeps handle_ctx
    keep.clear()
    t = {}

    def getter():                                   # loads handle_ctx under core_lock, then waits before its incref
        t["g0"] = time.monotonic()
        _ = log.retired_queue_len
        t["g1"] = time.monotonic()

    os.environ["TL_PY_TEST_INCREF_HOLD_US"] = str(int(HOLD * 1e6))
    th = threading.Thread(target=getter)
    th.start()
    while Timelog._test_holds() < 1:                # until the getter waits, holding core_lock
        time.sleep(0.001)
    t["a0"] = time.monotonic()
    log.close() if ACTION == "close" else log.reopen()   # drops the kept handle_ctx
    t["a1"] = time.monotonic()
    th.join()
    del os.environ["TL_PY_TEST_INCREF_HOLD_US"]
    log.close()
    faulthandler.cancel_dump_traceback_later()
    print(json.dumps({"t": t, "hold": HOLD}), flush=True)
    os._exit(0)                                     # a context freed under the getter can hang the exit
    """
)


@pytest.mark.freethreading
@pytest.mark.parametrize("action", ["close", "reopen"])
def test_f174_dropping_a_kept_handle_ctx_waits_for_core_lock(compat_runtime, compat_package_root, action):
    """F-174, forced: a log its finalizer closed while a reader pinned it keeps its handle_ctx. A getter loads that
    context under core_lock and waits before taking its reference (the seam) while close() or reopen() drops the
    context. The drop must wait for the getter's core_lock section; stack patch 10 dropped it without the lock, so
    the context was freed under the getter (a use after free on 3.14t)."""
    _require_hooks(compat_runtime)
    out = _run_child(_KEPT_CONTEXT, compat_package_root, action)
    t, hold = out["t"], out["hold"]
    # Trigger state: the getter's seam held, and the drop began inside it (the child waited for the hold to begin).
    assert t["g1"] - t["g0"] >= hold and t["a0"] < t["g0"] + hold, f"trigger not reached: {out}"
    assert t["a1"] >= t["g0"] + hold, f"{action}() dropped handle_ctx while the getter held core_lock {out}"


_CONFIG_WALK = dedent(
    """
    import faulthandler, gc, json, os, threading, time
    from timelog import Timelog

    faulthandler.dump_traceback_later(50, exit=True)
    gc.disable()                                    # no stop-the-world waits on the walker's hold
    HOLD = 1.0
    d = {"target_records": 1000}
    d["".join(["zz_", "victim"])] = 1               # an unknown key that only d references
    t, out = {}, {}

    cls = _timelog.Timelog if sys.argv[1] == "binding" else Timelog

    def builder():                                  # the walk waits after each key (the seam)
        t["b0"] = time.monotonic()
        try:
            cls(adaptive=d, maintenance="disabled").close()
            out["result"] = "built"
        except ValueError as e:
            out["result"] = str(e)
        t["b1"] = time.monotonic()

    os.environ["TL_PY_TEST_DICT_WALK_HOLD_US"] = str(int(HOLD * 1e6))
    th = threading.Thread(target=builder)
    th.start()
    while Timelog._test_holds() < 1:                # until the walk is in its first hold
        time.sleep(0.001)
    t["c0"] = time.monotonic()
    d.clear()                                       # inside the walk's first hold
    t["c1"] = time.monotonic()
    th.join()
    del os.environ["TL_PY_TEST_DICT_WALK_HOLD_US"]
    faulthandler.cancel_dump_traceback_later()
    print(json.dumps({"t": t, "hold": HOLD, **out}))
    """
)


@pytest.mark.freethreading
@pytest.mark.parametrize("which", ["binding", "facade"])
def test_f004_config_walk_reads_its_own_copy(which, compat_runtime, compat_package_root):
    """F-004, forced (F-200): the walk over an adaptive dict waits after each key (the seam) while another thread
    clears the dict. The walk reads the copy it took first, so it still meets the unknown key and raises. Walking the
    caller's dict, as 1.4.0 did, finds the dict emptied under it and builds the log (or reads a freed key on 3.14t).
    The binding's own type shows it: the facade hands the binding a dict it built itself (F-302), which no other
    thread holds, so through the facade the walk meets the key whichever dict it reads.
    The racing version without seams is test_free_threading.py's test_f004_config_dict_mutated_during_construction."""
    _require_hooks(compat_runtime)
    out = _run_child(_CONFIG_WALK, compat_package_root, which)
    t, hold = out["t"], out["hold"]
    # Trigger state: the walk's seam held, and the clear came inside its first hold (the child waited for it).
    assert t["b1"] - t["b0"] >= hold and t["c1"] < t["b0"] + hold, f"trigger not reached: {out}"
    assert out["result"] == "Unknown key 'zz_victim' in adaptive dict", out


_REOPEN_OVERLAP = dedent(
    """
    import faulthandler, gc, json, os, threading, time
    from timelog import Timelog, TimelogError

    faulthandler.dump_traceback_later(50, exit=True)
    gc.disable()                                    # no stop-the-world waits on the walker's hold
    HOLD = 1.0
    log = Timelog(maintenance="disabled")
    log.close()
    t, won = {}, {}

    def first():                                    # its config walk waits after each key (the seam)
        t["a0"] = time.monotonic()
        log.reopen(adaptive={"target_records": 1000})
        won["first"] = "ok"
        t["a1"] = time.monotonic()

    os.environ["TL_PY_TEST_DICT_WALK_HOLD_US"] = str(int(HOLD * 1e6))
    th = threading.Thread(target=first)
    th.start()
    while Timelog._test_holds() < 1:                # until the first reopen() is in its walk
        time.sleep(0.001)
    t["b0"] = time.monotonic()
    try:
        log.reopen()
        won["second"] = "ok"
    except TimelogError as e:
        won["second"] = str(e)
    t["b1"] = time.monotonic()
    th.join()
    del os.environ["TL_PY_TEST_DICT_WALK_HOLD_US"]
    log.append(1, "x")
    rows = len(list(log))
    log.close()
    faulthandler.cancel_dump_traceback_later()
    print(json.dumps({"t": t, "hold": HOLD, "won": won, "rows": rows}))
    """
)


@pytest.mark.freethreading
def test_f005_a_reopen_inside_another_is_refused(compat_runtime, compat_package_root):
    """F-005 (CP2B-C-9), forced: a thread's reopen() waits in its config walk (the seam) while the main thread calls
    reopen(). One reopen() may win: v1.4.0 let both build an engine, and the late one overwrote the early one's
    (its engine and worker thread leaked). The racing version is test_free_threading.py's
    test_f005_concurrent_reopen_opens_one_engine."""
    _require_hooks(compat_runtime)
    out = _run_child(_REOPEN_OVERLAP, compat_package_root)
    t, hold = out["t"], out["hold"]
    # Trigger state: the first reopen()'s seam held, and the second ran inside its first hold.
    assert t["a1"] - t["a0"] >= hold and t["b1"] < t["a0"] + hold, f"trigger not reached: {out}"
    assert out["won"] == {"first": "ok", "second": "Timelog initialization already in progress"}, out
    assert out["rows"] == 1, out


_SHUT_REOPEN = dedent(
    """
    import faulthandler, json, os, threading, time
    from timelog import Timelog, TimelogError
    from timelog import _timelog

    faulthandler.dump_traceback_later(50, exit=True)
    HOLD = 1.0
    out = {}
    for shape in ("facade", "raw"):
        log = Timelog(maintenance="disabled")
        t = {}
        base = Timelog._test_holds()

        def other():                                # reopens while the stream is held after its commit (the seam)
            while Timelog._test_holds() == base:
                time.sleep(0.001)
            t["r0"] = time.monotonic()
            log.reopen()
            t["r1"] = time.monotonic()

        def rows():
            for i in range(3000):
                if i == 1500:
                    log.close()                     # the stream's second commit finds the log closed
                yield (i, None)

        th = threading.Thread(target=other)
        th.start()
        os.environ["TL_PY_TEST_SHUT_HOLD_US"] = str(int(HOLD * 1e6))
        t["x0"] = time.monotonic()
        try:
            (_timelog.Timelog.extend if shape == "raw" else Timelog.extend)(log, rows())
            got = "returned"
        except TimelogError as e:
            got = [str(e), getattr(e, "__notes__", None), str(e.__cause__)]
        t["x1"] = time.monotonic()
        del os.environ["TL_PY_TEST_SHUT_HOLD_US"]
        th.join()
        out[shape] = {"got": got, "t": t, "holds": Timelog._test_holds() - base, "closed": log.closed,
                      "rows": None if log.closed else len(log)}
        if not log.closed:
            log.close()
    faulthandler.cancel_dump_traceback_later()
    print(json.dumps({"out": out, "hold": HOLD}))
    """
)


@pytest.mark.freethreading
def test_f434_a_reopen_right_after_a_commit_found_the_log_closed_fails_the_extend(compat_runtime, compat_package_root):
    """F-434 (b4-verify N-3), forced: an extend() input closes the log at row 1,500, so the stream's second commit finds
    it closed; the seam holds the stream right there, detached, and another thread reopens the log in the hold. The
    stream read the open it found closed after the hold, lock-free: the log was open again, so it took none, and
    extend() raised "Timelog is closed" with no note on an open, empty log, the 1,024 rows gone with the closed log. It
    reads that open with the closed state under core_lock now, at the commit, and raises the lifecycle rule's
    TimelogError, raised from "Timelog is closed", through the facade and the raw extend(). Both builds: the hold is
    detached; unforced, only a free-threaded build's other thread lands there, and the reopen's own order, its count
    of opens before its closed state, was a second such window."""
    _require_hooks(compat_runtime, free_threaded=False)
    out = _run_child(_SHUT_REOPEN, compat_package_root)
    hold = out["hold"]
    for shape, o in out["out"].items():
        t = o["t"]
        # Trigger state: one hold, which the stream waited out, and the reopen ran inside it.
        assert o["holds"] == 1 and t["x1"] - t["x0"] >= hold, f"trigger not reached: {out}"
        assert t["r1"] - t["r0"] < hold / 2, f"trigger not reached: the reopen took half the hold {out}"
        assert o["got"] != "returned", out
        msg, notes, cause = o["got"]
        assert msg.startswith("extend(): the log was closed and reopened during this call"), f"{shape}: {o}"
        assert " the 1024 record(s) this call stored went with the closed log" in msg, f"{shape}: {o}"
        assert (notes, cause, o["closed"], o["rows"]) == (None, "Timelog is closed", False, 0), f"{shape}: {o}"
