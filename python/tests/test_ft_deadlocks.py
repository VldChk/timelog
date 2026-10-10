"""Deterministic free-threaded deadlock and lifecycle-race tests, driven by the binding's test seams.

The seams exist only in a _timelog built with -DTL_PY_MODULE_TEST_HOOKS (matrix leg py-314t-hooks, ratchet suite
py-ft-hooks); wheels never define it. TL_PY_TEST_DRAIN_HOLD_US makes the drain hold pin_lock that long, the effect of
the drainer being preempted there; TL_PY_TEST_INCREF_HOLD_US makes every handle-context incref wait that long first;
TL_PY_TEST_CALL_HOLD_US stretches flush(), compact(), maint_step() and stop_maintenance() with core_lock held.
Elsewhere the seam tests skip, or fail when TL_REQUIRE_TEST_HOOKS=1. The cheap no-hook smoke versions of the F-001
tests are in test_free_threading.py.

Each case runs in a child interpreter: a deadlock ends it through faulthandler (every thread's stack on stderr), and
the parent survives to report it.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from textwrap import dedent

import pytest

from timelog import _timelog


def _require_hooks(compat_runtime) -> None:
    compat_runtime.require_free_threaded_build()  # with a GIL nothing stops the world: the deadlock cannot exist
    if getattr(_timelog, "_TEST_HOOKS", False):
        return
    if os.environ.get("TL_REQUIRE_TEST_HOOKS") == "1":
        pytest.fail("TL_REQUIRE_TEST_HOOKS=1 but _timelog was built without -DTL_PY_MODULE_TEST_HOOKS")
    pytest.skip("needs _timelog built with -DTL_PY_MODULE_TEST_HOOKS (matrix leg py-314t-hooks)")


def _run_child(script: str, package_root: str, *args: str) -> dict:
    env = os.environ.copy()
    if package_root:
        env["PYTHONPATH"] = package_root + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    env["PYTHON_GIL"] = "0"
    try:
        p = subprocess.run([sys.executable, "-c", script, *args], capture_output=True, env=env, text=True,
                           timeout=60, check=False)
    except subprocess.TimeoutExpired:
        pytest.fail("the child outlived its own faulthandler bound")
    assert p.returncode == 0, f"deadlock or crash (rc={p.returncode}); child stderr:\n{p.stderr[-6000:]}"
    return json.loads(p.stdout.strip().splitlines()[-1])


def test_f001_test_hooks_only_where_asked():
    """The seams are compiled in exactly when the run asks for them (TL_REQUIRE_TEST_HOOKS=1, the hooks leg).
    cibuildwheel runs this suite on every wheel, so a wheel built with the seams fails here."""
    hooks, asked = bool(getattr(_timelog, "_TEST_HOOKS", False)), os.environ.get("TL_REQUIRE_TEST_HOOKS") == "1"
    assert hooks is asked, f"seams compiled in: {hooks}, asked for (TL_REQUIRE_TEST_HOOKS=1): {asked}"


_PARKED_READER = dedent(
    """
    import faulthandler, gc, json, os, sys, threading, time

    WAITER, HOLD, D = sys.argv[1], 1.5, 0.25
    faulthandler.dump_traceback_later(30, exit=True)        # a deadlock ends the child with every thread's stack
    os.environ["TL_PY_TEST_DRAIN_HOLD_US"] = str(int(HOLD * 1e6))   # read by Timelog(): its drains hold pin_lock
    from timelog import Timelog

    gc.disable()                                    # the only stop-the-world is the one below
    log = Timelog(maintenance="disabled")
    payload = [1, 2, 3]                             # referenced only by the log
    log.append(0, payload)
    log.extend((ts, object()) for ts in range(1, 65))
    log.delete_range(1, 65)                         # the flush drops these 64, so its drain takes pin_lock
    t, seen = {}, []
    flushing, r_in, x_in = threading.Event(), threading.Event(), threading.Event()

    def reader():                                   # takes core_lock, then parks on pin_lock under it
        flushing.wait()
        time.sleep(D)
        t["r0"] = time.monotonic()
        r_in.set()
        log.min_ts()
        t["r1"] = time.monotonic()

    def waiter():                                   # waits for core_lock: attached in v1.4.0
        r_in.wait()
        time.sleep(D)
        t["x0"] = time.monotonic()
        x_in.set()
        _ = log.retired_queue_len if WAITER == "getter" else log.min_ts()
        t["x1"] = time.monotonic()

    def stopper():                                  # stops the world while the reader holds core_lock
        x_in.wait()
        time.sleep(D)
        t["g0"] = time.monotonic()
        seen.append(any(r is payload for r in gc.get_referents(log)))
        t["g1"] = time.monotonic()

    threads = [threading.Thread(target=f) for f in (reader, waiter, stopper)]
    for th in threads:
        th.start()
    flushing.set()
    t["w0"] = time.monotonic()
    log.flush()                                     # its drain holds pin_lock for HOLD s
    t["w1"] = time.monotonic()
    for th in threads:
        th.join()
    log.close()
    faulthandler.cancel_dump_traceback_later()
    print(json.dumps({"t": t, "seen": seen[0], "hold": HOLD}))
    """
)


@pytest.mark.freethreading
@pytest.mark.parametrize("waiter", ["getter", "reader"])
def test_f001_stop_the_world_with_a_reader_parked_under_core_lock(compat_runtime, compat_package_root, waiter):
    """F-001, forced: a flush's drain holds pin_lock (the seam); a reader takes core_lock and parks on pin_lock under
    it; a second thread waits for core_lock (a retired_queue_len getter: FORMAL-TLA-1's one-reader trace; or a second
    reader: BIND-1); then gc.get_referents(log) stops the world.

    v1.4.0 waited for core_lock attached, so the stop never completed (hang). Its try-lock tp_traverse skipped the
    payloads while the reader held core_lock (miss). The 13A fix waits detached and traverses without the lock.
    """
    _require_hooks(compat_runtime)
    out = _run_child(_PARKED_READER, compat_package_root, waiter)
    t, hold = out["t"], out["hold"]
    # Trigger state: the drain held pin_lock; the reader and the waiter were inside their calls when the world was
    # stopped, before the hold ended (with GC off nothing else stops the world, so the waiter was blocked on core_lock).
    assert t["w1"] - t["w0"] >= hold, f"trigger not reached: the drain did not hold pin_lock {out}"
    assert t["r0"] < t["x0"] < t["g0"] < t["w0"] + hold, f"trigger not reached: steps out of order {out}"
    assert t["r1"] > t["g0"] and t["x1"] > t["g0"], f"trigger not reached: nobody waited on core_lock {out}"
    assert out["seen"], f"tp_traverse missed the payload while a reader held core_lock {out}"


_LONG_CALL = dedent(
    """
    import faulthandler, gc, json, os, threading, time

    HOLD, D = 1.5, 0.25
    faulthandler.dump_traceback_later(30, exit=True)
    from timelog import Timelog

    gc.disable()                                    # the only stop-the-world is the one below
    log = Timelog(maintenance="disabled")
    payload = [1, 2, 3]                             # referenced only by the log
    log.append(0, payload)
    t, seen = {}, []
    calling, x_in = threading.Event(), threading.Event()

    def waiter():                                   # waits for core_lock while the flush holds it
        calling.wait()
        time.sleep(D)
        t["x0"] = time.monotonic()
        x_in.set()
        log.min_ts()
        t["x1"] = time.monotonic()

    def stopper():                                  # stops the world while the waiter waits
        x_in.wait()
        time.sleep(D)
        t["g0"] = time.monotonic()
        seen.append(any(r is payload for r in gc.get_referents(log)))
        t["g1"] = time.monotonic()

    threads = [threading.Thread(target=f) for f in (waiter, stopper)]
    for th in threads:
        th.start()
    os.environ["TL_PY_TEST_CALL_HOLD_US"] = str(int(HOLD * 1e6))   # the flush holds core_lock HOLD s, detached
    calling.set()
    t["w0"] = time.monotonic()
    log.flush()
    t["w1"] = time.monotonic()
    for th in threads:
        th.join()
    log.close()
    faulthandler.cancel_dump_traceback_later()
    print(json.dumps({"t": t, "seen": seen[0], "hold": HOLD}))
    """
)


@pytest.mark.freethreading
def test_f001_stop_the_world_while_a_thread_waits_for_core_lock(compat_runtime, compat_package_root):
    """F-001 (13A), forced: a flush holds core_lock, detached, for 1.5 s (the seam); a reader waits for core_lock;
    then gc.get_referents(log) stops the world.

    The 13A fix waits for core_lock detached, so the stop completes while the flush still runs, and its tp_traverse
    reads the live table without the lock. v1.4.0 waited attached: the stop lasted as long as the engine call
    (F-002's free-threaded half), and the deadlock of the test above once pin_lock parked. Its try-lock tp_traverse
    skipped the payloads while the flush held core_lock.
    """
    _require_hooks(compat_runtime)
    out = _run_child(_LONG_CALL, compat_package_root)
    t, hold = out["t"], out["hold"]
    # Trigger state: the flush held core_lock for the hold; the reader waited for it from before the stop request
    # until the flush ended (with GC off nothing else stops the world).
    assert t["w1"] - t["w0"] >= hold, f"trigger not reached: the flush did not hold core_lock {out}"
    assert t["w0"] < t["x0"] < t["g0"] < t["w0"] + hold <= t["x1"], f"trigger not reached: {out}"
    assert t["g1"] < t["w0"] + hold, f"the stop-the-world waited for the engine call: core_lock waited attached {out}"
    assert out["seen"], f"tp_traverse missed the payload while the flush held core_lock {out}"


_KEPT_CONTEXT = dedent(
    """
    import faulthandler, gc, json, os, sys, threading, time

    ACTION, HOLD, GAP = sys.argv[1], 1.0, 0.25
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
    ready = threading.Event()

    def getter():                                   # loads handle_ctx under core_lock, then waits before its incref
        ready.set()
        t["g0"] = time.monotonic()
        _ = log.retired_queue_len
        t["g1"] = time.monotonic()

    os.environ["TL_PY_TEST_INCREF_HOLD_US"] = str(int(HOLD * 1e6))
    th = threading.Thread(target=getter)
    th.start()
    ready.wait()
    time.sleep(GAP)
    t["a0"] = time.monotonic()
    log.close() if ACTION == "close" else log.reopen()   # drops the kept handle_ctx
    t["a1"] = time.monotonic()
    th.join()
    del os.environ["TL_PY_TEST_INCREF_HOLD_US"]
    log.close()
    faulthandler.cancel_dump_traceback_later()
    print(json.dumps({"t": t, "hold": HOLD}))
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
    assert t["g0"] < t["a0"] < t["g1"], f"trigger not reached: {action}() did not start inside the getter {out}"
    assert t["a1"] >= t["g0"] + hold, f"{action}() dropped handle_ctx while the getter held core_lock {out}"
