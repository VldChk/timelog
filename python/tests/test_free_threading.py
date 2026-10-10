"""Compatibility-baseline tests for free-threaded import behavior.

Importing the timelog C extension on a free-threaded CPython build
(Py_GIL_DISABLED=1) must NOT cause the runtime to re-enable the GIL.
The module's PyModuleDef declares Py_mod_gil = Py_MOD_GIL_NOT_USED,
which the runtime honors only when the extension is correctly
synchronized for genuine parallelism.

The thread tests run in a child interpreter with a timeout: on a
regression they hang or corrupt reference counts, and the parent must
survive to report it.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from textwrap import dedent

import pytest


pytestmark = [pytest.mark.freethreading]


def _run_child(script: str, package_root: str, timeout: float):
    """Run `script` on a GIL-less child; return the JSON of its last stdout line."""
    env = os.environ.copy()
    if package_root:
        existing = env.get("PYTHONPATH", "")
        env["PYTHONPATH"] = package_root + (os.pathsep + existing if existing else "")
    env["PYTHON_GIL"] = "0"
    completed = subprocess.run(
        [sys.executable, "-c", script], capture_output=True, env=env, text=True,
        timeout=timeout, check=False,
    )
    assert completed.returncode == 0, completed.stderr[-2000:]
    return json.loads(completed.stdout.strip().splitlines()[-1])


def test_import_does_not_enable_gil(compat_runtime, compat_package_root):
    compat_runtime.require_free_threaded_build()

    script = dedent(
        """
        import json
        import sys

        before = sys._is_gil_enabled()
        import timelog  # noqa: F401
        after = sys._is_gil_enabled()
        print(json.dumps({"before": before, "after": after}))
        """
    )

    payload = _run_child(script, compat_package_root, timeout=60)
    assert payload["before"] is False, "PYTHON_GIL=0 should disable GIL before import"
    assert payload["after"] is False, (
        "Importing timelog re-enabled the GIL on a free-threaded build. "
        "This indicates Py_mod_gil = Py_MOD_GIL_NOT_USED was not set, or "
        "the runtime refused the declaration."
    )


def test_f001_readers_and_gc_collect_do_not_deadlock(compat_runtime, compat_package_root):
    """A reader waiting for core_lock must not block a stop-the-world.

    v1.4.0 waited attached: the collector waited for that waiter, the waiter
    for the lock holder, the holder (parked on pin_lock) for the collector.
    One 2 s round of 8 readers hung there only about half the time, so the
    child runs three rounds of 16.
    """
    compat_runtime.require_free_threaded_build()

    script = dedent(
        """
        import gc, json, threading, time
        from timelog import Timelog

        reads, collections = [0] * 16, 0
        for _ in range(3):
            log = Timelog()
            log.extend((i, i) for i in range(100))
            stop = threading.Event()

            def reader(k):
                while not stop.is_set():
                    log.min_ts()
                    reads[k] += 1

            threads = [threading.Thread(target=reader, args=(k,)) for k in range(16)]
            for t in threads:
                t.start()
            deadline = time.monotonic() + 2.0
            while time.monotonic() < deadline:
                gc.collect()
                collections += 1
            stop.set()
            for t in threads:
                t.join()
            log.close()
        print(json.dumps({"reads": reads, "collections": collections}))
        """
    )

    try:
        out = _run_child(script, compat_package_root, timeout=60)
    except subprocess.TimeoutExpired:
        pytest.fail("readers + gc.collect() deadlocked (F-001)")
    # Trigger state: every reader ran while the collector stopped the world.
    assert min(out["reads"]) > 0 and out["collections"] >= 10, out


def test_f001_traverse_reports_payloads_while_core_lock_is_held(compat_runtime, compat_package_root):
    """The other half of F-001: tp_traverse walks the payloads without core_lock.

    A try-lock traverse skips them while another thread holds core_lock (a long
    flush here), so the collector could free a payload the log still holds.
    """
    compat_runtime.require_free_threaded_build()

    script = dedent(
        """
        import array, gc, json, threading
        from timelog import Timelog

        gc.disable()                        # a collection would stop the world inside the window
        payload = [1, 2, 3]
        in_flush = misses = 0
        n = 2_000_000                       # scrambled order: the flush sorts, so it outlasts a traverse
        ts = array.array("q", ((i * 1_000_003) % n + 1 for i in range(n)))
        for rounds in range(1, 21):
            log = Timelog(maintenance="disabled", memtable_max_bytes=256 << 20)
            log.append(0, payload)
            log.bulk_append(ts, [None] * n)
            flushing, started = threading.Event(), threading.Event()

            def flusher():
                flushing.set()
                started.set()                   # never cleared, so a late waiter cannot miss it
                log.flush()                     # holds core_lock for the whole flush
                flushing.clear()

            t = threading.Thread(target=flusher)
            t.start()
            started.wait()                      # sample only once the flush has begun
            while t.is_alive():
                during = flushing.is_set()
                seen = any(r is payload for r in gc.get_referents(log))
                if during:                      # only samples that start inside the flush count
                    in_flush += 1
                    misses += not seen
            t.join()
            log.close()
            if in_flush >= 3:
                break
        print(json.dumps({"rounds": rounds, "in_flush_samples": in_flush, "misses": misses}))
        """
    )

    out = _run_child(script, compat_package_root, timeout=120)
    assert out["in_flush_samples"] >= 3, out    # trigger state: sampled while the flush held core_lock
    assert out["misses"] == 0, out


def test_f092_two_writers_never_release_a_payload_twice(compat_runtime, compat_package_root):
    """A second writer deletes + flushes each batch the moment it is visible.

    Out of the README contract (writes must be serialised), but it must not
    corrupt memory. v1.4.0 registered payloads in the live table after
    releasing core_lock, so the drain could release a payload before its
    registration and close() released it again: thousands per round. Each
    payload has two test-held references, so a double release shows as a
    short refcount instead of freeing a live object. The deleter removes the
    batch's tail, the payloads a late registration would reach last; a
    whole-batch delete makes the drain's per-node epoch lookups as slow as
    the registration, and then even the 1.4.0 order never races.
    """
    compat_runtime.require_free_threaded_build()

    script = dedent(
        """
        import array, json, sys, threading
        from timelog import Timelog

        N, TAIL = 1_000_000, 1000         # 200k let a revert through in 4 of 12 runs on oversubscribed CPUs
        rounds = []
        for _ in range(3):
            log = Timelog(maintenance="disabled", busy_policy="silent")
            objs = [object() for _ in range(N)]
            keep = list(objs)
            before = [sys.getrefcount(o) for o in objs]
            returned = threading.Event()
            in_flight = []

            def deleter():
                while len(log) < N:
                    pass
                in_flight.append(not returned.is_set())
                log.delete_range(N - TAIL, N)
                log.flush()

            t = threading.Thread(target=deleter)
            t.start()
            log.bulk_append(array.array("q", range(N)), objs)
            returned.set()
            t.join()
            left = len(log)
            log.close()
            after = [sys.getrefcount(o) for o in objs]   # same expression as `before`
            short = sum(1 for a, b in zip(after, before) if a < b)
            rounds.append({"in_flight": in_flight[0], "left": left, "short": short})
            del objs, keep
        print(json.dumps(rounds))
        """
    )

    rounds = _run_child(script, compat_package_root, timeout=120)
    assert all(r["left"] == 1_000_000 - 1000 for r in rounds), rounds
    # Trigger state: the second writer saw a batch while bulk_append was still running.
    assert any(r["in_flight"] for r in rounds), rounds
    assert [r["short"] for r in rounds] == [0] * len(rounds), rounds
