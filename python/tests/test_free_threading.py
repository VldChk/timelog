"""Compatibility-baseline tests for free-threaded import behavior.

Importing the timelog C extension on a free-threaded CPython build
(Py_GIL_DISABLED=1) must NOT cause the runtime to re-enable the GIL.
The module's PyModuleDef declares Py_mod_gil = Py_MOD_GIL_NOT_USED,
which the runtime honors only when the extension is correctly
synchronized for genuine parallelism.

The thread tests run in a child interpreter with a timeout: on a
regression they hang or corrupt reference counts, and the parent must
survive to report it. The children (conftest's run_isolated) run without
PYTHON_GIL and with RuntimeWarning as an error, so the declaration, not
an override, keeps the GIL off (F-070).
"""

from __future__ import annotations

import os
import subprocess
import sys
from textwrap import dedent

import pytest


pytestmark = [pytest.mark.freethreading]


def test_import_does_not_enable_gil(compat_runtime, run_isolated):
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

    payload = run_isolated(script, timeout=60)
    assert payload["before"] is False, "free-threaded build must start without the GIL"
    assert payload["after"] is False, (
        "Importing timelog re-enabled the GIL on a free-threaded build. "
        "This indicates Py_mod_gil = Py_MOD_GIL_NOT_USED was not set, or "
        "the runtime refused the declaration."
    )


@pytest.mark.parametrize("readers, seconds", [(8, 2.0), pytest.param(10, 10.0, marks=pytest.mark.stress)])
def test_f001_smoke_readers_and_gc_collect(compat_runtime, run_isolated, readers, seconds):
    """No-hook smoke of F-001; the deterministic test is in test_ft_deadlocks.py.

    Readers loop min_ts() while the main thread loops gc.collect(). v1.4.0
    waited for core_lock attached and hung in most 10 s runs (the stress
    variant); the 2 s default is cheap and fails on a revert only sometimes.
    """
    compat_runtime.require_free_threaded_build()

    script = dedent(
        """
        import gc, json, sys, threading, time
        from timelog import Timelog

        n, seconds = int(sys.argv[1]), float(sys.argv[2])
        log = Timelog()
        log.extend((i, i) for i in range(100))
        stop = threading.Event()
        reads, collections = [0] * n, 0

        def reader(k):
            while not stop.is_set():
                log.min_ts()
                reads[k] += 1

        threads = [threading.Thread(target=reader, args=(k,)) for k in range(n)]
        for t in threads:
            t.start()
        deadline = time.monotonic() + seconds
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

    out = run_isolated(script, readers, seconds, timeout=seconds + 50)  # a hang is F-001's deadlock
    # Trigger state: every reader ran while the collector stopped the world.
    assert min(out["reads"]) > 0 and out["collections"] >= 10, out


def test_f002_a_reader_iterates_while_maint_step_compacts(compat_runtime, run_isolated):
    """F-002 (CP4-B-4): maint_step() runs under the op token without core_lock, so other threads acquire snapshots,
    iterate and count while the engine compacts: the binding relies on tl_maint_step being safe beside readers. A
    reader iterates while the main thread's maint_step() merges eight overlapping L0 segments. The ft-tsan and
    ft-tsan-full legs run this file with the extension built with TSan, so a race between the compaction and a reader
    is a report there; here every read must see every record.
    """
    compat_runtime.require_free_threaded_build()

    script = dedent(
        """
        import array, json, random, threading, time
        from timelog import Timelog

        n, segs = 20_000, 8
        log = Timelog(maintenance="disabled", busy_policy="silent")
        rnd = random.Random(7)
        for _ in range(segs):                   # overlapping L0 segments: the compaction merges them
            log.bulk_append(array.array("q", [rnd.randrange(10**7) for _ in range(n)]), [None] * n)
            log.flush()
        log.compact()                           # requested: the next maint_step() runs it
        stop, reads = threading.Event(), []

        def reader():
            while not stop.is_set():
                a = time.monotonic()
                k = sum(1 for _ in log.range(0, 10**7))
                reads.append((a, time.monotonic(), k, len(log)))

        th = threading.Thread(target=reader)
        th.start()
        while not reads:
            time.sleep(0.001)
        m0 = time.monotonic()
        while log.maint_step():                 # the compaction, detached, under the op token
            pass
        m1 = time.monotonic()
        stop.set()
        th.join()
        st = log.stats()
        log.close()
        print(json.dumps({"compactions": st["operational"]["compactions_total"], "l0": st["storage"]["segments_l0"],
                          "inside": sum(a < m1 and b > m0 for a, b, _, _ in reads),
                          "counts": sorted({(k, c) for _, _, k, c in reads}), "n": n * segs}))
        """
    )

    out = run_isolated(script, timeout=60)
    assert out["compactions"] >= 1 and out["l0"] == 0 and out["inside"] >= 1, f"trigger not reached: {out}"
    assert out["counts"] == [[out["n"], out["n"]]], f"a read during the compaction saw a wrong count {out}"


def test_f001_smoke_traverse_during_flush(compat_runtime, run_isolated):
    """No-hook smoke of F-001's traverse half; the deterministic test is in test_ft_deadlocks.py.

    gc.get_referents(log) while another thread flushes must still report the
    payloads; v1.4.0's try-lock traverse skipped them while the flush held
    core_lock (since F-002 a flush holds the op token instead).
    """
    compat_runtime.require_free_threaded_build()

    script = dedent(
        """
        import array, gc, json, threading
        from timelog import Timelog

        gc.disable()                        # a collection would stop the world inside the window
        payload = [1, 2, 3]
        in_flush = misses = 0
        n = 1_000_000                       # a flush of 5-60 ms
        ts = array.array("q", ((i * 7919) % n + 1 for i in range(n)))
        for rounds in range(1, 51):             # F-220: rounds until a sample lands inside a flush, at most 50
            log = Timelog(maintenance="disabled", memtable_max_bytes=256 << 20)
            log.append(0, payload)
            log.bulk_append(ts, [None] * n)
            started, done = threading.Event(), threading.Event()   # never cleared: a late waiter sees them

            def flusher():
                started.set()
                log.flush()                     # a long engine call, detached
                done.set()

            t = threading.Thread(target=flusher)
            t.start()
            started.wait()                      # sample only once the flush has begun
            while not done.is_set():            # every sample here starts inside the flush
                in_flush += 1
                misses += not any(r is payload for r in gc.get_referents(log))
            t.join()
            log.close()
            if in_flush:
                break
        print(json.dumps({"rounds": rounds, "in_flush_samples": in_flush, "misses": misses}))
        """
    )

    out = run_isolated(script, timeout=120)
    assert out["in_flush_samples"] >= 1, f"trigger not reached in 50 rounds: no sample inside a flush {out}"
    assert out["misses"] == 0, out


@pytest.mark.parametrize("seconds", [3.0, pytest.param(10.0, marks=pytest.mark.stress)])
def test_f004_config_dict_mutated_during_construction(compat_runtime, run_isolated, seconds):
    """Four threads build Timelog(adaptive=d) while two insert and pop keys of d.

    Mutating a config dict during construction is misuse, but it must end in a ValueError or a log, never a
    crash. v1.4.0 walked the caller's dict with PyDict_Next and no lock: segfault within about a second.
    A race, so it kills its mutant only most of the time under load; the forced version, which always does, is
    test_ft_deadlocks.py's test_f004_config_walk_reads_its_own_copy (F-200).
    """
    compat_runtime.require_free_threaded_build()  # with a GIL nothing mutates the dict during the walk

    script = dedent(
        """
        import faulthandler, json, sys, threading, time
        from timelog import Timelog

        faulthandler.enable()
        d = {"target_records": 1000}
        stop = threading.Event()
        built, unknown, mutations, other = [], [], [], []

        def mutator():
            i = 0
            while not stop.is_set():
                k = "zz_dynamic_key_%d_%s" % (i, "x" * (i % 37))
                d[k] = i
                d.pop(k, None)
                i += 1
            mutations.append(i)

        def builder():
            n = u = 0
            while not stop.is_set():
                try:
                    Timelog(adaptive=d, maintenance="disabled").close()
                    n += 1
                except ValueError as e:
                    if "Unknown key 'zz_dynamic_key_" not in str(e):
                        other.append(repr(e))
                    u += 1
                except Exception as e:  # noqa: BLE001 - reported to the parent
                    other.append(repr(e))
            built.append(n)
            unknown.append(u)

        threads = [threading.Thread(target=mutator) for _ in range(2)]
        threads += [threading.Thread(target=builder) for _ in range(4)]
        for t in threads:
            t.start()
        time.sleep(float(sys.argv[1]))
        stop.set()
        for t in threads:
            t.join()
        print(json.dumps({"built": sum(built), "unknown": sum(unknown), "mutations": sum(mutations),
                          "other": other[:5]}))
        """
    )

    out = run_isolated(script, seconds, timeout=seconds + 50)
    # Trigger state: a construction met a key another thread had just inserted.
    assert out["unknown"] > 0 and out["mutations"] > 0, f"trigger not reached: {out}"
    assert out["built"] > 0 and not out["other"], out


def test_f250_a_keyword_another_thread_rewrites_is_never_read_freed(compat_runtime, run_isolated):
    """F-250 (cp12f-a-1): a kwargs dict passed by reference, as _thread.start_new_thread passes its own, that another
    thread rewrites. 1.5.0's hold took the values, then the parser read the dict again and got a value nothing held;
    the next rewrite freed it. A debug build reads the freed kind as 0xDD bytes and TSan reports the read; a release
    build reads the old bytes and passes either way."""
    compat_runtime.require_free_threaded_build()
    out = run_isolated(dedent(
        """
        import ctypes, json, threading, time
        from timelog import Timelog
        call = ctypes.pythonapi.PyObject_Call
        call.restype, call.argtypes = ctypes.py_object, [ctypes.py_object] * 3
        log = Timelog(maintenance="disabled")
        class Slow:
            def __index__(self):
                time.sleep(0.0002)   # after the parse: the writer frees what the parser read meanwhile
                return 0
        d, stop = {"t1": Slow(), "t2": 1000, "kind": "segment"}, threading.Event()
        def writer():
            while not stop.is_set():
                d["kind"] = "".join(("seg", "ment"))
        th = threading.Thread(target=writer)
        th.start()
        bad = []
        for _ in range(2000):
            try:
                call(log.page_spans, (), d).close()
            except ValueError as e:
                bad.append(repr(e)[:80])
        stop.set()
        th.join()
        print(json.dumps(bad[:3]))
        """
    ), timeout=120)
    assert out == [], out


@pytest.mark.parametrize("op, rounds", [("append", 100), ("min_ts", 100), ("iter", 100)])
def test_f005_concurrent_reopen_opens_one_engine(compat_runtime, run_isolated, op, rounds):
    """Each round two threads reopen() one closed log, then use it.

    Concurrent lifecycle calls are misuse, but exactly one reopen() may win: v1.4.0 let both build an engine, so
    the loser's engine and worker thread leaked (274 of 300 rounds), and the late thread reset the log under the
    early one's method calls (segfault in min_ts and iteration). A race: whether the two calls overlap depends on
    the load (CP2B-C-9); the forced version, which always overlaps them, is test_ft_deadlocks.py's
    test_f005_a_reopen_inside_another_is_refused.
    """
    compat_runtime.require_free_threaded_build()  # with a GIL two reopen() calls never overlap

    script = dedent(
        """
        import faulthandler, json, os, sys, threading, time
        from timelog import Timelog, TimelogError

        faulthandler.enable()
        op, rounds = sys.argv[1], int(sys.argv[2])
        RACED = ("Timelog initialization already in progress", "Timelog already initialized")

        def threads(want=None):
            if not os.path.isdir("/proc/self/task"):
                return None
            for _ in range(100):  # a joined thread stays listed for a moment: wait up to 5 s for `want`
                n = len(os.listdir("/proc/self/task"))
                if n == want or want is None:
                    break
                time.sleep(0.05)
            return n

        def base_threads():  # count once a first thread has come and gone (a TSan runtime adds a helper with it)
            t = threading.Thread(target=int)
            t.start()
            t.join()
            for _ in range(100):
                if not os.path.exists(f"/proc/self/task/{t.native_id}"):
                    break
                time.sleep(0.05)
            return threads()

        base = base_threads()  # before any log: no worker yet
        log = Timelog(maintenance="disabled")
        log.close()
        both_won = raced = 0
        for r in range(rounds):
            barrier = threading.Barrier(2)
            won = [None, None]

            def worker(k):
                barrier.wait()
                try:
                    log.reopen(maintenance="background")
                    won[k] = "ok"
                except (TimelogError, TypeError) as e:
                    won[k] = str(e)
                for _ in range(50):
                    try:
                        if op == "append":
                            log.append(r, object())
                        elif op == "iter":
                            for _ in log[:]:
                                pass
                        else:
                            log.min_ts()
                    except TimelogError:
                        pass

            ts = [threading.Thread(target=worker, args=(k,)) for k in (0, 1)]
            for t in ts:
                t.start()
            for t in ts:
                t.join()
            both_won += won.count("ok") == 2
            raced += won.count("ok") == 2 or any(w in RACED for w in won)
            log.close()
        print(json.dumps({"both_won": both_won, "raced": raced, "threads": [base, threads(base)]}))
        """
    )

    out = run_isolated(script, op, rounds, timeout=60)
    assert out["both_won"] == 0, out
    base, now = out["threads"]
    assert base is None or now == base, f"leaked worker threads: {out}"


def test_f092_two_writers_never_release_a_payload_twice(compat_runtime, run_isolated):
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

    rounds = run_isolated(script, timeout=120)
    assert all(r["left"] == 1_000_000 - 1000 for r in rounds), rounds
    # Trigger state: the second writer saw a batch while bulk_append was still running.
    assert any(r["in_flight"] for r in rounds), rounds
    assert [r["short"] for r in rounds] == [0] * len(rounds), rounds


def test_f070_import_keeps_the_gil_off_without_python_gil(compat_runtime, compat_package_root):
    """F-070: the GIL stays off after the import with no PYTHON_GIL override.
    The other tests forced PYTHON_GIL=0 until run_isolated, which keeps the GIL
    off whatever the module declares, so a module declaring Py_MOD_GIL_USED
    passed them. This one does not depend on that helper."""
    compat_runtime.require_free_threaded_build()
    env = {k: v for k, v in os.environ.items() if k != "PYTHON_GIL"}
    if compat_package_root:
        env["PYTHONPATH"] = os.pathsep.join(filter(None, [compat_package_root, env.get("PYTHONPATH")]))
    proc = subprocess.run(
        [sys.executable, "-c", "import sys, timelog._timelog; print(sys._is_gil_enabled())"],
        capture_output=True, env=env, text=True, timeout=60, check=False,
    )
    assert (proc.returncode, proc.stdout.strip()) == (0, "False"), proc.stdout + proc.stderr[-2000:]


@pytest.mark.parametrize("seconds", [2.0, pytest.param(10.0, marks=pytest.mark.stress)])
def test_f164_short_reads_next_to_an_appender_and_close(compat_runtime, run_isolated, seconds):
    """F-164, decision D16 (documented, no code): on 3.14t a read takes the log's lock to take its snapshot, so short
    reads on one log take turns (F-152's invariant keeps the pin and the snapshot in one hold). They must stay exact
    and safe next to a writer and close(). Eight readers loop point(), `in` and log[ts] over records 0..999 (each
    value its timestamp) while a thread appends above them and the background worker flushes and compacts; close()
    raises while a reader holds an iterator; then close() is retried while the readers still run, until one lands
    between their pins, and the readers stop on the closed error."""
    compat_runtime.require_free_threaded_build()

    script = dedent(
        """
        import json, sys, threading, time
        from timelog import Timelog, TimelogError

        seconds, n = float(sys.argv[1]), 1000
        log = Timelog()
        log.extend((ts, ts) for ts in range(n))
        go, stop = threading.Barrier(10), threading.Event()
        reads, bad, appended, ended = [0] * 8, [], [0], [0] * 8

        def closed(e):
            if "Timelog is closed" not in str(e):
                raise e

        def reader(k):
            go.wait()
            ts = k
            while True:
                ts = (ts + 7) % n
                try:
                    ok = log[ts] == [ts] and ts in log and list(log.point(ts)) == [(ts, ts)]
                except TimelogError as e:
                    closed(e)
                    ended[k] = 1          # the only way out: the close landed while this reader read
                    return
                if not ok:
                    bad.append(ts)
                reads[k] += 1

        def appender():
            go.wait()
            ts = n
            while not stop.is_set():
                try:
                    log.append(ts, ts)
                except TimelogError as e:
                    return closed(e)
                ts += 1
                appended[0] += 1

        threads = [threading.Thread(target=reader, args=(k,)) for k in range(8)] + [threading.Thread(target=appender)]
        for t in threads:
            t.start()
        held = log.all()
        go.wait()
        time.sleep(seconds)
        try:
            log.close()
            refused = "closed"
        except TimelogError as e:
            refused = str(e)
        held.close()
        stop.set()
        tries = 1
        while True:
            try:
                log.close()
                break
            except TimelogError as e:
                assert "active reader" in str(e), e
                tries += 1
        for t in threads:
            t.join()
        print(json.dumps({"reads": reads, "bad": bad[:10], "appended": appended[0], "refused": refused,
                          "tries": tries, "ended_on_close": sum(ended)}))
        """
    )

    out = run_isolated(script, seconds, timeout=seconds + 90)
    assert min(out["reads"]) > 0 and out["appended"] > 0, f"trigger not reached: {out}"
    assert out["ended_on_close"] == 8, f"a reader did not end on the closed error: {out}"
    assert "active reader" in out["refused"], f"close() with an open reader did not raise: {out}"
    assert out["bad"] == [], f"a short read returned a wrong answer: {out}"


_F211_RACE = dedent(
    """
    import array, gc, json, sys, threading, weakref
    try:
        import resource
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))   # on a regression the child can die of a signal
    except ImportError:
        pass
    from timelog import Timelog, TimelogError

    write, race, rounds, n = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])

    class Pay:
        __slots__ = ("__weakref__",)

    out = []
    for _ in range(rounds):
        log = Timelog(maintenance="disabled")
        objs = [Pay() for _ in range(n)]
        refs = [weakref.ref(o) for o in objs]
        ts = array.array("q", range(n))
        at, go, how = threading.Event(), threading.Event(), []

        def rows():   # extend(): the race comes at its input's half, a point of the caller's own code
            for i, o in enumerate(objs):
                if i == n // 2:
                    at.set()
                    go.wait()
                yield i, o

        def writer():
            try:
                log.bulk_append(ts, objs) if write == "bulk_append" else log.extend(rows())
                how.append("stored")
            except (TimelogError, ValueError) as e:
                how.append(f"{type(e).__name__}: {e}")

        h0 = Timelog._test_holds()
        t = threading.Thread(target=writer)
        t.start()
        while Timelog._test_holds() == h0 and not at.is_set():   # until the write is in its window: a count, no sleep
            pass
        log.close()
        if race != "close":   # "floor": the reopened log's min_ts is above the batch's first row (F-459)
            log.reopen(maintenance="disabled", min_ts=1 if race == "floor" else None)
        go.set()
        t.join()
        holds, rows_stored = Timelog._test_holds() - h0, 0 if log.closed else len(log)
        del objs
        gc.collect()
        alive = sum(r() is not None for r in refs)   # what the log still holds: the test dropped its own references
        log.close()
        gc.collect()
        out.append({"how": how[0], "holds": holds, "rows": rows_stored, "alive": alive,
                    "left": sum(r() is not None for r in refs)})
    print(json.dumps(out))
    """
)


@pytest.mark.parametrize("write, race", [("bulk_append", "close"), ("bulk_append", "reopen"), ("bulk_append", "floor")])
def test_f211_a_close_or_a_reopen_while_a_batch_write_registers_its_payloads(run_isolated, monkeypatch, write, race):
    """F-211: a write of more than 4,096 payloads registers them before it takes the log's lock, then compares the
    handle context it registered in with the log's current one. Twenty times another thread runs close(), or close()
    and reopen(), inside that window of a bulk_append() of 200,000 distinct payloads. The window is placed by the seam
    TL_PY_TEST_NOTE_HOLD_US, which holds each registered chunk detached, so it works on a GIL build too, where no
    thread switch falls there by itself; the other thread waits for the first hold by its count, never by a sleep.
    A close() alone refuses the write, and every payload is freed once the test drops its own references. After a
    reopen() the write takes its registrations back and starts over in the new context: every row is stored, each
    with its payload alive, and close() frees them all. Without the compare the rows of the new engine point at
    payloads the old context released; without the unlock the write waits for its own lock for ever. A reopen() with
    min_ts=1 has the write start over too, then refuse its batch under the lock with the ValueError that names the
    floor of the log it would go into: row 0 is below it, so no row is stored and every payload is freed (F-459).
    extend() joins this test as one more `write` value, for RT-1's check between chunks: its race point is its input's
    half (the child's rows()). It never enters this window: its chunks of 1,024 rows take the small path, and
    bulk_append() is the one public call that takes the large one."""
    from timelog import _timelog

    if not getattr(_timelog, "_TEST_HOOKS", False):
        if os.environ.get("TL_REQUIRE_TEST_HOOKS") == "1":
            pytest.fail("TL_REQUIRE_TEST_HOOKS=1 but _timelog was built without -DTL_PY_MODULE_TEST_HOOKS")
        pytest.skip("needs _timelog built with -DTL_PY_MODULE_TEST_HOOKS (matrix legs py-313-hooks, py-314t-hooks)")
    n, chunks = 200_000, 49   # 49 registrations of 4,096 payloads: 49 holds for each pass over the batch
    if write == "bulk_append":
        monkeypatch.setenv("TL_PY_TEST_NOTE_HOLD_US", "3000")   # the child's: set before it starts
    rounds = run_isolated(_F211_RACE, write, race, 20, n, timeout=90)
    for r in rounds:   # no row or every row; a stored row keeps its payload; a refused write and close() free them
        assert r["rows"] in (0, n) and r["alive"] == r["rows"] and r["left"] == 0, f"{r} in {rounds}"
    want = {"close": {"how": "TimelogError: Timelog is closed", "holds": chunks, "rows": 0},
            "reopen": {"how": "stored", "holds": 2 * chunks, "rows": n},
            "floor": {"how": "ValueError: bulk_append() timestamp 0 at index 0 is below min_ts 1", "holds": 2 * chunks,
                      "rows": 0}}[race]
    assert [{k: r[k] for k in want} for r in rounds] == [want] * 20, f"trigger not reached: {rounds}"
