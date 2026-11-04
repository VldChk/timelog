"""Free-threaded concurrency stress tests.

The classes that need threads running in parallel (concurrent reads, span
release and object-state overlap, bulk_append and extend against a mutator)
gate on Py_GIL_DISABLED=1: on GIL builds the GIL serializes the threads and
they would pass with no signal about the critical sections and the
live-handle lock. The drop/drain and finalization tests run on every build:
a lock held across Py_DECREF deadlocks a re-entrant __del__ under the GIL
too (F-143).

Covers:
- Concurrent read stress (readers that check every row + serialized writer
  + a gc.collect() loop, in a child process)
- PageSpan owner cross-thread release
- Mutable object-state overlap
- Drop/drain stress with reentrant __del__
- Finalization and reopen

Iteration counts honor the TIMELOG_SHORT_STRESS env var so CI legs can
trade depth for runtime, while a full local run still exercises the
race windows hard enough to surface them under TSan.
"""

from __future__ import annotations

import gc
import importlib
import os
import random
import sys
import sysconfig
import threading
import weakref
from textwrap import dedent

import pytest


pytestmark = [pytest.mark.freethreading]


@pytest.fixture
def _require_freethreaded(compat_runtime) -> None:
    """Require both a free-threaded build and a disabled GIL runtime."""
    compat_runtime.require_free_threaded_build()
    if sysconfig.get_config_var("Py_GIL_DISABLED") != 1:
        pytest.skip("free-threaded stress requires Py_GIL_DISABLED=1 build")
    if sys._is_gil_enabled():
        pytest.fail("free-threaded stress must run with PYTHON_GIL=0")
    importlib.import_module("timelog")
    if sys._is_gil_enabled():
        pytest.fail("importing timelog re-enabled the GIL")


def _iters(short: bool, *, full: int, quick: int) -> int:
    return quick if short else full


# ---------------------------------------------------------------------------
# Concurrent read stress
# ---------------------------------------------------------------------------


_READ_STRESS = dedent(
    """
    import faulthandler, gc, json, random, sys, threading
    from itertools import islice
    from timelog import Timelog

    faulthandler.dump_traceback_later(100, exit=True)  # a deadlock prints every stack, before run_isolated's 120 s
    gc.disable()  # only the collector thread collects, when it runs
    per_reader, writer_budget, collect = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] == "1"
    N = 4096                                # the readers' window; the writer only appends ts >= N, in order
    seed = [(k, str(k)) for k in range(N)]
    log = Timelog(maintenance="background", maintenance_wakeup_ms=1)
    log.extend(seed)
    log.flush()
    errors, readers_out, gcs = [], [], [0]
    readers_done = threading.Event()

    def writer():
        try:
            for i in range(N, N + writer_budget):
                if readers_done.is_set():
                    break
                log.append(i, str(i))
                if i % 256 == 0:
                    log.flush()
        except Exception as e:
            errors.append(e)

    def check_spans(spans):
        # Each span ascending with its own objects; together they hold every seeded record exactly once.
        got = []
        with spans:
            for span in spans:
                with span:
                    ts = span.copy_timestamps()
                    assert ts == sorted(ts), f"span out of order: {ts[:8]}"
                    assert list(span.objects()) == [str(t) for t in ts], f"span objects differ: {ts[:8]}"
                    got += ts
        assert sorted(got) == list(range(N)), f"the spans of [0, {N}) hold {len(got)} records"

    def reader(k):
        rng, n, gc0 = random.Random(k), dict.fromkeys(("all", "views", "page_spans", "slice"), 0), gcs[0]
        try:
            for _ in range(per_reader):
                op = rng.choice(tuple(n))
                if op == "all":
                    with log.all() as it:
                        rows = list(islice(it, N))
                    assert rows == seed, f"all() starts with {rows[:4]}, {len(rows)} rows"
                elif op == "views":
                    check_spans(log.views(0, N))
                elif op == "page_spans":
                    check_spans(log.page_spans(0, N))
                else:
                    rows = list(log[0:64])
                    assert rows == seed[:64], f"log[0:64] is {rows[:4]}, {len(rows)} rows"
                n[op] += 1
        except Exception as e:
            errors.append(e)
        readers_out.append({"ops": n, "gc_overlap": gcs[0] - gc0})

    def collector():  # stop-the-world collections while the readers run (F-001's trigger)
        while collect and not readers_done.wait(0.001):  # back to back they starve a debug build (64 s, not 6 s)
            gc.collect()
            gcs[0] += 1

    writer_t, gc_t = threading.Thread(target=writer), threading.Thread(target=collector)
    readers = [threading.Thread(target=reader, args=(k,)) for k in range(4)]
    for t in (writer_t, gc_t, *readers):
        t.start()
    for t in readers:
        t.join()
    readers_done.set()
    writer_t.join()
    gc_t.join()
    if errors:
        raise ExceptionGroup("reader or writer errors", errors)
    log.close()
    print(json.dumps({"readers": readers_out, "collections": gcs[0]}))
    """
)


@pytest.mark.usefixtures("_require_freethreaded")
class TestConcurrentReadStress:
    """Four readers, one serialized writer and a gc.collect() loop, in a child process (a deadlock hangs it).

    Every read checks its rows: all(), views(), page_spans() and slices of the seeded window [0, 4096), which the
    writer never touches. v1.4.0's version accepted any result and collected only after the readers joined (F-067).
    """

    def test_f067_readers_check_their_rows_while_gc_runs(self, compat_runtime, run_isolated) -> None:
        per_reader = _iters(compat_runtime.short_stress, full=500, quick=100)
        writer_budget = _iters(compat_runtime.short_stress, full=20_000, quick=2_000)
        # ponytail: libtsan preloaded into a stock interpreter (ft-tsan, CI's free-threaded TSan job) cannot see a
        # collection's stop-the-world, so it reports each traverse of a reader's iterator or span as a race: there
        # the child does not collect at all. The TSan-built interpreter of ft-tsan-full sees it and reports none.
        collect = "libtsan" not in os.environ.get("LD_PRELOAD", "")
        out = run_isolated(_READ_STRESS, per_reader, writer_budget, int(collect))
        ops = {op: sum(r["ops"][op] for r in out["readers"]) for op in ("all", "views", "page_spans", "slice")}
        # Trigger state: every kind of read ran, and a collection finished while a reader was running.
        assert min(ops.values()) > 0, f"trigger not reached: a kind of read never ran {ops}"
        assert not collect or any(r["gc_overlap"] for r in out["readers"]), f"trigger not reached: no gc overlap {out}"


# ---------------------------------------------------------------------------
# PageSpan owner cross-thread release
# ---------------------------------------------------------------------------


@pytest.mark.usefixtures("_require_freethreaded")
class TestPageSpanCrossThreadRelease:
    """Independent PageSpan objects handed to different threads. Each
    thread releases its span via memoryview acquire/release + close in
    a randomized order. Validates that the PageSpan owner refcount is
    truly atomic and that close-vs-buffer-release is race-safe.
    """

    def test_independent_spans_released_concurrently(self, compat_runtime) -> None:
        from timelog import Timelog

        n_records = 4096
        per_span_ops = _iters(compat_runtime.short_stress, full=50, quick=8)
        errors: list[Exception] = []

        log = Timelog(maintenance="disabled")
        try:
            log.extend([(i, i) for i in range(n_records)])
            log.flush()

            spans = list(log.views(0, n_records))
            assert len(spans) >= 2, "need multiple spans for cross-thread test"

            def releaser(my_span, seed: int) -> None:
                rng = random.Random(seed)
                try:
                    for _ in range(per_span_ops):
                        try:
                            mv = memoryview(my_span)
                            idx = rng.randint(0, max(0, len(mv) - 1))
                            _ = mv[idx]
                            mv.release()
                        except (ValueError, BufferError):
                            return
                        # Random property reads while another thread may close
                        try:
                            _ = my_span.start_ts
                        except (ValueError, BufferError):
                            pass
                    try:
                        my_span.close()
                    except BufferError:
                        # Acceptable: another thread might still hold a buffer
                        pass
                except Exception as exc:
                    errors.append(exc)

            threads = [
                threading.Thread(target=releaser, args=(s, i))
                for i, s in enumerate(spans)
            ]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
            assert not errors, f"cross-thread release surfaced: {errors!r}"
        finally:
            for span in spans:
                try:
                    span.close()
                except Exception:
                    pass
            log.close()


# ---------------------------------------------------------------------------
# Mutable object-state overlap
# ---------------------------------------------------------------------------


@pytest.mark.usefixtures("_require_freethreaded")
class TestMutableObjectStateOverlap:
    """Overlap close, buffer export/release, property reads on the same
    PageSpan. The contract is "no crash, no torn state" — racing
    operations may surface errors, but never use-after-free.
    """

    def test_pagespan_close_overlapped_with_buffer_and_property_reads(
        self, compat_runtime
    ) -> None:
        from timelog import Timelog

        n_records = 256
        per_thread = _iters(compat_runtime.short_stress, full=500, quick=30)
        errors: list[Exception] = []

        log = Timelog(maintenance="disabled")
        spans = []
        try:
            log.extend([(i, i) for i in range(n_records)])
            log.flush()

            spans = list(log.views(0, n_records))
            for span in spans:
                e1: list[Exception] = []
                e2: list[Exception] = []

                def reader(target=span, err=e1):
                    try:
                        for _ in range(per_thread):
                            try:
                                mv = memoryview(target)
                                _ = mv[0] if len(mv) else 0
                                mv.release()
                                _ = target.start_ts
                            except (ValueError, BufferError):
                                return
                    except Exception as exc:
                        err.append(exc)

                def closer(target=span, err=e2):
                    try:
                        for _ in range(per_thread):
                            try:
                                target.close()
                            except (ValueError, BufferError):
                                pass
                    except Exception as exc:
                        err.append(exc)

                t1 = threading.Thread(target=reader)
                t2 = threading.Thread(target=closer)
                t1.start()
                t2.start()
                t1.join()
                t2.join()
                errors.extend(e1)
                errors.extend(e2)

            assert not errors, f"overlap surfaced unexpected crashes: {errors!r}"
        finally:
            for span in spans:  # F-176: a closer that lost every race leaves its span open and pinned
                span.close()
            log.close()

    def test_iter_exhaustion_overlapped_with_close_no_crash(
        self, compat_runtime
    ) -> None:
        """A single iterator instance is not thread-safe; the binding must
        not crash on accidental overlap. Acceptable exceptions are
        StopIteration / ValueError / RuntimeError."""
        from timelog import Timelog

        iters = _iters(compat_runtime.short_stress, full=200, quick=20)
        crashes: list[Exception] = []

        log = Timelog(maintenance="disabled")
        try:
            log.extend([(i, str(i)) for i in range(256)])
            log.flush()

            for _ in range(iters):
                it = log.all()

                def exhaust(target=it):
                    try:
                        for _ in target:
                            pass
                    except (RuntimeError, ValueError):
                        pass
                    except Exception as exc:
                        crashes.append(exc)

                def closer(target=it):
                    try:
                        target.close()
                    except (RuntimeError, ValueError):
                        pass
                    except Exception as exc:
                        crashes.append(exc)

                t1 = threading.Thread(target=exhaust)
                t2 = threading.Thread(target=closer)
                t1.start()
                t2.start()
                t1.join()
                t2.join()

            assert not crashes, f"unexpected crashes: {crashes!r}"
        finally:
            log.close()


# ---------------------------------------------------------------------------
# Drop/drain stress with reentrant __del__
# ---------------------------------------------------------------------------


_REENTRANT_DEL = dedent(
    """
    import faulthandler, gc, json, sys, threading, time
    from timelog import Timelog, TimelogError

    faulthandler.dump_traceback_later(100, exit=True)  # a deadlock prints every stack, before run_isolated's 120 s
    producers, per_producer = 4, int(sys.argv[1])
    finalize_lock, writer_lock = threading.Lock(), threading.Lock()  # __del__ may run on several threads at once
    finalized, errors, del_errors, closing = [0], [], [], [False]
    log = Timelog(maintenance="disabled", busy_policy="flush")

    class ReentrantPayload:
        __slots__ = ("val",)

        def __init__(self, val):
            self.val = val

        def __del__(self):
            # Re-enters the log from the binding's release path: the retired-stack drain when a tombstone drops
            # the handle while the log is open, or close()'s live-set sweep. If the binding held an internal lock
            # across Py_DECREF, this max_ts() would deadlock; a binding that refused it would raise. Once close()
            # has begun, the closed log's TimelogError is the answer.
            with finalize_lock:
                finalized[0] += 1
            try:
                log.max_ts()
            except Exception as e:  # Python ignores what __del__ raises: recorded for the parent
                if not (closing[0] and isinstance(e, TimelogError)):
                    del_errors.append(repr(e))

    def producer(start):
        try:
            for i in range(start, start + per_producer):
                with writer_lock:
                    log.append(i, ReentrantPayload(i))
        except Exception as e:
            errors.append(e)

    threads = [threading.Thread(target=producer, args=(i * 1_000_000,)) for i in range(producers)]
    for t in threads:
        t.start()
    for _ in range(5):  # flushes while the producers append
        with writer_lock:
            log.flush()
    for t in threads:
        t.join()
    if errors:
        raise ExceptionGroup("producer errors", errors)
    # The drop/drain path while the log is open: tombstone everything, flush, compact; in manual mode maint_step
    # does the merge, fires on_drop and drains the retired handles (their __del__ runs there).
    with writer_lock:
        log.delete(0, producers * 1_000_000 + per_producer)
        log.flush()
        log.compact()
    deadline = time.monotonic() + 10.0
    while finalized[0] == 0 and time.monotonic() < deadline:
        with writer_lock:
            if not log.maint_step():
                log.compact()
        time.sleep(0.002)
    while_open = finalized[0]
    closing[0] = True
    log.close()
    gc.collect()  # close() releases the rest; any straggler goes now
    print(json.dumps({"while_open": while_open, "finalized": finalized[0], "total": producers * per_producer,
                      "del_errors": del_errors[:5]}))
    """
)


class TestDropDrainStress:
    """Payloads whose __del__ re-enters the log, dropped by a tombstone through flush and compaction, then close().

    A bug where an internal lock is held across Py_DECREF deadlocks here, because the finalizer takes that lock again
    indirectly. That holds under the GIL too, so this runs on every build (F-143), in a child process: such a deadlock
    holds the GIL, which pytest-timeout's signal method cannot interrupt.
    """

    def test_f143_reentrant_del_under_flush_compact(self, compat_runtime, run_isolated) -> None:
        out = run_isolated(_REENTRANT_DEL, _iters(compat_runtime.short_stress, full=2_000, quick=200))
        assert out["while_open"] > 0, f"trigger not reached: no payload was released while the log was open {out}"
        assert out["finalized"] == out["total"], f"payloads never released (leaked handles): {out}"
        assert out["del_errors"] == [], f"the re-entrant call failed in __del__: {out}"


# ---------------------------------------------------------------------------
# Finalization and reopen
# ---------------------------------------------------------------------------


class TestFinalizationAndReopen:
    """Lifecycle closure validation. Reopen is supported only if the
    binding exposes it; gate on attribute presence."""

    def test_close_then_reopen_starts_fresh_state(self, compat_runtime) -> None:
        """reopen() creates a fresh engine; old records are not preserved.
        Verify the new instance is usable after reopen."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        if not hasattr(log, "reopen"):
            log.close()
            pytest.skip("reopen() not exposed on this build")
        log.extend([(i, i) for i in range(16)])
        log.flush()
        log.close()
        log.reopen(maintenance="disabled")
        # Engine is fresh — no old records.
        rows_before = list(log.all())
        assert len(rows_before) == 0
        log.extend([(i + 16, i + 16) for i in range(16)])
        log.flush()
        rows_after = list(log.all())
        assert len(rows_after) == 16
        log.close()

    def test_gc_finalization_of_unclosed_instance(self, compat_runtime) -> None:
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        log.extend([(i, str(i)) for i in range(8)])
        log_ref = weakref.ref(log)
        del log
        gc.collect()
        gc.collect()
        assert log_ref() is None, (
            "Unclosed Timelog was not collected — refcount cycle leak?"
        )

    def test_f177_close_right_after_another_thread_closes_the_last_reader(self, compat_runtime) -> None:
        """F-177: close() polls while another thread closes the last iterator, so the engine is freed right after
        that thread's snapshot release read it. Only an acquire load of the pin count orders the two; v1.4.0's
        relaxed load raced (two reports per run under the TSan-built interpreter, ft-tsan-full). Elsewhere this
        checks that the poll ends with a closed log."""
        from timelog import Timelog, TimelogError

        refusals = []
        was_enabled = gc.isenabled()
        gc.disable()  # a collection stops the world, which would order the two threads
        try:
            for _ in range(5):
                log = Timelog(maintenance="disabled")
                log.extend([(i, i) for i in range(1000)])
                log.flush()
                it = iter(log.all())
                next(it)
                barrier = threading.Barrier(2)
                close = log.close  # bound before the barrier: no refcount traffic on the log after it
                n = [0]

                def releaser() -> None:
                    barrier.wait()
                    it.close()

                def closer() -> None:
                    barrier.wait()
                    while True:
                        try:
                            close()
                            return
                        except TimelogError:
                            n[0] += 1

                threads = [threading.Thread(target=releaser), threading.Thread(target=closer)]
                for t in threads:
                    t.start()
                for t in threads:
                    t.join()
                refusals.append(n[0])
                assert log.closed
        finally:
            if was_enabled:
                gc.enable()
        assert any(refusals), f"trigger not reached: close() never met the live reader {refusals}"


# ---------------------------------------------------------------------------
# bulk_append under true parallelism
# ---------------------------------------------------------------------------


@pytest.mark.usefixtures("_require_freethreaded")
class TestBulkAppendFreeThreaded:
    """bulk_append (single writer, externally serialized) vs parallel readers,
    plus concurrent mutation of the caller-owned source list (the
    PySequence_Tuple snapshot must make that harmless)."""

    def test_bulk_append_with_concurrent_readers(self, compat_runtime) -> None:
        import array

        from timelog import Timelog

        batches = _iters(compat_runtime.short_stress, full=50, quick=8)
        log = Timelog(maintenance="background")
        stop = threading.Event()
        errors: list[Exception] = []

        def reader() -> None:
            while not stop.is_set():
                try:
                    for _ in log[0:10**9]:
                        pass
                except Exception as exc:  # snapshot reads must never error
                    errors.append(exc)
                    return

        threads = [threading.Thread(target=reader) for _ in range(4)]
        for t in threads:
            t.start()
        try:
            for batch in range(batches):
                base = batch * 1000
                log.bulk_append(
                    array.array("q", range(base, base + 1000)),
                    list(range(base, base + 1000)),
                )
        finally:
            stop.set()
            for t in threads:
                t.join()
        assert errors == []
        log.flush()
        assert len(log) == batches * 1000
        log.close()

    def test_bulk_append_with_concurrent_source_mutation(
        self, compat_runtime
    ) -> None:
        import array

        from timelog import Timelog

        rounds = _iters(compat_runtime.short_stress, full=200, quick=20)
        log = Timelog(maintenance="disabled")
        stop = threading.Event()
        source: list[object] = list(range(1000))

        def mutator() -> None:
            rng = random.Random(1234)
            while not stop.is_set():
                idx = rng.randrange(1000)
                source[idx] = rng.random()
                if rng.random() < 0.01:
                    source.append(rng.random())
                    del source[rng.randrange(len(source))]

        thread = threading.Thread(target=mutator)
        thread.start()
        inserted = 0
        try:
            for round_no in range(rounds):
                # Snapshot len/list pair under our control: bulk_append itself
                # tuple-snapshots `payload`, so torn reads must be impossible
                # even though `source` churns concurrently.
                payload = source
                ts = array.array("q", range(round_no * 2000, round_no * 2000 + len(payload)))
                try:
                    log.bulk_append(ts, payload)
                    inserted += len(ts)
                except ValueError:
                    # Length mismatch is acceptable if the mutator resized
                    # between our len() capture inside array construction and
                    # the call; nothing may be inserted in that case.
                    pass
        finally:
            stop.set()
            thread.join()
        log.flush()
        assert len(log) == inserted
        # Read every stored payload back: forces INCREF + type access on each
        # handle, turning a missing-snapshot UAF (dangling pointer to a freed
        # mutator float) into a deterministic failure even without ASan.
        seen = 0
        for _, obj in log[0:10**12]:
            assert isinstance(obj, (int, float))
            seen += 1
        assert seen == inserted
        log.close()


@pytest.mark.usefixtures("_require_freethreaded")
class TestExtendFreeThreaded:
    """extend() must not borrow directly from a caller-owned mutable list."""

    def test_extend_with_concurrent_source_replacement(self, compat_runtime) -> None:
        from timelog._timelog import Timelog as RawTimelog

        rounds = _iters(compat_runtime.short_stress, full=200, quick=20)
        width = 512
        log = RawTimelog(
            maintenance="disabled",
            busy_policy="flush",
            memtable_max_bytes=8 * 1024 * 1024,
        )
        stop = threading.Event()
        source: list[tuple[int, object]] = [(i, i) for i in range(width)]
        errors: list[Exception] = []

        def mutator() -> None:
            rng = random.Random(4321)
            try:
                while not stop.is_set():
                    idx = rng.randrange(width)
                    source[idx] = (rng.randrange(10**9), rng.random())
            except Exception as exc:  # pragma: no cover - failure path
                errors.append(exc)

        thread = threading.Thread(target=mutator)
        thread.start()
        try:
            for _ in range(rounds):
                log.extend(source)
        finally:
            stop.set()
            thread.join()

        assert errors == []
        log.flush()
        assert int(log.stats()["storage"]["records_estimate"]) == rounds * width
        for _, obj in log.range(0, 10**12):
            assert isinstance(obj, (int, float))
        log.close()
