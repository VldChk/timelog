"""Regression tests for the v1.3 usability-lab fixes.

Each test pins a behavior that the six-persona usability lab flagged:
silent exit for the no-context-manager lifecycle, maintenance triggers
that work without worker-driven flushes, observable backpressure,
container-protocol dunders, teaching errors, and stats enrichment.
"""
import array
import datetime
import operator
import os
from pathlib import Path
import subprocess
import sys
import time
import warnings

import pytest

from timelog import Timelog, TimelogError

REPO_ROOT = Path(__file__).resolve().parents[2]


def _subprocess_env():
    """Minimal child env, plus sanitizer/runtime passthrough.

    Sanitizer legs stage an instrumented extension and run pytest with
    LD_PRELOAD; the child must inherit that (and GIL/TSan knobs) or it dies
    loading the staged module before the behavior under test runs.
    """
    env = os.environ.copy()
    env.setdefault("PATH", os.defpath)
    for key in ("LD_PRELOAD", "ASAN_OPTIONS", "TSAN_OPTIONS",
                "LSAN_OPTIONS", "PYTHON_GIL"):
        if key in os.environ:
            env[key] = os.environ[key]
    return env


class TestCleanExitSilence:
    def test_abandoned_log_exits_silently(self):
        # The dominant real-world pattern: module-global log, records in,
        # no close(), interpreter exits. stderr must be EMPTY.
        code = "from timelog import Timelog; log = Timelog(); log[1] = 'x'"
        proc = subprocess.run(
            [sys.executable, "-c", code], capture_output=True, text=True,
            env=_subprocess_env(), timeout=60,
            cwd=REPO_ROOT)
        assert proc.returncode == 0
        assert proc.stderr.strip() == "", f"clean exit printed: {proc.stderr!r}"

    def test_exported_buffer_at_exit_does_not_crash(self):
        # A PageSpan buffer export pinned at process exit must not abort during
        # late interpreter teardown. Runtime pin leaks still warn outside
        # finalization; exit itself stays silent for the no-context-manager
        # lifecycle.
        code = ("from timelog import Timelog\n"
                "log = Timelog(maintenance='disabled')\n"
                "log.extend([(i, i) for i in range(100)])\n"
                "log.flush()\n"
                "spans = log.views()\n"
                "span = next(iter(spans))\n"
                "mv = memoryview(span)\n")
        proc = subprocess.run(
            [sys.executable, "-c", code], capture_output=True, text=True,
            env=_subprocess_env(), timeout=60,
            cwd=REPO_ROOT)
        assert proc.returncode == 0


class TestMaintenanceTriggers:
    def test_explicit_flush_triggers_compaction(self):
        # Previously: 20 user flushes -> L0=20 forever (compaction trigger
        # was only evaluated when the WORKER had flush work).
        log = Timelog(maintenance="background")
        for k in range(20):
            log.extend([(k * 1000 + i, i) for i in range(500)])
            log.flush()
        deadline = time.monotonic() + 5.0
        compacted = False
        while time.monotonic() < deadline:
            if log.stats()["operational"]["compactions_total"] > 0:
                compacted = True
                break
            time.sleep(0.05)
        assert compacted, "user-driven flushes never triggered compaction"
        assert log.stats()["storage"]["segments_l0"] < 20
        log.close()

    def test_idle_delete_debt_compaction(self):
        # Tombstone flushed into L0, then NO further writes: the idle worker
        # must fire debt-triggered compaction and physically reclaim.
        log = Timelog(maintenance="background", delete_debt_threshold=0.2)
        log.extend([(i, i) for i in range(10_000)])
        log.cutoff(9_000)      # tombstone enters the memtable pre-flush
        log.flush()            # records + tombstone land in L0 together
        deadline = time.monotonic() + 5.0
        fired = False
        while time.monotonic() < deadline:
            s = log.stats()
            if (s["operational"]["compactions_total"] > 0
                    or s["storage"]["segments_l1"] > 0):
                fired = True
                break
            time.sleep(0.05)
        assert fired, "idle delete-debt never triggered compaction"
        assert len(log) == 1_000
        log.close()


class TestBackpressureObservability:
    def test_busy_events_counts_under_silent_policy(self):
        log = Timelog(maintenance="disabled", busy_policy="silent",
                      memtable_max_bytes=4096, sealed_max_runs=1,
                      sealed_wait_ms=0)
        for b in range(3):
            log.bulk_append(array.array("q", range(b * 1000, b * 1000 + 1000)),
                            list(range(1000)))
        assert log.busy_events > 0
        assert log.stats()["operational"]["busy_events"] == log.busy_events
        log.close()

    def test_busy_events_zero_when_quiet(self):
        log = Timelog(maintenance="disabled")
        log.extend([(i, i) for i in range(100)])
        assert log.busy_events == 0
        log.close()


class TestContainerProtocol:
    def test_contains(self):
        log = Timelog(maintenance="disabled")
        log[10] = "a"
        log[20] = "b"
        assert 10 in log
        assert 15 not in log
        assert 20 in log
        log.close()

    def test_contains_rejects_non_int(self):
        log = Timelog(maintenance="disabled")
        with pytest.raises(TypeError):
            operator.contains(log, "ten")
        log.close()

    @pytest.mark.timing
    def test_f089_contains_cost_does_not_grow_with_l1_segments(self):
        # 1.4.0 visited every L1 segment per point lookup: `in` was ~8x slower
        # at 5,000 segments than at 500. A ratio, so machine speed cancels.
        # Eight keys, each looked up 50 times, keep their segments in the cache, so the ratio is the lookup's
        # own work: 400 scattered keys also timed cache misses, which passed 4x on hosted macOS runners (F-441).
        import statistics

        hour = 3_600_000

        def median_contains_ns(segments):
            # One L1 segment per hour: an explicit window, as the default picks wider windows for sparse data (F-104).
            log = Timelog(maintenance="disabled", busy_policy="flush", window_size=hour)
            ts = array.array("q", [w * hour + k * 1000 for w in range(segments) for k in range(10)])
            log.bulk_append(ts, [None] * len(ts))
            log.flush()
            log.compact()
            while log.maint_step():
                pass
            assert log.stats()["storage"]["segments_l1"] == segments  # trigger state
            keys = [(i * 7919 % segments) * hour + 1000 for i in range(8)]
            ns = []
            for w in range(400):
                key = keys[w % 8]
                t0 = time.perf_counter_ns()
                found = key in log
                ns.append(time.perf_counter_ns() - t0)
                assert found
            log.close()
            return statistics.median(ns)

        few, many = median_contains_ns(500), median_contains_ns(8000)
        assert many < 4 * few, f"`in` {many / 1000:.1f} us at 8000 L1 segments vs {few / 1000:.1f} us at 500"

    def test_reversed_raises_with_guidance(self):
        log = Timelog(maintenance="disabled")
        log[1] = "a"
        with pytest.raises(TypeError, match="prev_ts|forward"):
            reversed(log)
        log.close()

    def test_repr_open_and_closed(self):
        log = Timelog(maintenance="disabled")
        log[10] = "a"
        r = repr(log)
        assert "Timelog" in r and "len=1" in r and "'ms'" in r   # len() is exact: 1.4.0 printed len~1
        log.close()
        assert "closed" in repr(log)

    def test_reversed_slice_returns_empty(self):
        # Sequence semantics: lst[10:1] == []; an NTP step backwards must
        # not blow up a monitoring window query.
        log = Timelog(maintenance="disabled")
        log[5] = "x"
        assert list(log[100:10]) == []
        assert list(log[10:10]) == []
        # Explicit range() keeps raising (defensive API for programmatic use).
        with pytest.raises(ValueError):
            log.range(100, 10)
        log.close()


class TestTeachingErrors:
    def test_datetime_hint(self):
        log = Timelog(maintenance="disabled")
        with pytest.raises(TypeError, match=r"timestamp\(\) \* 1000"):
            log[datetime.datetime(2026, 1, 1)] = "x"
        log.close()

    def test_f377_the_date_hint_runs_as_written(self):
        # F-377: a date got the datetime hint, and the AttributeError of its dt.timestamp(). Its own hint must run.
        log = Timelog(time_unit="ms", maintenance="disabled")
        d = datetime.date(2026, 12, 11)
        with pytest.raises(TypeError) as e:
            log.append(d, "x")
        expr = str(e.value).split(" use ", 1)[1].split(" with ", 1)[0]
        log.append(eval(expr, {"datetime": datetime, "d": d}), "x")   # our own text, run as a user copies it
        assert list(log) == [((d - datetime.date(1970, 1, 1)).days * 86_400_000, "x")]
        log.close()

    def test_float_hint(self):
        log = Timelog(maintenance="disabled")
        with pytest.raises(TypeError, match="int\\(x\\)|finer time_unit"):
            log[1.5] = "x"
        log.close()

    def test_extend_skip_warns(self):
        # F-019: only the deprecated insert_on_error=True skips (the default raises, like append()).
        log = Timelog(maintenance="disabled")
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            log.extend([(1, "a"), ("bad", "b"), (2, "c")], insert_on_error=True)
        msgs = [str(w.message) for w in caught
                if issubclass(w.category, RuntimeWarning)]
        assert any("skipped 1" in m for m in msgs)
        assert list(log[0:10]) == [(1, "a"), (2, "c")]
        log.close()

    def test_error_messages_have_no_status_suffix(self):
        log = Timelog(maintenance="disabled")
        log.close()
        with pytest.raises(TimelogError) as ei:
            log.append("x")
        assert "invalid state" not in str(ei.value)
        assert str(ei.value).startswith("Timelog is closed")


class TestStatsEnrichment:
    def test_empty_log_bounds_are_none(self):
        log = Timelog(maintenance="disabled")
        s = log.stats()["storage"]
        assert s["min_ts"] is None and s["max_ts"] is None
        log.close()

    def test_config_echo(self):
        log = Timelog(maintenance="disabled", busy_policy="silent",
                      min_ts=100, mostly_ordered_default=False)
        cfg = log.stats()["config"]
        assert cfg["busy_policy"] == "silent"
        assert cfg["maintenance"] == "disabled"
        assert cfg["min_ts"] == 100
        assert cfg["mostly_ordered_default"] is False
        assert log.min_ts_floor == 100
        log.close()

    def test_min_ts_floor_none_by_default(self):
        log = Timelog(maintenance="disabled")
        assert log.min_ts_floor is None
        log.close()


class TestSealDropRelease:
    def test_cutoff_then_flush_releases_payloads(self):
        # v1.2 bug: flush's seal elided tombstone-covered memtable records
        # WITHOUT firing on_drop_handle -> their Python objects stayed
        # strongly held until close(). The natural retention order
        # (cutoff THEN flush) must release them like every other path.
        import gc
        import weakref

        class Payload:
            pass

        log = Timelog(maintenance="disabled")
        refs = []
        for i in range(500):
            p = Payload()
            refs.append(weakref.ref(p))
            log[i] = p
            del p
        log.cutoff(500)        # tombstone first (memtable-resident records)
        log.flush()            # seal elides them -> MUST route to drop path
        log.stats()            # any entrypoint drains the retired queue
        gc.collect()
        alive = sum(1 for r in refs if r() is not None)
        assert alive == 0, f"{alive}/500 payloads leaked by seal-time elision"
        assert len(log) == 0
        log.close()

    def test_point_delete_then_flush_releases(self):
        import gc
        import weakref

        class Payload:
            pass

        log = Timelog(maintenance="disabled")
        p = Payload()
        ref = weakref.ref(p)
        log[42] = p
        del p
        log.delete(42)
        log.flush()
        log.stats()
        gc.collect()
        assert ref() is None
        log.close()

    def test_f152_open_reader_does_not_hold_later_deletes(self):
        # An open reader keeps what its snapshot holds, nothing written after it.
        import weakref

        class Payload:
            pass

        log = Timelog(maintenance="disabled")
        old = Payload()
        log.append(0, old)
        reader = log.range(0, 1)            # pinned, not consumed
        new = [Payload() for _ in range(1000)]
        refs = [weakref.ref(p) for p in new]
        log.extend(zip(range(10, 1010), new))
        del new
        log.delete_range(0, 1010)
        log.flush()
        alive = sum(1 for r in refs if r() is not None)
        assert alive == 0, f"{alive}/1000 payloads held back by a reader opened before them"
        assert list(reader) == [(0, old)]   # the reader's own row stays valid
        log.close()

    @pytest.mark.timing
    def test_f094_limited_drain_cost_does_not_grow_with_the_backlog(self):
        # With drain_batch_limit, each write drains a few retired payloads. 1.4.0
        # walked the whole retired list on every write: 80-100x slower per append
        # with 500k retired than with 5k. A ratio, not a time, so machine speed cancels.
        import statistics

        limit, k = 10, 50

        def median_append_ns(n):
            log = Timelog(maintenance="disabled", busy_policy="silent", drain_batch_limit=limit)
            log.extend((i, object()) for i in range(n))
            log.flush()
            log.cutoff(n)
            log.flush()
            log.compact()
            while log.maint_step():
                pass
            log.append(n, None)             # the first drain after a drop may cost O(n) once
            q0 = log.retired_queue_len
            ns = []
            for i in range(k):
                t0 = time.perf_counter_ns()
                log.append(n + 1 + i, None)
                ns.append(time.perf_counter_ns() - t0)
            q1 = log.retired_queue_len
            log.close()
            assert q0 > n - 1000, f"backlog not built: {q0} of {n}"
            assert q0 - q1 == k * limit, f"each append must drain {limit}: {q0} -> {q1}"
            return statistics.median(ns)

        small, large = median_append_ns(5_000), median_append_ns(500_000)
        assert large < 10 * small, f"append {large / 1000:.1f} us at 500k retired vs {small / 1000:.1f} us at 5k"

    @pytest.mark.timing
    def test_f171_gate_cost_does_not_grow_with_open_readers(self):
        # The drain searched each retired payload's pin from the youngest open
        # reader backwards: O(payloads x readers) under pin_lock, 1.6 s for 100k
        # payloads and 1,000 readers. A ratio against no reader, so speed cancels.
        import gc

        def first_drain_ns_per_node(readers, n=100_000):
            log = Timelog(delete_debt_threshold=0.01, memtable_max_bytes=64 << 20)
            log.stop_maintenance()          # nothing retires while the calls below drain
            log.extend([(10**9 + i, i) for i in range(10)])
            log.bulk_append(array.array("q", range(n)), [object() for _ in range(n)])
            log.flush()
            log.delete_range(0, n)
            log.flush()
            log.start_maintenance()         # the worker compacts and retires all n; no drain runs
            deadline = time.monotonic() + 30
            while log.retired_queue_len < n and time.monotonic() < deadline:
                time.sleep(0.005)
            assert log.retired_queue_len == n, log.retired_queue_len  # trigger state: the whole backlog waits
            its = [log.range(10**9, 10**9 + 10) for _ in range(readers)]  # younger than every node
            t0 = time.perf_counter_ns()
            log.append(3 * 10**9, None)     # the first drain
            dt = time.perf_counter_ns() - t0
            for it in its:
                it.close()
            log.close()
            return dt / n

        gc.disable()
        try:  # the best of three per side: a single shot failed under machine load
            none = min(first_drain_ns_per_node(0) for _ in range(3))
            many = min(first_drain_ns_per_node(1000) for _ in range(3))
        finally:
            gc.enable()
        assert many < 4 * none, f"drain {many:.0f} ns per payload with 1,000 open readers vs {none:.0f} with none"

    def test_f152_gate_never_releases_what_an_open_reader_can_yield(self):
        # The gate's safety direction: three readers see every row; after the
        # rows are deleted and flushed, no payload may be finalized while any
        # reader is open, whatever order they close in. A gate that releases
        # early is a use-after-free (a broken hand-over segfaults), hence the child.
        code = (
            "import itertools\n"
            "from timelog import Timelog\n"
            "freed = set()\n"
            "class P:\n"
            "    __slots__ = ('k', '__weakref__')\n"
            "    def __init__(self, k): self.k = k\n"
            "    def __del__(self): freed.add(self.k)\n"
            "n = 2000\n"
            "for order in itertools.permutations(range(3)):\n"
            "    freed.clear()\n"
            "    log = Timelog(maintenance='disabled')\n"
            "    for i in range(n):\n"
            "        log.append(i, P(i))\n"
            "    readers = [log.range(0, n) for _ in range(3)]\n"
            "    log.delete_range(0, n)\n"
            "    log.flush()\n"
            "    assert log.retired_queue_len == n, (order, 'trigger', log.retired_queue_len)\n"
            "    log.stats()\n"
            "    assert not freed, (order, 'after flush', len(freed))\n"
            "    for idx in order[:-1]:\n"
            "        readers[idx].close()\n"
            "        log.stats()\n"
            "        assert not freed, (order, 'after closing', idx, len(freed))\n"
            "    rows = list(readers[order[-1]])\n"
            "    assert len(rows) == n and all(p.k == t for t, p in rows), order\n"
            "    del rows\n"
            "    readers[order[-1]].close()\n"
            "    log.stats()\n"
            "    assert len(freed) == n, (order, 'released', len(freed))\n"
            "    log.close()\n"
            "print('ok')\n"
        )
        proc = subprocess.run(
            [sys.executable, "-c", code], capture_output=True, text=True,
            env=_subprocess_env(), timeout=120, cwd=REPO_ROOT)
        assert proc.returncode == 0 and proc.stdout.strip() == "ok", (proc.returncode, proc.stderr[-2000:])

    def test_f170_parked_reader_does_not_retain_immortal_payloads(self):
        # The retention runbook beside one parked reader. A payload stored many
        # times carries its first insert, so the reader keeps every removed record
        # of it. Py_DECREF does nothing to None and the other immortal objects, so
        # their records are let go at once; a shared mortal payload still waits for
        # the reader. 1.4.0 kept a pending entry per removed None record, without bound.
        log = Timelog(maintenance="disabled")
        shared = object()
        log.append(0, None)
        log.append(1, shared)
        reader = iter(log[0:2])          # parked; opened after both payloads' first insert
        t, n, ticks = 2, 10_000, 5
        for _ in range(ticks):
            log.extend([(t + i, None) for i in range(n)])
            log.append(t + n, shared)
            t += n + 1
            log.cutoff(t)                # every record so far; the reader's two rows stay in its snapshot
            log.flush()                  # the seal drops them; the flush drains
        pending = log.retired_queue_len
        assert pending >= ticks + 1, f"trigger not reached: the reader blocked {pending} of the shared payload's records"
        assert pending == ticks + 1, f"{pending} removed records held back by the parked reader, None's included"
        assert list(reader) == [(0, None), (1, shared)]
        reader.close()
        assert log.retired_queue_len == 0
        log.close()

    def test_f171_regated_payloads_wait_for_every_reader_that_can_yield_them(self):
        # The gate's safety direction once a closing reader's payloads are gated
        # again (F-171 c): up to 1,000 open readers, payloads removed at many
        # different times, readers closed in random order; drain_batch_limit keeps
        # a backlog, so the drain gates re-gated payloads among fresh ones. No
        # payload may be finalized while a reader opened after its insert and before
        # its removal is open, and each one goes once none is. A gate that releases
        # early is a use-after-free, hence the child.
        code = (
            "import bisect, random\n"
            "from timelog import Timelog\n"
            "freed = []\n"
            "class P:\n"
            "    __slots__ = ('k', '__weakref__')\n"
            "    def __init__(self, k): self.k = k\n"
            "    def __del__(self): freed.append(self.k)\n"
            "rnd = random.Random(1171)\n"
            "log = Timelog(maintenance='disabled', drain_batch_limit=64)\n"
            "clock, ins, gone, readers, opened, live, k, seen = 0, {}, {}, {}, [], [], 0, 0\n"
            "def insert(m):\n"
            "    global k\n"
            "    for _ in range(m):\n"
            "        ins[k] = clock\n"
            "        log.append(k, P(k))\n"
            "        live.append(k)\n"
            "        k += 1\n"
            "def open_reader():\n"
            "    global clock\n"
            "    clock += 1\n"
            "    readers[clock] = log.range(0, 1 << 62)\n"
            "    opened.append(clock)                    # clocks only grow: stays sorted\n"
            "def check(where):\n"
            "    global seen\n"
            "    for x in freed[seen:]:\n"
            "        assert x in gone, (where, 'freed before its removal', x)\n"
            "        i = bisect.bisect_right(opened, ins[x])\n"
            "        assert i == len(opened) or opened[i] > gone[x], (where, 'freed while a reader can yield it', x)\n"
            "    seen = len(freed)\n"
            "for i in range(1000):                       # 1,000 readers, each opened after the batches before it\n"
            "    insert(10)\n"
            "    open_reader()\n"
            "    if i % 50 == 49:\n"
            "        log.flush()\n"
            "blocked_max = 0\n"
            "for step in range(5000):\n"
            "    r = rnd.random()\n"
            "    if r < 0.45 and live:                   # remove a run of live payloads, physically\n"
            "        a = rnd.randrange(len(live))\n"
            "        run = live[a:a + rnd.randrange(1, 60)]\n"
            "        del live[a:a + len(run)]\n"
            "        log.delete_range(run[0], run[-1] + 1)\n"
            "        log.flush()\n"
            "        log.compact()\n"
            "        while log.maint_step():\n"
            "            pass\n"
            "        for x in run:\n"
            "            gone[x] = clock\n"
            "    elif r < 0.8 and readers:               # close a random reader\n"
            "        c = rnd.choice(opened)\n"
            "        opened.remove(c)\n"
            "        readers.pop(c).close()\n"
            "    elif r < 0.9:\n"
            "        insert(rnd.randrange(1, 20))\n"
            "    elif len(readers) < 1000:\n"
            "        open_reader()\n"
            "    check(step)\n"
            "    blocked_max = max(blocked_max, log.retired_queue_len)\n"
            "assert blocked_max > 4096 and len(gone) > 4096, ('trigger', blocked_max, len(gone))\n"
            "for c in opened:\n"
            "    readers.pop(c).close()\n"
            "opened.clear()\n"
            "for _ in range(10**5):\n"
            "    if not log.retired_queue_len:\n"
            "        break\n"
            "    len(log)                                # every reader exit drains, 64 at a time\n"
            "check('end')\n"
            "assert sorted(freed) == sorted(gone), ('released', len(freed), len(gone))\n"
            "log.close()\n"
            "print('ok')\n"
        )
        proc = subprocess.run(
            [sys.executable, "-c", code], capture_output=True, text=True,
            env=_subprocess_env(), timeout=300, cwd=REPO_ROOT)
        assert proc.returncode == 0 and proc.stdout.strip() == "ok", (proc.returncode, proc.stderr[-2000:])


class TestExitSilenceWithRetiredQueue:
    def test_exit_after_retention_tick_is_silent(self):
        # The documented retention runbook followed by immediate exit used to
        # warn whenever the retired queue was non-empty at teardown.
        code = (
            "import time\n"
            "from timelog import Timelog\n"
            "log = Timelog(delete_debt_threshold=0.2)\n"
            "log.extend([(i, object()) for i in range(5000)])\n"
            "log.cutoff(4000)\n"
            "log.flush()\n"
            "time.sleep(0.4)\n"   # worker compacts; retired queue fills
        )
        proc = subprocess.run(
            [sys.executable, "-c", code], capture_output=True, text=True,
            env=_subprocess_env(), timeout=60,
            cwd=REPO_ROOT)
        assert proc.returncode == 0
        assert proc.stderr.strip() == "", f"retention-exit printed: {proc.stderr!r}"

    @pytest.mark.parametrize("child, reached", [
        ("""
from timelog import Timelog
log = Timelog(maintenance="disabled")
log.extend([(i, object()) for i in range(1000)])
log.flush()
span = next(iter(log.views()))
mv = span.timestamps
try:
    span.close()
except BufferError:
    print("reached")
""", "an export still pinned"),
        ("""
from timelog import Timelog
log = Timelog(maintenance="disabled")
log.extend([(i, object()) for i in range(1000)])
reader = iter(log)
log.cutoff(500)
log.flush()
if log.retired_queue_len > 0:
    print("reached")
""", "deferred releases not drained"),
    ], ids=["live_span_export", "undrained_releases"])
    def test_f140_exit_with_pins_and_undrained_releases_is_silent(self, child, reached):
        # docs/operations.md: exit is always silent, whatever is still pinned or undrained.
        proc = subprocess.run(
            [sys.executable, "-c", child], capture_output=True, text=True,
            env=_subprocess_env(), timeout=60, cwd=REPO_ROOT)
        assert "reached" in proc.stdout, f"trigger not reached: {reached}: {proc.stdout!r} {proc.stderr!r}"
        assert proc.returncode == 0
        assert proc.stderr.strip() == "", f"exit printed: {proc.stderr!r}"


class TestTeachingErrorsParity:
    def test_append_float_ts_teaches(self):
        log = Timelog(maintenance="disabled")
        with pytest.raises(TypeError, match="int\\(x\\)|finer time_unit"):
            log.append("x", ts=1500.5)
        with pytest.raises(TypeError, match="int\\(x\\)|finer time_unit"):
            log.append(1500.5, "x")
        log.close()

    def test_append_datetime_ts_teaches(self):
        log = Timelog(maintenance="disabled")
        with pytest.raises(TypeError, match=r"timestamp\(\) \* 1000"):
            log.append("x", ts=datetime.datetime(2026, 1, 1))
        log.close()

    def test_extend_skipped_counter(self):
        log = Timelog(maintenance="disabled")
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            log.extend([(1, "a"), ("bad", "b"), (2, "c")], insert_on_error=True)
            log.extend([(3, "d"), ("bad", "e"), ("bad2", "f")], insert_on_error=True)
        with pytest.warns(DeprecationWarning):   # 2.0 removes it (F-224)
            assert log.extend_skipped == 3
        assert log.stats()["operational"]["extend_skipped"] == 3
        log.close()

    def test_reopen_resets_extend_skipped_counter(self):
        log = Timelog(maintenance="disabled")
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            log.extend([(1, "a"), ("bad", "b")], insert_on_error=True)
        assert log.stats()["operational"]["extend_skipped"] == 1
        log.close()

        log.reopen(maintenance="disabled")
        with pytest.warns(DeprecationWarning):
            assert log.extend_skipped == 0
        assert log.stats()["operational"]["extend_skipped"] == 0
        log.close()


class TestIterRepr:
    def test_bounded_repr(self):
        log = Timelog(maintenance="disabled")
        log.extend([(i, i) for i in range(5)])
        it = log.range(1, 4)
        assert repr(it) == "<TimelogIter [1..4) remaining=3>"
        next(it)
        assert "remaining=2" in repr(it)
        it.close()
        assert repr(it) == "<TimelogIter closed>"
        log.close()

    def test_unbounded_repr(self):
        log = Timelog(maintenance="disabled")
        log[7] = "x"
        it = log.since(5)
        assert repr(it).startswith("<TimelogIter [5..)")
        it.close()
        log.close()
