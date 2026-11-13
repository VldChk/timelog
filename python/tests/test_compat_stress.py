"""Opt-in compatibility stress harnesses for lifetime and concurrency."""

from __future__ import annotations

import gc
import json
import os
import subprocess
import sys
import threading
import time
import weakref
from textwrap import dedent

import pytest


pytestmark = [pytest.mark.stress]


class _Payload:
    __slots__ = ("value", "__weakref__")

    def __init__(self, value: tuple[int, int]):
        self.value = value


def _snapshot_reader(log, expected_rows, loops):
    for _ in range(loops):
        rows = [(ts, obj.value) for ts, obj in log[0:100]]
        assert rows == expected_rows

        with log.views(0, 8) as spans_iter:
            spans = list(spans_iter)
            assert len(spans) > 0

        del spans
        del rows
        time.sleep(0)


def test_snapshot_and_pagespan_lifecycle_harness(compat_runtime):
    short_stress = compat_runtime.require_stress_enabled()

    from timelog import Timelog

    iterations = 4 if short_stress else 12
    reader_loops = 6 if short_stress else 20

    for batch in range(iterations):
        refs = []
        expected_rows = []

        with Timelog() as log:
            for ts in range(8):
                obj = _Payload((batch, ts))
                refs.append(weakref.ref(obj))
                expected_rows.append((ts, (batch, ts)))
                log.append(ts, obj)
            del obj

            log.flush()

            for ts in range(8, 12):
                obj = _Payload((batch, ts))
                refs.append(weakref.ref(obj))
                expected_rows.append((ts, (batch, ts)))
                log.append(ts, obj)
            del obj

            baseline = [(ts, obj.value) for ts, obj in log[0:100]]
            assert baseline == expected_rows

            readers = [
                threading.Thread(
                    target=_snapshot_reader,
                    args=(log, expected_rows, reader_loops),
                    daemon=False,
                )
                for _ in range(2)
            ]

            for reader in readers:
                reader.start()
            for reader in readers:
                reader.join()

            del baseline
            del readers

        for _ in range(3):
            gc.collect()

        assert all(ref() is None for ref in refs)


# The for_streaming() retention loop of the review (perf_streaming_starvation.py), shortened: writes that never wait
# (sealed_wait_ms=0) and a small memtable make busy_policy="flush" flush from the application thread whenever the two
# sealed slots are full. Since F-045 a cutoff no longer makes a compaction rewrite the retained history, so few
# compactions outlast two memtables; a second application thread therefore flushes every millisecond, inside the
# compactions, each of which merges a backlog of max_delta_segments L0 segments. Prints [L0 segments, compactions,
# rebases, maintenance failures] every 250k appends.
_STREAMING_RETENTION = dedent(
    """
    import faulthandler, json, os, sys, threading
    # F-066: a thread that raises ends the child with rc 70, so its test fails (conftest's THREADS_FAIL)
    threading.excepthook = lambda a: (sys.__excepthook__(a.exc_type, a.exc_value, a.exc_traceback), sys.stderr.flush(),
                                      os._exit(70))
    faulthandler.dump_traceback_later(280, exit=True)
    from timelog import Timelog, TimelogBusyError

    n, retention = int(sys.argv[1]), int(sys.argv[2])
    log = Timelog.for_streaming(sealed_wait_ms=0, memtable_max_bytes=256 * 1024, sealed_max_runs=2)
    stop = threading.Event()

    def flusher():
        while not stop.wait(0.001):
            try:
                log.flush()
            except TimelogBusyError:
                pass

    th = threading.Thread(target=flusher)
    th.start()
    t, samples = 1_700_000_000_000, []
    for i in range(4 * n):       # F-218: rounds of n until a flush lands inside a merge or a step fails, at most four
        if i % n == 0 and samples and (samples[-1][2] > 0 or samples[-1][3] > 0):
            break
        t += 100
        try:
            log.append(t, None)
        except TimelogBusyError:
            pass
        if i % 100_000 == 99_999:
            try:
                log.cutoff(t - retention * 100)
            except TimelogBusyError:
                pass
        if i % 250_000 == 249_999:
            op = log.stats()["operational"]
            samples.append([log.stats()["storage"]["segments_l0"], op["compactions_total"],
                            op["compaction_publish_ebusy"], op["maintenance_failures"]])
    stop.set()
    th.join()
    log.close()
    print(json.dumps(samples))
    """
)


def test_f044_streaming_compaction_keeps_up(compat_runtime, compat_package_root):
    """F-044: a flush from the application thread during a compaction only adds newer L0 segments; the compaction
    rebases onto it and lands. 1.4.0 threw the merge away: here compactions stopped within the first 750k appends while
    L0 climbed past 450 segments, in 1.4.0 and with F-045 fixed but the rebase reverted alike. Now compactions keep
    coming and L0 stays near the trigger (8)."""
    # One size, short_stress or not: 4M appends stay quick even on a debug interpreter.
    compat_runtime.require_stress_enabled()
    env = os.environ.copy()
    if compat_package_root:
        env["PYTHONPATH"] = compat_package_root + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    try:
        p = subprocess.run([sys.executable, "-c", _STREAMING_RETENTION, "4000000", "1000000"],
                           capture_output=True, env=env, text=True, timeout=300, check=False)
    except subprocess.TimeoutExpired:
        pytest.fail("the child outlived its own faulthandler bound")
    assert p.returncode == 0, f"child failed (rc={p.returncode}):\n{p.stderr[-4000:]}"
    samples = json.loads(p.stdout.strip().splitlines()[-1])
    # The symptoms first, the reach last (CP5-V-7): a merge thrown away fails a step, as the F-044 revert does.
    cols = "(L0, compactions, rebases, maintenance failures)"
    assert samples[-1][3] == 0, f"maintenance steps failed (a merge thrown away fails one) {cols}: {samples}"
    assert max(s[0] for s in samples) <= 64, f"L0 grew without bound {cols}: {samples}"
    mid = samples[len(samples) // 2]
    assert samples[-1][1] > mid[1], f"compactions stopped landing {cols}: {samples}"
    assert samples[-1][2] > 0, f"trigger not reached in 4 rounds: no application flush raced a compaction: {samples}"
