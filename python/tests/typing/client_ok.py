"""Valid timelog code that mypy --strict and pyright must accept with no error (F-120, F-126). Never run.

The README and getting-started snippets, plus assert_type on each facade type, so a type that
loosens to Any fails here as well. Checked by test_facade.py::TestTyping
(test_f120_type_checkers_accept_client_ok_and_flag_every_line_of_client_bad).
"""
from __future__ import annotations

from array import array
from typing import Any, assert_type

import numpy as np
from numpy.typing import NDArray

import timelog
from timelog import (
    TL_TS_MAX,
    TL_TS_MIN,
    AdaptiveConfig,
    CompactionConfig,
    PageSpanIter,
    Record,
    Timelog,
    TimelogBusyError,
    TimelogIter,
    TimelogOptions,
)


def readme() -> None:
    log = Timelog.for_streaming(time_unit="ms")
    log.append({"event": "boot"})
    log[1_700_000_000_000] = {"event": "tick"}
    rows = list(log[1_700_000_000_000:1_700_000_000_001])
    assert_type(rows, list[tuple[int, object]])
    del log[5:15]
    log.close()


def window(log: Timelog) -> list[Record]:
    out: list[Record] = []
    for ts, obj in log[0:10]:  # the loop of the module and class docstrings
        assert_type(ts, int)
        assert_type(obj, object)
        out.append((ts, obj))
    return out


def getting_started() -> None:
    log = Timelog.for_streaming(time_unit="ms")
    log.append({"event": "start"})
    log[1700000000000] = {"event": "a"}
    log.extend([(1700000000100, {"event": "b"}), (1700000000200, {"event": "c"})])
    assert_type(log.at(1700000000100), list[object])
    log.cutoff(1700000000050)
    log.flush()
    log.close()

    bulk = Timelog.for_bulk_ingest(time_unit="ms")
    bulk.bulk_append(array("q", [100, 101, 102]), [{"event": "a"}, {"event": "b"}, {"event": "c"}])
    for span in bulk.views():
        assert_type(span.timestamps, memoryview)
    bulk.close()


def reads_writes_deletes(log: Timelog) -> None:
    assert_type(log[5], list[object])
    assert_type(log[np.int64(5)], list[object])  # any __index__ timestamp
    assert_type(log[1:5], TimelogIter)
    assert_type(5 in log, bool)
    assert_type(len(log), int)
    assert_type(log.to_dict(), dict[int, object])
    timestamps, values = log.to_numpy(0, TL_TS_MAX, dtype=np.int64)
    assert_type(timestamps, NDArray[np.int64])
    assert_type(values, NDArray[Any])
    assert_type(log.stats(), dict[str, Any])
    assert_type(log.views(), PageSpanIter)
    assert_type(log.views(1, 5), PageSpanIter)
    assert_type(log.min_ts_floor, int | None)
    assert_type(log.extend_skipped, int)
    log.extend([1, 2], ["a", "b"])
    log.extend(((t, str(t)) for t in range(3)), mostly_ordered=True)
    del log[5]
    log.delete(5)
    log.delete(1, TL_TS_MAX)
    log.cutoff(TL_TS_MIN + 1)


class MyLog(Timelog):
    pass


def options() -> None:
    adaptive: AdaptiveConfig = {"target_records": 10_000, "alpha": 0.3}
    compaction: CompactionConfig = {"target_bytes": 1 << 20, "max_inputs": 4}
    opts: TimelogOptions = {"time_unit": "ns", "maintenance": "disabled", "min_ts": 0,
                            "adaptive": adaptive, "compaction": compaction}
    log = MyLog.for_low_latency(**opts)
    assert_type(log, MyLog)
    log.close()
    log.reopen(busy_policy="silent", memtable_max_bytes=1 << 20)
    log.close()
    log.configure(mostly_ordered_default=False, adaptive=None)
    try:
        log.flush()
    except TimelogBusyError:
        pass
    log.close()
    assert_type(timelog.__version__, str)
