"""Valid client code: it runs, and mypy --strict and pyright report no error in it (F-119, F-120, F-126).

The snippets of README.md and docs/getting-started.md; the context-manager forms, which keep the facade type, or a
subclass's own type, through the C base class's __enter__ (F-119, python/tests/test_stub.py); assert_type on each
facade type, so a type that loosens to Any fails here as well (F-120, test_facade.py::TestTyping).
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


class MyLog(Timelog):
    pass


def readme_streaming() -> None:
    log = Timelog.for_streaming(time_unit="ms")
    log.append({"event": "boot"})
    log[1_700_000_000_000] = {"event": "tick"}
    rows = list(log[1_700_000_000_000:1_700_000_000_001])
    print(rows)
    log.close()


def readme_correctness() -> None:
    log = Timelog(time_unit="ms")
    log[10] = "A"
    del log[5:15]
    log[10] = "B"
    print(log[10])
    print(list(log[0:20]))
    log.close()


def getting_started() -> None:
    log = Timelog.for_streaming(time_unit="ms")
    log.append({"event": "start"})
    log[1700000000000] = {"event": "a"}
    log.extend([
        (1700000000100, {"event": "b"}),
        (1700000000200, {"event": "c"}),
    ])
    rows = list(log[1700000000000:1700000000300])
    at_t = log.at(1700000000100)
    print(rows, at_t)
    log.cutoff(1700000000050)
    log.flush()
    log.close()


def getting_started_bulk() -> None:
    log = Timelog.for_bulk_ingest(time_unit="ms")
    timestamps = array("q", [100, 101, 102])
    objects = [{"event": "a"}, {"event": "b"}, {"event": "c"}]
    log.bulk_append(timestamps, objects)
    log.flush()
    print(list(log[100:103]))
    log.close()


def getting_started_views() -> None:
    log = Timelog()
    for ts in range(1_000):
        log.append(ts, {"value": ts})
    log.flush()
    for span in log.views():
        ts_view = span.timestamps
        first = span.start_ts
        count = len(span)
        print(first, count)
        ts_view.release()
        span.close()
    log.close()


def with_block(ts: list[int], objs: list[object], x: object) -> dict[int, object]:
    with Timelog() as log:
        assert_type(log, Timelog)
        log.extend(ts, objs)
        log[5] = x
        return log.to_dict()


def subclass_with_block() -> None:
    with MyLog() as log:
        assert_type(log, MyLog)
        log.cutoff(5)
    with MyLog.for_streaming() as streaming:
        streaming.cutoff(5)


def reader_with_blocks() -> list[tuple[int, object]]:
    with Timelog() as log:
        log.append(1, "a")
        log.append("b", ts=2)
        log.flush()
        with log.range(0, 10) as it:
            rows = [(ts, obj) for ts, obj in it]
        with log.page_spans(0, None) as spans:
            for span in spans:
                with span, memoryview(span) as mv:  # a span is a buffer of its int64 timestamps
                    print(mv.tolist(), span.copy_timestamps(), span.objects()[0])
        return rows


def append_forms() -> list[tuple[int, object]]:
    """Every call form of append() the runtime takes, the legacy keywords and ts=None included (F-363)."""
    with Timelog(time_unit="ms") as log:
        log.append(obj_or_ts="a", ts=1)
        log.append(2, obj_or_none="b")
        log.append(obj_or_ts=3, obj_or_none="c")
        log.append(4, "d", ts=None)
        log.append("e", ts=5)
        log.append(obj_or_ts="f")  # stamped from the clock, as are the next two
        log.append("g", ts=None)
        log.append(obj_or_ts="h", ts=None)
        return [(ts, obj) for ts, obj in log.range(0, 10)]


def readme_types() -> None:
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


def getting_started_types() -> None:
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


if __name__ == "__main__":
    readme_streaming()
    readme_correctness()
    getting_started()
    getting_started_bulk()
    getting_started_views()
    assert with_block([1, 2], ["a", "b"], "x") == {1: "a", 2: "b", 5: "x"}
    subclass_with_block()
    assert reader_with_blocks() == [(1, "a"), (2, "b")]
    assert append_forms() == [(1, "a"), (2, "b"), (3, "c"), (4, "d"), (5, "e")]
