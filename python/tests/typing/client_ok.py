"""Valid client code: it runs, and mypy and pyright report no error in it (python/tests/test_stub.py).

The snippets of README.md and docs/getting-started.md, and the context-manager forms, which keep the facade
type, or a subclass's own type, through the C base class's __enter__ (F-119).
"""

from __future__ import annotations

from array import array
from typing import assert_type

from timelog import Timelog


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


if __name__ == "__main__":
    readme_streaming()
    readme_correctness()
    getting_started()
    getting_started_bulk()
    getting_started_views()
    assert with_block([1, 2], ["a", "b"], "x") == {1: "a", 2: "b", 5: "x"}
    subclass_with_block()
    assert reader_with_blocks() == [(1, "a"), (2, "b")]
