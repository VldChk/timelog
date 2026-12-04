# mypy: warn-unused-ignores
# pyright: reportUnnecessaryTypeIgnoreComment=error
"""Calls the runtime rejects, and misuse the facade's types reject. Never run.

Each line's ignore must stay necessary: a stub or a facade type that accepts the call again leaves the ignore unused,
which mypy and pyright report (python/tests/test_stub.py for F-012, test_facade.py::TestTyping for F-120).
Not caught by design: extend(timestamps, "ab") type-checks, a str being an Iterable[object]; the runtime raises
TypeError (F-133 item 9).
"""

from __future__ import annotations

from timelog import PageSpan, Timelog


def keyword_timestamps(log: Timelog) -> None:
    log.range(t1=1, t2=2)  # type: ignore[call-arg]  # F-012: positional-only, TypeError at runtime


def objects_view_closed(span: PageSpan) -> None:
    _ = span.objects().closed  # type: ignore[attr-defined]  # F-012: AttributeError at runtime


def append_forms(log: Timelog) -> None:
    log.append(1, "a", "b")  # type: ignore[call-overload]  # F-012: TypeError at runtime
    log.append(obj_or_ts="a")  # type: ignore[call-overload]  # F-012: legacy keyword, runs; the stub leaves it out


# F-120: the facade's types
log = Timelog(time_unit=5)  # type: ignore[arg-type]
Timelog(bogus=True)  # type: ignore[call-arg]
Timelog.for_streaming(maintenance="sometimes")  # type: ignore[arg-type]
log.reopen(memtable_max_bytes="1MB")  # type: ignore[arg-type]
log.extend([("1", "a")])  # type: ignore[list-item]
log.extend([1.5], ["a"])  # type: ignore[list-item]
log.at(1.5)  # type: ignore[arg-type]
log.cutoff("5")  # type: ignore[arg-type]
log.delete(1, 2.5)  # type: ignore[arg-type]
del log["5"]  # type: ignore[arg-type]
log.to_dict("a")  # type: ignore[arg-type]
for ts, obj in log[5]:  # type: ignore[misc]
    pass
floor: int = log.min_ts_floor  # type: ignore[assignment]
