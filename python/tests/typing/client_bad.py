# pyright: reportUnnecessaryTypeIgnoreComment=true
"""Misuse that mypy --strict and pyright must both reject (F-120). Never run.

Each line carries a targeted ignore; mypy --strict (warn_unused_ignores) and pyright
(reportUnnecessaryTypeIgnoreComment, above) report an ignore that no error needs, so a
facade type that loosens fails test_facade.py::TestTyping
(test_f120_type_checkers_accept_client_ok_and_flag_every_line_of_client_bad).
Not caught by design: extend(timestamps, "ab") type-checks, a str being an
Iterable[object]; the runtime raises TypeError (F-133 item 9).
"""
from timelog import Timelog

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
