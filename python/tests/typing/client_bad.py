# mypy: warn-unused-ignores
# pyright: reportUnnecessaryTypeIgnoreComment=error
"""Calls the runtime rejects. Each line's ignore must stay necessary: a stub that accepts the call again leaves the
ignore unused, which mypy and pyright report (python/tests/test_stub.py)."""

from __future__ import annotations

from timelog import PageSpan, Timelog


def keyword_timestamps(log: Timelog) -> None:
    log.range(t1=1, t2=2)  # type: ignore[call-arg]  # F-012: positional-only, TypeError at runtime


def objects_view_closed(span: PageSpan) -> None:
    _ = span.objects().closed  # type: ignore[attr-defined]  # F-012: AttributeError at runtime
