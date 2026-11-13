"""Private helpers for the Timelog facade. Do not import directly."""

from __future__ import annotations

import operator
from typing import TYPE_CHECKING, Literal, SupportsIndex, TypedDict, cast

from timelog._timelog import TimelogBusyError, TimelogError

if TYPE_CHECKING:
    from timelog import Timelog, TimelogIter

# The int64 bounds, as C's TL_TS_MIN / TL_TS_MAX; TL_TS_MAX bounds a query or a delete, no record has it (D5)
TL_TS_MIN = -(2**63)      # INT64_MIN
TL_TS_MAX = 2**63 - 1     # INT64_MAX


class AdaptiveConfig(TypedDict, total=False):
    """The ``adaptive`` dict of ``Timelog()``; see the Timelog docstring."""

    target_records: SupportsIndex
    min_window: SupportsIndex
    max_window: SupportsIndex
    hysteresis_pct: SupportsIndex
    window_quantum: SupportsIndex
    # hysteresis_pct and the five below do nothing since 1.5 and warn (F-213); timelog 2.0 removes them.
    alpha: float
    warmup_flushes: SupportsIndex
    stale_flushes: SupportsIndex
    failure_backoff_threshold: SupportsIndex
    failure_backoff_pct: SupportsIndex


class CompactionConfig(TypedDict, total=False):
    """The ``compaction`` dict of ``Timelog()``; see the Timelog docstring."""

    target_bytes: SupportsIndex
    max_inputs: SupportsIndex
    max_windows: SupportsIndex


class TimelogOptions(TypedDict, total=False):
    """Every keyword of ``Timelog()``, ``reopen()``, ``configure()`` and the presets.

    A type checker flags an unknown keyword or a wrong value type; see the
    Timelog docstring for what each option does.
    """

    time_unit: Literal["s", "ms", "us", "ns"]
    maintenance: Literal["disabled", "background"]
    busy_policy: Literal["raise", "silent", "flush"]
    min_ts: SupportsIndex | None
    mostly_ordered_default: bool
    memtable_max_bytes: SupportsIndex
    target_page_bytes: SupportsIndex
    sealed_max_runs: SupportsIndex
    drain_batch_limit: SupportsIndex
    ooo_budget_bytes: SupportsIndex
    sealed_wait_ms: SupportsIndex
    maintenance_wakeup_ms: SupportsIndex
    max_delta_segments: SupportsIndex
    window_size: SupportsIndex
    window_origin: SupportsIndex
    delete_debt_threshold: float
    adaptive: AdaptiveConfig | None
    compaction: CompactionConfig | None
    # Deprecated (F-124): each warns with DeprecationWarning; timelog 2.0 removes them.
    compaction_target_bytes: SupportsIndex
    max_compaction_inputs: SupportsIndex
    max_compaction_windows: SupportsIndex
    adaptive_target_records: SupportsIndex
    adaptive_min_window: SupportsIndex
    adaptive_max_window: SupportsIndex
    adaptive_hysteresis_pct: SupportsIndex
    adaptive_window_quantum: SupportsIndex
    adaptive_alpha: float
    adaptive_warmup_flushes: SupportsIndex
    adaptive_stale_flushes: SupportsIndex
    adaptive_failure_backoff_threshold: SupportsIndex
    adaptive_failure_backoff_pct: SupportsIndex


# Note: auto-timestamping now lives in C (tl_py_now_ts); the former Python
# _now_ts/_UNIT_DIVISORS helpers were removed when append folded into C.

# F-265: a write raises TimelogBusyError only for its own backpressure. Another write's, which code the write called let
# out, comes as TimelogError with this text, raised from it, as the C binding's tl_py_not_own does.
_NOT_OWN = ("another write's TimelogBusyError, raised in code this write called: "
            "this write stored nothing but the rows an extend() note names")


# extend()'s note, as the C stream writes it (py_timelog.c, TL_PY_EXTEND_NOTE_TAIL).
_EXTEND_NOTE_TAIL = " record(s) from this iterable were committed before this error; later records were not inserted"


def _is_extend_note(n: object) -> bool:
    """extend()'s note, matched whole: a caller's own note that only starts alike is the caller's (dur-e-5)."""
    if not isinstance(n, str) or not n.startswith("extend(): ") or not n.endswith(_EXTEND_NOTE_TAIL):
        return False
    count = n[len("extend(): "):len(n) - len(_EXTEND_NOTE_TAIL)]
    return count.isascii() and count.isdigit()


_SHARED = "the error of code this write called is shared and cannot be copied: it is this error's __cause__"


def _renote(e: BaseException, note: str | None = None) -> BaseException:
    """The error extend() raises for e, an error of code it called, as the C binding's tl_py_not_own makes it: without
    another extend()'s note (F-266), with the call's own note when given (F-269). e itself when no note comes or goes.
    Else a copy with the notes in a new list, which the caller raises from e: its except clause holds e, so a change
    to e could reach other code (F-270). A plain MemoryError's copy is a fresh one (F-264). When no copy of e's type
    can be made, TimelogError takes the notes, but a MemoryError goes as it is (D6)."""
    notes = getattr(e, "__notes__", None)
    if notes is not None and not isinstance(notes, list):
        return e
    keep = [n for n in notes or () if not _is_extend_note(n)]
    if note is None and len(keep) == len(notes or ()):
        return e
    try:
        import copy
        c = MemoryError() if type(e) is MemoryError else copy.copy(e)
    except Exception:  # noqa: BLE001 - any copy failure takes the fallback
        c = e
    if c is e or type(c) is not type(e):
        if type(e) is MemoryError:
            return e
        c = TimelogError(_SHARED)
    try:
        c.__notes__ = keep if note is None else [*keep, note]
    except Exception:  # noqa: BLE001 - notes that cannot be set: e goes as it is
        return e
    return c


def _coerce_ts(x: object) -> int:
    """Coerce x to an int64 timestamp via ``__index__``.

    Raises:
        TypeError: If x is bool or lacks ``__index__``.
        OverflowError: If value is outside signed int64 range.
    """
    if isinstance(x, bool):
        raise TypeError("timestamp must be int (bool not allowed)")
    try:
        ts = operator.index(cast(SupportsIndex, x))
    except TypeError:
        # The two mistakes every user makes once: teach, don't scold. The
        # tests and texts of the C tl_py_coerce_ts, so append() and extend()
        # give one hint (CP3-B-13). A datetime is told by its type's name,
        # as C does: importing datetime crashes CPython 3.12 and 3.13 in a
        # second isolated interpreter (F-251).
        if isinstance(x, float):
            raise TypeError(
                f"timestamps are integers in the log's time_unit, not float "
                f"({x!r}); use int(x), or a finer time_unit"
            ) from None
        if type(x).__module__ == "datetime" and type(x).__qualname__ in ("datetime", "date"):
            raise TypeError(
                "timestamps are integers in the log's time_unit; for a "
                "datetime use int(dt.timestamp() * 1000) with "
                "time_unit='ms' (UTC-aware recommended)"
            ) from None
        raise
    except TimelogBusyError as e:   # another write's, from x's __index__ (F-265)
        raise TimelogError(_NOT_OWN) from e
    if ts < TL_TS_MIN or ts > TL_TS_MAX:
        raise OverflowError(
            f"timestamp {ts} is outside int64 range [{TL_TS_MIN}, {TL_TS_MAX}]"
        )
    return ts


def _slice_to_iter(log: Timelog, s: slice) -> TimelogIter:
    """Convert a slice to a TimelogIter via the appropriate query method.

    Raises:
        TypeError: If s is not a slice.
        ValueError: If slice step is not None or 1.
    """
    if not isinstance(s, slice):
        raise TypeError(
            f"Timelog indices must be slices, not {type(s).__name__}; "
            "use .at(ts) or .point(ts) for single-timestamp queries"
        )

    # Reject non-int steps; bool/float are rejected even if == 1.
    if s.step is not None and (isinstance(s.step, bool) or not isinstance(s.step, int) or s.step != 1):
        raise ValueError(f"Timelog slice step must be None or 1, not {s.step!r}")

    start = s.start
    stop = s.stop

    if start is None and stop is None:
        return log.all()

    if start is None:
        return log.until(_coerce_ts(stop))

    if stop is None:
        return log.since(_coerce_ts(start))

    t1 = _coerce_ts(start)
    t2 = _coerce_ts(stop)
    if t1 > t2:
        # Sequence semantics: lst[10:1] == [], and the engine's own
        # convention says "empty range: t1 >= t2". Explicit range()/delete()
        # calls still raise on reversed bounds; the slice OPERATOR follows
        # Python container instincts (e.g. a wall clock stepping backwards
        # in a now-window loop should not blow up a monitoring endpoint).
        return log.range(t1, t1)
    return log.range(t1, t2)
