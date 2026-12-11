"""Private helpers for the Timelog facade. Do not import directly."""

from __future__ import annotations

import operator
from typing import TYPE_CHECKING, Literal, SupportsIndex, TypedDict, cast

from timelog._timelog import Timelog as _CTimelog
from timelog._timelog import TimelogError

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

# F-265: a write raises TimelogBusyError only for its own backpressure. Another write's, which code the call ran let
# out, comes as TimelogError with this text, raised from it, as the C binding's tl_py_not_own does. The test is the C
# one, Timelog._foreign (F-282), and a read takes it too.
_NOT_OWN = ("another write's TimelogBusyError, or an exception group that holds one or another extend()'s note "
            "or is too deep or too large to search, raised in code this call ran: "
            "this call stored nothing but the rows an extend() note names")


def _coerce_ts(x: object, log: _CTimelog | None = None) -> int:
    """Coerce x to an int64 timestamp via ``__index__``.

    A delete passes its log: an error of x then goes through the notes core,
    Timelog._renote, as the C deletes' errors do (F-283).

    Raises:
        TypeError: If x is bool or lacks ``__index__``.
        OverflowError: If value is outside signed int64 range.
    """
    try:   # every line that runs code of x's, its __index__, __repr__ or type's, runs in here (F-282)
        if type(x) is bool:
            raise TypeError("timestamp must be int (bool not allowed)")
        try:
            ts = operator.index(cast(SupportsIndex, x))
        except TypeError as e:
            # The two mistakes every user makes once: teach, don't scold. The
            # tests and texts of the C tl_py_coerce_ts, so append() and extend()
            # give one hint (CP3-B-13). A datetime is told by its type's name,
            # as C does: importing datetime crashes CPython 3.12 and 3.13 in a
            # second isolated interpreter (F-251). A TypeError of another type,
            # such as a group, goes to the busy test below.
            if type(e) is not TypeError:
                raise
            if issubclass(type(x), float):
                raise TypeError(
                    f"timestamps are integers in the log's time_unit, not float "
                    f"({x!r}); use int(x), or a finer time_unit"
                ) from None
            if type(x).__module__ == "datetime" and type(x).__qualname__ == "datetime":
                raise TypeError(
                    "timestamps are integers in the log's time_unit; for a "
                    "datetime use int(dt.timestamp() * 1000) with "
                    "time_unit='ms' (UTC-aware recommended)"
                ) from None
            if type(x).__module__ == "datetime" and type(x).__qualname__ == "date":
                # F-377: a date has no timestamp(); this expression runs as copied after `import datetime`
                raise TypeError(
                    "timestamps are integers in the log's time_unit; for a "
                    "date use int(datetime.datetime.combine(d, datetime.time(), "
                    "datetime.timezone.utc).timestamp() * 1000) with "
                    "time_unit='ms' (midnight UTC)"
                ) from None
            raise
    except BaseException as e:   # another write's busy error, from x's __index__ (F-265)
        if log is not None:   # it runs the busy test first, and drops another extend()'s note too (F-283)
            _CTimelog._renote(log, e, None)
        elif _CTimelog._foreign(e):
            raise TimelogError(_NOT_OWN) from e
        raise
    if ts < TL_TS_MIN or ts > TL_TS_MAX:
        # F-327: an int beyond a float is not printed, as in C: past sys.get_int_max_str_digits() digits str() raises
        # ValueError, and with that limit off it imports _pylong. One within a float has 309 digits.
        try:
            float(ts)
        except OverflowError:
            raise OverflowError(f"timestamp is outside int64 range [{TL_TS_MIN}, {TL_TS_MAX}]") from None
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
