"""Timelog: in-memory time-indexed storage engine for Python.

Stores (timestamp, object) records with fast range queries, snapshot
isolation, and automatic background compaction. See the ``Timelog`` class
for full API documentation.

Example::

    >>> from timelog import Timelog
    >>> log = Timelog()
    >>> log.append("hello")           # auto-timestamp
    >>> log[1000] = "explicit ts"     # dict-style insert
    >>> for ts, obj in log[1000:]:
    ...     print(ts, obj)
    >>> log.close()
"""

from __future__ import annotations

import linecache  # noqa: F401 - CPython's display of a write's warning imports these two (F-292)
import os
import tokenize  # noqa: F401
import warnings  # here, not in a write: an import near the stack's end can hang the process at its exit (F-289)
from collections.abc import Generator, Iterable, Iterator, Mapping
from itertools import chain as _chain
from itertools import islice as _islice
from itertools import repeat as _repeat
from operator import index as _index
from operator import itemgetter as _itemgetter
from types import GeneratorType as _GeneratorType
from typing import TYPE_CHECKING, Any, NoReturn, Self, SupportsIndex, Unpack, overload

if TYPE_CHECKING:
    import numpy as np
    from numpy.typing import DTypeLike, NDArray

# Export consumption chunk: ~5ms of np.fromiter/dict.update work per chunk so
# a large export cannot monopolize the GIL for its whole duration (a monolithic
# fromiter/dict(it) is one uninterruptible C call; measured on 1.4.0: 71-72ms
# stall at 1M rows, at identical throughput). Chunked, to_numpy's gap stays
# ~5-7ms on 1.4.0; to_dict additionally pays one table-sized dict rehash inside
# update() that grows with the result (18ms @1M, 41ms @4M rows on 1.4.0) —
# unfixable in pure Python (dicts cannot be presized), still 3-5x better than
# monolithic.
_EXPORT_CHUNK = 65536

try:
    from timelog._timelog import (
        PageSpan,
        PageSpanIter,
        PageSpanObjectsView,
        TimelogBusyError,
        TimelogError,
        TimelogIter,
        __version__,  # the version the extension was built from (F-014)
    )
    from timelog._timelog import Timelog as _CTimelog
except ImportError as e:
    raise ImportError(
        "timelog extension module not found. "
        "Ensure the package is properly installed."
    ) from e

from timelog._api import (
    TL_TS_MAX,
    TL_TS_MIN,
    AdaptiveConfig,
    CompactionConfig,
    TimelogOptions,
    _coerce_ts,
    _slice_to_iter,
)

Record = tuple[int, object]
RecordIter = Iterator[Record]
RecordBatch = list[Record]

# F-124: each deprecated flat keyword with its group dict and key; timelog 2.0 removes them.
_FLAT = {"compaction_target_bytes": ("compaction", "target_bytes"),
         "max_compaction_inputs": ("compaction", "max_inputs"),
         "max_compaction_windows": ("compaction", "max_windows"),
         **{"adaptive_" + k: ("adaptive", k) for k in (
             "target_records", "min_window", "max_window", "hysteresis_pct", "window_quantum", "alpha",
             "warmup_flushes", "stale_flushes", "failure_backoff_threshold", "failure_backoff_pct")}}
# F-213: the adaptive keys that do nothing since 1.5 (still parsed and validated); timelog 2.0 removes them.
_DEAD = ("alpha", "warmup_flushes", "stale_flushes", "hysteresis_pct", "failure_backoff_threshold",
         "failure_backoff_pct")


def _fold_deprecated(options: Mapping[str, Any], stored: Mapping[str, Any] | None = None) -> Mapping[str, Any]:
    """options with each deprecated flat keyword moved into its group dict (F-124).

    The group is the dict passed in options, else reopen()'s stored one (a flat
    key changes one entry of it), else a new dict. One DeprecationWarning per
    call, at the caller's line (through presets and reopen() too), that also
    names each key of _DEAD passed in adaptive= (F-213). The C keywords stay
    for direct _timelog users until 2.0.
    """
    flat = [name for name in options if name in _FLAT]
    group = options.get("adaptive")
    # Look the six up, never iterate the caller's dict: another thread may be changing it (F-004).
    dead = [key for key in _DEAD if key in group] if isinstance(group, dict) else []
    if not flat and not dead:
        return options
    warnings.warn("Timelog(): deprecated keyword(s): " + ", ".join(
        [f"{name} -> {_FLAT[name][0]}={{'{_FLAT[name][1]}': ...}}"
         + (", which does nothing since 1.5" if _FLAT[name][1] in _DEAD else "") for name in flat]
        + [f"adaptive['{key}'] does nothing since 1.5" for key in dead])
        + "; timelog 2.0 removes them", DeprecationWarning,
        skip_file_prefixes=(os.path.dirname(__file__) + os.sep,))
    # The keys, never the items view: CPython can crash in that view's iterator when an allocation fails (F-314).
    out = {k: options[k] for k in options if k not in _FLAT}
    for name in flat:
        group, key = _FLAT[name]
        d = out[group] if group in out else (stored or {}).get(group)
        if d is None:
            d = {}
        elif not isinstance(d, dict):
            raise TypeError(f"{group} must be a dict or None")
        if key in (options.get(group) or {}):
            raise ValueError(f"Cannot specify both {name} and {group}={{'{key}': ...}}")
        out[group] = {**d, key: options[name]}
    return out


class _ReadOnce:
    """An option whose conversion runs the caller's code, its __index__ or __float__ (F-302).

    The native open reads the value through this object, in its own order and with its own errors, and what it read
    replaces the value in the options that reopen() starts from: that call then runs none of the caller's code.
    """

    __slots__ = ("_key", "_saved", "_value")

    def __init__(self, saved: dict[Any, Any], key: object, value: Any) -> None:
        self._saved, self._key, self._value = saved, key, value

    def __index__(self) -> int:
        self._saved[self._key] = n = _index(self._value)   # a TypeError here is the open's own, word for word
        return n

    def __float__(self) -> float:   # a float subclass by its value, as PyFloat_AsDouble reads it, never by its __float__
        self._saved[self._key] = x = (float.__float__ if issubclass(type(self._value), float) else float)(self._value)
        return x


def _read_once(saved: dict[Any, Any], key: object) -> object:
    """saved[key] as the native open gets it: itself, or in a _ReadOnce when converting it can run the caller's code.

    An exact int, float, str or bool, None and a dict run none. Neither does a type with no __index__ and no
    __float__: the open refuses it by its own name, and float() would parse a str or bytes that the open refuses.
    """
    value = saved[key]
    kind = type(value)
    if (value is None or kind in (int, float, str, bool) or isinstance(value, dict)
            or not (hasattr(kind, "__index__") or hasattr(kind, "__float__"))):
        return value
    return _ReadOnce(saved, key, value)


# The str options: the native open names the type of any other value in its TypeError, so they go as they are.
_TEXT = ("time_unit", "maintenance", "busy_policy")

# F-298: the log was reopened with another min_ts floor than the one extend() read for the call, before it stored.
_REOPENED = ("extend(): the log was reopened with another min_ts than the one this call checks its input against, "
             "which breaks the rule that close(), reopen() and configure() are serialized against every other use of "
             "the log; nothing was stored")
# F-298: the same, found at a row: the rows of chunks the C stream committed before it went with the closed log.
_REOPENED_AT_ROW = _REOPENED.removesuffix("nothing was stored") + "the reopened log holds none of this call's records"

# F-007: a sized input whose len() is not the count of the rows its check read.
_LENGTH = ("extend(): the input's len() is {} but it yields {} row(s); a sized input's len() must match what it "
           "yields; nothing was stored")


def _floor_kept(log: Any, floor: int | None) -> Iterator[tuple[int, object]]:
    """The first row the C stream reads of a checked input, after it read its own floor, compares the floor the check
    used: a reopen() with another min_ts during the check, by the objects' __iter__ when the zip is made, or by another
    thread before the stream starts stores nothing when this compare sees it; the C stream's compares follow (F-298)."""
    if _CTimelog._min_ts_floor(log) != floor:
        raise TimelogError(_REOPENED)
    yield from ()


def _close_input(log: Any, stream: Iterable[tuple[int, object]], e: BaseException, stake: bytearray) -> None:
    """extend()'s except clause, but its raise, after the C stream raised e: the close of its input, which raises in e's
    place what takes it, then the last check of the lifecycle rule. The close runs code, as the skip warning's hook, and
    so can code before it, as a monitoring callback or a signal handler: a close and reopen of the log there makes e's
    note, "All records were committed" or "Timelog is closed" false, and e gives way to the rule's TimelogError, raised
    from it, or a stop comes with no note (F-423, F-424, F-425). An error of that code takes the note e took, unless the
    log was reopened since: none when e took none, as after a reopen since the first commit (F-269, F-423). A stop that
    the C stream held alone loses its note in place and comes itself when the close does not raise (F-425). stake is
    where the C stream left e's open, the counts of the rows stored and of e's note, and e's address when it held e
    alone. A function of its own (F-395): CPython 3.13 allocates the int it pushes for a handler at a raise or call past
    code unit 256, and when that fails it keeps the frames of the error's traceback; in the clause these lines put its
    raises past 256. The clause keeps this call and its raise only."""
    try:
        if type(stream) is _GeneratorType:   # count and warn the skips now; a return ran the input to its end
            stream.close()
    except BaseException as c:   # in e's place, such as the skip warning as an error: e's note (F-269)
        _CTimelog._renote(log, c, stake)
        raise
    _CTimelog._settle(log, e, stake)   # raises what takes e's place, if anything


class Timelog(_CTimelog):
    """Time-indexed multimap for (timestamp, object) records.

    Supports slicing (``log[t1:t2]``), dict-style access (``log[ts] = obj``),
    auto-timestamped append, time-based eviction, out-of-order ingestion,
    snapshot-isolated reads, and zero-copy bulk access via ``views()``.

    Thread Safety:
        Writes and maintenance calls of one instance may come from several
        threads. Each engine call takes its turn. An ``extend()`` is many
        calls: another thread's write or delete can land between its chunks
        of 1,024 rows. Lifecycle calls (``close()``, ``reopen()``, and
        ``configure()``) must be externally serialized against all other
        users of the same instance. Iterators are
        snapshot-based and safe for concurrent reads from independent threads.

        Supported builds:
            * Regular CPython 3.12-3.15 (single interpreter).
            * Isolated subinterpreters with per-interpreter GIL (3.12+).
            * Free-threaded CPython 3.14t (Py_GIL_DISABLED=1).

    Warning:
        ``close()`` discards all records; Timelog is in-memory and nothing
        survives close. ``flush()`` materializes pending writes for zero-copy
        ``views()`` while the log is open. Call ``close()`` for deterministic
        cleanup; release active iterators, PageSpans, object views, and
        memoryview exports before closing because they hold snapshot pins.
        If explicit ``close()`` is omitted, collection auto-closes the log
        as a best-effort cleanup path.

    Reopening:
        ``reopen(**changes)`` (alias ``configure``) reopens a closed log, empty,
        with its previous options updated by ``changes``: the values the open
        read, so an option given as an object with ``__index__`` or
        ``__float__`` is not asked again. ``adaptive`` and
        ``compaction`` are replaced as a whole: pass the full dict. For the
        default configuration, create a new ``Timelog()``.

    Example::

        >>> log = Timelog(time_unit="ms")
        >>> log.append({"event": "start"})
        >>> log[2000] = {"event": "end"}
        >>> for ts, obj in log[1000:]:
        ...     print(ts, obj)
        >>> log.close()

    Args (Essential):
        time_unit: Timestamp resolution. One of "s", "ms", "us", "ns".
            Default: "ms" (milliseconds). It sets the clock of
            append(obj), the labels, and the window before the first
            compaction (delete debt included); the window after that comes
            from the data, in ticks of any unit. Without it, a timestamp
            above 9999-12-31 in ms, which looks like us or ns since 1970,
            warns once per log (UserWarning); the record is stored.
            TL_TS_MAX - 1, the far future sentinel, is exempt.
        maintenance: Background maintenance mode. "disabled" for manual
            control, "background" for automatic. Default: "background".
        min_ts: If provided, sets a persistent lower-bound guard that
            rejects inserts below this timestamp (raises ValueError),
            but for an append(), log[ts] = obj or bulk_append() during
            which the log was closed and reopened (docs/python-api.md,
            Threads).
        mostly_ordered_default: Default value for extend(mostly_ordered=...).
            If None is passed to extend(), this value is used. A hint;
            currently ignored by the engine.

    Args (Tuning):
        busy_policy: How to handle write backpressure (TL_EBUSY) for
            append/delete operations. Default: "raise".
            "raise": Raise TimelogBusyError (record still inserted).
            "silent": Silently continue (record inserted).
            "flush": Auto-flush then continue (record inserted).
            Note: since 1.5 flush() and maint_step() no longer raise
            TimelogBusyError for a publish conflict; busy_policy
            covers writes only.
            Under "raise", with maintenance="disabled" (no worker drains the
            queue) or for_low_latency() (no wait), a plain append loop can
            raise although every record is stored: catch TimelogBusyError without
            retrying, or choose "flush" or "silent".
        memtable_max_bytes: Maximum bytes before memtable seals (0 = engine
            default; else at least 256).
        target_page_bytes: Target size for storage pages (0 = engine default;
            else at least 256).
        sealed_max_runs: Max sealed memruns before backpressure (0 = engine
            default; at most 65,536).
        ooo_budget_bytes: OOO budget before early seal (0 = engine default;
            else at least 256).
        sealed_wait_ms: Backpressure wait timeout while the background
            worker runs (0 = immediate TL_EBUSY; manual mode or after
            stop_maintenance(): always immediate).
        drain_batch_limit: Objects to drain per operation (0 = unlimited).

    Args (Advanced):
        maintenance_wakeup_ms: Worker wake interval (0 = engine default).
        max_delta_segments: L0 segment bound (0 = engine default, 8). The
            tiering<->leveling dial: when L0 reaches this many segments,
            compaction collapses them into L1. Lower = eager leveling (faster
            reads, more compaction CPU/write-amp); higher = lazy tiering
            (cheaper writes, higher read fan-in). Raising it above the L0 count
            your workload accumulates stops the automatic L0-count trigger
            only: 4,096 flushed tombstone intervals, delete_debt_threshold and
            compact() still compact -- a delete-free workload that never calls
            compact() then keeps up to that many L0 segments unmerged, and every
            read pays for each. See docs/configuration.md for the measured
            trade-off curve and guidance.
        window_size: L1 window size (0 = sized from the data, about
            65,536 records per window in ticks of any unit; see
            docs/configuration.md, "The default window"). A positive value
            is a fixed window with adaptive target_records 0;
            window_size=3_600_000 on ms data keeps 1.4.0's hour.
        window_origin: Window origin (default 0).
        delete_debt_threshold: Ratio [0.0, 1.0] to trigger delete-debt
            compaction. 0.0 = disabled (no delete-debt compaction).
        compaction: Dict of compaction settings. Keys:
            "target_bytes" (int): Output size cap (0 = unlimited).
            "max_inputs" (int): Max inputs per compaction (0 = unlimited).
            "max_windows" (int): Max windows per compaction (0 = unlimited).
            Example: ``compaction={"target_bytes": 1048576, "max_inputs": 4}``
        adaptive: Dict of adaptive segmentation settings, or None (the
            default picker). Compaction sizes L1 windows from the stored
            timestamps, in ticks of any unit, unless window_size is set and
            target_records is 0. Keys:
            "target_records" (int): Records per window, from the median
                time that many records take to arrive (0 = 65,536). With an
                explicit window_size a nonzero target still picks. The window
                of new data may change until the first compaction at or past
                the warm-up's end (16 x target_records stored records, at most
                max(2**20, target_records)) whose estimate finds a window;
                older data keeps its own.
            "min_window" (int): Minimum window size.
            "max_window" (int): Maximum window size.
            "window_quantum" (int): Snap window to multiples (0 = none);
                a min_window or max_window that is not one still clamps it.
            "hysteresis_pct", "alpha", "warmup_flushes", "stale_flushes",
            "failure_backoff_threshold", "failure_backoff_pct": deprecated,
                they do nothing since 1.5: validated, then ignored. Each
                warns with DeprecationWarning; timelog 2.0 removes them.
            Example: ``adaptive={"target_records": 10000, "max_window": 3_600_000}``

    Args (Deprecated -- each call warns with DeprecationWarning and timelog 2.0
    removes them; use the ``adaptive`` and ``compaction`` dicts instead):
        compaction_target_bytes: Use ``compaction={"target_bytes": ...}``.
        max_compaction_inputs: Use ``compaction={"max_inputs": ...}``.
        max_compaction_windows: Use ``compaction={"max_windows": ...}``.
        adaptive_target_records: Use ``adaptive={"target_records": ...}``.
        adaptive_min_window: Use ``adaptive={"min_window": ...}``.
        adaptive_max_window: Use ``adaptive={"max_window": ...}``.
        adaptive_window_quantum: Use ``adaptive={"window_quantum": ...}``.
        adaptive_hysteresis_pct, adaptive_alpha, adaptive_warmup_flushes,
        adaptive_stale_flushes, adaptive_failure_backoff_threshold,
        adaptive_failure_backoff_pct: do nothing since 1.5, as their
            ``adaptive`` keys do; drop them.

    Zero semantics:
        For most numeric parameters, 0 means "use engine default".
        Exceptions:
        - ``delete_debt_threshold``: 0.0 means disabled.
        - ``window_size``: 0 means a window sized from the data.
        - ``sealed_wait_ms``: 0 means an immediate busy, no wait.
        - ``drain_batch_limit``: 0 means unlimited.
        - ``adaptive["target_records"]``: 0 means 65,536, not disabled.
        - ``adaptive``: None or omitted means the default picker, not
          disabled. Set ``window_size`` for a fixed window.

    Raises:
        ValueError: Invalid configuration parameter or unknown dict key.
        TypeError: ``adaptive`` or ``compaction`` is not a dict.
        MemoryError: Allocation failure during open.

    See Also:
        TimelogIter: Iterator for query results.
        PageSpan: Zero-copy timestamp view.
    """

    __slots__ = ("_extend_skipped", "_mostly_ordered_default", "_options")

    def __init__(self, **kwargs: Unpack[TimelogOptions]) -> None:
        self._open(_fold_deprecated(kwargs))

    def _open(self, folded: Mapping[str, Any]) -> None:
        """__init__ after the fold; reopen() calls it too, so a call warns once (F-213)."""
        options = dict(folded)
        mostly_ordered_default = options.pop("mostly_ordered_default", True)
        if not isinstance(mostly_ordered_default, bool):
            raise TypeError("mostly_ordered_default must be bool")
        min_ts = options.pop("min_ts", None)
        try:
            min_ts_val = None if min_ts is None else _coerce_ts(min_ts)
        except (TypeError, ValueError, OverflowError) as e:   # named as the native options' errors are (F-339)
            if type(e) not in (TypeError, ValueError, OverflowError):
                raise
            raise type(e)(f"Timelog() min_ts: {e}") from None
        # saved is what reopen() starts from (F-121): the options of this open, each group dict copied, so a caller
        # reusing its dict does not change them. It is whole before the native open, so a call that raises before
        # that open returns has opened nothing and saved nothing (F-300). Only stores follow the open. An
        # exception among them, such as a signal handler's, leaves the log open on the new engine, the stores before it
        # done and the old options saved: this call cannot tell its engine from one that another call's close() and
        # reopen() put there meanwhile, and closing that one would lose that call's rows. The open reads native,
        # the same values, those that run the caller's code through a _ReadOnce, which puts what the open read into
        # saved (F-302). By key, never the items view: F-314.
        saved: dict[str, Any] = {}
        native: dict[str, Any] = {}
        for name in options:   # noqa: PLC0206 - by key: the items view is what F-314 forbids
            value = options[name]
            if isinstance(value, dict):
                value = saved[name] = dict(value)
                native[name] = {key: _read_once(value, key) for key in value}
            else:
                saved[name] = value
                native[name] = value if name in _TEXT else _read_once(saved, name)
        saved.update(min_ts=min_ts_val, mostly_ordered_default=mostly_ordered_default)
        native["_min_ts_floor"] = min_ts_val   # published with the engine: no write finds it without its floor (F-298)
        super().__init__(**native)
        self._mostly_ordered_default = mostly_ordered_default
        self._extend_skipped = 0
        self._options = saved

    def reopen(self, **changes: Unpack[TimelogOptions]) -> None:
        """Reopen a closed Timelog, empty, with its previous options updated by changes.

        An option not passed keeps the value the open read, min_ts and
        mostly_ordered_default included (min_ts=None clears the floor): none of
        its code, an __index__ or __float__, runs again. adaptive and compaction are
        replaced as a whole: pass the full dict (a deprecated flat keyword, such
        as adaptive_target_records, changes only its key). For the default
        configuration, create a new Timelog(). A call that raises opens
        nothing and keeps the options the log had. One case is left: a
        signal handler's exception, such as the KeyboardInterrupt of a
        Ctrl-C, that Python raises after the open leaves the log open on
        the new engine with old, new or mixed options; close() it and reopen.
        Two opens that overlap, which breaks the lifecycle rule, can leave
        the options of either call: pass them all to the next reopen().
        """
        if not self.closed:
            raise TimelogError("Timelog must be closed to reopen")
        if not hasattr(self, "_options"):   # never opened: Timelog.__new__ only (F-101)
            raise TimelogError("Timelog is closed")
        self._open({**self._options, **_fold_deprecated(changes, self._options)})

    def configure(self, **changes: Unpack[TimelogOptions]) -> None:
        """Alias for reopen(); requires a closed log."""
        self.reopen(**changes)

    @classmethod
    def for_streaming(cls, **overrides: Unpack[TimelogOptions]) -> Self:
        """Create a Timelog for streaming writes (background maintenance, default sizing)."""
        defaults: TimelogOptions = {
            "maintenance": "background",
            "busy_policy": "flush",
        }
        defaults.update(overrides)
        return cls(**defaults)

    @classmethod
    def for_bulk_ingest(cls, **overrides: Unpack[TimelogOptions]) -> Self:
        """Create a Timelog for bulk ingestion (no background maintenance, large memtable).

        After loading, call ``flush()``, then ``compact()``, then ``maint_step()`` until it returns False.
        This preset runs no maintenance: ``flush()`` leaves one L0 segment per memtable, and a read searches
        each one it overlaps.
        """
        defaults: TimelogOptions = {
            "maintenance": "disabled",
            "busy_policy": "flush",
            "memtable_max_bytes": 16 * 1024 * 1024,  # 16 MiB
        }
        defaults.update(overrides)
        return cls(**defaults)

    @classmethod
    def for_low_latency(cls, **overrides: Unpack[TimelogOptions]) -> Self:
        """Create a Timelog for low-latency reads (small memtable, immediate backpressure).

        Every write must handle TimelogBusyError (the record is stored; never retry).
        """
        defaults: TimelogOptions = {
            "maintenance": "background",
            "busy_policy": "raise",
            "memtable_max_bytes": 256 * 1024,  # 256 KiB
            "sealed_wait_ms": 0,
        }
        defaults.update(overrides)
        return cls(**defaults)

    # ------------------------------------------------------------------
    # Internal helpers
    # ------------------------------------------------------------------

    # Not a subclass extension point: extend() calls Timelog._valid_pairs
    # explicitly. The C-owned min_ts floor is checked by append() and
    # bulk_append() in C and by extend() here, before a row is stored; the
    # raw _timelog extend() checks it again as it parses each row.

    def _valid_pairs(self, rows: Iterable[Any], insert_on_error: bool | None,
                     done: list[int], floor: int | None) -> Generator[tuple[int, object]]:
        """Yield the validated (ts, obj) pairs of rows, for extend().

        A row is checked as append() checks its arguments (F-019): a non-pair
        or a timestamp below the min_ts floor raises ValueError, and an invalid
        timestamp raises: whatever _coerce_ts rejects its TypeError or
        OverflowError, TL_TS_MAX, which no record may have (D5), ValueError,
        unless the deprecated insert_on_error=True skips it.
        Skips are counted and warned once in the finally, so a call that
        aborts later still reports them (F-128).

        floor is the one _stream read for the call: a reopen() with another
        one before the check starts raises here (F-298). For an input checked
        as the C stream reads it, that is the stream's first read, after it
        read its own floor. An exact int in range passes the caller's own
        tuple through (F-107).

        done gets the count of skipped rows when the loop ends: CPython 3.12
        can drop the generator's error under memory exhaustion, and list()
        then ends early with no error (F-297).
        """
        if _CTimelog._min_ts_floor(self) != floor:
            raise TimelogError(_REOPENED)
        lo = TL_TS_MIN if floor is None else floor
        skipped = 0
        try:
            for row in rows:
                try:
                    ts, obj = row
                except (TypeError, ValueError) as exc:
                    raise ValueError("extend() expects (ts, obj) pairs") from exc
                if type(ts) is not int or not lo <= ts < TL_TS_MAX:
                    try:
                        ts = _coerce_ts(ts)
                    except (TypeError, OverflowError):
                        if not insert_on_error:
                            raise
                        skipped += 1
                        continue
                    if ts == TL_TS_MAX:   # append()'s error (D5), before a chunk is stored
                        if not insert_on_error:
                            raise ValueError(f"timestamp {ts} is TL_TS_MAX, which no record may have: no delete "
                                             f"could reach it; the largest record timestamp is {TL_TS_MAX - 1}")
                        skipped += 1
                        continue
                    if ts < lo:
                        if _CTimelog._min_ts_floor(self) != floor:   # a reopen lowered it during the check
                            raise TimelogError(_REOPENED_AT_ROW)
                        raise ValueError(
                            f"timestamp {ts} is below min_ts boundary ({floor})"
                        )
                    row = (ts, obj)
                elif type(row) is not tuple:
                    row = (ts, obj)
                yield row
            done.append(skipped)
        finally:
            if skipped:
                self._extend_skipped += skipped
                # The caller's line, through any facade frame.
                warnings.warn(f"extend() skipped {skipped} record(s) with invalid timestamps "
                              "(insert_on_error=True)", RuntimeWarning,
                              skip_file_prefixes=(os.path.dirname(__file__) + os.sep,))

    # ------------------------------------------------------------------
    # Write path
    # ------------------------------------------------------------------

    # append() is implemented entirely in C (METH_FASTCALL|METH_KEYWORDS):
    # 3 signatures + wall-clock auto-timestamp + _coerce_ts parity (bool reject)
    # + the min_ts floor guard (self._min_ts_floor in C). No Python override.

    @overload
    def extend(self, rows: Iterable[tuple[SupportsIndex, object]], /, *,
               mostly_ordered: bool | None = None, insert_on_error: bool | None = None) -> None: ...

    @overload
    def extend(self, timestamps: Iterable[SupportsIndex], objects: Iterable[object], /, *,
               mostly_ordered: bool | None = None, insert_on_error: bool | None = None) -> None: ...

    def extend(self, rows: Any, objects: Any = None, /, *,
               mostly_ordered: bool | None = None, insert_on_error: bool | None = None) -> None:
        """Append many (ts, obj) records.

        Signatures::

            extend([(ts, obj), ...])       # pairs: a list, tuple or any iterable
            extend(timestamps, objects)    # two parallel containers

        Each row is checked as append() checks its arguments: a bool,
        float, str, None or datetime timestamp raises TypeError, one outside
        int64 OverflowError, a non-pair, a timestamp below min_ts or one at
        TL_TS_MAX (no record may have it: no delete could reach it) ValueError.
        A sized input (one whose __len__ attribute getattr() finds and is
        not None, such as a list; both containers in the two-argument form)
        is checked whole before the first
        record is stored, so a bad row stores nothing, and one whose len()
        differs from the rows it yields raises ValueError. Two cases still
        keep the chunks stored before the error: the time-unit warning under
        -W error, and, in the two-argument form, an objects container whose
        len() differs from what it yields or that raises as it is read. Any
        other input is checked and stored chunk by chunk. The engine
        commits in chunks of 1,024 records either way, so a MemoryError
        during the insert, or a bad row of any other input, leaves the chunks
        before it stored; the exception then carries a note with their
        count. For one all-or-nothing engine batch use bulk_append().

        Args:
            insert_on_error: Deprecated, warns with DeprecationWarning;
                timelog 2.0 removes it. True skips an invalid timestamp
                instead of raising, counts it in extend_skipped and warns with
                a RuntimeWarning (the 1.4 default). False does what omitting
                it does.

        Note:
            TimelogBusyError means the records WERE committed; do not retry.
            Under busy_policy="raise" it comes once, after the whole input
            is stored. Another write's TimelogBusyError, which the input
            made and let out, comes as TimelogError raised from it.
        """
        if self.closed:   # before a row is checked, skipped or counted
            _CTimelog.min_ts(self)   # raises the binding's own error: in a fork() child, the fork rule (F-030)
            # It returns only when a reopen since the read above left the log open: the call goes on (F-444).
        if mostly_ordered is None:
            mostly_ordered = self._mostly_ordered_default
        # An error of code this call ran goes through _renote, as the C stream's does: another write's busy error comes
        # as TimelogError from it (F-265), another extend()'s note goes (F-266), and a change goes on a copy raised
        # from it, as this except clause holds it (F-270). _renote raises any error in its place itself, as the C stream
        # does: a raise here would replace that error's __context__, such as what the copy raised (F-274).
        try:
            mostly_ordered = bool(mostly_ordered)   # its __bool__ runs before the check, not after it (F-320)
            stake = bytearray(32)   # the C stream's error leaves its open, rows, note, own error (F-423, F-425)
            stream = Timelog._stream(self, rows, objects, insert_on_error)
        except BaseException as e:      # an extend() the input ran left its note (F-266)
            _CTimelog._renote(self, e, None)
            raise
        try:
            _CTimelog._extend(self, stream, mostly_ordered, stake)
        except BaseException as e:
            # No code that can raise runs before the raise but _close_input, which raises what takes e's place: an
            # ABC's isinstance() can raise RecursionError near the stack's end, in place of e and its note (F-286).
            # Nothing else goes here: on CPython 3.13 a raise or call past code unit 256 can keep the error's frames
            # (_close_input).
            _close_input(self, stream, e, stake)
            raise

    # Not a subclass extension point either: extend() calls it explicitly.
    def _stream(self, rows: Any, objects: Any, insert_on_error: bool | None) -> Iterable[tuple[int, object]]:
        """What extend() hands the C stream: a sized input checked whole here, before any row is stored, any other one
        checked as the stream reads it. The C stream handles the errors of what it reads; extend() those of this call."""
        if insert_on_error is not None:
            warnings.warn("extend(): insert_on_error is deprecated and timelog 2.0 removes it; "
                          "without it an invalid timestamp raises, as in append()", DeprecationWarning,
                          skip_file_prefixes=(os.path.dirname(__file__) + os.sep,))
        # __len__ = None says "no len()", as the data model has it: such an input streams (F-007)
        sized = getattr(rows, "__len__", None) is not None and (objects is None or
                                                               getattr(objects, "__len__", None) is not None)
        n = len(rows) if sized else 0   # the check must read as many rows as len() says (F-007)
        done: list[int] = []   # the check's loop ended, with its skips: on 3.12 list() can end early (F-297)
        floor = _CTimelog._min_ts_floor(self)   # a reopen() with another floor that a check sees stores nothing (F-298)
        if objects is not None:
            if isinstance(objects, (str, bytes, bytearray)):
                raise TypeError("extend() objects must be a sequence of "
                                "payload objects, not str/bytes")
            if sized and n != len(objects):
                raise ValueError("timestamps and objects must have same length")
            if sized and not insert_on_error:
                # Check the timestamps whole and hold only them (F-223): the
                # caller's int objects, 8 B/row, a converted timestamp about
                # 40; the C stream builds each pair from zip as it reads it.
                ts = list(map(_itemgetter(0), Timelog._valid_pairs(self, zip(rows, _repeat(None)), None, done, floor)))
                if not done:
                    raise MemoryError("extend(): the input's check ended early; nothing was stored")
                if len(ts) != n:
                    raise ValueError(_LENGTH.format(n, len(ts)))
                return _chain(_floor_kept(self, floor), zip(ts, objects, strict=True))
            rows = zip(rows, objects, strict=True)
        pairs: Iterable[tuple[int, object]] = Timelog._valid_pairs(self, rows, insert_on_error, done, floor)
        # Validate everything first: a bad row stores nothing (F-007). The
        # C stream then commits in bounded chunks (memtable bound,
        # per-chunk backpressure), not as one engine batch: it reads the
        # checked list, which only this call holds, through an iterator,
        # since an exact list takes its one-batch path. list() grows by
        # appends: 3.14's tuple() of a generator builds a PyList_New(16)
        # list, which free-threaded CPython crashes in when its item array
        # cannot be allocated (F-295).
        # ponytail: the list holds every row for the call (8 B/row, 15 on
        # 3.14t while it grows; about 96 B/row when a timestamp is converted,
        # e.g. numpy.int64, and 65 B/row for two-argument rows under
        # insert_on_error=True); a second validating pass over the input
        # avoids it if that matters.
        if sized:
            pairs = list(pairs)
            if not done:
                raise MemoryError("extend(): the input's check ended early; nothing was stored")
            if len(pairs) + done[0] != n:
                raise ValueError(_LENGTH.format(n, len(pairs) + done[0]))
            pairs = _chain(_floor_kept(self, floor), pairs)
        return iter(pairs) if sized else pairs

    if TYPE_CHECKING:
        def __setitem__(self, ts: SupportsIndex, obj: object, /) -> None: ...
    else:
        # log[ts] = obj is append(ts, obj): the C method coerces ts, checks
        # the min_ts floor and inserts, with no Python frame (F-107).
        __setitem__ = _CTimelog.append

    # ------------------------------------------------------------------
    # Size
    # ------------------------------------------------------------------

    def __len__(self) -> int:
        """Return the exact visible record count, deletes applied (one snapshot per call)."""
        s = self.stats()
        return int(s["storage"]["records_estimate"])

    def __contains__(self, ts: object) -> bool:
        """Return True if any record exists at exactly ``ts``.

        Takes the first record of ``point(ts)`` instead of counting its
        matches. The lookup is a binary search in each source that can hold
        ``ts`` (one L1 segment, every L0 segment and memtable run), so its
        cost grows with the L0 segments; it is not O(log n) overall.
        Without this, Python's fallback would full-scan ``(ts, obj)``
        tuples and silently answer False for timestamps that exist.
        """
        it = self.point(_coerce_ts(ts))
        try:
            return next(it, None) is not None   # a record is a (ts, obj) tuple; no count (F-049)
        finally:
            it.close()

    def __reversed__(self) -> NoReturn:
        """Descending iteration is not supported by the LSM read path."""
        raise TypeError(
            "Timelog does not support reversed(); iterate forward over a "
            "bounded window instead, e.g. list(log[t1:t2]) and reverse the "
            "materialized list, or walk back with prev_ts(ts)"
        )

    def __repr__(self) -> str:
        try:
            if self.closed:
                return f"<{type(self).__name__} closed>"
            s = self.stats()["storage"]
            n = int(s["records_estimate"])
            lo, hi = s["min_ts"], s["max_ts"]
            span = f" [{lo}..{hi}]" if (lo is not None and hi is not None) else ""
            return (f"<{type(self).__name__} len={n} "
                    f"time_unit={self.time_unit!r}{span}>")
        except Exception:  # noqa: BLE001 - repr() must not raise
            return object.__repr__(self)

    @property
    def extend_skipped(self) -> int:
        """Total records with invalid timestamps that extend() skipped.

        Deprecated: reading it warns with DeprecationWarning. Only the
        deprecated ``insert_on_error=True`` skips; timelog 2.0 removes it, with
        this counter and ``stats()['operational']['extend_skipped']``.
        Python's warning machinery deduplicates the skip warning per call
        site, so a long-running ingest loop sees it once; this counter makes
        recurring drops monitorable.
        """
        warnings.warn("extend_skipped is deprecated; timelog 2.0 removes it with insert_on_error",
                      DeprecationWarning, stacklevel=2)
        return getattr(self, "_extend_skipped", 0)   # 0 on a log never opened, as busy_events (F-101)

    @property
    def min_ts_floor(self) -> int | None:
        """The configured ``min_ts`` retention floor, or None.

        Distinct from ``min_ts()`` (the smallest timestamp currently in the
        data). Writes below the floor raise ValueError, but for an append(),
        log[ts] = obj or bulk_append() during which the log was closed and
        reopened (docs/python-api.md, Threads).
        """
        return _CTimelog._min_ts_floor(self)

    if not TYPE_CHECKING:   # type checkers keep the stub's str: only a log never opened has no unit
        @property
        def time_unit(self):
            """The timestamp unit, "s", "ms", "us" or "ns"; None for a Timelog.__new__ object never opened."""
            return super().time_unit if hasattr(self, "_options") else None

    def stats(self) -> dict[str, Any]:
        """Return engine statistics with facade enrichments.

        On top of the C engine's counters: ``storage.min_ts``/``max_ts``
        read None when no record is stored (an empty log, or one that holds
        only deletes), ``operational.busy_events`` counts write-path
        backpressure under every busy_policy, and ``config`` echoes the
        effective instance configuration for dashboards/alerting.
        """
        s = super().stats()
        storage = s["storage"]
        if storage["min_ts"] == TL_TS_MAX and storage["max_ts"] == TL_TS_MIN:
            storage["min_ts"] = None    # no record stored
            storage["max_ts"] = None
        s["operational"]["busy_events"] = self.busy_events
        s["operational"]["extend_skipped"] = self._extend_skipped
        s["config"] = {
            "time_unit": self.time_unit,
            "maintenance": self.maintenance_mode,
            "busy_policy": self.busy_policy,
            "min_ts": _CTimelog._min_ts_floor(self),
            "mostly_ordered_default": self._mostly_ordered_default,
        }
        return s

    # ------------------------------------------------------------------
    # Protocols: truthiness (F-020), pickling and copying (F-133)
    # ------------------------------------------------------------------

    def __bool__(self) -> bool:
        """False when the log is closed or empty: ``if log:`` means open and holding records."""
        return not self.closed and len(self) > 0

    def __reduce__(self) -> NoReturn:
        """A log holds live engine state: pickle.dumps (every protocol), copy.copy and copy.deepcopy raise."""
        raise TypeError(f"cannot pickle {type(self).__name__!r} object")

    # ------------------------------------------------------------------
    # Read path
    # ------------------------------------------------------------------

    def __iter__(self) -> TimelogIter:
        """Return an iterator over all records (equivalent to ``all()``)."""
        return self.all()

    @overload
    def __getitem__(self, key: slice, /) -> TimelogIter: ...

    @overload
    def __getitem__(self, key: SupportsIndex, /) -> list[object]: ...

    def __getitem__(self, key: slice | SupportsIndex, /) -> TimelogIter | list[object]:
        """Query by timestamp or time range.

        ::

            log[ts]    -> list of objects at exact timestamp ts
            log[t1:t2] -> TimelogIter over [t1, t2)
            log[t1:]   -> TimelogIter over ts >= t1
            log[:t2]   -> TimelogIter over ts < t2
            log[:]     -> TimelogIter over all records

        Timestamps are data values, not indices; negative values are
        valid timestamps, not reverse indexing. ``len(log[t1:t2])``
        returns remaining rows in the iterator's snapshot.

        Raises:
            ValueError: If slice step is not None or 1.
        """
        if isinstance(key, slice):
            return _slice_to_iter(self, key)
        ts = _coerce_ts(key)
        return [obj for _, obj in self.point(ts)]

    def at(self, ts: SupportsIndex) -> list[object]:
        """Return list of objects at exact timestamp ts (alias for ``log[ts]``)."""
        return self[_coerce_ts(ts)]

    # ------------------------------------------------------------------
    # Delete path
    # ------------------------------------------------------------------

    def _delete_point_checked(self, ts: int) -> None:
        if ts >= TL_TS_MAX:
            raise ValueError(
                f"point delete at TL_TS_MAX ({TL_TS_MAX}) is not representable "
                "with half-open delete ranges"
            )
        super().delete_range(ts, ts + 1)

    def cutoff(self, ts: SupportsIndex) -> None:
        """Delete all records before ts (tombstone over ``[TL_TS_MIN, ts)``)."""
        super().delete_before(_coerce_ts(ts, self))

    def delete(self, t1: SupportsIndex, t2: SupportsIndex | None = None) -> None:
        """Delete records at a point (``delete(ts)``) or range (``delete(t1, t2)``).

        ``delete(t1, None)`` is a point delete; for an open end use ``del log[t1:]``.

        Raises:
            ValueError: If point delete at TL_TS_MAX (not representable as half-open).
        """
        t1 = _coerce_ts(t1, self)
        if t2 is None:
            self._delete_point_checked(t1)
        else:
            super().delete_range(t1, _coerce_ts(t2, self))

    def __delitem__(self, key: slice | SupportsIndex, /) -> None:
        """Delete records: ``del log[ts]`` or ``del log[t1:t2]``.

        Raises:
            ValueError: If slice step is not None or 1, or point delete at TL_TS_MAX.
        """
        if type(key) is slice:   # no code of key's runs: a __class__ property can make another write (F-282)
            step = key.step
            try:
                if step is not None and (isinstance(step, bool) or not isinstance(step, int) or step != 1):
                    raise ValueError(f"slice step must be None or 1, not {step!r}")
            except BaseException as e:   # another write's busy error, from the step's __ne__ or __repr__ (F-265)
                _CTimelog._renote(self, e, None)   # the notes core, as the C deletes' errors take it (F-283)
                raise
            t1 = TL_TS_MIN if key.start is None else _coerce_ts(key.start, self)
            t2 = TL_TS_MAX if key.stop is None else _coerce_ts(key.stop, self)
            super().delete_range(t1, t2)
        else:
            ts = _coerce_ts(key, self)
            self._delete_point_checked(ts)

    # ------------------------------------------------------------------
    # Views (PageSpan)
    # ------------------------------------------------------------------

    def views(self, t1: SupportsIndex | None = None, t2: SupportsIndex | None = None, *,
              kind: str = "segment") -> PageSpanIter:
        """Return a PageSpanIter for zero-copy timestamp access.

        Call with no args for all records, or ``views(t1, t2)`` for
        [t1, t2); ``views(t1, TL_TS_MAX)`` reaches every record from t1 on,
        as no record is stored at ``TL_TS_MAX``, and so does the open-ended
        ``page_spans(t1, None)``.
        Reflects physical storage spans, not tombstone-filtered rows.

        Raises:
            ValueError: If only one of t1/t2 is provided.
        """
        if not isinstance(kind, str):   # else the C parser's error names page_spans()
            raise TypeError(f"views() kind must be str, not {type(kind).__name__}")
        if t1 is None and t2 is None:
            return self.page_spans(TL_TS_MIN, None, kind=kind)
        if t1 is None or t2 is None:
            raise ValueError("views() requires both t1 and t2, or neither")
        return self.page_spans(_coerce_ts(t1), _coerce_ts(t2), kind=kind)

    # ------------------------------------------------------------------
    # Export
    # ------------------------------------------------------------------

    def to_dict(self, t1: SupportsIndex | None = None, t2: SupportsIndex | None = None) -> dict[int, object]:
        """Export records as ``{timestamp: object}``.

        Bounds behave exactly like ``log[t1:t2]`` slicing: ``None`` = open
        end, half-open ``[t1, t2)``, reversed bounds yield ``{}``. The export
        is snapshot-isolated and holds a reader pin from the moment its
        snapshot is taken, after the bounds are read (``close()`` then raises
        until it finishes). Values are returned as-is.

        Duplicate timestamps collapse to ONE value: the last in iteration
        order. Which record wins is deterministic for a given storage state
        but otherwise UNSPECIFIED — out-of-order ingestion and background
        compaction can reorder equal-timestamp records. If you need a
        specific winner, avoid duplicate timestamps or pick explicitly from
        ``point(ts)``.
        """
        if _EXPORT_CHUNK < 1:
            raise ValueError("_EXPORT_CHUNK must be >= 1")
        it = _slice_to_iter(self, slice(t1, t2))
        try:
            d: dict[int, object] = {}
            while len(it):
                d.update(_islice(it, _EXPORT_CHUNK))
            return d
        finally:
            it.close()

    def to_numpy(self, t1: SupportsIndex | None = None, t2: SupportsIndex | None = None, *,
                 dtype: DTypeLike | None = None) -> tuple[NDArray[np.int64], NDArray[Any]]:
        """Export records as a ``(timestamps, values)`` pair of numpy arrays.

        Returns two fresh, contiguous 1-D arrays: ``timestamps`` is int64;
        ``values`` is float64 unless ``dtype`` overrides it. ``dtype`` must
        be a scalar numeric dtype (integer or float kind); conversion
        semantics within it are numpy's (e.g. ``dtype=np.int64`` truncates
        floats). Value conversion follows numpy: ``bool`` becomes 1.0/0.0,
        ``None`` becomes NaN under float dtypes (TypeError under integer
        dtypes), and ints beyond 2**53 lose precision under the default —
        pass ``dtype=np.int64`` for exact big-int payloads. A non-convertible
        value raises its original exception with the failing row index
        attached as a note, once per error object and row. An exception
        whose class refuses the note comes without it, and so does a plain
        MemoryError, which may be CPython's shared one. Shape-compatible
        with ``bulk_append``.

        Bounds behave exactly like ``log[t1:t2]`` slicing; ``t2=TL_TS_MAX``
        reaches every record, as ``t2=None`` does. Empty ranges
        return empty arrays. Snapshot-isolated; holds a reader pin from the
        moment the snapshot is taken, after the bounds are read (``close()``
        then raises until it finishes). Duplicate
        timestamps are all exported (multimap). numpy is imported lazily —
        ``to_dict`` works without it.
        """
        try:
            import numpy as np
        except ModuleNotFoundError as exc:
            if exc.name != "numpy":   # numpy is installed and a module of its own is missing: no advice fits (F-304)
                raise
            raise ModuleNotFoundError('to_numpy() needs numpy: pip install "timelog-lib[numpy]"', name=exc.name) from exc

        value_dtype = np.dtype(np.float64 if dtype is None else dtype)
        if value_dtype.kind not in "iuf":
            raise TypeError(
                f"to_numpy() dtype must be a scalar numeric dtype "
                f"(integer or float), not {value_dtype!r}"
            )
        # list() of a tuple, not a list display: free-threaded CPython's PyList_New(2) crashes when its item array
        # cannot be allocated (F-295)
        pair_dtype = np.dtype(list((("ts", np.int64), ("value", value_dtype))))  # noqa: C410
        if _EXPORT_CHUNK < 1:
            raise ValueError("_EXPORT_CHUNK must be >= 1")
        it = _slice_to_iter(self, slice(t1, t2))
        try:
            n = len(it)
            timestamps = np.empty(n, np.int64)
            values = np.empty(n, value_dtype)
            pos = 0
            try:
                while pos < n:
                    k = min(_EXPORT_CHUNK, n - pos)
                    chunk = np.fromiter(_islice(it, k), dtype=pair_dtype, count=k)
                    timestamps[pos:pos + k] = chunk["ts"]
                    values[pos:pos + k] = chunk["value"]
                    pos += k
            except Exception as exc:
                # Any failure while filling gets the row note, whatever its
                # type (a custom __float__ can raise anything; value
                # conversion is the usual cause but not the only one, so the
                # note names the row without presuming why). The guard skips
                # pre-consumption errors (row -1) and closed iterators —
                # engine errors and exhaustion auto-close, so a row label
                # cannot mislabel those failures. A plain MemoryError takes no
                # note: it may be CPython's shared one, which extend() raises
                # in its input's place, and other code holds it (F-268).
                # add_note() and __notes__ are the error class's own: when
                # they fail the note is given up and the error comes out as
                # it is, and an object that has this note takes no second one
                # (F-303). Only an Exception is caught: a Ctrl-C there passes.
                row = n - len(it) - 1
                if row >= 0 and not it.closed and type(exc) is not MemoryError:
                    note = f"to_numpy(): raised at row {row} of {n}"
                    try:
                        if note not in getattr(exc, "__notes__", ()):
                            exc.add_note(note)
                    except Exception:  # noqa: BLE001, S110 - the note is extra, the error is what the caller needs
                        pass
                raise
            return timestamps, values
        finally:
            it.close()


__all__ = [
    "TL_TS_MAX",
    "TL_TS_MIN",
    "AdaptiveConfig",
    "CompactionConfig",
    "PageSpan",
    "PageSpanIter",
    "PageSpanObjectsView",
    "Record",
    "RecordBatch",
    "RecordIter",
    "Timelog",
    "TimelogBusyError",
    "TimelogError",
    "TimelogIter",
    "TimelogOptions",
    "__version__",
]
