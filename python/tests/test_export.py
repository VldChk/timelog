"""Export API tests: Timelog.to_numpy() and Timelog.to_dict().

Contracts under test (docs/superpowers/specs/2026-07-10-exportability-design.md):
- bounds behave exactly like log[t1:t2] slicing (None = open end, reversed =
  empty, half-open [t1, t2), TS_MAX included only via t2=None)
- to_numpy returns fresh contiguous 1-D (int64 ts, numeric values) arrays;
  dtype= accepts scalar numeric dtypes only; conversion errors propagate with
  their original type plus a row-index note; no snapshot pin outlives the call
- to_dict collapses duplicate timestamps to ONE value; which record wins is
  deliberately UNSPECIFIED (asserted weakly on purpose)
- numpy stays optional: to_dict never imports it
"""

from __future__ import annotations

import sys
import threading

import pytest

import timelog as timelog_module
from timelog import Timelog, TimelogError
from timelog._api import TL_TS_MIN, TL_TS_MAX

try:  # numpy gates ONLY the to_numpy tests, never the module: the to_dict
    import numpy as np  # contract tests must always run (numpy is optional)
except ImportError:  # pragma: no cover - exercised on numpy-less CI legs
    np = None

requires_numpy = pytest.mark.skipif(np is None, reason="numpy not installed")


@pytest.fixture
def log():
    lg = Timelog()
    yield lg
    if not lg.closed:
        lg.close()


def fill(lg, n=10, start=0):
    for i in range(n):
        lg[start + i] = float(i)


# ---------------------------------------------------------------------------
# to_dict
# ---------------------------------------------------------------------------

def test_to_dict_basic(log):
    objs = {1: "a", 2: [1, 2], 3: None, 4: {"k": 1}}
    for ts, obj in objs.items():
        log[ts] = obj
    d = log.to_dict()
    assert d == objs
    assert d[2] is objs[2]          # identity preserved, no copies


def test_to_dict_bounds(log):
    fill(log, 10)
    assert set(log.to_dict(3, 7)) == {3, 4, 5, 6}       # half-open
    assert set(log.to_dict(t1=7)) == {7, 8, 9}
    assert set(log.to_dict(t2=3)) == {0, 1, 2}
    assert log.to_dict(7, 3) == {}                       # reversed -> empty
    assert log.to_dict(5, 5) == {}


def test_to_dict_empty(log):
    assert log.to_dict() == {}


def test_to_dict_duplicates_collapse_to_one_unspecified(log):
    # In-order duplicates: exactly one key, value is one of the appended ones.
    log[100] = "a"
    log[100] = "b"
    log[100] = "c"
    d = log.to_dict()
    assert set(d) == {100}
    assert d[100] in {"a", "b", "c"}


def test_to_dict_duplicates_ooo_unspecified(log):
    # OOO duplicates land in the OOO head where equal-ts order is
    # address-dependent: the contract is only "exactly one wins".
    log[1000] = "barrier"
    log[500] = "old"
    log[500] = "new"
    d = log.to_dict()
    assert set(d) == {500, 1000}
    assert d[500] in {"old", "new"}


def test_to_dict_duplicates_survive_compaction():
    # Duplicate collapse still holds after flush + real L0->L1 compaction.
    lg = Timelog(maintenance="disabled")
    try:
        lg[5] = "one"
        lg.flush()
        lg[5] = "two"
        lg.flush()
        lg.compact()
        for _ in range(64):
            if not lg.maint_step():
                break
        s = lg.stats()["storage"]
        assert s["segments_l1"] > 0, "compaction never produced L1; test is vacuous"
        d = lg.to_dict()
        assert set(d) == {5}
        assert d[5] in {"one", "two"}
    finally:
        lg.close()


def test_to_dict_tombstone_filtering(log):
    fill(log, 10)
    log.delete(3, 7)
    assert set(log.to_dict()) == {0, 1, 2, 7, 8, 9}


def test_to_dict_closed_log_raises(log):
    log.close()
    with pytest.raises(TimelogError):
        log.to_dict()


def test_to_dict_works_without_numpy(log, monkeypatch):
    fill(log, 3)
    monkeypatch.setitem(sys.modules, "numpy", None)
    assert set(log.to_dict()) == {0, 1, 2}


def test_to_dict_chunk_boundaries(monkeypatch):
    monkeypatch.setattr(timelog_module, "_EXPORT_CHUNK", 7)
    for n in (6, 7, 8, 15):
        lg = Timelog()
        fill(lg, n)
        assert set(lg.to_dict()) == set(range(n))
        lg.close()


def test_to_dict_releases_pin(log):
    fill(log, 5)
    log.to_dict()
    log.close()                     # would raise if a reader pin leaked
    assert log.closed


# ---------------------------------------------------------------------------
# to_numpy
# ---------------------------------------------------------------------------

@requires_numpy
def test_to_numpy_basic(log):
    fill(log, 10)
    ts, vals = log.to_numpy()
    assert ts.dtype == np.int64 and vals.dtype == np.float64
    assert ts.ndim == vals.ndim == 1
    assert ts.flags.c_contiguous and vals.flags.c_contiguous
    assert ts.flags.owndata and vals.flags.owndata
    np.testing.assert_array_equal(ts, np.arange(10))
    np.testing.assert_array_equal(vals, np.arange(10, dtype=np.float64))


@requires_numpy
def test_to_numpy_payload_types(log):
    log[1] = 3          # int
    log[2] = 2.5        # float
    log[3] = True       # bool -> 1.0 (payload; key-side bool rejection N/A)
    ts, vals = log.to_numpy()
    np.testing.assert_array_equal(vals, [3.0, 2.5, 1.0])


@requires_numpy
def test_to_numpy_bounds(log):
    fill(log, 10)
    ts, vals = log.to_numpy(3, 7)
    np.testing.assert_array_equal(ts, [3, 4, 5, 6])
    ts, _ = log.to_numpy(t1=8)
    np.testing.assert_array_equal(ts, [8, 9])
    ts, _ = log.to_numpy(t2=2)
    np.testing.assert_array_equal(ts, [0, 1])
    ts, vals = log.to_numpy(7, 3)                    # reversed -> empty
    assert len(ts) == len(vals) == 0
    assert ts.dtype == np.int64 and vals.dtype == np.float64


@requires_numpy
def test_to_numpy_empty(log):
    ts, vals = log.to_numpy()
    assert len(ts) == 0 and len(vals) == 0


@requires_numpy
def test_to_numpy_duplicates_all_exported(log):
    for v in (1.0, 2.0, 3.0):
        log[5] = v
    ts, vals = log.to_numpy()
    np.testing.assert_array_equal(ts, [5, 5, 5])
    assert sorted(vals) == [1.0, 2.0, 3.0]


@requires_numpy
def test_to_numpy_tombstone_filtering(log):
    fill(log, 10)
    log.delete(3, 7)
    ts, _ = log.to_numpy()
    np.testing.assert_array_equal(ts, [0, 1, 2, 7, 8, 9])


@requires_numpy
def test_to_numpy_ts_extremes(log):
    log[TL_TS_MIN] = 1.0
    log[0] = 2.0
    log[TL_TS_MAX - 1] = 3.0                         # the largest stamp (D5), exempt from the unit warning (F-216)
    ts, vals = log.to_numpy()
    np.testing.assert_array_equal(ts, [TL_TS_MIN, 0, TL_TS_MAX - 1])
    ts, _ = log.to_numpy(t2=TL_TS_MAX)               # a bounded t2 = TL_TS_MAX reaches every record
    np.testing.assert_array_equal(ts, [TL_TS_MIN, 0, TL_TS_MAX - 1])


@requires_numpy
def test_to_numpy_dtype_int64_roundtrip(log):
    big = 2**60 + 1                                  # not float64-representable
    log[1] = big
    log[2] = -(2**60)
    ts, vals = log.to_numpy(dtype=np.int64)
    assert vals.dtype == np.int64
    assert vals[0] == big and vals[1] == -(2**60)


@requires_numpy
def test_to_numpy_dtype_guard():
    lg = Timelog()
    try:
        lg[1] = 1.0
        for bad in (str, object, "U8", ("i4", (2,)), "c16", "M8[ns]", bool):
            with pytest.raises(TypeError):
                lg.to_numpy(dtype=bad)
    finally:
        lg.close()


@pytest.mark.parametrize("row", [0, 2, 4])
@requires_numpy
def test_to_numpy_conversion_error_row_note(log, row):
    for i in range(5):
        log[i] = "bad" if i == row else float(i)
    with pytest.raises(ValueError) as exc_info:
        log.to_numpy()
    notes = getattr(exc_info.value, "__notes__", [])
    assert any(f"row {row} of 5" in note for note in notes)
    log.close()                     # pin released despite the error
    assert log.closed


class _TwoArgError(ValueError):
    """ValueError subclass with a mandatory 2-arg constructor."""

    def __init__(self, code, msg):
        super().__init__(code, msg)


class _RaisingValue:
    def __init__(self, exc):
        self._exc = exc

    def __float__(self):
        raise self._exc


@requires_numpy
def test_to_numpy_error_type_and_args_preserved(log):
    original = _TwoArgError(42, "boom")
    log[1] = 1.0
    log[2] = _RaisingValue(original)
    with pytest.raises(_TwoArgError) as exc_info:
        log.to_numpy()
    assert exc_info.value is original                # not reconstructed
    assert exc_info.value.args == (42, "boom")
    assert any("row 1 of 2" in n for n in getattr(exc_info.value, "__notes__", []))


@requires_numpy
def test_to_numpy_overflow_gets_note(log):
    log[1] = 10**400
    with pytest.raises(OverflowError) as exc_info:
        log.to_numpy()
    assert any("row 0 of 1" in n for n in getattr(exc_info.value, "__notes__", []))


@requires_numpy
def test_to_numpy_none_payload(log):
    # numpy's conversion semantics: None -> NaN under float dtypes (the
    # ecosystem's missing-value convention), TypeError under integer dtypes.
    log[1] = None
    _, vals = log.to_numpy()
    assert np.isnan(vals[0])
    with pytest.raises(TypeError) as exc_info:
        log.to_numpy(dtype=np.int64)
    assert any("row 0 of 1" in n for n in getattr(exc_info.value, "__notes__", []))


@requires_numpy
def test_to_numpy_closed_log_raises(log):
    log.close()
    with pytest.raises(TimelogError):
        log.to_numpy()


def test_to_numpy_missing_numpy(log, monkeypatch):
    fill(log, 3)
    monkeypatch.setitem(sys.modules, "numpy", None)
    with pytest.raises(ImportError):
        log.to_numpy()


@requires_numpy
def test_to_numpy_chunk_boundaries(monkeypatch):
    monkeypatch.setattr(timelog_module, "_EXPORT_CHUNK", 7)
    for n in (6, 7, 8, 15):
        lg = Timelog()
        fill(lg, n)
        ts, vals = lg.to_numpy()
        np.testing.assert_array_equal(ts, np.arange(n))
        np.testing.assert_array_equal(vals, np.arange(n, dtype=np.float64))
        lg.close()


@requires_numpy
def test_export_consumption_is_chunked(log, monkeypatch):
    # Chunking is a load-bearing property (bounds GIL monopolization), not
    # just an implementation detail: spy on the islice binding to prove both
    # methods consume via _EXPORT_CHUNK-sized chunks read at call time.
    # (Mutation review: a hardcoded-chunk or monolithic rewrite passed the
    # boundary tests, which only check outputs.)
    from itertools import islice as _real_islice

    fill(log, 20)
    calls = []

    def spy(iterable, limit):
        calls.append(limit)
        return _real_islice(iterable, limit)

    monkeypatch.setattr(timelog_module, "_EXPORT_CHUNK", 7)
    monkeypatch.setattr(timelog_module, "_islice", spy)
    ts, _ = log.to_numpy()
    assert len(ts) == 20
    assert calls == [7, 7, 6]                        # ceil(20/7) chunks
    calls.clear()
    assert len(log.to_dict()) == 20
    assert calls and all(limit == 7 for limit in calls)
    assert len(calls) >= 3


@pytest.mark.parametrize("bad_chunk", [0, -1])
def test_export_invalid_chunk_fails_fast(log, monkeypatch, bad_chunk):
    # A broken private knob must raise, not hang (0 would spin forever).
    fill(log, 3)
    monkeypatch.setattr(timelog_module, "_EXPORT_CHUNK", bad_chunk)
    with pytest.raises(ValueError):
        log.to_dict()
    if np is not None:  # numpy-less builds raise ImportError before the guard
        with pytest.raises(ValueError):
            log.to_numpy()


@requires_numpy
def test_to_numpy_error_row_note_across_chunks(log, monkeypatch):
    # Row indexing is global, not per-chunk (mutation review: a chunk-local
    # row formula passed the single-chunk row tests).
    monkeypatch.setattr(timelog_module, "_EXPORT_CHUNK", 7)
    for i in range(20):
        log[i] = "bad" if i == 13 else float(i)
    with pytest.raises(ValueError) as exc_info:
        log.to_numpy()
    assert any("row 13 of 20" in n for n in getattr(exc_info.value, "__notes__", []))


class _AppMemoryError(MemoryError):
    """An app's own MemoryError: never CPython's shared one, so it keeps its row note (dur-s-4)."""


@pytest.mark.parametrize("exc_type", [RuntimeError, LookupError, _AppMemoryError])
@requires_numpy
def test_to_numpy_custom_exception_gets_note(log, exc_type):
    # The row note is attached whatever the conversion failure's type is —
    # a custom __float__ can raise anything (Exception-wide net).
    log[1] = 1.0
    log[2] = _RaisingValue(exc_type("custom boom"))
    with pytest.raises(exc_type) as exc_info:
        log.to_numpy()
    assert any("row 1 of 2" in n for n in getattr(exc_info.value, "__notes__", []))
    log.close()
    assert log.closed


@requires_numpy
def test_f268_to_numpy_notes_no_memory_error(log):
    # dur-r-4: a plain MemoryError may be CPython's shared one, which a later extend() raises in its input's place,
    # so to_numpy()'s row note there would ride out on another call's error (F-268).
    err = MemoryError()
    log[1] = 1.0
    log[2] = _RaisingValue(err)
    with pytest.raises(MemoryError) as exc_info:
        log.to_numpy()
    assert exc_info.value is err and getattr(err, "__notes__", None) is None


class _NoNotes(Exception):
    """An error class whose own add_note() fails."""

    def add_note(self, note):
        raise RuntimeError("this class takes no notes")


class _NotesProperty(Exception):
    """An error class whose __notes__ cannot be read."""

    __notes__ = property(lambda self: 1 / 0)


@pytest.mark.parametrize("exc_type", [_NoNotes, _NotesProperty])
@requires_numpy
def test_f303_to_numpy_raises_the_payload_s_error_when_its_class_takes_no_note(log, exc_type):
    # F-303: add_note() is the error class's own method. When it raised, its RuntimeError came out of to_numpy() in
    # place of the payload's conversion error. The note is given up; the log is unharmed.
    err = exc_type("the payload's own conversion error")
    log[1] = 1.0
    log[2] = _RaisingValue(err)
    with pytest.raises(exc_type) as exc_info:
        log.to_numpy()
    assert exc_info.value is err
    log.close()
    assert log.closed


@requires_numpy
def test_f303_to_numpy_notes_one_error_object_once_per_row(log):
    # F-303: one error object that a payload raises at every export gained a note per export.
    held = ValueError("one error object the payload raises each time")
    log[5] = _RaisingValue(held)
    for _ in range(3):
        with pytest.raises(ValueError):
            log.to_numpy()
    assert held.__notes__ == ["to_numpy(): raised at row 0 of 1"]
    log[1] = 1.0                      # the same object now fails at another row: that is a new note
    with pytest.raises(ValueError):
        log.to_numpy()
    assert held.__notes__ == ["to_numpy(): raised at row 0 of 1", "to_numpy(): raised at row 1 of 2"]


@requires_numpy
def test_f303_a_ctrl_c_in_add_note_passes(log):
    # F-303: only an Exception from add_note() is dropped. A Ctrl-C taken there comes out, from the payload's error.
    class Interrupted(Exception):
        def add_note(self, note):
            raise KeyboardInterrupt

    err = Interrupted("the payload's own conversion error")
    log[1] = _RaisingValue(err)
    with pytest.raises(KeyboardInterrupt) as exc_info:
        log.to_numpy()
    assert exc_info.value.__context__ is err


class _AppendingValue:
    """Hostile payload: mutates the log mid-export from inside __float__."""

    def __init__(self, lg):
        self._lg = lg

    def __float__(self):
        self._lg[999999] = 123.0    # must NOT appear in the running export
        return 7.0


@requires_numpy
def test_to_numpy_snapshot_isolation_against_reentrant_writes():
    lg = Timelog()
    try:
        lg[1] = 1.0
        lg[2] = _AppendingValue(lg)
        lg[3] = 3.0
        ts, vals = lg.to_numpy()
        np.testing.assert_array_equal(ts, [1, 2, 3])
        np.testing.assert_array_equal(vals, [1.0, 7.0, 3.0])
        assert 999999 in lg.to_dict()               # later export sees it
    finally:
        lg.close()


@requires_numpy
def test_to_numpy_close_blocked_during_export():
    lg = Timelog()

    class _ClosingValue:
        def __float__(self):
            lg.close()              # pin held by the export -> must raise
            return 1.0

    lg[1] = _ClosingValue()
    with pytest.raises(TimelogError):
        lg.to_numpy()
    assert not lg.closed            # log survived the hostile close attempt
    lg.close()


@requires_numpy
def test_to_numpy_concurrent_exports(log):
    fill(log, 50_000)
    results = []
    errors = []

    def worker():
        try:
            results.append(log.to_numpy())
        except BaseException as exc:  # noqa: BLE001 - test must capture all
            errors.append(exc)

    threads = [threading.Thread(target=worker) for _ in range(4)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    assert not errors
    assert len(results) == 4
    for ts, vals in results:
        assert len(ts) == 50_000
        np.testing.assert_array_equal(ts, results[0][0])


@pytest.mark.stress
@requires_numpy
def test_export_1m_smoke():
    import time

    lg = Timelog.for_bulk_ingest()
    try:
        n = 1_000_000
        lg.bulk_append(np.arange(n, dtype=np.int64), [float(i) for i in range(n)])
        lg.flush()
        t0 = time.perf_counter()
        ts, vals = lg.to_numpy()
        dt_numpy = time.perf_counter() - t0
        assert len(ts) == n
        assert ts[0] == 0 and ts[-1] == n - 1 and vals[-1] == float(n - 1)
        t0 = time.perf_counter()
        d = lg.to_dict()
        dt_dict = time.perf_counter() - t0
        assert len(d) == n
        print(f"\nto_numpy 1M: {dt_numpy*1000:.1f}ms  to_dict 1M: {dt_dict*1000:.1f}ms")
    finally:
        lg.close()


def test_f230_to_numpy_without_numpy_names_the_extra(monkeypatch):
    monkeypatch.setitem(sys.modules, "numpy", None)  # an import of it now raises ModuleNotFoundError
    with Timelog(maintenance="disabled") as log, pytest.raises(ModuleNotFoundError, match=r"timelog-lib\[numpy\]"):
        log.to_numpy()


@pytest.mark.parametrize("missing", ["a_dependency_that_is_missing", "numpy.a_part_that_is_missing"])
def test_f304_a_numpy_that_lacks_a_module_of_its_own_is_not_called_missing(missing, monkeypatch, tmp_path):
    # F-304: every ModuleNotFoundError of the import became "to_numpy() needs numpy: pip install ...", so a numpy
    # that is installed and fails on another missing module got advice that is false and hid the module's name.
    # A missing part of numpy itself is the same case: numpy is installed, so the advice to install it is false.
    (tmp_path / "numpy").mkdir()
    (tmp_path / "numpy" / "__init__.py").write_text(f"import {missing}\n")
    monkeypatch.syspath_prepend(str(tmp_path))
    monkeypatch.delitem(sys.modules, "numpy", raising=False)   # the import runs again, and finds this one first
    with Timelog(maintenance="disabled") as log, pytest.raises(ModuleNotFoundError) as exc_info:
        log.to_numpy()
    assert exc_info.value.name == missing
    assert "timelog-lib" not in str(exc_info.value) and exc_info.value.__cause__ is None
