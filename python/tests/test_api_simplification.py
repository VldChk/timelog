"""Tests for dict kwargs (adaptive, compaction) and preset constructors."""

import array
import inspect
import re
import time
import warnings

import pytest
from timelog import Timelog, TimelogError
from timelog._timelog import Timelog as _CTimelog

# F-124: the 13 deprecated flat keywords -> (group dict, key, a valid value)
_FLAT_KW = {
    "compaction_target_bytes": ("compaction", "target_bytes", 1 << 20),
    "max_compaction_inputs": ("compaction", "max_inputs", 4),
    "max_compaction_windows": ("compaction", "max_windows", 8),
    "adaptive_target_records": ("adaptive", "target_records", 5000),
    "adaptive_min_window": ("adaptive", "min_window", 100),
    "adaptive_max_window": ("adaptive", "max_window", 100_000),
    "adaptive_hysteresis_pct": ("adaptive", "hysteresis_pct", 10),
    "adaptive_window_quantum": ("adaptive", "window_quantum", 1000),
    "adaptive_alpha": ("adaptive", "alpha", 0.5),
    "adaptive_warmup_flushes": ("adaptive", "warmup_flushes", 3),
    "adaptive_stale_flushes": ("adaptive", "stale_flushes", 10),
    "adaptive_failure_backoff_threshold": ("adaptive", "failure_backoff_threshold", 5),
    "adaptive_failure_backoff_pct": ("adaptive", "failure_backoff_pct", 20),
}


_HOUR = 3_600_000
_T0 = 1_767_225_600_000                      # 2026-01-01 in ms
_NS = 1_700_000_000_000_000_000              # 2023-11-14 in ns since 1970
_TS_MAX = (1 << 63) - 1


def _segments_after(log):
    """Flush, compact to the end, and return the L1 segment count."""
    log.flush()
    log.compact()
    while log.maint_step():
        pass
    return log.stats()["storage"]["segments_l1"]


def _window_after(log):
    """20,000 records one tick apart, flushed and compacted: the window. 5,000
    with target_records 5,000, 65,536 by default (F-213: what the adaptive
    settings still change)."""
    for t in range(20_000):
        log.append(t, None)
    _segments_after(log)
    return log.stats()["adaptive"]["window"]


def test_stats_window_shows_the_widened_default():
    """CP5-B-3, CP6d: stats()["adaptive"]["window"] is the effective window in
    every mode. 20,000 hourly records in a default log get the window of 65,536
    of them, 65,536 hours, at the first compaction: 1 L1 segment."""
    with Timelog(maintenance="disabled") as log:
        assert log.stats()["adaptive"]["window"] == _HOUR
        for i in range(20_000):
            log.append(i * _HOUR, None)
        assert _segments_after(log) == 1, "trigger not reached: the window did not follow the data"
        assert log.stats()["adaptive"]["window"] == 65_536 * _HOUR


def test_f216_ns_and_ms_get_the_same_segments():
    """F-216: the same hourly series as ms and as ns integers, through
    bulk_append into a default log (time_unit left at ms), takes the same L1
    segments: the window comes from the data, in ticks. The one-hour default
    in the unit gave 834 segments for ms data and 20,000 for ns data."""
    counts = []
    for mul in (1, 1_000_000):
        with Timelog(maintenance="disabled") as log, warnings.catch_warnings():
            warnings.simplefilter("ignore")   # the unit warning is not under test here
            ts = array.array("q", [(_T0 + i * _HOUR) * mul for i in range(20_000)])
            log.bulk_append(ts, [None] * len(ts))
            counts.append(_segments_after(log))
    assert max(counts) <= 2 * min(counts), f"F-216: ms and ns data took {counts} L1 segments"
    assert max(counts) <= 2


def _w_append(log): log.append(_NS, None)                       # noqa: E704
def _w_append_kw(log): log.append(None, ts=_NS)                 # noqa: E704
def _w_setitem(log): log[_NS] = None                            # noqa: E704
def _w_extend_pairs(log): log.extend([(_NS, None)])             # noqa: E704
def _w_extend_lists(log): log.extend([_NS], [None])             # noqa: E704
def _w_extend_tuple(log): _CTimelog.extend(log, [(_NS, None)])  # noqa: E704
def _w_bulk(log): log.bulk_append(array.array("q", [_NS]), [None])  # noqa: E704


@pytest.mark.parametrize("write", [_w_append, _w_append_kw, _w_setitem, _w_extend_pairs, _w_extend_lists,
                                   _w_extend_tuple, _w_bulk], ids=lambda f: f.__name__[3:])
def test_f216_ns_timestamps_warn_once_at_the_callers_line(write):
    """F-216: a log whose time_unit was not passed warns once, at the caller's
    line, when a timestamp looks like ns since 1970; the record is stored and
    a second such write is silent. A closed log raises first and warns not."""
    line = inspect.getsourcelines(write)[1]
    with Timelog(maintenance="disabled") as log, warnings.catch_warnings(record=True) as rec:
        warnings.simplefilter("always")
        write(log)
        write(log)
        assert len(log) == 2
    got = [(w.category, w.filename, w.lineno) for w in rec]
    assert got == [(UserWarning, __file__, line)], got
    assert "looks like nanoseconds since 1970" in str(rec[0].message)
    assert "time_unit='ns'" in str(rec[0].message)
    log = Timelog(maintenance="disabled")
    log.close()
    with warnings.catch_warnings(record=True) as rec, pytest.raises(TimelogError):
        warnings.simplefilter("always")
        write(log)
    assert rec == []


def test_f216_a_refused_timestamp_does_not_spend_the_warning():
    with Timelog(maintenance="disabled", min_ts=2 * _NS) as log, warnings.catch_warnings(record=True) as rec:
        warnings.simplefilter("always")
        with pytest.raises(ValueError):
            log.append(_NS, None)
        assert rec == []
        log.append(2 * _NS, None)
        assert [w.category for w in rec] == [UserWarning]


def test_f216_no_unit_warning_when_time_unit_was_passed():
    """F-216: a unit passed explicitly is never second-guessed, and ms data
    never warns: 253,402,300,799,999 (9999-12-31T23:59:59.999) stays silent in
    a default log. TL_TS_MAX, which 1.4 took as a sentinel, raises (D5)."""
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        for unit in ("ms", "ns"):
            with Timelog(maintenance="disabled", time_unit=unit) as log:
                log.append(_NS, None)
        with Timelog(maintenance="disabled") as log:
            for ts in (_T0, 253_402_300_799_999):
                log.append(ts, None)
            with pytest.raises(ValueError, match="TL_TS_MAX"):
                log.append(_TS_MAX, None)
            assert len(log) == 2


def test_f216_the_sentinel_at_ts_max_minus_1_does_not_spend_the_warning():
    """F-216, D5: the ValueError of TL_TS_MAX advises TL_TS_MAX - 1 as the far
    future sentinel. It stays silent under -W error, a later real ns write still
    warns, and the value below it is not exempt."""
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        log = Timelog(maintenance="disabled")
        log.append(_TS_MAX - 1, "far future")
        assert len(log) == 1
    with warnings.catch_warnings(record=True) as rec:
        warnings.simplefilter("always")
        log.append(_NS, None)
        assert len(rec) == 1 and "nanoseconds" in str(rec[0].message)
        log.close()
    with warnings.catch_warnings(record=True) as rec, Timelog(maintenance="disabled") as log:
        warnings.simplefilter("always")
        log.append(_TS_MAX - 2, None)
    assert len(rec) == 1


def _d_range(log): log.delete_range(0, _NS)          # noqa: E704
def _d_before(log): log.delete_before(_NS)           # noqa: E704
def _d_delete(log): log.delete(0, _NS)               # noqa: E704
def _d_point(log): log.delete(_NS)                   # noqa: E704
def _d_cutoff(log): log.cutoff(_NS)                  # noqa: E704
def _d_slice(log): del log[0:_NS]                    # noqa: E704
def _d_item(log): del log[_NS]                       # noqa: E704


@pytest.mark.parametrize("delete", [_d_range, _d_before, _d_delete, _d_point, _d_cutoff, _d_slice, _d_item],
                         ids=lambda f: f.__name__[3:])
def test_f338_a_doubtful_delete_bound_warns_once_at_the_callers_line(delete):
    """F-338 (RC-M7-UNIT-DELETE): the unit hint ran on written timestamps only, so a cutoff in ns on a log without
    time_unit removed every row unwarned. A real bound of a delete that is not empty now warns as a write does, at the
    caller's line through the facade's frames, and the delete is applied. Under -W error it raises, deleting nothing."""
    line = inspect.getsourcelines(delete)[1]
    with Timelog(maintenance="disabled") as log, warnings.catch_warnings(record=True) as rec:
        log.append(1, "a")
        warnings.simplefilter("always")
        delete(log)
        delete(log)
        assert list(log) == ([(1, "a")] if delete in (_d_point, _d_item) else [])
    assert [(w.category, w.filename, w.lineno) for w in rec] == [(UserWarning, __file__, line)]
    assert "looks like nanoseconds since 1970" in str(rec[0].message)
    with Timelog(maintenance="disabled") as log, warnings.catch_warnings():
        log.append(1, "a")
        warnings.simplefilter("error")
        with pytest.raises(UserWarning, match="looks like nanoseconds"):
            delete(log)
        assert list(log) == [(1, "a")]


def test_f338_no_hint_for_an_open_end_the_sentinel_or_an_empty_range():
    """F-338: TL_TS_MAX as an end, TL_TS_MAX - 1, TL_TS_MIN, an omitted bound and an empty range are not unit
    mistakes: none warns or spends the hint, so a later ns write still warns."""
    with Timelog(maintenance="disabled") as log, warnings.catch_warnings(record=True) as rec:
        warnings.simplefilter("error")
        for ts in (1, 2, 3, _TS_MAX - 1):
            log.append(ts, None)
        del log[_TS_MAX - 1]
        log.delete(_TS_MAX - 1)
        log.delete_range(3, _TS_MAX)
        log.delete_range(_NS, _NS)
        log.delete_range(-(1 << 63), 2)
        del log[2:]
        log.delete_before(_TS_MAX)
        del log[:]
        assert len(log) == 0
        warnings.simplefilter("always")
        log.append(_NS, None)
    assert [w.category for w in rec] == [UserWarning]


# F-213: the six adaptive settings that do nothing until 2.0, with a valid value each
_DEAD = {"alpha": 0.5, "warmup_flushes": 3, "stale_flushes": 2, "hysteresis_pct": 50,
         "failure_backoff_threshold": 1, "failure_backoff_pct": 50}


@pytest.mark.parametrize("flat", [False, True], ids=["dict", "flat"])
@pytest.mark.parametrize("key", sorted(_DEAD))
def test_f213_old_adaptive_settings_warn_and_change_nothing(key, flat):
    """F-213: alpha, the warm-up, stale and hysteresis settings and the failure
    backoff do nothing since 1.5: each warns once at the caller's line, as a
    flat keyword or a key of adaptive=, and the window stays what it is
    without it."""
    with Timelog(maintenance="disabled", adaptive={"target_records": 5000}) as log:
        want = _window_after(log)
    kw = ({"adaptive": {"target_records": 5000}, "adaptive_" + key: _DEAD[key]} if flat
          else {"adaptive": {"target_records": 5000, key: _DEAD[key]}})
    text = (f"adaptive_{key} -> adaptive={{'{key}': ...}}, which does nothing since 1.5" if flat
            else f"adaptive['{key}'] does nothing since 1.5")
    with pytest.warns(DeprecationWarning, match=re.escape(text)) as rec:
        log = Timelog(maintenance="disabled", **kw)
    assert [w.filename for w in rec if issubclass(w.category, DeprecationWarning)] == [__file__]
    with log:
        assert _window_after(log) == want


def test_f213_the_dead_key_scan_never_iterates_the_callers_dict():
    """F-213, F-004: the facade looks the six keys up in adaptive=; iterating
    it raised 'dictionary changed size during iteration' when another thread
    changed the dict during the constructor (free-threaded 3.14t)."""
    class NoIter(dict):
        def __iter__(self):
            raise AssertionError("the caller's adaptive dict was iterated")

    with pytest.warns(DeprecationWarning, match=re.escape("adaptive['alpha'] does nothing since 1.5")):
        Timelog(maintenance="disabled", adaptive=NoIter(target_records=5000, alpha=0.5)).close()


def _warnings(call):
    """The categories of every warning call emits."""
    with warnings.catch_warnings(record=True) as rec:
        warnings.simplefilter("always")
        call()
    return [w.category for w in rec]


def test_f213_reopen_warns_once_and_arms_the_unit_warning():
    """F-213 (cp6d-b-3): reopen() warns for the deprecated settings it passes,
    not again for those the log was opened with: reopen() and
    configure(memtable_max_bytes=...) warn nothing, reopen(adaptive_alpha=...)
    once. F-216: reopen() arms the unit warning again, so ns data warns once
    more after it."""
    with pytest.warns(DeprecationWarning):
        log = Timelog(maintenance="disabled", adaptive={"target_records": 100, "alpha": 0.5})
    log.close()
    assert _warnings(log.reopen) == []
    log.close()
    assert _warnings(lambda: log.reopen(adaptive_alpha=0.3)) == [DeprecationWarning]
    log.close()
    assert _warnings(lambda: log.configure(memtable_max_bytes=1 << 20)) == []
    log.close()

    log = Timelog(maintenance="disabled")
    assert _warnings(lambda: (log.append(_NS, None), log.append(_NS, None))) == [UserWarning]
    log.close()
    assert _warnings(log.reopen) == []
    assert _warnings(lambda: (log.append(_NS, None), log.append(_NS, None))) == [UserWarning]
    log.close()


# =============================================================================
# Category 1: adaptive dict kwarg
# =============================================================================


class TestAdaptiveDict:
    """Test adaptive={...} grouped kwarg."""

    def test_adaptive_dict_basic(self):
        """adaptive dict with target_records enables adaptive mode."""
        with Timelog(adaptive={"target_records": 5000}) as log:
            log.append(1, "a")
            assert list(log) == [(1, "a")]

    def test_adaptive_dict_all_keys(self):
        """All 10 adaptive keys are accepted; the six that do nothing warn (F-213)."""
        with pytest.warns(DeprecationWarning, match="does nothing since 1.5"), Timelog(
                maintenance="disabled", adaptive={
            "target_records": 5000,
            "min_window": 100,
            "max_window": 100000,
            "hysteresis_pct": 10,
            "window_quantum": 1000,
            "alpha": 0.5,
            "warmup_flushes": 3,
            "stale_flushes": 10,
            "failure_backoff_threshold": 5,
            "failure_backoff_pct": 20,
        }) as log:
            assert _window_after(log) == 5000

    def test_adaptive_none_accepted(self):
        """adaptive=None is the same as omitting it: the default picker."""
        with Timelog(maintenance="disabled", adaptive=None) as log:
            assert _window_after(log) == 65_536

    def test_adaptive_empty_dict(self):
        """Empty adaptive dict is valid (all defaults: the default picker)."""
        with Timelog(maintenance="disabled", adaptive={}) as log:
            assert _window_after(log) == 65_536

    def test_adaptive_unknown_key_rejected(self):
        """Unknown key in adaptive dict raises ValueError."""
        with pytest.raises(ValueError, match="Unknown key.*bogus.*adaptive"):
            Timelog(adaptive={"bogus": 42})

    def test_adaptive_non_string_key_rejected(self):
        """Non-string keys in adaptive dict raise TypeError."""
        with pytest.raises(TypeError, match="adaptive keys must be str"):
            Timelog(adaptive={1: 2})

    def test_adaptive_not_dict_rejected(self):
        """Non-dict adaptive raises TypeError, also next to a flat keyword the facade folds into it (F-124)."""
        with pytest.raises(TypeError, match="adaptive must be a dict"):
            Timelog(adaptive="oops")
        with pytest.warns(DeprecationWarning), pytest.raises(TypeError, match="adaptive must be a dict"):
            Timelog(adaptive="oops", adaptive_alpha=0.5)

    def test_adaptive_not_dict_list_rejected(self):
        """List adaptive raises TypeError."""
        with pytest.raises(TypeError, match="adaptive must be a dict"):
            Timelog(adaptive=[1, 2, 3])

    def test_adaptive_conflict_raises(self):
        """Flat kwarg + same key in dict is an error."""
        with pytest.warns(DeprecationWarning), pytest.raises(
                ValueError, match=re.escape("Cannot specify both adaptive_target_records and "
                                            "adaptive={'target_records': ...}")):
            Timelog(
                adaptive_target_records=5000,
                adaptive={"target_records": 5000},
            )

    def test_adaptive_flat_still_works(self):
        """Flat adaptive_* kwargs continue to work (backward compat)."""
        with pytest.warns(DeprecationWarning), Timelog(maintenance="disabled", adaptive_target_records=5000) as log:
            assert _window_after(log) == 5000

    @pytest.mark.parametrize("val", [float("nan"), float("inf"), float("-inf")])
    def test_adaptive_alpha_non_finite_rejected_flat(self, val):
        """adaptive_alpha rejects NaN/Inf (flat kwarg)."""
        with pytest.warns(DeprecationWarning), pytest.raises(ValueError, match=r"adaptive\['alpha'\] must be finite"):
            Timelog(adaptive_alpha=val)

    @pytest.mark.parametrize("val", [float("nan"), float("inf"), float("-inf")])
    def test_adaptive_alpha_non_finite_rejected_dict(self, val):
        """adaptive alpha rejects NaN/Inf (dict kwarg); it does nothing, so it warns first (F-213)."""
        with pytest.warns(DeprecationWarning), pytest.raises(ValueError, match=r"adaptive\['alpha'\] must be finite"):
            Timelog(adaptive={"alpha": val})

    def test_f118_adaptive_window_follows_density_then_freezes(self):
        """F-118, CP6d: adaptive sizing works end to end. The first compaction
        moves the window to the data's (one record per 10 units, target 1,000:
        about 10,000), and the estimate at the warm-up's end (16 windows'
        worth, 16,000 records) freezes the grid: records at another density
        then keep the window (invariant 9). An estimate never made, a window
        never committed and a grid never frozen each passed every Python test."""
        with Timelog(maintenance="disabled", window_size=5000,
                     adaptive={"target_records": 1000}) as log:
            for t in range(0, 160_000, 10):
                log.append(t, t)
            log.flush()
            log.compact()
            while log.maint_step():
                pass
            s = log.stats()
            assert s["storage"]["segments_l1"] > 0, "trigger not reached: no L1 segment"
            window = s["adaptive"]["window"]
            assert window != 5000                 # moved off the configured window
            for t in range(160_000, 2_560_000, 150):  # a provisional grid would take 150,000
                log.append(t, t)
            log.flush()
            log.compact()
            while log.maint_step():
                pass
            assert log.stats()["adaptive"]["window"] == window
            assert len(log) == 32_000


# =============================================================================
# Category 2: compaction dict kwarg
# =============================================================================


class TestCompactionDict:
    """Test compaction={...} grouped kwarg."""

    def test_compaction_dict_all_keys(self):
        """All 3 compaction keys are accepted."""
        with Timelog(compaction={
            "target_bytes": 1048576,
            "max_inputs": 4,
            "max_windows": 8,
        }) as log:
            log.append(1, "a")
            assert len(log) == 1

    def test_compaction_none_accepted(self):
        """compaction=None is accepted."""
        with Timelog(compaction=None) as log:
            log.append(1, "a")
            assert len(log) == 1

    def test_compaction_empty_dict(self):
        """Empty compaction dict is valid."""
        with Timelog(compaction={}) as log:
            log.append(1, "a")
            assert len(log) == 1

    def test_compaction_unknown_key_rejected(self):
        """Unknown key in compaction dict raises ValueError."""
        with pytest.raises(ValueError, match="Unknown key.*bogus.*compaction"):
            Timelog(compaction={"bogus": 42})

    def test_compaction_non_string_key_rejected(self):
        """Non-string keys in compaction dict raise TypeError."""
        with pytest.raises(TypeError, match="compaction keys must be str"):
            Timelog(compaction={1: 2})

    def test_compaction_not_dict_rejected(self):
        """Non-dict compaction raises TypeError."""
        with pytest.raises(TypeError, match="compaction must be a dict"):
            Timelog(compaction=123)

    def test_compaction_conflict_raises(self):
        """Flat kwarg + same key in dict is an error."""
        with pytest.warns(DeprecationWarning), pytest.raises(
                ValueError, match=re.escape("Cannot specify both compaction_target_bytes and "
                                            "compaction={'target_bytes': ...}")):
            Timelog(
                compaction_target_bytes=1048576,
                compaction={"target_bytes": 1048576},
            )

    def test_compaction_flat_still_works(self):
        """Flat compaction kwargs continue to work."""
        with pytest.warns(DeprecationWarning), Timelog(compaction_target_bytes=1048576) as log:
            log.append(1, "a")
            assert len(log) == 1


# =============================================================================
# Category 3: Both dicts together
# =============================================================================


class TestBothDicts:
    """Test using adaptive and compaction dicts simultaneously."""

    def test_both_dicts_together(self):
        """Both dict kwargs can be used at the same time."""
        with Timelog(
            maintenance="disabled",
            adaptive={"target_records": 5000, "max_window": 100_000},
            compaction={"target_bytes": 1048576},
        ) as log:
            assert _window_after(log) == 5000

    def test_mixed_dict_and_flat(self):
        """Dict for one group, flat kwargs for the other."""
        with pytest.warns(DeprecationWarning), Timelog(
            maintenance="disabled",
            adaptive={"target_records": 5000},
            compaction_target_bytes=1048576,
        ) as log:
            assert _window_after(log) == 5000


# =============================================================================
# Category 3b: Validation edge cases
# =============================================================================


class TestValidation:
    """Validate numeric edge cases and sentinel handling."""

    @pytest.mark.parametrize("val", [float("nan"), float("inf"), float("-inf")])
    def test_delete_debt_threshold_non_finite_rejected(self, val):
        """delete_debt_threshold rejects NaN/Inf."""
        with pytest.raises(ValueError, match="delete_debt_threshold must be finite"):
            Timelog(delete_debt_threshold=val)

    def test_memtable_max_bytes_negative_rejected(self):
        """Negative Py_ssize_t values are invalid (no -1 sentinel)."""
        with pytest.raises(ValueError, match="memtable_max_bytes must be >= 0"):
            Timelog(memtable_max_bytes=-1)

    def test_adaptive_target_records_negative_rejected_dict(self):
        """Adaptive target_records rejects negative values from dict."""
        with pytest.raises(ValueError, match=r"adaptive\['target_records'\] must be >= 0"):
            Timelog(adaptive={"target_records": -1})

    @pytest.mark.filterwarnings("ignore::DeprecationWarning")   # hysteresis_pct does nothing (F-213)
    @pytest.mark.parametrize("bad, good, name", [
        ({"target_page_bytes": 255}, {"target_page_bytes": 256}, "target_page_bytes"),
        ({"memtable_max_bytes": 255}, {"memtable_max_bytes": 256}, "memtable_max_bytes"),
        ({"ooo_budget_bytes": 255}, {"ooo_budget_bytes": 256}, "ooo_budget_bytes"),
        ({"sealed_max_runs": 65537}, {"sealed_max_runs": 65536}, "sealed_max_runs"),
        ({"adaptive": {"target_records": 10, "hysteresis_pct": 101}},
         {"adaptive": {"target_records": 10, "hysteresis_pct": 100}}, "hysteresis_pct"),
        ({"adaptive": {"target_records": 10, "min_window": 6, "max_window": 5}},
         {"adaptive": {"target_records": 10, "min_window": 5, "max_window": 5}}, "min_window"),
    ])
    def test_f125_tl_open_rejection_names_the_rule(self, bad, good, name):
        """The rules only tl_open checks, named at the bound it uses; 1.4.0 said 'invalid argument'."""
        with pytest.raises(ValueError, match=rf"^Timelog\(\): invalid configuration: .*\b{name}\b"):
            Timelog(maintenance="disabled", **bad)
        Timelog(maintenance="disabled", **good).close()

    @pytest.mark.filterwarnings("ignore::DeprecationWarning")   # six of the keys do nothing (F-213)
    @pytest.mark.parametrize("name", sorted(_FLAT_KW))
    def test_f125_value_errors_use_the_dict_spelling(self, name):
        """1.4.0 named adaptive={'hysteresis_pct': -1} adaptive_hysteresis_pct, a deprecated keyword."""
        group, key, _ = _FLAT_KW[name]
        spelled = re.escape(f"{group}['{key}'] must be")
        with pytest.raises(ValueError, match=spelled):
            Timelog(**{group: {key: -1}})
        with pytest.warns(DeprecationWarning), pytest.raises(ValueError, match=spelled):
            Timelog(**{name: -1})                    # folded into the dict by the facade (F-124)


# =============================================================================
# Category 3c: deprecated flat keywords (F-124)
# =============================================================================


@pytest.mark.parametrize("name", sorted(_FLAT_KW))
def test_f124_flat_keyword_warns_at_the_caller(name):
    """One DeprecationWarning per call, at this file's line; the value still reaches the engine. 1.4.0 was silent."""
    group, key, value = _FLAT_KW[name]
    with warnings.catch_warnings(record=True) as seen:
        warnings.simplefilter("always")
        Timelog(maintenance="disabled", **{name: value}).close()
        with pytest.raises(ValueError):              # the engine's range check sees the value
            Timelog(maintenance="disabled", **{name: -1})
    assert [(w.category, w.filename) for w in seen] == [(DeprecationWarning, __file__)] * 2
    assert f"{name} -> {group}={{'{key}': ...}}" in str(seen[0].message)


def test_f124_presets_and_reopen_warn_at_the_caller():
    """skip_file_prefixes: the warning names the caller's line, through a preset, reopen() and configure()."""
    with pytest.warns(DeprecationWarning) as seen:
        log = Timelog.for_bulk_ingest(adaptive_target_records=5000)
        log.close()
        log.reopen(compaction_target_bytes=1 << 20)
        log.close()
        log.configure(max_compaction_inputs=4)
        log.close()
    assert [(w.category, w.filename) for w in seen] == [(DeprecationWarning, __file__)] * 3


def test_f124_error_filter_turns_a_flat_keyword_into_an_exception():
    """A -W error run finds every use: 1.4.0 constructed silently."""
    with warnings.catch_warnings():
        warnings.simplefilter("error", DeprecationWarning)
        with pytest.raises(DeprecationWarning, match=re.escape("adaptive_alpha -> adaptive={'alpha': ...}")):
            Timelog(adaptive_alpha=0.5)

# =============================================================================
# Category 4: Preset constructors
# =============================================================================


class TestPresets:
    """Test for_streaming, for_bulk_ingest, for_low_latency classmethods."""

    def test_for_streaming_creates_timelog(self):
        """for_streaming() returns a working Timelog."""
        with Timelog.for_streaming() as log:
            log.append(1, "a")
            log.append(2, "b")
            assert list(log) == [(1, "a"), (2, "b")]

    def test_for_streaming_with_overrides(self):
        """for_streaming() accepts overrides."""
        with Timelog.for_streaming(time_unit="us") as log:
            assert (log.time_unit, log.maintenance_mode) == ("us", "background")

    def test_for_bulk_ingest_creates_timelog(self):
        """for_bulk_ingest() returns a working Timelog."""
        with Timelog.for_bulk_ingest() as log:
            for i in range(100):
                log.append(i, f"val_{i}")
            log.flush()
            assert len(list(log)) == 100

    def test_for_bulk_ingest_with_overrides(self):
        """for_bulk_ingest() accepts overrides."""
        with Timelog.for_bulk_ingest(time_unit="ns") as log:
            assert (log.time_unit, log.maintenance_mode) == ("ns", "disabled")

    def test_for_low_latency_creates_timelog(self):
        """for_low_latency() returns a working Timelog."""
        with Timelog.for_low_latency() as log:
            log.append(1, "a")
            assert list(log) == [(1, "a")]

    def test_for_low_latency_with_overrides(self):
        """for_low_latency() accepts overrides."""
        with Timelog.for_low_latency(time_unit="s") as log:
            assert (log.time_unit, log.busy_policy) == ("s", "raise")

    def test_preset_returns_timelog_instance(self):
        """All presets return Timelog (subclass) instances."""
        for factory in [Timelog.for_streaming, Timelog.for_bulk_ingest,
                        Timelog.for_low_latency]:
            with factory() as log:
                assert isinstance(log, Timelog)

    def test_preset_override_maintenance(self):
        """Presets allow overriding maintenance mode."""
        with Timelog.for_streaming(maintenance="disabled") as log:
            assert log.maintenance_mode == "disabled"

    def test_f137_presets_pass_their_kwargs(self):
        """F-137: each preset passes exactly its documented kwargs, and an
        override wins. A preset that lost its 16 MiB memtable passed every
        test."""
        seen = []

        class Recorder(Timelog):
            def __init__(self, **kw):
                seen.append(kw)
                super().__init__(**kw)

        expected = {
            "for_streaming": {"maintenance": "background", "busy_policy": "flush"},
            "for_bulk_ingest": {"maintenance": "disabled", "busy_policy": "flush",
                                "memtable_max_bytes": 16 * 1024 * 1024},
            "for_low_latency": {"maintenance": "background", "busy_policy": "raise",
                                "memtable_max_bytes": 256 * 1024, "sealed_wait_ms": 0},
        }
        for name, kwargs in expected.items():
            getattr(Recorder, name)().close()
            assert seen.pop() == kwargs, name
        Recorder.for_bulk_ingest(memtable_max_bytes=4096, time_unit="ns").close()
        assert seen.pop() == {"maintenance": "disabled", "busy_policy": "flush",
                              "memtable_max_bytes": 4096, "time_unit": "ns"}

    def test_f118_for_streaming_worker_flushes_on_its_own(self):
        """F-118: the background worker flushes with no flush() call. A worker
        that never flushed passed every Python test. Liveness poll, up to 10 s;
        it takes milliseconds."""
        with Timelog.for_streaming(memtable_max_bytes=64 * 1024) as log:
            for t in range(10_000):              # 2 seals; the queue never fills
                log.append(t, t)
            deadline = time.monotonic() + 10
            while (log.stats()["operational"]["flushes_total"] == 0
                   and time.monotonic() < deadline):
                time.sleep(0.01)
            assert log.stats()["operational"]["flushes_total"] > 0
            assert len(log) == 10_000

    def test_preset_with_dict_kwargs(self):
        """Presets accept dict kwargs too."""
        with Timelog.for_streaming(
            compaction={"target_bytes": 1048576}
        ) as log:
            log.append(1, "a")
            assert (len(log), log.busy_policy) == (1, "flush")
