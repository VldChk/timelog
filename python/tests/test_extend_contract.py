"""The extend() contract: what a bad row, an invalid timestamp and an error after a commit do (F-007, F-019, F-128)."""
from __future__ import annotations

import datetime
import gc
import time
import tracemalloc
import warnings

import pytest

from timelog import Timelog, TimelogBusyError, TimelogError, _timelog

try:
    import numpy as np
except ImportError:
    np = None

NOTE = ("extend(): {} record(s) from this iterable were committed before this error; "
        "later records were not inserted")


def rows(n, start=100):
    return [(start + i, i) for i in range(n)]


@pytest.mark.parametrize("row", [(2**63 - 1, "x"), [2**63 - 1, "x"]], ids=["tuple", "list"])
def test_f010_raw_extend_names_the_limit_at_ts_max(row):
    """D5: the facade raises first, so only the raw type's extend reaches its own check; the engine's TL_EINVAL would
    refuse the record too, without naming the limit."""
    log = _timelog.Timelog(maintenance="disabled")
    with pytest.raises(ValueError, match="TL_TS_MAX"):
        log.extend([(1, "a"), row])
    log.close()


class TestValidateFirst:
    def test_f007_list_with_a_floor_violation_inserts_nothing(self):
        log = Timelog(min_ts=100, maintenance="disabled")
        batch = rows(5000) + [(99, "x")]   # min_ts - 1, the edge: 50 let a check of ts < lo - 1 pass (F-378)
        with pytest.raises(ValueError, match="min_ts"):
            log.extend(batch)
        assert len(log) == 0          # 1.4.0: 4,096 rows already committed
        batch[-1] = (150, "x")
        log.extend(batch)             # the natural retry
        assert len(log) == 5001       # 1.4.0: 9,097 (4,096 duplicates)
        log.close()

    def test_f007_dual_form_with_a_floor_violation_inserts_nothing(self):
        log = Timelog(min_ts=100, maintenance="disabled")
        with pytest.raises(ValueError, match="min_ts"):
            log.extend([ts for ts, _ in rows(5000)] + [99], list(range(5001)))   # min_ts - 1 (F-378)
        assert len(log) == 0
        log.close()

    def test_f007_non_pair_inserts_nothing(self):
        log = Timelog(min_ts=100, maintenance="disabled")
        with pytest.raises(ValueError, match=r"\(ts, obj\) pairs"):
            log.extend(rows(5000) + [(1, 2, 3)])
        assert len(log) == 0
        log.close()

    def test_f007_iterator_error_after_a_commit_carries_the_committed_count(self):
        log = Timelog(min_ts=100, maintenance="disabled")

        def gen():
            yield from rows(3000)
            yield (50, "x")
        with pytest.raises(ValueError, match="min_ts") as ei:
            log.extend(gen())
        assert len(log) == 2048, "trigger not reached: no chunk was committed before the error"
        assert ei.value.__notes__ == [NOTE.format(2048)]
        log.close()

    @pytest.mark.parametrize("shape", ["list", "generator"])
    def test_f007_busy_raise_stores_the_whole_input_then_raises_once(self, shape):
        # Guards F-091 from Python: the binding test named for it never produces EBUSY (F-136).
        log = Timelog(maintenance="disabled", busy_policy="raise", memtable_max_bytes=64 * 1024,
                      sealed_max_runs=1)
        batch = rows(200_000, start=0)
        with pytest.raises(TimelogBusyError, match="All records were committed"):
            log.extend(batch if shape == "list" else (r for r in batch))
        assert log.busy_events > 1, "trigger not reached: fewer than two busy chunks"
        assert len(log) == 200_000
        log.close()


def float_row(i):
    return (time.time() + i, i)            # epoch seconds, the most common first mistake


def datetime_row(i):
    return (datetime.datetime(2026, 1, 1) + datetime.timedelta(seconds=i), i)


def dict_row(i):
    return {"ts": i, "value": i}           # unpacks to its two keys


class MyDatetime(datetime.datetime):
    pass


def skipped(log):
    """extend_skipped without the property's DeprecationWarning (F-224)."""
    return log.stats()["operational"]["extend_skipped"]


def outcome(call):
    """None when call() returns, else the type of the exception it raised."""
    try:
        call()
    except Exception as exc:
        return type(exc)
    return None


# Each kind of timestamp with what append() does with it under min_ts=100: None stores it, else the exception type.
KINDS = [
    pytest.param(500, None, id="int"),
    pytest.param(np.int64(100) if np else None, None, id="numpy-int64",   # the floor itself: a converted row
                 marks=pytest.mark.skipif(np is None, reason="numpy is not installed: no numpy.int64 to pass")),
    pytest.param(True, TypeError, id="bool"),
    pytest.param(1.5, TypeError, id="float"),
    pytest.param("500", TypeError, id="str"),
    pytest.param(None, TypeError, id="None"),
    pytest.param(datetime.datetime(2026, 1, 1), TypeError, id="datetime"),
    pytest.param(2**63, OverflowError, id="above-int64"),
    pytest.param(-(2**63) - 1, OverflowError, id="below-int64"),
    pytest.param(50, ValueError, id="below-min_ts"),
    pytest.param(2**63 - 1, ValueError, id="TL_TS_MAX"),   # D5: no record at TL_TS_MAX
]


class TestLikeAppend:
    @pytest.mark.parametrize("shape", ["list", "iterator", "two-argument"])
    @pytest.mark.parametrize("value,expected", KINDS)
    def test_f019_extend_raises_what_append_raises(self, value, expected, shape):
        # The owner's D2: extend() accepts or rejects a timestamp exactly as append() does. A valid row comes first,
        # so the value is the only thing that can make extend() raise.
        a = Timelog(min_ts=100, maintenance="disabled")
        b = Timelog(min_ts=100, maintenance="disabled")
        got = outcome(lambda: a.append(value, "x"))
        assert got is expected, "trigger not reached: append() did not do what this kind expects"
        args = {"list": ([(200, "ok"), (value, "x")],), "iterator": (iter([(200, "ok"), (value, "x")]),),
                "two-argument": ([200, value], ["ok", "x"])}[shape]
        assert outcome(lambda: b.extend(*args)) is got
        assert len(b) == (0 if got else 2)
        a.close()
        b.close()

    def test_f007_two_lists_of_unequal_length_store_nothing(self):
        log = Timelog(maintenance="disabled")
        with pytest.raises(ValueError, match="same length"):
            log.extend(list(range(3000)), ["o"] * 2999)   # past two 1,024-row chunks
        assert len(log) == 0
        log.close()

    @pytest.mark.parametrize("bad,error,match", [(1.5, TypeError, "not float"),
                                                 (2**63 - 1, ValueError, "is TL_TS_MAX")],   # D5
                             ids=["float", "TL_TS_MAX"])
    @pytest.mark.parametrize("shape", ["list", "two-argument"])
    def test_f019_one_bad_row_in_a_list_stores_nothing(self, shape, bad, error, match):
        log = Timelog(maintenance="disabled")
        batch = rows(5000) + [(bad, "bad")] + rows(5000, start=10_000)
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            with pytest.raises(error, match=match):
                if shape == "list":
                    log.extend(batch)
                else:
                    log.extend([ts for ts, _ in batch], [obj for _, obj in batch])
        assert caught == []                # no skip warning
        assert len(log) == 0
        assert skipped(log) == 0
        log.close()

    @pytest.mark.parametrize("kwargs", [{}, {"insert_on_error": False}], ids=["default", "insert_on_error=False"])
    def test_f007_an_iterator_streams_up_to_its_invalid_timestamp(self, kwargs):
        # The owner's D3: an iterator is checked and stored chunk by chunk, never read whole first.
        log = Timelog(maintenance="disabled")

        def gen():
            yield from rows(3000)
            yield (1.5, "bad")
            yield from rows(10, start=5000)
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            with pytest.raises(TypeError, match="not float") as ei:
                log.extend(gen(), **kwargs)
        assert len(log) == 2048, "no chunk was committed before the bad row: the iterator was read whole"
        assert ei.value.__notes__ == [NOTE.format(2048)]
        log.close()

    def test_f019_insert_on_error_true_skips_with_a_deprecation_warning(self):
        log = Timelog(maintenance="disabled")
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            log.extend([(1, "a"), (1.5, "b"), (2, "c")], insert_on_error=True)
        assert [w.category for w in caught] == [DeprecationWarning, RuntimeWarning]
        assert [w.filename for w in caught] == [__file__, __file__]
        assert "2.0 removes it" in str(caught[0].message)
        assert "skipped 1 record(s)" in str(caught[1].message)
        assert list(log.all()) == [(1, "a"), (2, "c")]
        assert skipped(log) == 1
        log.close()

    def test_f224_reading_extend_skipped_warns(self):
        # 2.0 removes the counter with insert_on_error; 1.4.0 and the first 1.5 drafts read it silently (CP3-B-3).
        log = Timelog(maintenance="disabled")
        with pytest.warns(DeprecationWarning, match="extend_skipped is deprecated") as caught:
            assert log.extend_skipped == 0
        assert [w.filename for w in caught] == [__file__]
        log.close()

    def test_f019_a_closed_log_raises_before_checking_a_row(self):
        # 1.4.0 raised 'closed' at once; the first 1.5 drafts skipped and counted the bad row first, then raised.
        log = Timelog(maintenance="disabled")
        log.close()
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            with pytest.raises(TimelogError, match="closed"):
                log.extend([(1, "a"), ("bad", "b")], insert_on_error=True)
        assert caught == [], [str(w.message) for w in caught]
        with pytest.warns(DeprecationWarning):
            assert log.extend_skipped == 0

    @pytest.mark.parametrize("shape", ["list", "iterator", "two-argument"])
    @pytest.mark.parametrize("value", [1.5, datetime.date(2026, 1, 1), datetime.datetime(2026, 1, 1),
                                       MyDatetime(2026, 1, 1), "5", None], ids=lambda v: type(v).__name__)
    def test_f019_append_and_extend_give_one_hint(self, value, shape):
        # One text for one value (CP3-B-13): the first 1.5 drafts gave a date the datetime hint from append() and the
        # bare index error from extend(), a datetime subclass the reverse, and a float two different hints.
        log = Timelog(maintenance="disabled")
        with pytest.raises(TypeError) as by_append:
            log.append(value, "x")
        args = {"list": ([(value, "x")],), "iterator": (iter([(value, "x")]),),
                "two-argument": ([value], ["x"])}[shape]
        with pytest.raises(TypeError) as by_extend:
            log.extend(*args)
        assert str(by_extend.value) == str(by_append.value)
        log.close()

    def test_f019_insert_on_error_false_warns_and_raises_like_the_default(self):
        log = Timelog(maintenance="disabled")
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            with pytest.raises(TypeError, match="not float"):
                log.extend([(1, "a"), (1.5, "b"), (2, "c")], insert_on_error=False)
        assert [w.category for w in caught] == [DeprecationWarning]
        assert caught[0].filename == __file__
        assert len(log) == 0
        log.close()


class TestInvalidTimestamps:
    @pytest.mark.parametrize("make,match", [(float_row, "not float"), (datetime_row, "for a datetime"),
                                            (dict_row, "cannot be interpreted as an integer")],
                             ids=["float", "datetime", "dict"])
    @pytest.mark.parametrize("shape", ["list", "iterator"])
    def test_f019_nothing_valid_raises(self, make, match, shape):
        log = Timelog(maintenance="disabled")
        batch = [make(i) for i in range(1000)]
        with pytest.raises(TypeError, match=match):
            log.extend(batch if shape == "list" else iter(batch))
        assert len(log) == 0
        assert skipped(log) == 0
        log.close()


class TestDualForm:
    @pytest.mark.parametrize("objects", ["ab", b"ab", bytearray(b"ab")], ids=["str", "bytes", "bytearray"])
    def test_f133_text_objects_container_rejected(self, objects):
        # F-133 item 9 (its spec puts it in this unit): bulk_append rejects these too; 1.4.0 stored one row per char.
        log = Timelog(maintenance="disabled")
        with pytest.raises(TypeError, match="not str/bytes"):
            log.extend([1, 2], objects)
        assert len(log) == 0
        log.close()


class TestSkipsBeforeAnAbort:
    @pytest.mark.parametrize("shape", ["list", "generator"])
    def test_f128_skips_before_an_abort_are_counted(self, shape):
        log = Timelog(min_ts=10)
        batch = [("bad", 1), ("bad", 2), (50, "ok"), (5, "low")]
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            with pytest.raises(ValueError, match="min_ts"):
                log.extend(batch if shape == "list" else (r for r in batch), insert_on_error=True)
        assert skipped(log) == 2     # 1.4.0: 0
        assert [w.category for w in caught] == [DeprecationWarning, RuntimeWarning]
        assert len(log) == 0
        log.close()


class TestMemory:
    def test_f223_two_argument_extend_holds_only_the_timestamps(self):
        # Checking a sized input whole holds it for the call (D3). extend(timestamps, objects) holds the checked
        # timestamps, the caller's ints: tracemalloc's transient peak (the engine's buffers are outside it) was 8 B per
        # row on 3.13 and 15 on 3.14t; the first 1.5 drafts held a new pair per row, 65 and 80 (CP3-B-2).
        n = 100_000
        timestamps, objects = list(range(n)), [object() for _ in range(n)]
        log = Timelog(maintenance="disabled", memtable_max_bytes=1 << 30)
        gc.collect()
        tracemalloc.start()
        try:
            base = tracemalloc.get_traced_memory()[0]
            log.extend(timestamps, objects)
            peak = tracemalloc.get_traced_memory()[1] - base
        finally:
            tracemalloc.stop()
        assert len(log) == n, "trigger not reached: the rows were not stored"
        assert peak / n < 24, f"{peak / n:.1f} B per row held during extend(timestamps, objects)"
        log.close()
