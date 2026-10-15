"""The extend() contract: what a bad row, an invalid timestamp and an error after a commit do (F-007, F-019, F-128)."""
from __future__ import annotations

import datetime
import time
import warnings

import pytest

from timelog import Timelog, TimelogBusyError

NOTE = ("extend(): {} record(s) from this iterable were committed before this error; "
        "later records were not inserted")


def rows(n, start=100):
    return [(start + i, i) for i in range(n)]


class TestValidateFirst:
    def test_f007_list_with_a_floor_violation_inserts_nothing(self):
        log = Timelog(min_ts=100, maintenance="disabled")
        batch = rows(5000) + [(50, "x")]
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
            log.extend([ts for ts, _ in rows(5000)] + [50], list(range(5001)))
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
        assert log.extend_skipped == 0     # the exception is the signal
        log.close()

    def test_f019_partial_skip_gives_one_future_warning_at_the_caller(self):
        log = Timelog(maintenance="disabled")
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            log.extend([(1, "a"), (1.5, "b")])
        assert [w.category for w in caught] == [FutureWarning]
        assert caught[0].filename == __file__
        msg = str(caught[0].message)
        assert "skipped 1 record(s)" in msg and "not float" in msg and "2.0 will raise" in msg
        assert len(log) == 1
        assert log.extend_skipped == 1
        log.close()

    def test_f019_insert_on_error_true_keeps_skipping(self):
        log = Timelog(maintenance="disabled")
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            log.extend([float_row(i) for i in range(1000)], insert_on_error=True)
        assert [w.category for w in caught] == [RuntimeWarning]
        assert caught[0].filename == __file__
        assert len(log) == 0
        assert log.extend_skipped == 1000
        log.close()

    def test_f019_insert_on_error_false_raises_at_the_first_bad_row(self):
        log = Timelog(maintenance="disabled")

        def gen():
            yield from rows(3000)
            yield (1.5, "bad")
            yield from rows(10, start=5000)
        with pytest.raises(TypeError, match="not float"):
            log.extend(gen(), insert_on_error=False)
        assert len(log) == 0
        assert log.extend_skipped == 0
        log.extend(iter(rows(3000)), insert_on_error=False)   # an iterator is validated whole, then stored
        assert len(log) == 3000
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
        assert log.extend_skipped == 2     # 1.4.0: 0
        assert [w.category for w in caught] == [RuntimeWarning]
        assert len(log) == 0
        log.close()
