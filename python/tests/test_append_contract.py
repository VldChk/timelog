"""Characterization tests for the facade `append` contract — written FIRST against
the CURRENT Python override, so they form the regression net for folding append into C
(idea 3). They pin every behavior the fold must preserve EXACTLY: all 3 signatures,
auto-timestamp, bool rejection on the append path, the min_ts guard (incl. parity with
extend), overflow, and arity/keyword errors. These must pass on the current facade and
stay passing after the fold.
"""
from __future__ import annotations
import array
import inspect
import re
import time
from pathlib import Path
import pytest

import timelog


_UNIT_DIVISORS = {"s": 10**9, "ms": 10**6, "us": 10**3, "ns": 1}
_AUTOTS_SLACK_NS = 20_000_000


def _assert_auto_timestamp_near_wall_clock(ts: int, unit: str,
                                           before_ns: int,
                                           after_ns: int) -> None:
    div = _UNIT_DIVISORS[unit]
    slack = max(2, _AUTOTS_SLACK_NS // div)
    before = before_ns // div
    after = after_ns // div
    assert before - slack <= ts <= after + slack


class TestAppendSignatures:
    def test_append_signature_remains_introspectable(self):
        sig = inspect.signature(timelog.Timelog.append)
        assert list(sig.parameters) == ["self", "obj_or_ts", "obj_or_none", "ts"]
        assert sig.parameters["obj_or_ts"].kind is inspect.Parameter.POSITIONAL_OR_KEYWORD
        assert sig.parameters["obj_or_none"].kind is inspect.Parameter.POSITIONAL_OR_KEYWORD
        assert sig.parameters["obj_or_none"].default is None
        assert sig.parameters["ts"].kind is inspect.Parameter.KEYWORD_ONLY
        sig.bind(object(), obj_or_ts="x")

    def test_two_positional_legacy(self):
        tl = timelog.Timelog()
        tl.append(5, "obj")                 # append(ts, obj)
        assert list(tl.point(5)) == [(5, "obj")]
        tl.close()

    def test_one_positional_keyword_ts(self):
        tl = timelog.Timelog()
        tl.append("obj", ts=7)              # append(obj, ts=X)
        assert list(tl.point(7)) == [(7, "obj")]
        tl.close()

    def test_one_positional_keyword_ts_none_autotimestamps(self):
        # Old Python facade treated explicit ts=None the same as omitted ts.
        tl = timelog.Timelog(time_unit="ms")
        before = time.time_ns()
        tl.append("obj", ts=None)
        after = time.time_ns()
        got = list(tl.all())
        assert len(got) == 1
        _assert_auto_timestamp_near_wall_clock(got[0][0], "ms", before, after)
        assert got[0][1] == "obj"
        tl.close()

    def test_f123_two_positional_with_ts_kw_raises(self):
        # 1.4.0 ignored ts=9 and stored the record at 5.
        tl = timelog.Timelog()
        with pytest.raises(TypeError, match="multiple values"):
            tl.append(5, "obj", ts=9)
        assert list(tl.all()) == []
        tl.append(5, "obj", ts=None)        # code that forwards ts=None keeps working
        assert list(tl.all()) == [(5, "obj")]
        tl.close()

    def test_legacy_parameter_name_keywords_preserved(self):
        # The deleted Python override exposed these parameter names in its
        # signature. Keep them working even though the documented forms are
        # append(obj), append(obj, ts=X), and append(ts, obj).
        tl = timelog.Timelog(time_unit="ms")
        before = time.time_ns()
        tl.append(obj_or_ts="auto")
        after = time.time_ns()
        auto = list(tl.all())
        assert len(auto) == 1
        _assert_auto_timestamp_near_wall_clock(auto[0][0], "ms", before, after)
        assert auto[0][1] == "auto"

        tl.append(obj_or_ts="kw-ts", ts=7)
        with pytest.raises(TypeError, match="multiple values"):   # F-123: two timestamps
            tl.append(obj_or_ts=5, obj_or_none="both-kw", ts=9)
        with pytest.raises(TypeError, match="multiple values"):
            tl.append(6, obj_or_none="mixed", ts=10)
        tl.append(obj_or_ts=5, obj_or_none="both-kw")
        tl.append(6, obj_or_none="mixed")
        assert list(tl.point(7)) == [(7, "kw-ts")]
        assert list(tl.point(5)) == [(5, "both-kw")]
        assert list(tl.point(6)) == [(6, "mixed")]
        assert list(tl.point(9)) == []
        assert list(tl.point(10)) == []
        with pytest.raises(TypeError):
            tl.append(obj_or_none="missing")
        tl.close()

    def test_one_positional_autotimestamp(self):
        tl = timelog.Timelog(time_unit="ms")
        before = time.time_ns()
        tl.append("obj")                    # auto-ts
        after = time.time_ns()
        got = list(tl.all())
        assert len(got) == 1
        ts, val = got[0]
        assert val == "obj"
        _assert_auto_timestamp_near_wall_clock(ts, "ms", before, after)
        tl.close()

    @pytest.mark.parametrize("unit", ["s", "ms", "us", "ns"])
    def test_autotimestamp_unit_scaling(self, unit):
        tl = timelog.Timelog(time_unit=unit)
        before = time.time_ns()
        tl.append("x")
        after = time.time_ns()
        ts = list(tl.all())[0][0]
        _assert_auto_timestamp_near_wall_clock(ts, unit, before, after)
        tl.close()

    def test_autotimestamp_monotonicish(self):
        tl = timelog.Timelog(time_unit="ns", mostly_ordered_default=True)
        prev = None
        for _ in range(50):
            tl.append("x")
            ts = tl.max_ts()
            assert ts is not None
            if prev is not None:
                assert ts >= prev
            prev = ts
        tl.close()


class TestAppendErrors:
    def test_bool_rejected_keyword_ts(self):
        tl = timelog.Timelog()
        with pytest.raises(TypeError, match="bool"):
            tl.append("obj", ts=True)
        tl.close()

    def test_bool_rejected_positional_ts(self):
        tl = timelog.Timelog()
        with pytest.raises(TypeError, match="bool"):
            tl.append(True, "obj")          # legacy ts,obj with bool ts
        tl.close()

    def test_float_ts_rejected(self):
        tl = timelog.Timelog()
        with pytest.raises(TypeError):
            tl.append(1.5, "obj")
        with pytest.raises(TypeError):
            tl.append("obj", ts=1.5)
        tl.close()

    def test_overflow_ts(self):
        tl = timelog.Timelog()
        with pytest.raises(OverflowError):
            tl.append(2 ** 63, "obj")
        with pytest.raises(OverflowError):
            tl.append("obj", ts=2 ** 63)
        tl.close()

    def test_index_object_ts_accepted(self):
        class Ix:
            def __index__(self):
                return 11
        tl = timelog.Timelog()
        tl.append(Ix(), "obj")
        assert list(tl.point(11)) == [(11, "obj")]
        tl.close()

    def test_arity_errors(self):
        tl = timelog.Timelog()
        with pytest.raises(TypeError):
            tl.append()                     # too few
        with pytest.raises(TypeError):
            tl.append(1, 2, 3)              # too many positional
        with pytest.raises(TypeError):
            tl.append(ts=5)                 # ts kw but no obj
        with pytest.raises(TypeError):
            tl.append("obj", ts=5, foo=1)   # unknown kw
        tl.close()

    def test_closed_append_preserves_facade_error_precedence(self):
        # Before append was folded into C, Python argument binding/coercion and
        # the facade min_ts guard ran before super().append() observed that the
        # raw engine was closed. Keep that public error ordering for ordinary
        # non-context-manager users who explicitly close a long-lived log.
        tl = timelog.Timelog(min_ts=100)
        tl.close()

        with pytest.raises(TypeError):
            tl.append()
        with pytest.raises(TypeError):
            tl.append(foo=1)
        with pytest.raises(TypeError):
            tl.append("obj", ts=1.5)
        with pytest.raises(ValueError, match="min_ts"):
            tl.append(50, "below")
        with pytest.raises(timelog.TimelogError):
            tl.append(150, "valid-but-closed")


class TestAppendMinTsGuard:
    def test_append_below_min_ts_raises(self):
        tl = timelog.Timelog(min_ts=100)
        with pytest.raises(ValueError, match="min_ts"):
            tl.append(50, "low")
        tl.append(150, "ok")
        assert list(tl.point(150)) == [(150, "ok")]
        tl.close()

    def test_append_and_extend_guard_agree(self):
        # The min_ts guard must be ONE source of truth: append and extend reject
        # identically below the boundary.
        tl = timelog.Timelog(min_ts=100)
        with pytest.raises(ValueError):
            tl.append(50, "a")
        with pytest.raises(ValueError):
            tl.extend([(50, "b")])
        tl.close()

    def test_reopen_clears_guard(self):
        tl = timelog.Timelog(min_ts=100)
        with pytest.raises(ValueError):
            tl.append(50, "a")
        tl.close()
        tl.reopen(min_ts=None)
        tl.append(50, "now_ok")             # guard cleared -> must succeed
        assert list(tl.point(50)) == [(50, "now_ok")]
        tl.close()

    def test_reopen_changes_guard_no_stale_leak(self):
        # The C floor is the single source of truth: the facade passes min_ts
        # to the native open, which stores it with the engine it publishes (a
        # raw open leaves it alone). Reopening to a DIFFERENT bound must take
        # effect exactly for serialized lifecycle use, with no stale leak from
        # the prior floor.
        tl = timelog.Timelog(min_ts=100)
        with pytest.raises(ValueError):
            tl.append(50, "below-old")
        tl.close()
        tl.reopen(min_ts=200)               # raise the floor
        assert tl.min_ts_floor == 200        # property reads the C field
        with pytest.raises(ValueError):
            tl.append(150, "below-new")     # was OK under old floor=100
        tl.append(250, "ok")
        assert list(tl.point(250)) == [(250, "ok")]
        tl.close()
        tl.reopen(min_ts=50)                # lower the floor
        assert tl.min_ts_floor == 50
        tl.append(50, "now_ok")             # rejected under floor=200, ok now
        assert list(tl.point(50)) == [(50, "now_ok")]
        tl.close()

    def test_fresh_instance_has_no_guard(self):
        # Fresh tp_alloc memory must zero-initialize the floor fields even though
        # PyTimelog_init no longer explicitly resets them.
        tl = timelog.Timelog()
        assert tl.min_ts_floor is None
        tl.append(-999, "neg")              # no floor -> negative ts accepted
        assert list(tl.point(-999)) == [(-999, "neg")]
        tl.close()

    def test_subclass_cannot_shadow_internal_floor_setter(self):
        # Timelog is subclassable. The facade sets the C floor in the native
        # open only and reads it through _CTimelog, never through the
        # overridable self._set_min_ts_floor or self._min_ts_floor methods;
        # otherwise a subclass can disable the guard that append() enforces in C.
        class ShadowedFloor(timelog.Timelog):
            def _set_min_ts_floor(self, value):
                self.shadowed_setter_seen = value

            def _min_ts_floor(self):
                return -999

        tl = ShadowedFloor(min_ts=100)
        assert not hasattr(tl, "shadowed_setter_seen")
        assert tl.min_ts_floor == 100
        with pytest.raises(ValueError, match="min_ts"):
            tl.append(50, "blocked")
        tl.close()

    def test_subclass_check_min_ts_override_cannot_bypass_write_guards(self):
        # append enforces the floor in C; extend and __setitem__ must use the
        # same non-overridable C floor instead of dispatching to a subclass hook.
        class PermissiveCheck(timelog.Timelog):
            def _check_min_ts(self, ts):
                return None

        tl = PermissiveCheck(min_ts=100)
        with pytest.raises(ValueError, match="min_ts"):
            tl.append(50, "append")
        with pytest.raises(ValueError, match="min_ts"):
            tl.extend([(50, "extend")])
        with pytest.raises(ValueError, match="min_ts"):
            tl[50] = "setitem"
        assert list(tl.point(50)) == []
        tl.close()

    def test_setitem_respects_guard(self):
        tl = timelog.Timelog(min_ts=100)
        with pytest.raises(ValueError):
            tl[50] = "x"
        tl.close()


class TestRawExtendItemParse:
    @pytest.mark.parametrize("shape", ["sequence", "stream"])
    def test_f099_item_conversion_error_propagates_after_one_call(self, shape):
        # 1.4.0 cleared the first error and converted again: two __index__ calls, (7, 'x') stored.
        calls = []

        class TS:
            def __index__(self):
                calls.append(1)
                if len(calls) == 1:
                    raise ZeroDivisionError("first conversion")
                return 7
        raw = timelog._timelog.Timelog()
        items = [(TS(), "x")]
        with pytest.raises(ZeroDivisionError, match="first conversion"):
            raw.extend(items if shape == "sequence" else iter(items))
        assert len(calls) == 1
        assert list(raw.all()) == []
        raw.close()


class TestExtendBackpressure:
    @pytest.mark.parametrize("policy", ["raise", "flush", "silent"])
    @pytest.mark.parametrize("shape", ["list", "generator", "insert_on_error=False"])
    def test_f091_f136_extend_under_backpressure_commits_every_row_once(self, policy, shape):
        # Tiny memtable, 1-slot sealed queue, no wait, no worker: a later chunk of
        # the stream finds the queue full (TL_EBUSY = committed + backpressure).
        tl = timelog.Timelog(maintenance="disabled", busy_policy=policy,
                             memtable_max_bytes=4096, sealed_max_runs=1,
                             sealed_wait_ms=0)
        rows = [(i, str(i)) for i in range(3000)]
        busy = 0
        try:
            if shape == "list":
                tl.extend(rows)
            elif shape == "generator":
                tl.extend(r for r in rows)
            else:
                with pytest.warns(DeprecationWarning, match="insert_on_error"):
                    tl.extend(rows, insert_on_error=False)
        except timelog.TimelogBusyError as exc:
            assert "All records were committed" in str(exc)
            busy += 1
        assert tl.busy_events > 0, "trigger not reached: no chunk found the queue full"
        assert busy == (1 if policy == "raise" else 0)
        assert list(tl) == rows   # every row, once, whatever the policy
        tl.close()

    def test_f136_append_and_delete_that_raise_keep_their_effect(self):
        tl = timelog.Timelog(maintenance="disabled", busy_policy="raise",
                             memtable_max_bytes=4096, sealed_max_runs=1,
                             sealed_wait_ms=0)
        rows = []
        with pytest.raises(timelog.TimelogBusyError):
            for i in range(100_000):
                rows.append((i, str(i)))    # before the call: the row that raises is stored too
                tl.append(i, str(i))
        assert len(rows) < 100_000, "trigger not reached: the sealed queue never filled"
        assert list(tl) == rows

        with pytest.raises(timelog.TimelogBusyError):
            tl.delete(5, 10)
        rows = rows[:5] + rows[10:]
        assert list(tl) == rows
        with pytest.raises(timelog.TimelogBusyError):
            tl.cutoff(3)
        rows = rows[3:]
        assert list(tl) == rows

        tl.flush()                          # the relief the message names: nothing was retried
        assert list(tl) == rows
        tl.close()


def _doc(name: str) -> str:
    path = Path(__file__).resolve().parents[2] / "docs" / name
    if not path.is_file():
        pytest.skip("no docs/ in this copy (the sdist ships none): no text to drift from the code")
    return path.read_text(encoding="utf-8")


def _raised(call) -> str:
    with pytest.raises(Exception) as exc:  # noqa: PT011 - the class is what is asked
        call()
    return exc.type.__name__


def _busy_log() -> timelog.Timelog:
    """Manual mode with one sealed slot and a tiny memtable, written until every next write is busy."""
    log = timelog.Timelog(maintenance="disabled", memtable_max_bytes=256, sealed_max_runs=1)
    with pytest.raises(timelog.TimelogBusyError):
        for i in range(100, 10_000):
            log.append(i, i)
    return log


class TestErrorDocs:
    def test_f017_the_status_table_names_what_each_status_raises(self):
        """docs/errors-and-retry-semantics.md against the calls that reach a status. No healthy log reaches the other
        three, so they stand against the literal, and test_py_errors.c runs that literal through the mapping."""
        table = dict(re.findall(r"^\| `(TL_E\w+)` \| `(\w+)` \|", _doc("errors-and-retry-semantics.md"), re.M))
        assert table == {"TL_EINVAL": "ValueError", "TL_ENOMEM": "MemoryError", "TL_EOVERFLOW": "OverflowError",
                         "TL_EINTERNAL": "SystemError", "TL_ESTATE": "TimelogError", "TL_EBUSY": "TimelogBusyError"}
        assert issubclass(timelog.TimelogBusyError, timelog.TimelogError)
        assert _raised(lambda: timelog.Timelog(memtable_max_bytes=1)) == table["TL_EINVAL"]
        with timelog.Timelog() as background:
            assert _raised(background.maint_step) == table["TL_ESTATE"]
        log = _busy_log()
        assert _raised(lambda: log.append(1, 1)) == table["TL_EBUSY"]
        log.close()

    def test_f017_a_write_that_raises_busy_stands_in_every_form_of_the_retry_table(self):
        log = _busy_log()
        rows = list(log)
        for write, want in [(lambda: log.__setitem__(20_000, "a"), rows + [(20_000, "a")]),
                            (lambda: log.bulk_append(array.array("q", [20_001, 20_002]), ["b", "c"]),
                             rows + [(20_000, "a"), (20_001, "b"), (20_002, "c")]),
                            (lambda: log.delete_range(20_000, 20_001), rows + [(20_001, "b"), (20_002, "c")]),
                            (lambda: log.delete(20_001), rows + [(20_002, "c")]),
                            (lambda: log.__delitem__(20_002), rows),
                            (lambda: log.__delitem__(slice(rows[-1][0], None)), rows[:-1]),
                            (lambda: log.delete_before(rows[1][0]), rows[1:-1]),
                            (lambda: log.cutoff(rows[2][0]), rows[2:-1])]:
            with pytest.raises(timelog.TimelogBusyError):
                write()
            assert list(log) == want
        log.flush()   # no retry was needed: nothing is lost or doubled
        assert list(log) == rows[2:-1]
        log.close()

    def test_f331_a_busy_message_names_the_retry_rule(self):
        """F-331 (SURF-BUSY-TEXT): the busy messages said what was stored, not the rule the retry table gives. Each
        now says it, a delete's in its own words: a retried delete stores no copy, it removes what was written since."""
        write = "Do not retry this write. Call flush() or wait for background maintenance to relieve."
        delete = ("Tombstone inserted but backpressure occurred. Do not retry this delete: a retry also deletes what was "
                  "written since. Call flush() or wait for background maintenance to relieve.")
        log = _busy_log()
        want = {"append": "Record inserted but backpressure occurred. " + write,
                "log[ts] = obj": "Record inserted but backpressure occurred. " + write,
                "extend, a list": "Backpressure during batch insert. All records were committed. " + write,
                "extend, an iterator": "Backpressure during batch insert. All records were committed. " + write,
                "bulk_append": "Backpressure during bulk insert. All records were committed. " + write,
                "delete_range": delete, "delete_before": delete, "delete": delete, "cutoff": delete,
                "del log[ts]": delete, "del log[a:]": delete}
        got = {}
        for name, call in {"append": lambda: log.append(20_000, "a"),
                           "log[ts] = obj": lambda: log.__setitem__(20_001, "b"),
                           "extend, a list": lambda: log.extend([(20_002, "c")]),
                           "extend, an iterator": lambda: log.extend(iter([(20_003, "d")])),
                           "bulk_append": lambda: log.bulk_append(array.array("q", [20_004]), ["e"]),
                           "delete_range": lambda: log.delete_range(1, 2),
                           "delete_before": lambda: log.delete_before(3),
                           "delete": lambda: log.delete(4),
                           "cutoff": lambda: log.cutoff(5),
                           "del log[ts]": lambda: log.__delitem__(6),
                           "del log[a:]": lambda: log.__delitem__(slice(30_000, None))}.items():
            try:
                call()
                got[name] = "returned"
            except timelog.TimelogBusyError as e:
                got[name] = str(e)
        assert got == want
        log.close()

    @pytest.mark.parametrize("shape", [list, iter])
    def test_f017_extend_retried_as_the_table_says_stores_every_row_once(self, shape):
        rows = [(i, str(i)) for i in range(3000)]
        bad = list(rows)
        bad[2500] = (1.5, "bad")
        log = timelog.Timelog(maintenance="disabled", busy_policy="silent")
        with pytest.raises(TypeError) as exc:
            log.extend(shape(bad))
        notes = getattr(exc.value, "__notes__", [])
        if shape is list:   # a sized input is checked whole: no note, nothing stored
            assert notes == [] and len(log) == 0
            n = 0
        else:               # the note counts the chunks stored before the bad row
            n = int(re.fullmatch(r"extend\(\): (\d+) record\(s\) .*", notes[0]).group(1))
            assert n == 2048 and list(log) == rows[:n], "trigger not reached: no chunk stored before the bad row"
        log.extend(rows[n:])
        assert list(log) == rows
        log.close()

    def test_f129_the_default_policy_and_the_plain_loop_are_as_documented(self):
        doc = _doc("configuration.md")
        section = doc[doc.index("## Backpressure: `busy_policy`"):doc.index("## Retention floor")]
        documented = re.search(r'The default is `busy_policy="(\w+)"`', section).group(1)
        with timelog.Timelog() as log, timelog.Timelog.for_low_latency() as low:
            assert log.busy_policy == documented == low.busy_policy
        assert re.search(r'busy_policy:.*?Default: "(\w+)"', timelog.Timelog.__doc__, re.S).group(1) == documented

        # Manual mode at the default sizes: the record the text names, then every write until a flush.
        record = int(re.search(r"from about record ([\d,]+)", section).group(1).replace(",", ""))
        log = timelog.Timelog(maintenance="disabled")
        n, first, raised = record + 2000, None, 0
        for i in range(n):
            try:
                log.append(i, i)
            except timelog.TimelogBusyError:
                first = i if first is None else first
                raised += 1
        assert first is not None, "trigger not reached: the sealed queue never filled"
        assert abs(first - record) < 1000 and raised == n - first and len(log) == n
        log.flush()
        log.append(n, n)   # the flush relieved it: no raise
        log.close()

        # The text's own loop: every record once, though writes went busy.
        example = re.search(r"```python\n(.*?)```", section, re.S).group(1)
        rows = [(i, str(i)) for i in range(3000)]
        log = timelog.Timelog(maintenance="disabled", memtable_max_bytes=256, sealed_max_runs=1)
        exec(example, {"log": log, "stream": rows, "TimelogBusyError": timelog.TimelogBusyError})
        assert log.busy_events > 0, "trigger not reached: no write went busy"
        assert list(log) == rows
        log.close()
