"""Hardening regression guards (idea 5).

Each test pins a safety property that ALREADY holds today, so it passes on first
run and fails only if a future change regresses the property:

1. The binding heap types wire no ``tp_call`` / vectorcall slot (instances are
   not callable). The load-bearing probe is the ``Py_TPFLAGS_HAVE_VECTORCALL``
   flag bit, NOT ``callable()`` alone -- ``callable()`` reads only ``tp_call``
   and would miss a half-wired ``tp_vectorcall_offset``.
2. PageSpan is the SOLE buffer exporter, and it exports only the read-only
   int64 timestamp array. The encoded handle array (``h[]``, raw ``PyObject*``)
   is never exposed as numeric zero-copy data -- doing so would disclose/forge
   pointers (UAF). Decoded objects are reachable only as real Python objects.
3. PageSpan satisfies the PEP 688 buffer protocol (``collections.abc.Buffer``).

Regression tests for review findings follow the same idea (``test_fNNN_*``).
"""
from __future__ import annotations

import collections.abc
import contextlib
import copy
import copyreg
import dataclasses
import json
import os
import re
import shutil
import subprocess
import sys
import sysconfig
import textwrap
import threading
import traceback

import pytest

from timelog import Timelog
from timelog import _timelog

# Py_TPFLAGS_HAVE_VECTORCALL (Include/object.h). The binding must never set it.
_HAVE_VECTORCALL = 1 << 11

# The binding heap types whose call/buffer surface we pin (raw C types, so the
# invariant is the binding's, independent of any facade subclassing).
_C_TYPES = (
    _timelog.Timelog,
    _timelog.TimelogIter,
    _timelog.PageSpan,
    _timelog.PageSpanIter,
    _timelog.PageSpanObjectsView,
)


def _make_span(values=("v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7")):
    """Return (log, span) with `len(values)` records materialized into a page."""
    log = Timelog(maintenance="disabled")
    log.extend([(i, v) for i, v in enumerate(values)])
    log.flush()
    span = next(log.views(0, len(values)))
    return log, span


class TestNoVectorcall:
    def test_binding_types_lack_have_vectorcall_flag(self):
        # Load-bearing: HAVE_VECTORCALL must stay clear on every binding type.
        for T in _C_TYPES:
            assert not (T.__flags__ & _HAVE_VECTORCALL), (
                f"{T.__name__} grew Py_TPFLAGS_HAVE_VECTORCALL -- a tp_vectorcall"
                " slot was wired on a binding heap type"
            )

    def test_instances_not_callable(self):
        # Secondary (weaker) check: nothing the binding exposes is callable.
        # (A type is always callable -- that is construction. We pin that
        # INSTANCES are not callable, i.e. no tp_call/vectorcall on the type.)
        log, span = _make_span()
        try:
            assert not callable(log)
            assert not callable(span)
        finally:
            span.close()
            log.close()


class TestBufferSurface:
    def test_pagespan_is_sole_buffer_exporter(self):
        # Structural guard: if any other binding type grows a buffer slot, this
        # trips. PEP 688's subclasshook recognizes the C bf_getbuffer slot.
        buffer_types = {T for T in _C_TYPES if issubclass(T, collections.abc.Buffer)}
        assert buffer_types == {_timelog.PageSpan}

    def test_buffer_is_readonly_int64_timestamps(self):
        log, span = _make_span()
        mv = memoryview(span)
        try:
            assert mv.readonly is True
            assert mv.ndim == 1
            assert mv.format == "q"          # hardcoded PAGESPAN_TS_FORMAT
            assert mv.itemsize == 8          # int64
            assert mv.nbytes == len(span) * 8
            assert mv.tolist() == list(range(len(span)))   # timestamps 0..len-1
        finally:
            mv.release()
            span.close()
            log.close()

    def test_buffer_rejects_writes(self):
        # Read-only export -> any write must raise (the getbuffer also refuses a
        # PyBUF_WRITABLE request with BufferError at the C level; from Python the
        # observable guarantee is read-only + write rejection).
        log, span = _make_span()
        mv = memoryview(span)
        try:
            assert mv.readonly is True
            with pytest.raises((TypeError, ValueError)):
                mv[0] = 999
            # Reinterpret as bytes (q->B is allowed) and confirm the write is
            # still refused -- read-only propagates through cast.
            with pytest.raises((TypeError, ValueError)):
                mv.cast("B")[0] = 1
        finally:
            mv.release()
            span.close()
            log.close()

    def test_handles_never_exported_as_numeric(self):
        # The decoded objects view yields the ORIGINAL Python objects, never the
        # raw uint64 handle, and is not itself a numeric buffer.
        log, span = _make_span(values=("a", "b", "c", "d"))
        try:
            objs = list(span.objects())
            assert objs == ["a", "b", "c", "d"]
            assert not isinstance(span.objects(), collections.abc.Buffer)
            with pytest.raises(TypeError):
                memoryview(span.objects())
        finally:
            span.close()
            log.close()


class TestPep688Buffer:
    def test_pagespan_is_collections_abc_buffer(self):
        log, span = _make_span()
        try:
            assert isinstance(span, collections.abc.Buffer)
            # memoryview() must succeed on a PEP 688 Buffer.
            mv = memoryview(span)
            mv.release()
        finally:
            span.close()
            log.close()


def test_f153_degenerate_sizes_rejected():
    # F-153: v1.4.0 accepted these: a 1-byte memtable sealed on every append,
    # and sealed_max_runs reserved its whole queue at open.
    for kwargs in ({"memtable_max_bytes": 1}, {"ooo_budget_bytes": 255},
                   {"sealed_max_runs": 65537}):
        with pytest.raises(ValueError):
            Timelog(maintenance="disabled", **kwargs)
    Timelog(maintenance="disabled", memtable_max_bytes=256, ooo_budget_bytes=256,
            sealed_max_runs=65536).close()


# Parent: a background log (its worker thread idles in a condvar wait), then
# one fork() child per way a child can let go of the inherited log. A child
# still running after 10 s counts as hung and is killed.
_FORK_SCRIPT = textwrap.dedent("""
    import gc, os, signal, sys, time, warnings
    from timelog import Timelog

    warnings.simplefilter("ignore", DeprecationWarning)  # fork() with threads
    log = Timelog()
    log.extend([(i, i) for i in range(1000)])
    time.sleep(0.05)  # let the worker reach its wait
    if os.path.isdir("/proc/self/task") and len(os.listdir("/proc/self/task")) < 2:
        sys.exit("trigger not reached: no maintenance thread at fork time")

    def close():
        log.close()

    def drop():  # the finalizer path
        global log
        del log
        gc.collect()

    def wait(pid):
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            done, status = os.waitpid(pid, os.WNOHANG)
            if done:
                return os.waitstatus_to_exitcode(status)
            time.sleep(0.01)
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        return "hung"

    results = {}
    for name in ("close", "drop", "exit"):
        pid = os.fork()
        if pid == 0:
            if name == "exit":
                sys.exit(0)  # interpreter finalization closes the log
            code = 1
            try:
                globals()[name]()
                code = 0
            finally:
                os._exit(code)  # no finalization, no LeakSanitizer pass
        results[name] = wait(pid)
    log.close()
    print(results)
    sys.exit(0 if set(results.values()) == {0} else 1)
""")


@pytest.mark.skipif(not hasattr(os, "fork"), reason="no fork() on this platform")
def test_f030_fork_child_close_does_not_hang():
    # F-030: a fork() child can close, drop or exit with an inherited
    # background log. v1.4.0 hung in tl_close() in all three.
    proc = subprocess.run([sys.executable, "-c", _FORK_SCRIPT], capture_output=True,
                          text=True, timeout=60 * _SLOW, check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr[-2000:]


# F-066: a thread that raises ends the child with rc 70, so its test fails (conftest's THREADS_FAIL).
_THREADS_FAIL = ("import os, sys, threading\n"
                 "threading.excepthook = lambda a: (sys.__excepthook__(a.exc_type, a.exc_value, a.exc_traceback), "
                 "sys.stderr.flush(), os._exit(70))\n")

# F-440: a child gets 5x its timeout on a sanitizer-built interpreter, as conftest's run_isolated gives (F-210): F-295's
# child ran 65 s alone on ft-tsan-full's interpreter and past 120 s under the rigor tier's load. A hang still fails.
_SLOW = 5 if "sanitizer" in (sysconfig.get_config_var("CONFIG_ARGS") or "") else 1


def _child(script: str, *args: str) -> dict:
    """Run script in a fresh interpreter; return the JSON of its last stdout line."""
    proc = subprocess.run([sys.executable, "-c", _THREADS_FAIL + script, *args], capture_output=True, text=True,
                          timeout=120 * _SLOW, check=False)
    assert proc.returncode == 0, f"child failed (rc={proc.returncode}):\n{proc.stderr[-3000:]}"
    return json.loads(proc.stdout.strip().splitlines()[-1])


# One allocation failure at a time (n = 1..120) during the constructor. A child process: an allocation failure
# can upset the interpreter itself, and the parent must survive to report it.
_F162_SCRIPT = textwrap.dedent("""
    import json, _testcapi
    import timelog._timelog as ext

    def sweep(kw):  # a function: module-level names live in a dict, and storing one can allocate
        seen = {}
        for n in range(1, 121):
            log = err = None
            _testcapi.set_nomemory(n - 1, n)
            try:
                log = ext.Timelog(maintenance="disabled", **kw)
            except BaseException as e:  # noqa: BLE001 - every outcome is recorded
                err = e  # its name is read once the hooks are gone: type.__name__ allocates
            finally:
                _testcapi.remove_mem_hooks()
            res = "constructed" if err is None else type(err).__name__
            seen[res] = seen.get(res, 0) + 1
            if log is not None:
                log.close()
        return seen

    print(json.dumps({
        "delete_debt_threshold=nan": sweep({"delete_debt_threshold": float("nan")}),
        "adaptive={'alpha': 'x'}": sweep({"adaptive": {"alpha": "x"}}),
        "adaptive={'target_records': 'x'}": sweep({"adaptive": {"target_records": "x"}}),
        "valid": sweep({}),
    }))
""")


def test_f162_config_values_survive_one_allocation_failure():
    # F-162: on CPython 3.12 the dict-lookup fallback read a MemoryError as "key absent", so a value the caller
    # passed was silently replaced by its default (cp312 wheels), and the finalizing check turned a pending
    # MemoryError into SystemError (debug builds). 3.13+ never had either, so this fails only on a 3.12 that
    # ships _testcapi.
    testcapi = pytest.importorskip("_testcapi", reason="needs _testcapi.set_nomemory to inject the failure")
    if not hasattr(testcapi, "set_nomemory"):
        pytest.skip("needs _testcapi.set_nomemory to inject the failure")
    out = _child(_F162_SCRIPT)
    assert all(seen.get("MemoryError") for seen in out.values()), f"trigger not reached: {out}"
    for name, seen in out.items():
        allowed = {"constructed", "MemoryError"} if name == "valid" else {"ValueError", "TypeError", "MemoryError"}
        assert set(seen) <= allowed, f"{name}: {seen}"


def _need_set_nomemory():
    testcapi = pytest.importorskip("_testcapi", reason="needs _testcapi.set_nomemory to inject the failure")
    if not hasattr(testcapi, "set_nomemory"):
        pytest.skip("needs _testcapi.set_nomemory to inject the failure")


# One allocation failure at a time (k = 0..39) inside each C write of a busy log. write() owns its frame object before
# the hook, so CPython can only replace the busy error when a traceback cannot be allocated, and then keeps it as the
# MemoryError's __context__.
_DUR_D1_SCRIPT = textwrap.dedent("""
    import json, sys, _testcapi
    from array import array
    from timelog import Timelog, TimelogBusyError, _timelog
    C = _timelog.Timelog

    def write(fn, args, k):
        sys._getframe()
        try:
            _testcapi.set_nomemory(k, k + 1)
            fn(*args)
        finally:
            _testcapi.remove_mem_hooks()

    def sweep(name):
        seen = {}
        for k in range(40):
            log = Timelog(busy_policy="raise", maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256)
            ts = 0
            while log.busy_events == 0:
                ts += 1
                try:
                    log.append(ts, ts)
                except TimelogBusyError:
                    pass
            o = object()
            fn, args = {"append": (log.append, (5000, o)), "bulk_append": (log.bulk_append, (array("q", [5000]), [o])),
                        "extend_iter": (C.extend, (log, iter([(5000, o)]))), "extend_list": (C.extend, (log, [(5000, o)])),
                        "delete_range": (C.delete_range, (log, 1, 3)), "delete_before": (C.delete_before, (log, 3))}[name]
            err = None
            try:
                write(fn, args, k)
            except BaseException as e:
                err = e
            stored = len(log[1:3]) == 0 if name.startswith("delete") else len(log[5000]) == 1
            if err is None or isinstance(err, TimelogBusyError):
                res = ("returned" if err is None else "busy") + ("" if stored else ": the write is lost")
            elif isinstance(err, MemoryError) and isinstance(err.__context__, TimelogBusyError):
                res = "MemoryError from CPython's traceback"
            else:
                res = type(err).__name__ + (" with the write stored" if stored else "")
            seen[res] = seen.get(res, 0) + 1
            log.close()
        return seen

    print(json.dumps({n: sweep(n) for n in ("append", "bulk_append", "extend_iter", "extend_list", "delete_range",
                                            "delete_before")}))
""")


def test_f263_a_stored_write_never_raises_memory_error():
    """F-263: under busy_policy="raise" a write that met backpressure is stored before TimelogBusyError is built. When
    that fails, the binding raised the MemoryError, which the retry table reads as nothing stored: a retry doubled the
    rows, a retried delete removed rows written since. The write now returns as stored, its busy event counted."""
    _need_set_nomemory()
    out = _child(_DUR_D1_SCRIPT)
    for name, seen in out.items():
        bad = [r for r in seen if r.endswith("stored")]
        assert not bad, f"{name}: a stored write raised {bad}: {seen}"
        lost = [r for r in seen if r.endswith("lost")]   # codex-16: a return is read as stored, so it is checked
        assert not lost, f"{name}: a write that returned or came as busy is not in the log: {seen}"
        assert seen.get("returned"), f"trigger not reached, no busy error failed to build: {name} {seen}"


# 16 live MemoryErrors empty CPython's free list: then PyErr_NoMemory() hands out one shared last-resort object.
_DUR_D2_SCRIPT = textwrap.dedent("""
    import json, _testcapi
    from timelog import Timelog

    def rows(fail_at):
        for i in range(3000):
            if i == fail_at:
                _testcapi.set_nomemory(0, 1)    # the next allocation fails: this one, at this row on every version,
                bytearray(8)                    # as on 3.15.2 the rows allocated nothing until the first chunk stored
            yield (i, i)

    def main():
        kept = []
        for _ in range(20):
            try:
                _testcapi.set_nomemory(0, 1)
                bytearray(1 << 20)
            except MemoryError as e:
                kept.append(e)
            finally:
                _testcapi.remove_mem_hooks()
        log = Timelog(maintenance="disabled", busy_policy="silent")
        calls = []
        for fail_at in (1500, 10):              # the first commits a chunk of 1,024, the second nothing
            before, err = len(log), None
            try:
                log.extend(rows(fail_at))
            except MemoryError as e:
                err = e
                kept.append(e)                  # kept, as a loader keeps its errors for a report
            finally:
                _testcapi.remove_mem_hooks()
            calls.append([len(log) - before, [n for n in getattr(err, "__notes__", ()) if n.startswith("extend()")],
                          err is kept[16], getattr(err, "__cause__", None) is kept[16],
                          getattr(kept[16], "__notes__", [])])
        print(json.dumps({"shared": kept[16] is kept[19], "calls": calls}))

    main()
""")


def test_f264_extend_never_notes_a_memory_error_cpython_shares():
    """F-264: extend() wrote its note onto CPython's shared last-resort MemoryError, so a later extend() that stored
    nothing raised it with the earlier call's count, and a loader resuming after that count lost those rows. The note
    now goes on a fresh MemoryError raised from the original."""
    _need_set_nomemory()
    out = _child(_DUR_D2_SCRIPT)
    assert out["shared"], f"trigger not reached, CPython handed out fresh MemoryErrors: {out}"
    (stored1, notes1, *shared1), (stored2, notes2, *_) = out["calls"]
    assert stored1 == 1024 and notes1 == ["extend(): 1024 record(s) from this iterable were committed before this "
                                          "error; later records were not inserted"], out
    # dur-e-2: seen at once, before the second call, whose note drop (F-266) would wipe a note on the shared object
    assert shared1 == [False, True, []], f"[raised it, raised from it, its notes]: the note went on it: {out}"
    assert stored2 == 0 and notes2 == [], f"an extend that stored nothing carries a note: {out}"


_NOTE = "extend(): {} record(s) from this iterable were committed before this error; later records were not inserted"


def test_f265_a_write_never_passes_on_another_write_s_busy_error():
    """F-265 (dur-d-5): TimelogBusyError means "stored, never retry". A write let out unchanged the TimelogBusyError of
    another write that code it called made (an extend() input, a sized input's __iter__, an objects sequence, a
    timestamp's __index__), so the caller dropped rows the write never stored, and took a delete for applied. The write
    now raises TimelogError from it, with extend()'s note. dur-h-7: also from the repr of a bad step, which the
    facade's ValueError text runs."""
    from array import array

    from timelog import TimelogBusyError, TimelogError

    busy = Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, time_unit="ms")
    for i in range(2000):
        try:
            busy.append(i, i)
        except TimelogBusyError:
            pass

    def other_write():
        busy.append(0, 0)   # stored, and raises TimelogBusyError: no worker drains the full sealed queue

    with pytest.raises(TimelogBusyError):
        other_write()       # trigger reached

    class Ts:
        def __index__(self):
            other_write()
            return 5

    class Step(int):        # dur-e-4: del log[a:b:step] compares its step with 1
        def __ne__(self, other):
            other_write()
            return int(self) != other

    class BadStep(int):     # dur-h-7: a step that is not 1, whose repr the facade's ValueError text runs
        def __repr__(self):
            other_write()
            return "BadStep(2)"

    def gen(at):
        for i in range(3000):
            if i == at:
                other_write()
            yield (i, i)

    class Sized:            # the facade checks a sized input whole, before a row is stored
        def __len__(self):
            return 3000

        def __iter__(self):
            return gen(10)

    class Objects:
        def __len__(self):
            return 3000

        def __getitem__(self, i):
            if i >= 3000:
                raise IndexError
            if i == 10:
                other_write()
            return i

    writes = [("extend(generator)", lambda log: log.extend(gen(2500)), 2048),
              ("extend(sized)", lambda log: log.extend(Sized()), 0),
              ("bulk_append", lambda log: log.bulk_append(array("q", range(3000)), Objects()), 0),
              ("append", lambda log: log.append(Ts(), "x"), 0),
              ("log[ts] = obj", lambda log: log.__setitem__(Ts(), "x"), 0),
              ("delete", lambda log: log.delete(0, Ts()), 2),
              ("cutoff", lambda log: log.cutoff(Ts()), 2),
              ("del log[a:b]", lambda log: log.__delitem__(slice(0, Ts())), 2),
              ("del log[a:b:step]", lambda log: log.__delitem__(slice(0, 10, Step(1))), 2),
              ("del log[a:b:bad step]", lambda log: log.__delitem__(slice(0, 10, BadStep(2))), 2),
              ("delete_range", lambda log: log.delete_range(0, Ts()), 2),
              ("delete_before", lambda log: log.delete_before(Ts()), 2)]
    for name, write, left in writes:
        log = Timelog(maintenance="disabled", time_unit="ms")
        if name.startswith(("del", "cut")):
            log.extend([(1, "a"), (2, "b")])   # a delete that raised is not applied: both rows stay
        with pytest.raises(TimelogError) as ei:
            write(log)
        err = ei.value
        assert type(err) is TimelogError and type(err.__cause__) is TimelogBusyError, f"{name}: {err!r}"
        notes = [_NOTE.format(left)] if name == "extend(generator)" else []
        assert (len(log), getattr(err, "__notes__", [])) == (left, notes), name
        log.close()
    busy.close()


def test_f266_an_extend_note_is_only_ever_the_call_s_own():
    """F-266 (dur-d-8): an extend() input that ran a failing extend() of another log let that call's note out with its
    error, and the outer extend() added its own after it, or none: a caller that resumed after the first note skipped
    rows never stored. The error now carries only the call's own note, or none when it stored nothing."""
    class SourceDown(Exception):
        pass

    def archive_load(err):  # another log's extend(): commits 2,048 rows, then raises with its note
        def batch():
            yield from ((10_000 + j, j) for j in range(2500))
            raise err
        archive = Timelog(maintenance="disabled", busy_policy="silent")
        try:
            archive.extend(batch())
        finally:
            archive.close()

    def gen(at, err=SourceDown):
        for i in range(3000):
            if i == at:
                archive_load(err)
            yield (i, i)

    class Sized:            # the facade checks a sized input whole, before a row is stored
        def __init__(self, err=SourceDown):
            self.err = err

        def __len__(self):
            return 3000

        def __iter__(self):
            return gen(2500, self.err)

    for name, load, stored, err in (("after a chunk", lambda log: log.extend(gen(1500)), 1024, SourceDown),
                                    ("before a chunk", lambda log: log.extend(gen(500)), 0, SourceDown),
                                    ("sized", lambda log: log.extend(Sized()), 0, SourceDown),
                                    # dur-e-3: a Ctrl-C in the archive's load, a BaseException the drop must take too
                                    ("sized, Ctrl-C", lambda log: log.extend(Sized(KeyboardInterrupt)), 0,
                                     KeyboardInterrupt)):
        log = Timelog(maintenance="disabled", busy_policy="silent")
        with pytest.raises(err) as ei:
            load(log)
        notes = [n for n in getattr(ei.value, "__notes__", []) if n.startswith("extend(): ")]
        assert (len(log), notes) == (stored, [_NOTE.format(stored)] if stored else []), name
        log.close()

    # dur-e-5: the caller's own note that only starts as timelog's does stays, in the C stream and the facade's drop
    mine = "extend(): failed in batch 7 of source s3://bucket/x"

    def rows():
        yield from ((i, i) for i in range(1500))
        e = SourceDown()
        e.add_note(mine)
        raise e

    class Mine:
        def __len__(self):
            return 3000

        def __iter__(self):
            return rows()

    for name, load, notes in (("iterator", lambda log: log.extend(rows()), [mine, _NOTE.format(1024)]),
                              ("sized", lambda log: log.extend(Mine()), [mine])):
        log = Timelog(maintenance="disabled", busy_policy="silent")
        with pytest.raises(SourceDown) as ei:
            load(log)
        assert ei.value.__notes__ == notes, f"{name}: the caller's own note is dropped"
        log.close()


@pytest.mark.skipif(sys.platform == "win32", reason="libc's raise() is reached through ctypes.CDLL(None)")
def test_f267_a_ctrl_c_stops_extend_s_stream_at_a_chunk_with_its_note():
    """F-267 (dur-d-3): the C stream that stores the facade's checked rows runs no bytecode, so a Ctrl-C waited until
    every row was stored, then raised with no note, which reads as nothing stored. The stream now takes it after each
    chunk of 1,024 and at the input's end. libc's raise() through ctypes leaves SIGINT pending (signal.raise_signal()
    and os.kill() run its handler at once), and map() calls extend() next with no bytecode between: the Ctrl-C is
    pending when the stream starts."""
    import operator
    import signal
    from functools import partial

    ctypes = pytest.importorskip("ctypes")
    trip = partial(getattr(ctypes.CDLL(None), "raise"), signal.SIGINT)
    old = signal.signal(signal.SIGINT, signal.default_int_handler)
    try:
        for n, stored in ((5000, 1024), (500, 0)):   # stops after the first chunk; at the end of a short input
            log = Timelog(maintenance="disabled", busy_policy="silent")
            stream = partial(_timelog.Timelog.extend, log, iter([(i, i) for i in range(n)]))
            with pytest.raises(KeyboardInterrupt) as ei:
                list(map(operator.call, [trip, stream]))
            notes = [_NOTE.format(stored)] if stored else []
            assert (len(log), getattr(ei.value, "__notes__", [])) == (stored, notes), f"{n} rows"
            log.close()
    finally:
        signal.signal(signal.SIGINT, old)


def test_f269_a_skip_warning_that_replaces_extend_s_error_carries_its_note():
    """F-269: under the deprecated insert_on_error=True, extend() closes its input after the C stream raised, and the
    skip warning raised there as an error replaced the stream's error and its note. A write that raised with no note
    reads as nothing stored, so a retry doubled every row the note named. The warning now carries the note, and none
    when the stream stored nothing."""
    import warnings

    def rows(unit_at):
        yield ("bad", 0)                                   # skipped, and warned when extend() closes its input
        for i in range(2100):
            yield (i, i)
            if i == unit_at:
                yield (10**15, "us")                       # the time-unit warning: the log has no time_unit

    for unit_at, stored in ((2099, 2048), (499, 0)):       # after two chunks; before the first
        log = Timelog(maintenance="disabled", busy_policy="silent")
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)   # insert_on_error's own
            warnings.simplefilter("error", UserWarning)           # the time-unit warning stops the stream
            warnings.simplefilter("error", RuntimeWarning)        # the skip warning, at close(), replaces it
            with pytest.raises(RuntimeWarning) as ei:
                log.extend(rows(unit_at), insert_on_error=True)
        notes = [_NOTE.format(stored)] if stored else []
        assert (len(log), getattr(ei.value, "__notes__", [])) == (stored, notes), f"{stored} rows stored"
        log.close()


class _SourceDown(Exception):
    pass


class _FetchError(Exception):   # copy.copy rebuilds an error from its args: this __init__ takes others
    def __init__(self, url, status):
        super().__init__(f"{url}: {status}")


def _failed_future(exc):
    import concurrent.futures as cf

    fut = cf.Future()
    fut.set_exception(exc)
    return fut


def test_f270_a_shared_error_is_copied_with_the_call_s_own_note():
    """F-270 (dur-e-1): a failed concurrent.futures.Future raises one stored exception to every caller of result().
    extend() wrote its note on that object, and the next extend() whose input raised it dropped the note or swapped in
    its own: a loader that resumed after the note it read lost or doubled rows. An error other code can hold now comes
    as a copy of its type with the call's own note, raised from it, and stays as it was; with no note to add or drop,
    as it is."""
    fut = _failed_future(_SourceDown("upstream down"))
    held = fut.exception()

    def rows(name, fail_at, start=0):
        for i in range(start, 3000):
            if i == fail_at:
                fut.result()
            yield (i, (name, i))

    logs, errors = {}, {}
    for name, fail_at in (("a", 1500), ("b", 500)):   # a stores a chunk of 1,024 first, b nothing
        logs[name] = Timelog(maintenance="disabled", busy_policy="silent")
        with pytest.raises(_SourceDown) as ei:
            logs[name].extend(rows(name, fail_at))
        errors[name] = ei.value
    assert getattr(held, "__notes__", []) == [], "the Future's exception changed"
    for name, stored in (("a", 1024), ("b", 0)):
        err, notes = errors[name], [_NOTE.format(stored)] if stored else []
        assert (err is held, err.__cause__ is held, len(logs[name]), getattr(err, "__notes__", [])) == \
            (not stored, bool(stored), stored, notes), name
        logs[name].extend(rows(name, None, stored))   # the documented resume, after the note's count
        assert sorted(ts for ts, _ in logs[name]) == list(range(3000)), f"{name}: rows lost or doubled"
        logs[name].close()

    kept = _SourceDown("kept for a report")   # an error a caller kept and its input raises again
    kept.add_note(_NOTE.format(2048))         # with the note of the extend() that raised it first

    def again(at):
        for i in range(3000):
            if i == at:
                raise kept
            yield (i, i)

    class Sized:            # the facade checks a sized input whole, before a row is stored
        def __len__(self):
            return 3000

        def __iter__(self):
            return again(2500)

    for name, load, stored in (("iterator", lambda log: log.extend(again(1500)), 1024),
                               ("sized", lambda log: log.extend(Sized()), 0)):
        log = Timelog(maintenance="disabled", busy_policy="silent")
        with pytest.raises(_SourceDown) as ei:
            load(log)
        err, notes = ei.value, [_NOTE.format(stored)] if stored else []
        assert (err is kept, err.__cause__ is kept, len(log), err.__notes__) == (False, True, stored, notes), name
        assert kept.__notes__ == [_NOTE.format(2048)], f"{name}: the kept error changed"
        log.close()


def _extend_with_skip_hook(hook, unit_at):
    """extend() under the deprecated insert_on_error=True of one skipped row and 3,000 good ones, whose C stream the
    time-unit warning after row unit_at stops, as an error. Closing the input then warns the skip, and hook runs there.
    Returns the log and the error extend() raised."""
    import warnings

    def rows():
        yield ("bad", 0)                       # skipped, and warned when extend() closes its input
        for i in range(3000):
            yield (i, i)
            if i == unit_at:
                yield (10**15, "us")           # the time-unit warning, an error here, stops the C stream

    def show(message, category, filename, lineno, file=None, line=None):
        if category is RuntimeWarning:
            hook()

    shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t, whose warnings are context-aware
    log = Timelog(maintenance="disabled", busy_policy="silent")
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            warnings.simplefilter("error", UserWarning)
            warnings.simplefilter("always", RuntimeWarning)
            warnings.showwarning = show
            with pytest.raises(BaseException) as ei:   # noqa: PT011 - the caller asserts what came
                log.extend(rows(), insert_on_error=True)
    finally:
        warnings.showwarning = shown
    return log, ei.value


def test_f270_a_held_error_at_the_skip_warning_stays_as_it_was():
    """F-270 with F-269: extend() wrote the stream's note onto the error that closing its input raised. A warning hook
    can raise an object it holds there: the next call raised it with the old count, and the documented resume lost
    those rows. The note now goes on a copy raised from it. dur-f-7: the held error has a note of its own, so its copy
    shares that list, and no note may be added to it."""
    mine = "while loading archive 7"
    held = RuntimeError("held by the caller's module")
    held.add_note(mine)

    def hook():
        raise held

    for unit_at, stored in ((2099, 2048), (499, 0)):   # after two chunks; before the first
        log, err = _extend_with_skip_hook(hook, unit_at)
        notes = [mine, _NOTE.format(stored)] if stored else [mine]
        assert (err is held, err.__cause__ is held, len(log), err.__notes__) == \
            (not stored, bool(stored), stored, notes), f"{stored} rows stored"
        assert held.__notes__ == [mine], "the held error changed"
        log.extend((i, i) for i in range(stored, 3000))   # the documented resume
        assert sorted(ts for ts, _ in log) == list(range(3000)), f"{stored}: rows lost or doubled"
        log.close()


class _CopyOther(Exception):   # dur-f-6: its __copy__ gives another type, which a handler of its own type misses
    def __copy__(self):
        return ValueError("another type")


def test_f270_a_shared_error_that_cannot_be_copied_comes_as_timelog_error():
    """F-270: a shared error copy.copy cannot rebuild, whose __init__ takes other arguments than its args, or whose
    copy has another type, comes as TimelogError with the call's note, raised from it, in the C stream and the facade;
    the error stays as it was."""
    import copy

    from timelog import TimelogError

    fut = _failed_future(_FetchError("s3://bucket/x", 503))
    held = fut.exception()
    with pytest.raises(TypeError):
        copy.copy(held)                        # trigger: no copy can be made
    kept = _FetchError("s3://bucket/y", 500)   # a kept error with another extend()'s note
    kept.add_note(_NOTE.format(2048))
    other = _CopyOther("upstream down")        # the same, its copy of another type
    other.add_note(_NOTE.format(2048))

    def rows(at, raise_it):
        for i in range(3000):
            if i == at:
                raise_it()
            yield (i, i)

    def raiser(err):
        def raise_it():
            raise err
        return raise_it

    class Sized:
        def __init__(self, err):
            self.err = err

        def __len__(self):
            return 3000

        def __iter__(self):
            return rows(2500, raiser(self.err))

    for name, load, stored, cause in (
            ("iterator", lambda log: log.extend(rows(1500, fut.result)), 1024, held),
            ("sized", lambda log: log.extend(Sized(kept)), 0, kept),
            ("iterator, a copy of another type", lambda log: log.extend(rows(1500, raiser(other))), 1024, other),
            ("sized, a copy of another type", lambda log: log.extend(Sized(other)), 0, other)):
        log = Timelog(maintenance="disabled", busy_policy="silent")
        with pytest.raises(Exception) as ei:   # noqa: PT011 - the type is the assert's first item
            load(log)
        notes = [_NOTE.format(stored)] if stored else []
        assert (type(ei.value), ei.value.__cause__ is cause, len(log), ei.value.__notes__) == \
            (TimelogError, True, stored, notes), name
        log.close()
    assert (getattr(held, "__notes__", []), kept.__notes__, other.__notes__) == \
        ([], [_NOTE.format(2048)], [_NOTE.format(2048)]), "a shared error changed"


def test_f270_an_error_only_the_input_holds_is_raised_itself_with_its_note():
    """F-270: the common failures, a bad row or an error of the input after a commit, raise the input's own error with
    the note, as before: only an error other code can hold is copied."""
    made = []

    def bad_source():
        e = _SourceDown("source down")
        made.append(id(e))                     # an id holds no reference
        return e

    def rows(bad):
        yield from ((i, i) for i in range(1500))
        if bad:
            yield ("bad", 0)                   # the facade's check raises TypeError
        raise bad_source()

    for name, bad, err_type in (("bad row", True, TypeError), ("input's error", False, _SourceDown)):
        log = Timelog(maintenance="disabled", busy_policy="silent")
        with pytest.raises(err_type) as ei:
            log.extend(rows(bad))
        assert (ei.value.__cause__, len(log), ei.value.__notes__) == (None, 1024, [_NOTE.format(1024)]), name
        if not bad:
            assert id(ei.value) == made[-1], "the input's error was copied"
        log.close()


def test_f271_another_write_s_busy_error_at_extend_s_close_comes_as_timelog_error():
    """F-271 (dur-f-1): under the deprecated insert_on_error=True, extend() closes its input after the C stream raised,
    and a warning hook at the skip warning can make another write. That write's TimelogBusyError came out as the
    extend's own: a loader that never retries a busy error lost every row the call did not store. It now comes as
    TimelogError from it, with the call's note, as at every other site (F-265)."""
    from timelog import TimelogBusyError, TimelogError

    busy = Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, time_unit="ms")
    for i in range(2000):
        try:
            busy.append(i, i)
        except TimelogBusyError:
            pass

    def other_write():
        busy.append(0, 0)   # stored, and raises TimelogBusyError: no worker drains the full sealed queue

    with pytest.raises(TimelogBusyError):
        other_write()       # trigger reached
    for unit_at, stored in ((2099, 2048), (499, 0)):   # after two chunks; before the first
        log, err = _extend_with_skip_hook(other_write, unit_at)
        notes = [_NOTE.format(stored)] if stored else []
        assert (type(err), type(err.__cause__), len(log), getattr(err, "__notes__", [])) == \
            (TimelogError, TimelogBusyError, stored, notes), f"{stored} rows stored"
        log.close()
    busy.close()


def test_f271_renote_s_arity_error_names_its_arity():
    """dur-g-3: Timelog._renote, the facade's way into the one notes core, said "err must be an exception" when it got
    a wrong number of arguments."""
    log = Timelog(maintenance="disabled")
    for args in ((ValueError(),), (ValueError(), None, None)):
        with pytest.raises(TypeError, match=rf"takes exactly 2 arguments \({len(args)} given\)"):
            log._renote(*args)
    log.close()


@dataclasses.dataclass(frozen=True)
class _Frozen(Exception):   # every setattr raises FrozenInstanceError, add_note()'s too
    source: str


class _TupleNotes(Exception):
    def __init__(self, msg):
        super().__init__(msg)
        self.__notes__ = ("the caller's context",)   # not a list, which add_note() refuses


class _StrNotes(Exception):
    def __init__(self, msg):
        super().__init__(msg)
        self.__notes__ = "the caller's context"


class _ReadOnlyNotes(Exception):
    @property
    def __notes__(self):
        return ["the caller's context"]


class _DropsSetattr(Exception):
    def __setattr__(self, name, value):
        pass   # every attribute write does nothing


def test_f272_an_error_that_cannot_take_the_note_comes_as_timelog_error_with_it():
    """F-272 (dur-f-2): an error whose notes cannot change came after a commit with no note, which reads as nothing
    stored, so a retry doubled every row stored: a frozen dataclass error, a __notes__ that is not a list, a read-only
    one, a __setattr__ that drops the write. A change now counts only when it reads back; else TimelogError takes the
    note, raised from the error, which stays as it was. Built in the raise, or held, in the C stream and at the skip
    warning (F-269). F-294: notes that are not an exact list are unknown, so TimelogError takes only the call's."""
    from timelog import TimelogError

    def rows(raise_it):
        for i in range(3000):
            if i == 1500:
                raise_it()
            yield (i, i)

    for cls in (_Frozen, _TupleNotes, _StrNotes, _ReadOnlyNotes, _DropsSetattr):
        held = cls("upstream down")
        before = getattr(held, "__notes__", None)

        def built(cls=cls):
            raise cls("upstream down")

        def again(held=held):
            raise held

        for how, raise_it in (("built in the raise", built), ("held", again)):
            log = Timelog(maintenance="disabled", busy_policy="silent")
            with pytest.raises(Exception) as ei:   # noqa: PT011 - the type is the assert's first item
                log.extend(rows(raise_it))
            ours = [n for n in getattr(ei.value, "__notes__", []) if str(n).startswith("extend(): ")]
            assert (type(ei.value), type(ei.value.__cause__), len(log), ours) == \
                (TimelogError, cls, 1024, [_NOTE.format(1024)]), f"{cls.__name__}, {how}"
            log.close()
        assert getattr(held, "__notes__", None) == before, f"{cls.__name__}: the held error changed"

    def hook():
        raise _TupleNotes("warnings sink")

    log, err = _extend_with_skip_hook(hook, 2099)
    assert (type(err), type(err.__cause__), len(log), err.__notes__) == \
        (TimelogError, _TupleNotes, 2048, [_NOTE.format(2048)]), "at the skip warning"
    log.close()


# One allocation failure at a time (k = 0..299) after the raise, in a child: an allocation failure can upset the
# interpreter itself, and the parent must survive to report it. Its arguments name the input errors it sweeps.
_F272_SWEEP = textwrap.dedent("""
    import json, sys, _testcapi
    from timelog import Timelog

    NOTE = "extend(): {} record(s) from this iterable were committed before this error; later records were not inserted"
    drops = [0]

    class Drops(Exception):   # its __setattr__ drops every write
        def __setattr__(self, name, value):
            drops[0] += 1

    class CopyRaises(ValueError):
        def __copy__(self):
            raise Drops("the copy failed")

    def boom(shape):   # an error with another extend()'s note
        e = {"copy raises": CopyRaises, "memory": MemoryError}.get(shape, ValueError)("upstream down")
        if shape == "tuple":
            e.__notes__ = (NOTE.format(2048),)   # notes timelog does not read: TimelogError takes the call's
        else:
            e.add_note(NOTE.format(2048))
        return e

    def shared_memory_error():   # CPython's one shared MemoryError: an allocation failure with its free list empty
        spare = [MemoryError() for _ in range(16)]
        try:
            _testcapi.set_nomemory(0, 8)
            bytearray(1 << 20)
        except MemoryError as e:
            return e
        finally:
            _testcapi.remove_mem_hooks()

    SHARED = shared_memory_error()

    def state(e):   # what other code that holds e sees change: its notes and its cause; CPython itself notes the
        notes = e.__dict__.get("__notes__")   # shared one when it cannot build an error ("Normalization failed")
        return (e.__cause__, notes, [n for n in notes or () if not str(n).startswith("Normalization failed")])

    def run(k, shape, held):
        log = Timelog(maintenance="disabled", busy_policy="silent")
        base = shape.removesuffix(", shared")
        keep = [boom(base)] if held else None
        # 16 live MemoryErrors empty CPython's free list: an allocation failure then raises its one shared MemoryError
        spare = [MemoryError() for _ in range(16)] if shape != base else None
        was = state(keep[0]) if held else None
        cpython = state(SHARED)

        def rows():
            for i in range(1100):
                yield (i, i)
            box = [keep[0] if held else boom(base)]
            junk = [[] for _ in range(100)]   # fill the list free list: on 3.14t a list made with it empty crashes
            del junk                          # CPython when its array's allocation fails, as a class's copy code can
            _testcapi.set_nomemory(k, k + 1)
            raise box.pop()   # alone, only the raise holds it: its notes change in place
        got = None
        try:
            log.extend(rows())
        except BaseException as e:  # noqa: BLE001 - every outcome is recorded
            _testcapi.remove_mem_hooks()
            got = e
        finally:
            _testcapi.remove_mem_hooks()
        foreign = any("2048 record(s)" in str(n) for n in (getattr(got, "__notes__", None) or []))
        now = state(SHARED)
        changed = [held and state(keep[0]) != was and "the held error",
                   (now[0] is not cpython[0] or now[2] != cpython[2]) and "CPython's MemoryError"]
        log.close()
        del spare
        return type(got).__name__ + (" with note 2048" if foreign else "") + "".join(
            f", changed {c}" for c in changed if c)

    out = {}
    for shape in sys.argv[1:]:
        for held in (False, True):
            seen = {}
            for k in range(300):
                kind = run(k, shape, held)
                seen[kind] = seen.get(kind, 0) + 1
            out[f"{shape}, {'held' if held else 'alone'}"] = seen
    print(json.dumps({"drops": drops[0], "out": out}))
""")


def test_f272_a_failed_write_never_leaves_another_call_s_note():
    """F-272 under F-294: no error whose assignment can refuse a note reaches a write now, so the guard catches a write
    that fails, as under memory exhaustion. An extend() stores 1,024 rows, then its input raises a ValueError carrying
    another extend()'s note 2048: alone, so its notes change in place, or held, so a copy takes them. One allocation
    fails at a time after the raise: no outcome may carry note 2048, which a loader reads as this call's, and neither
    the held error nor CPython's shared MemoryError may change, as other code holds both (F-270, dur-r-1)."""
    _need_set_nomemory()
    out = _child(_F272_SWEEP, "plain")["out"]
    for how, seen in out.items():
        assert not [kind for kind in seen if "with note 2048" in kind or ", changed " in kind], f"{how}: {seen}"
        assert {"TimelogError", "MemoryError"} & set(seen), f"{how}: no write failed: {seen}"


def test_f287_an_error_that_cannot_take_the_notes_never_brings_back_another_call_s_note():
    """F-287 (VF-DUR-O-4): when the error built to take the call's notes, TimelogError or F-264's fresh MemoryError,
    could not take them under memory exhaustion, the write raised the input's error as it came, with another extend()'s
    note 2048, or wrote the notes on what the copy raised, running its __setattr__. Now the error built comes without
    them, or what its build raised, or CPython's shared MemoryError unchanged: a note can be missing (D6), never
    another call's. One allocation fails at a time after the raise, over a held error whose copy raises an error that
    drops writes, a tuple of notes and a MemoryError, each alone and held, and each with CPython's free list of
    MemoryErrors empty, so its shared one comes. Neither the held error nor CPython's shared MemoryError may change
    (dur-r-1)."""
    _need_set_nomemory()
    got = _child(_F272_SWEEP, "copy raises", "tuple", "memory", "copy raises, shared", "tuple, shared",
                 "memory, shared")
    for how, seen in got["out"].items():
        assert not [kind for kind in seen if "with note 2048" in kind or ", changed " in kind], f"{how}: {seen}"
        assert {"TimelogError", "MemoryError"} & set(seen), f"{how}: no write failed: {seen}"
    assert got["drops"] == 0, "the copy's error's __setattr__ ran"


# One allocation failure at a time (k = 0..299) after an extend() input lets out another write's TimelogBusyError, in a
# child: an allocation failure can upset the interpreter itself.
_F265_MADE = textwrap.dedent("""
    import json, _testcapi
    from timelog import Timelog, TimelogBusyError

    busy = Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, time_unit="ms")
    for i in range(2000):
        try:
            busy.append(i, i)
        except TimelogBusyError:
            pass

    def run(k):
        log = Timelog(maintenance="disabled", busy_policy="silent")

        def rows():
            yield from ((i, i) for i in range(1100))
            box = []
            try:
                busy.append(0, 0)   # another write: stored, and its TimelogBusyError comes
            except TimelogBusyError as e:
                box.append(e)
            _testcapi.set_nomemory(k, k + 1)
            raise box.pop()         # only the raise holds it
        got = ["returned", "NoneType", None]
        try:
            log.extend(rows())
        except BaseException as e:  # noqa: BLE001 - every outcome is recorded
            _testcapi.remove_mem_hooks()
            got = [type(e).__name__, type(e.__cause__).__name__, getattr(e, "__notes__", None)]
        finally:
            _testcapi.remove_mem_hooks()
        stored = list(log)
        got += [len(stored), stored == [(i, i) for i in range(len(stored))]]
        log.close()
        return got

    print(json.dumps([run(k) for k in range(300)]))
""")


def test_f265_what_a_failed_timelog_error_build_raised_keeps_the_call_s_note():
    """FO-2 (F-265): when the TimelogError that takes another write's TimelogBusyError could not be built, the write
    raised what that build raised, with no note and no cause, though only the write held it. It now takes the call's
    note as tl_py_made gives it, raised from the busy error, as F-264's and F-287's builds do. One allocation fails at a
    time after the input's raise: the build's MemoryError carries the note of the 1,024 rows stored, and no outcome is
    the busy error itself. A free-threaded build before 3.14 counts every error as shared, so there it comes as is."""
    import sysconfig

    _need_set_nomemory()
    out = _child(_F265_MADE)
    kinds = sorted({(o[0], o[1], o[2] is not None) for o in out})   # (type, cause, noted)
    assert not [o for o in out if o[0] == "TimelogBusyError"], f"the busy error passed as the write's own: {kinds}"
    made = [o for o in out if o[:2] == ["MemoryError", "TimelogBusyError"]]
    if not (sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info < (3, 14)):
        assert made, f"no MemoryError from the busy error: the build's came bare: {kinds}"
    assert all(o[2:4] == [[_NOTE.format(1024)], 1024] for o in made), made
    # codex-16: every outcome against the destination's rows, [type, cause, notes, rows, they are the input's first].
    # An error leaves whole chunks of 1,024, as many as its note says. The input ends in an error, so no call
    # returns, but on 3.12, where CPython can drop a generator's error under one failure and every row is stored
    # (docs/errors-and-retry-semantics.md, memory exhaustion); owner item 29's guard ends that: then drop the clause.
    wrong = [o for o in out if not o[4] or (o[3] != 1100 if o[0] == "returned" else o[3] % 1024)
             or (o[2] and o[2] != [_NOTE.format(o[3])])]
    assert not wrong, f"rows and outcome disagree: {wrong[:5]}"
    assert sys.version_info < (3, 13) or not [o for o in out if o[0] == "returned"], f"it returned: {kinds}"


# The TimelogError build for another write's busy error fails with no allocation failure, as at the stack's end, and
# then one allocation fails, the j-th from there (j = 0..39; None: none fails), in a child: a crash kills it. The
# layout is _F295_SCRIPT's: stale one-item tuples where a new list's memory is, and the list free list empty ("cold")
# or with four lists in it ("warm"). What the build raises is held by other code, or fresh, so it takes the note.
_F295_OWN = textwrap.dedent("""
    import gc, json, _testcapi
    from timelog import Timelog, TimelogBusyError, TimelogError

    busy = Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, time_unit="ms")
    for i in range(2000):
        try:
            busy.append(i, i)
        except TimelogBusyError:
            pass

    held = RecursionError("as at the stack's end")
    hold, how = [], []   # how: the run's j, cold and fresh

    def failing_init(self, *args, **kwargs):
        if type(self) is not TimelogError:      # TimelogBusyError inherits this __init__: its build must work
            return Exception.__init__(self, *args)
        j, cold, fresh = how
        hold.append([[] for _ in range(300)])   # the list free list is empty now
        if not cold:
            a, b, c, d = [], [], [], []
            del a, b, c, d                      # four lists back in it, each with its item pointer cleared
        if j is not None:
            _testcapi.set_nomemory(j, j + 1)
        raise RecursionError("as at the stack's end") if fresh else held

    TimelogError.__init__ = failing_init

    def run(j, cold, fresh):
        how[:] = j, cold, fresh
        log = Timelog(maintenance="disabled", busy_policy="silent")

        def rows():
            yield from ((i, i) for i in range(1100))
            box = []
            try:
                busy.append(0, 0)   # another write: stored, and its TimelogBusyError comes
            except TimelogBusyError as e:
                box.append(e)
            raise box.pop()         # only the raise holds it

        tuples = [(object(),) for _ in range(40000)]   # stale one-item tuples: what a new list's memory then holds
        keep = tuples[::2]
        del tuples
        gc.disable()
        got = ["returned", "NoneType", None]
        try:
            log.extend(rows())
        except BaseException as e:  # noqa: BLE001 - every outcome is recorded
            _testcapi.remove_mem_hooks()
            got = [type(e).__name__, type(e.__cause__).__name__, getattr(e, "__notes__", None)]
        finally:
            _testcapi.remove_mem_hooks()
            gc.enable()
        got.append(len(log))
        del keep
        log.close()
        return got

    out = {f"{'cold' if cold else 'warm'}, {'a fresh' if fresh else 'a held'} error":
           [run(j, cold, fresh) for j in (None, *range(40))] for cold in (True, False) for fresh in (False, True)}
    print(json.dumps({"out": out, "builds": len(hold)}))
""")


@pytest.mark.skipif(sys.platform == "win32", reason="resource, which turns the child's core dumps off, is POSIX only")
def test_f295_a_write_survives_a_failed_timelog_error_build_and_an_allocation_failure_after_it():
    """F-295 in FO-2's branch: when the TimelogError for another write's TimelogBusyError cannot be built, tl_py_renote
    builds a list of the call's note for what that build raised. Built as Py_BuildValue("[O]", own), which is
    PyList_New(1), as fix-notes's patch first had it, that list crashed a free-threaded process when its item array
    could not be allocated either, and every open log was lost; it starts empty and takes the note by an append. Here
    the build fails as at the stack's end, with no allocation failure, and then one allocation fails, each of the 40
    that follow in turn, with the list free list empty and with four lists in it, and with what the build raised held
    by other code or fresh. The child lives through all of them; each write stored its 1,024 rows, no outcome is the
    busy error itself, and an error carries the call's note or none (D6): a fresh error whose note list could not be
    built comes from the busy error without it. The child starts with core dumps off, as red it dies of a signal."""
    import resource

    if not sysconfig.get_config_var("Py_GIL_DISABLED"):
        pytest.skip("the crash is free-threaded CPython's: a GIL build's PyList_New(1) fails cleanly")
    _need_set_nomemory()
    proc = subprocess.run([sys.executable, "-c", _THREADS_FAIL + _F295_OWN], capture_output=True, text=True,
                          timeout=120 * _SLOW, check=False,
                          preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    assert proc.returncode == 0, f"the child died (rc={proc.returncode}):\n{proc.stderr[-3000:]}"
    got = json.loads(proc.stdout.strip().splitlines()[-1])
    assert got["builds"] == 4 * 41, f"trigger not reached: {got['builds']} TimelogError builds in 164 writes"
    for how, (unfailed, *seen) in got["out"].items():
        kinds = sorted({(t, cause, notes is not None) for t, cause, notes, _ in seen})   # (type, cause, noted)
        assert any(t == "MemoryError" for t, _, _ in kinds), f"{how}: no allocation failure was reached: {kinds}"
        assert seen[-8:] == [unfailed] * 8, f"{how}: the sweep ended before the write's last allocation: {seen[-8:]}"
        assert not [o for o in seen if o[0] == "TimelogBusyError"], f"{how}: the busy error passed as the write's own"
        assert all(o[2:] in ([None, 1024], [[_NOTE.format(1024)], 1024]) for o in [unfailed, *seen]), f"{how}: {seen}"
        if "fresh" in how and sys.version_info >= (3, 14):   # before 3.14 every error counts as shared: none is noted
            assert ("RecursionError", "TimelogBusyError", False) in kinds, f"{how}: no note list failed: {kinds}"


def test_f287_a_timelog_error_built_here_takes_the_notes_though_it_reads_as_shared(monkeypatch):
    """VF-DUR-P-2 (F-287): tl_py_made writes the notes on a TimelogError it built whatever its reference count says,
    as only this code holds it: one can read as shared near the stack's end on 3.14t, and always on 3.13t. Without that,
    it came in the input's error's place with no note and no cause. Here TimelogError.__init__ keeps a reference to
    each instance, so a fresh one reads as shared on every build. An extend() stores 1,024 rows, then its input raises
    an error whose notes timelog does not read, alone or held: TimelogError takes the call's note, raised from it."""
    from timelog import TimelogError

    kept = []
    init = TimelogError.__init__

    def keeping(self, *args, **kwargs):
        kept.append(self)   # a second reference: the TimelogError built reads as shared
        init(self, *args, **kwargs)
    monkeypatch.setattr(TimelogError, "__init__", keeping)

    def make():
        e = ValueError("upstream down")
        e.__notes__ = (_NOTE.format(2048),)   # a tuple: notes timelog does not read
        return e

    held = make()
    for how, err in (("alone", None), ("held", held)):
        def rows(err=err):
            yield from ((i, i) for i in range(1100))
            raise make() if err is None else err
        log = Timelog(maintenance="disabled", busy_policy="silent")
        with pytest.raises(TimelogError) as ei:
            log.extend(rows())
        e = ei.value
        assert (type(e.__cause__), getattr(e, "__notes__", None), len(log)) == \
            (ValueError, [_NOTE.format(1024)], 1024), how
        log.close()
    assert len(kept) == 2, "trigger not reached: no TimelogError was built"


def test_f272_a_copy_that_changes_its_class_never_passes_another_call_s_note():
    """F-272 under F-294: the notes core reads an error's class before the copy, and the copy runs Python code, which
    can change that class. Here __copy__ gives it a __setattr__ that drops every write, so the note write does nothing
    and only its read-back sees it: what comes must not carry another extend()'s note 2048 the copy shares."""
    from timelog import TimelogError

    class Morph(ValueError):
        def __copy__(self):
            new = Morph(*self.args)
            new.__dict__.update(self.__dict__)   # the notes list too, as copy.copy shares it
            Morph.__setattr__ = lambda self, name, value: None
            return new

    held = Morph("upstream down")
    held.add_note(_NOTE.format(2048))

    def rows():
        yield from ((i, i) for i in range(1100))
        raise held
    log = Timelog(maintenance="disabled", busy_policy="silent")
    with pytest.raises(Exception) as ei:   # noqa: PT011 - the type is the assert's first item
        log.extend(rows())
    e = ei.value
    assert (type(e), e.__cause__ is held, getattr(e, "__notes__", None), len(log)) == \
        (TimelogError, True, [_NOTE.format(1024)], 1024)
    assert held.__notes__ == [_NOTE.format(2048)], "the error the caller holds changed"
    log.close()


# One allocation failure at a time in each call that builds a list, in a child: a crash kills it. Lens r's layout: a
# 3.14 list and a 1-tuple share a size class, and a freed tuple's cached hash, -1, lies where a list keeps its item
# pointer; every other tuple stays, so the freed ones' bytes stay too.
_F295_SCRIPT = textwrap.dedent("""
    import collections, copy, gc, json, sys, sysconfig, warnings, _testcapi
    from array import array
    from timelog import Timelog, _timelog

    p = object()   # the payload: every reference a call takes it gives back
    log = Timelog(maintenance="disabled", busy_policy="silent")
    log.extend([(i, p) for i in range(100)])
    log.flush()
    span = next(iter(log.views()))
    objs = span.objects()
    it = log.all()
    w = None   # the write's log: one() opens one for each call and reads its rows before it closes (codex-16)

    class Sub(list):   # a list subclass: a list to bulk_append(), an iterable to tuple() (dur-s-3)
        pass

    class Keeps(ValueError):   # its copy code keeps four new lists, as many as timelog frees before a copy (dur-s-1)
        def __reduce__(self):
            return (type(self), self.args, {"a": [1], "b": [2], "c": [3], "d": [4]})

    rows, ts, dq, row9 = [(i, p) for i in range(20)], array("q", range(20)), collections.deque([p] * 20), [
        collections.deque([p] * 9)]
    sub, pre = Sub([p] * 20), [(i, p) for i in range(1100)]

    def copied(cls=ValueError):
        held = (cls("upstream down"),)   # an error other code holds: extend() copies it to note it; a
        # tuple, as a list display here, under the failure, is itself free-threaded CPython's PyList_New
        yield from pre
        raise held[0]

    # b3-verify V-2: one allocation fails from these inputs' raise. On CPython 3.13 a raise or call of extend()'s
    # except clause past code unit 256 then keeps the frames of the error's traceback, and they hold the input.
    class Fails:   # sized objects that raise after the first commit: the except clause re-raises the C stream's error
        def __init__(self):
            self.items = [p] * 1500

        def __len__(self):
            return len(self.items)

        def __iter__(self):
            for i, x in enumerate(self.items):
                if i == 1100:
                    err = ValueError("the objects failed")
                    fail_here()
                    raise err
                yield x

    def hook_raises():   # N1's [raises] case: the skip warning's hook reopens the log, then raises
        def rows(objs):
            yield (1.5, p)   # skipped under insert_on_error=True: extend()'s close of its input warns
            for i, x in enumerate(objs):
                if i == 1500:
                    w.close()   # after the first commit: the second raises "Timelog is closed" with the note
                yield (i, x)

        def show(message, category, *args, **kwargs):
            if category is RuntimeWarning and w.closed:
                w.reopen()
                err = LookupError("the hook's own error")
                fail_here()
                raise err

        shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", DeprecationWarning)
                warnings.simplefilter("always", RuntimeWarning)
                warnings.showwarning = show
                w.extend(rows([p] * 3000), insert_on_error=True)
        finally:
            warnings.showwarning = shown

    calls = {"next_batch": lambda: it.next_batch(5), "copy_timestamps": span.copy_timestamps,
             "objects().copy()": objs.copy, "extend(a list)": lambda: w.extend(rows),
             "bulk_append(a deque)": lambda: w.bulk_append(ts, dq),
             "bulk_append(a list subclass)": lambda: w.bulk_append(ts, sub),
             "a row that is not a tuple": lambda: _timelog.Timelog.extend(w, row9),
             "extend()'s copy of a held error": lambda: w.extend(copied()),
             "extend()'s copy of an error that keeps lists": lambda: w.extend(copied(Keeps)),
             "extend()'s sized input, failing from its objects' raise": lambda: w.extend(range(1500), Fails()),
             "extend()'s skip warning hook, failing from its raise": hook_raises}
    if not (sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info < (3, 14)):   # 3.13t makes no copy
        calls["extend()'s copy after a collection"] = lambda: w.extend(copied())
    # codex-16: name: (the rows the write was given, whether its input ends in an error). A return or an error's
    # name says nothing of what was stored: each write is judged by its own log's rows once the failure is gone.
    wrote = {"extend(a list)": (rows, False), "bulk_append(a deque)": (rows, False),
             "bulk_append(a list subclass)": (rows, False), "a row that is not a tuple": ([], True),
             "extend()'s copy of a held error": (pre, True), "extend()'s copy of an error that keeps lists": (pre, True),
             "extend()'s copy after a collection": (pre, True),
             "extend()'s sized input, failing from its objects' raise": (pre, True),
             "extend()'s skip warning hook, failing from its raise": (pre, True)}
    # F-430 (Codex 112.10): the rows each "failing from" call stores whatever fails after its raise: the first chunk
    # of the sized input, none in the log the hook reopened
    exact = {"extend()'s sized input, failing from its objects' raise": 1024,
             "extend()'s skip warning hook, failing from its raise": 0}
    wrong, late, fired = [], [], []
    try:
        import numpy   # noqa: F401  (to_numpy imports it: here, not under the failure)
        nlog = Timelog(maintenance="disabled")
        nlog.extend([(i, float(i)) for i in range(20)])
        calls["to_numpy"] = nlog.to_numpy
    except ImportError:
        pass

    arm = []   # the failure to arm at the copy's first Python frame, after a collection, or at an input's raise

    def at_copy(code, offset):   # copy.copy's entry; a free-threaded build calls copy._reconstruct, not copy.copy
        if arm:
            gc.collect()
            _testcapi.set_nomemory(arm[0], arm[0] + 1)
            arm.clear()

    def fail_here():   # an input's raise, for the calls that fail from there
        if arm:
            fired.append(arm[0])   # before the failure is armed: the append allocates
            _testcapi.set_nomemory(arm[0], arm[0] + 1)
            arm.clear()

    sys.monitoring.use_tool_id(4, "f295")
    sys.monitoring.register_callback(4, sys.monitoring.events.PY_START, at_copy)
    for code in (copy.copy.__code__, copy._reconstruct.__code__):
        sys.monitoring.set_local_events(4, code, sys.monitoring.events.PY_START)

    def one(name, call, k):
        global w
        w = Timelog(maintenance="disabled", busy_policy="silent")
        tuples = [(object(),) for _ in range(40000)]
        keep = tuples[::2]
        del tuples
        hold = [[] for _ in range(300)]   # empties the list free list: a list it gives has its item pointer cleared
        err = None
        fired.clear()
        # A collection empties the list free list on a free-threaded build: off here, so a call's only collection is
        # the one at_copy makes, at a fixed point (dur-s-1).
        gc.disable()
        if "collection" in name or "failing from" in name:
            arm.append(k)
        else:
            _testcapi.set_nomemory(k, k + 1)
        try:
            call()
        except BaseException as e:  # noqa: BLE001 - every outcome is recorded
            err = e   # its name is read once the hooks are gone: type.__name__ allocates
        finally:
            _testcapi.remove_mem_hooks()
            arm.clear()
            gc.enable()
        del hold, keep
        got = "returned" if err is None else type(err).__name__
        if name in wrote:
            given, raises = wrote[name]
            stored = list(w)
            n, why = len(stored), []
            noted = [x for x in getattr(err, "__notes__", None) or [] if isinstance(x, str) and x[:10] == "extend(): "]
            if stored != given[:n]:
                why.append("the stored rows are not the input's first rows")
            if err is None and n != len(given):
                why.append(f"returned with {n} of {len(given)} rows stored")
            if err is not None and n % 1024:   # whole chunks: none of a sized input, none of an input's last part
                why.append(f"{n} rows stored under an error")
            if noted and noted != [f"extend(): {n} record(s) from this iterable were committed before this error; "
                                   "later records were not inserted"]:
                why.append(f"{n} rows stored under {noted}")
            if name in exact and (fired != [k] or n != exact[name]):
                why.append(f"{n} rows stored, failure armed at the raise {fired}: want {exact[name]} and [{k}]")
            if why:
                wrong.append([name, k, got, why])
            elif err is None and raises:
                late.append([name, k, n])   # the input ended in an error and the call returned, every row stored
            del stored
        w.close()
        del err
        gc.collect()   # a held error's traceback cycle, before CPython runs out of MemoryErrors and shares one
        return got

    refs = sys.getrefcount(p)
    out = {name: sorted({one(name, call, k) for k in range(64 if name.startswith("extend()'s") else 8)})
           for name, call in calls.items()}
    print(json.dumps({"out": out, "rows": len(list(log.all())), "refs": sys.getrefcount(p) - refs, "wrong": wrong,
                      "late": late}))
""")


def test_f295_a_call_that_builds_a_list_survives_one_allocation_failure():
    """F-295 (dur-r-5): free-threaded CPython 3.13 to 3.15 releases a list that PyList_New(n > 0) could not take from
    its free list before it sets the item pointer, when the item array cannot be allocated, and the process crashes,
    losing every open log. next_batch(), copy_timestamps(), objects().copy(), extend() of a sized input, bulk_append()
    of a deque, a raw extend() row that is not a tuple, to_numpy() and extend()'s copy of a held error reached it.
    One allocation fails at a time in each, on every build: each raises MemoryError at least once, the process lives,
    the log keeps its rows and every reference to the payload comes back, on 3.13 and later: 3.12's own copy.copy can
    keep its argument alive after a failed allocation, with no timelog code involved. dur-s-1: copy.copy's own list
    crashed after a collection, which empties the free list, and after a class's copy code took the free lists, so a
    free-threaded build takes copy.copy's steps with no list; dur-s-3: bulk_append() of a list subclass, which
    tuple() would iterate. codex-16: each write runs on a log of its own, and its rows are read before that log
    closes: the input's first rows, all of them under a return, whole chunks of 1,024 under an error, as many as
    its note says. A write that returned with nothing stored passed this test before. F-395 (b3-verify V-2): from the
    raise of a sized input's objects after the first commit, and of N1's skip warning hook after its reopen, one
    allocation fails at a time: CPython 3.13 allocates the int it pushes for a handler at a raise or call past code
    unit 256, and when that fails it keeps the frames of the error's traceback, with the input they hold. extend()'s
    except clause keeps its own under unit 256. F-430 (Codex 112.10): each of those two calls armed its failure at the
    raise, and stored exactly the sized input's first chunk of 1,024 rows, or none in the log the hook reopened."""
    _need_set_nomemory()
    got = _child(_F295_SCRIPT)
    for name, seen in got["out"].items():
        assert "MemoryError" in seen, f"{name}: the failure was not reached: {seen}"
    assert got["rows"] == 100
    assert got["refs"] == 0 or sys.version_info < (3, 13), got["refs"]
    assert not got["wrong"], f"a write's rows and its outcome disagree: {got['wrong'][:5]}"
    # 3.12 can drop an error raised in a generator under one failure: extend() returns, every row stored
    # (docs/errors-and-retry-semantics.md, memory exhaustion). Owner item 29's guard ends it: then drop the clause.
    assert not got["late"] or sys.version_info < (3, 13), f"an input that ends in an error returned: {got['late']}"


class _CopyNone(ValueError):   # getattr(cls, "__copy__", None) is None: the reduce steps follow
    __copy__ = None


class _ReduceStr(ValueError):   # rv is a str: copy.copy returns x itself
    def __reduce_ex__(self, protocol):
        return "a global name"


class _ReduceExNone(ValueError):   # __reduce_ex__ is None: copy.copy takes __reduce__
    __reduce_ex__ = None

    def __reduce__(self):
        return (type(self), ("made by __reduce__",))


class _BothNone(ValueError):   # neither: copy.Error
    __reduce_ex__ = None
    __reduce__ = None


class _Registered(ValueError):   # copyreg's dispatch table
    pass


copyreg.pickle(_Registered, lambda e: (_Registered, ("made by copyreg",)))


class _NotIterable(ValueError):   # *rv of what is not iterable: TypeError
    def __reduce__(self):
        return 5


class _WithState(ValueError):   # a state dict: __setstate__ sets it on the copy
    def __reduce__(self):
        return (type(self), ("upstream down",), {"tag": "state"})


class _CopyMeta(type):
    def __getattr__(cls, name):   # getattr(cls, "__copy__", None) finds it on the metaclass
        if name == "__copy__":
            return lambda x: type(x)("made by the metaclass")
        raise AttributeError(name)


class _MetaCopy(ValueError, metaclass=_CopyMeta):
    pass


_COPY_STEPS = [   # the class, then what extend() raises: its type, its __context__'s type, its first argument
    (_CopyNone, "_CopyNone", None, "upstream down"), (_ReduceStr, "TimelogError", None, None),
    (_ReduceExNone, "_ReduceExNone", None, "made by __reduce__"), (_BothNone, "TimelogError", copy.Error, None),
    (_Registered, "_Registered", None, "made by copyreg"), (_NotIterable, "TimelogError", TypeError, None),
    (_WithState, "_WithState", None, "upstream down"), (_MetaCopy, "_MetaCopy", None, "made by the metaclass")]


@pytest.mark.parametrize(("cls", "name", "context", "arg"), _COPY_STEPS, ids=[s[0].__name__ for s in _COPY_STEPS])
def test_f295_extend_copies_a_held_error_in_copy_copy_s_steps(cls, name, context, arg):
    """dur-s-1: a free-threaded build takes copy.copy's steps in C, with no list; every build must copy a held error
    as copy.copy does, by each step: __copy__ on the class or its metaclass, copyreg's table, __reduce_ex__(4),
    __reduce__, copy.Error, a str rv, an rv that is not iterable, a state. 3.13t makes no copy (VF-DUR-R-3)."""
    if sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info < (3, 14):
        pytest.skip("3.13t makes no copy: every object counts as shared there")
    held = cls("upstream down")

    def rows():
        yield from ((i, i) for i in range(1100))
        raise held
    log = Timelog(maintenance="disabled", busy_policy="silent")
    with pytest.raises(Exception) as ei:   # noqa: PT011 - the type is the assert's first item
        log.extend(rows())
    e = ei.value
    assert (type(e).__name__, e.__cause__ is held, None if e.__context__ is None else type(e.__context__),
            e.__notes__) == (name, True, context, [_NOTE.format(1024)])
    if arg is not None:   # a copy: its own arguments, and the state's attribute
        assert (e.args[0], vars(e).get("tag")) == (arg, "state" if cls is _WithState else None)
    assert vars(held) == {}, "the error the caller holds changed"
    log.close()


# F-317: a metaclass __getattr__, which the __copy__ lookup of extend()'s copy runs, gives the held error another class
# and collects the old one, which nothing else holds.
_F317_SCRIPT = textwrap.dedent("""
    import gc, json, weakref
    from timelog import Timelog

    class Other(ValueError):
        pass

    armed = []

    class Meta(type):
        def __getattr__(cls, name):
            if name == "__copy__" and armed:
                armed.clear()
                held[0].__class__ = Other
                del cls
                gc.collect()
                if old() is None:   # the copy steps read the class again: a release build hangs at exit
                    print("the error's class was freed inside its own __copy__ lookup", file=sys.stderr, flush=True)
                    os._exit(3)
            raise AttributeError(name)

    class E(ValueError, metaclass=Meta):
        pass

    held = [E("upstream down")]   # other code holds it: extend() copies it to add its note
    old = weakref.ref(E)
    del E

    def rows():
        yield from ((i, i) for i in range(1100))
        armed.append(True)
        raise held[0]

    log = Timelog(maintenance="disabled")
    try:
        log.extend(rows())
    except ValueError as e:
        out = [type(e).__name__, e.__notes__]
    log.close()
    print(json.dumps(out))
""")


def test_f317_the_copy_keeps_the_class_that_its_own_lookup_drops():
    """F-317, Codex 109.4: free-threaded 3.14+ copies a held error in C, in copy.copy's steps, which read the error's
    class again after the class's code ran. A metaclass __getattr__ run by the __copy__ lookup gave the error another
    class and collected the old one: the steps read freed memory, a release build hung at exit and a debug build died
    by SIGSEGV. The copy holds the class now, as copy.copy's frame does."""
    if not (sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info >= (3, 14)):
        pytest.skip("only free-threaded 3.14+ copies in C; elsewhere copy.copy's frame holds the class")
    assert _child(_F317_SCRIPT) == ["Other", [_NOTE.format(1024)]]


# One allocation failure at a time in extend() of a sized input whose last row is bad, in both forms.
_F297_SCRIPT = textwrap.dedent("""
    import json, _testcapi
    from timelog import Timelog

    def sweep(two):
        seen = set()
        ts = list(range(1099)) + ["x"]   # the last timestamp raises TypeError: nothing may be stored (F-007)
        objs = [None] * 1100
        rows = list(zip(ts, objs))
        for k in range(160):
            log = Timelog(maintenance="disabled", busy_policy="silent")
            err = None
            _testcapi.set_nomemory(k, k + 1)
            try:
                if two:
                    log.extend(ts, objs)
                else:
                    log.extend(rows)
            except BaseException as e:  # noqa: BLE001 - every outcome is recorded
                err = e   # its name is read once the hooks are gone: type.__name__ allocates
            finally:
                _testcapi.remove_mem_hooks()
            seen.add(("returned" if err is None else type(err).__name__, len(log)))
            del err
            log.close()
        return sorted(seen)

    print(json.dumps({"one": sweep(False), "two": sweep(True)}))
""")


def test_f297_a_sized_input_with_a_bad_row_stores_nothing_under_one_allocation_failure():
    """F-297 (dur-s-6): CPython 3.12 drops a generator's error when one allocation fails as it releases the generator's
    frame, and list() then ends early with no error. The facade checks a sized input in such a generator: under one
    failure, extend() of a list with a bad last row stored the rows before it and returned, and extend(ts, objs) stored
    a chunk and raised zip()'s ValueError. One allocation fails at a time: no call returns, none stores a row."""
    _need_set_nomemory()
    got = _child(_F297_SCRIPT)
    for form, seen in got.items():
        assert all(kind != "returned" and rows == 0 for kind, rows in seen), f"{form}: {seen}"
        assert ["TypeError", 0] in seen, f"{form}: the bad row was not reached: {seen}"


@pytest.mark.parametrize("two", [False, True], ids=["pairs", "two containers"])
def test_f297_a_check_that_ends_early_stores_nothing(monkeypatch, two):
    """F-297: when the facade's check of a sized input ends before its loop does, as CPython 3.12 ends it when it
    drops the check's error, extend() raises MemoryError before it stores a row, in both forms."""
    real = Timelog._valid_pairs

    def early(self, rows, insert_on_error, done, floor):   # three rows, then the end a dropped error makes
        it = real(self, rows, insert_on_error, [], floor)
        for _ in range(3):
            yield next(it)

    monkeypatch.setattr(Timelog, "_valid_pairs", early)
    log = Timelog(maintenance="disabled")
    with pytest.raises(MemoryError, match="ended early"):
        if two:
            log.extend(range(10), [None] * 10)
        else:
            log.extend([(i, None) for i in range(10)])
    assert len(log) == 0
    log.close()


class _CopyCached(Exception):   # a flyweight: its copy is one cached instance of the type
    def __copy__(self):
        return _CACHED


_CACHED = _CopyCached("the cached instance")


def _cached():
    return _CACHED_TOO


class _ReduceCached(Exception):   # copy.copy rebuilds it through a registry that gives one cached instance
    def __reduce_ex__(self, protocol):
        return (_cached, ())


_CACHED_TOO = _ReduceCached("the cached instance")


def test_f273_a_copy_other_code_holds_never_takes_the_note():
    """F-273 (dur-f-3): a __copy__ or __reduce_ex__ can give one cached instance of the type, and extend() wrote its
    note on it: every call raised that shared object with the last call's note, and a loader that resumed after the
    note it read lost rows. A copy counts only when this code holds its only reference; else TimelogError takes the
    note, raised from the error. dur-g-6: only the module holds the cached instance during the calls, so a test that
    allows the copy one more reference, copy.copy's say, takes it."""
    from timelog import TimelogError

    def rows(err, at, start=0):
        for i in range(start, 3000):
            if i == at:
                raise err
            yield (i, i)

    for cls in (_CopyCached, _ReduceCached):
        held = cls("upstream down")
        logs, errors = {}, {}
        for name, at in (("a", 1500), ("b", 2500)):   # a stores 1,024 rows, b 2,048
            logs[name] = Timelog(maintenance="disabled", busy_policy="silent")
            with pytest.raises(Exception) as ei:   # noqa: PT011 - the type is the assert's first item
                logs[name].extend(rows(held, at))
            errors[name] = ei.value
        cached = _CACHED if cls is _CopyCached else _CACHED_TOO   # fetched now: no local held it during the calls
        assert getattr(cached, "__notes__", []) == [], f"{cls.__name__}: the cached instance changed"
        for name, stored in (("a", 1024), ("b", 2048)):
            err = errors[name]
            assert (type(err), err.__cause__ is held, len(logs[name]), err.__notes__) == \
                (TimelogError, True, stored, [_NOTE.format(stored)]), f"{cls.__name__}, {name}"
            logs[name].extend(rows(held, None, stored))   # the documented resume, after the note's count
            assert sorted(ts for ts, _ in logs[name]) == list(range(3000)), f"{cls.__name__}, {name}: rows lost"
            logs[name].close()


class _CopyStops(Exception):   # a Ctrl-C, or a SIGTERM handler's SystemExit, taken while extend() copies it
    def __init__(self, msg, stop):
        super().__init__(msg, stop)
        self.stop = stop

    def __copy__(self):
        raise self.stop


def test_f274_a_ctrl_c_in_the_copy_comes_with_the_call_s_note():
    """F-274 (dur-f-4): extend()'s C stream cleared a KeyboardInterrupt or SystemExit raised while it copied a shared
    error, and raised TimelogError: the Ctrl-C was lost, and a service did not stop on SIGTERM. It now comes in the
    error's place, with the call's note when rows were stored, as the facade's path lets it out; so does any error that
    is not an Exception, such as a cancelled task's. dur-g-2: an Exception raised there, such as a watchdog's
    TimeoutError, was cleared without trace; it is now the __context__ of the TimelogError that takes the note."""
    import asyncio

    from timelog import TimelogError

    def rows(err, at):
        for i in range(3000):
            if i == at:
                raise err
            yield (i, i)

    class Sized:   # the facade checks a sized input whole, before a row is stored
        def __init__(self, err):
            self.err = err

        def __len__(self):
            return 3000

        def __iter__(self):
            return rows(self.err, 2500)

    for stop in (KeyboardInterrupt, SystemExit, asyncio.CancelledError, TimeoutError):
        held = _CopyStops("upstream down", stop)
        held.add_note(_NOTE.format(2048))   # another call's note, which the call must drop: it copies the error
        # in the error's place with the held error as its context; an Exception makes no copy: TimelogError comes
        chain = (TimelogError, held, stop) if issubclass(stop, Exception) else (stop, None, _CopyStops)
        for name, load, stored in (("iterator", lambda log, held=held: log.extend(rows(held, 1500)), 1024),
                                   ("sized", lambda log, held=held: log.extend(Sized(held)), 0)):
            log = Timelog(maintenance="disabled", busy_policy="silent")
            with pytest.raises(BaseException) as ei:   # noqa: PT011 - the type is the assert's first item
                load(log)
            err, notes = ei.value, [_NOTE.format(stored)] if stored else []
            assert ((type(err), err.__cause__, type(err.__context__)), len(log), getattr(err, "__notes__", [])) == \
                (chain, stored, notes), f"{stop.__name__}, {name}"
            assert held.__notes__ == [_NOTE.format(2048)], "the held error changed"
            log.close()


class _Stop(BaseException):   # a framework's stop, not an Exception, which copy.copy cannot rebuild from its args
    def __init__(self, why, code):
        super().__init__(why)
        self.code = code


class _CopyRaises(Exception):   # its copy runs raise_it, as a SIGTERM handler or an __init__ copy.copy calls can
    def __init__(self, msg, raise_it):
        super().__init__(msg)
        self.raise_it = raise_it

    def __copy__(self):
        self.raise_it()


def _bound_exit():
    exc = SystemExit(3)   # named before it is raised, as handlers often do: its frame, which its traceback keeps, holds it
    raise exc


def test_f275_a_held_ctrl_c_or_exit_in_the_copy_comes_with_the_call_s_own_note():
    """F-275 (dur-g-1): a KeyboardInterrupt, SystemExit or other error that is not an Exception, raised while extend()
    copied an error, came as it was when other code held it: a prebuilt one, one bound to a local first, one an
    earlier call noted. After a commit it had no note, so a retry doubled the rows, or the earlier call's, so a resume
    lost them. It now takes the same steps as any held error: a copy with the call's own note, raised from it, else
    TimelogError, and stays as it was (dur-g-5: timelog sets no __context__ on it). The copy keeps its arguments, so
    a SystemExit its exit status (dur-h-8), and the input's error as its __context__ (dur-h-4)."""
    from timelog import TimelogError

    exit3 = SystemExit(3)                      # a SIGTERM handler's prebuilt exit
    ctrl_c = KeyboardInterrupt("kept")         # a Ctrl-C a retry loop kept, with the note of the call it stopped
    ctrl_c.add_note(_NOTE.format(2048))
    stop = _Stop("shutting down", 3)

    def raiser(obj):
        def raise_it():
            raise obj
        return raise_it

    def rows(held, at):
        for i in range(3000):
            if i == at:
                raise held
            yield (i, i)

    class Sized:   # the facade checks a sized input whole, before a row is stored
        def __init__(self, held):
            self.held = held

        def __len__(self):
            return 3000

        def __iter__(self):
            return rows(self.held, 2500)

    for what, raise_it, obj in (("a prebuilt SystemExit", raiser(exit3), exit3),
                                ("a Ctrl-C an earlier call noted", raiser(ctrl_c), ctrl_c),
                                ("a SystemExit bound to a local", _bound_exit, None),
                                ("a stop copy.copy cannot rebuild", raiser(stop), stop)):
        before = (getattr(obj, "__notes__", None), obj.__context__) if obj is not None else None
        held = _CopyRaises("upstream down", raise_it)
        held.add_note(_NOTE.format(2048))      # another call's note, which the call must drop: it copies the error
        for path, load, stored in (("iterator", lambda log, h=held: log.extend(rows(h, 1500)), 1024),
                                   ("iterator, before a chunk", lambda log, h=held: log.extend(rows(h, 500)), 0),
                                   ("sized", lambda log, h=held: log.extend(Sized(h)), 0),
                                   ("at the skip warning", None, 2048)):
            if load is None:
                log, err = _extend_with_skip_hook(raiser(held), 2099)
            else:
                log = Timelog(maintenance="disabled", busy_policy="silent")
                with pytest.raises(BaseException) as ei:   # noqa: PT011 - the type is the assert's first item
                    load(log)
                err = ei.value
            kind = TimelogError if obj is stop and stored else type(obj) if obj is not None else SystemExit
            ours = [n for n in getattr(err, "__notes__", []) if str(n).startswith("extend(): ")]
            assert (type(err), len(log), ours) == (kind, stored, [_NOTE.format(stored)] if stored else []), \
                f"{what}, {path}"
            assert obj is None or err is obj or err.__cause__ is obj, f"{what}, {path}: not raised from it"
            if kind is not TimelogError:   # dur-h-8: a copy keeps the stop's arguments, so a SystemExit its code
                assert err.args == (obj.args if obj is not None else (3,)), f"{what}, {path}: its arguments changed"
                # dur-h-4: a copy only timelog holds keeps the input's error, why the load stopped, in its chain
                assert err.__cause__ is None or err.__context__ is held, f"{what}, {path}: the input's error is lost"
            if obj is not None:   # the copy hook's own raise chains it when a facade except clause runs it
                now = (getattr(obj, "__notes__", None), obj.__context__)
                assert now[0] == before[0] and (now[1] is before[1] or not path.startswith("iterator")), \
                    f"{what}, {path}: the held object changed"
            log.close()


def test_f276_another_write_s_busy_error_in_an_exception_group_comes_as_timelog_error():
    """F-276 (dur-g-4): code that runs tasks, as asyncio.TaskGroup does, lets out an ExceptionGroup, which holds the
    TimelogBusyError of a task's write that met backpressure. A write let the group out as it was, so except*
    TimelogBusyError took it for the write's own and never retried: the rows the write did not store were lost, and a
    delete not applied read as applied. A group that holds one at any depth now comes as TimelogError from it, with
    the call's note, at every site. dur-h-6: a BaseExceptionGroup too, as a cancelled task beside it makes one.
    dur-h-5: a group nested deeper than the busy walk searches counts, on every build; 3.13 counted it, 3.14 not."""
    import asyncio

    from timelog import TimelogBusyError, TimelogError

    busy = Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, time_unit="ms")
    for i in range(2000):
        try:
            busy.append(i, i)
        except TimelogBusyError:
            pass

    deep = ValueError("no busy error in here")
    for _ in range(1000):
        deep = ExceptionGroup("nested", [deep])
    shapes = [(ExceptionGroup, lambda e: ExceptionGroup("tasks failed", [ValueError("a lookup"),
                                                                         ExceptionGroup("writes", [e])])),
              (BaseExceptionGroup, lambda e: BaseExceptionGroup("tasks", [asyncio.CancelledError(),
                                                                          ExceptionGroup("writes", [e])])),
              (ExceptionGroup, lambda e: deep)]
    shape = [shapes[0][1]]

    def tasks_failed():   # one task's write is stored and raises TimelogBusyError: no worker drains the sealed queue
        try:
            busy.append(0, 0)
        except TimelogBusyError as e:
            raise shape[0](e) from None

    with pytest.raises(ExceptionGroup):
        tasks_failed()      # trigger reached

    class Ts:
        def __index__(self):
            tasks_failed()
            return 5

    class Step(int):        # del log[a:b:step] compares its step with 1
        def __ne__(self, other):
            tasks_failed()
            return int(self) != other

    def gen(at):
        for i in range(3000):
            if i == at:
                tasks_failed()
            yield (i, i)

    class Sized:            # the facade checks a sized input whole, before a row is stored
        def __len__(self):
            return 3000

        def __iter__(self):
            return gen(10)

    writes = [("extend(generator)", lambda log: log.extend(gen(1500)), 1024),
              ("extend(generator), before a chunk", lambda log: log.extend(gen(500)), 0),
              ("extend(sized)", lambda log: log.extend(Sized()), 0),
              ("append", lambda log: log.append(Ts(), "x"), 0),
              ("delete_range", lambda log: log.delete_range(0, Ts()), 2),
              ("delete", lambda log: log.delete(0, Ts()), 2),
              ("cutoff", lambda log: log.cutoff(Ts()), 2),
              ("del log[ts]", lambda log: log.__delitem__(Ts()), 2),
              ("del log[a:b:step]", lambda log: log.__delitem__(slice(0, 10, Step(1))), 2)]
    for n, (group, make) in enumerate(shapes):
        shape[0] = make
        for name, write, left in writes:
            log = Timelog(maintenance="disabled", time_unit="ms")
            if name.startswith(("del", "cut")):
                log.extend([(1, "a"), (2, "b")])   # a delete that raised is not applied: both rows stay
            with pytest.raises(BaseException) as ei:   # noqa: PT011 - the type is the assert's first item
                write(log)
            err = ei.value
            notes = [_NOTE.format(left)] if name == "extend(generator)" else []
            assert (type(err), type(err.__cause__), len(log), getattr(err, "__notes__", [])) == \
                (TimelogError, group, left, notes), f"shape {n}, {name}"
            log.close()
    busy.close()


def test_f276_a_group_whose_tuples_share_members_ends_its_walk():
    """F-276 (dur-i-4): the walk reads a group's tuples as except* does, once per path, so a group whose tuple holds
    one group twice at each of 40 levels cost 2**40 reads, and a write never ended. The walk now visits at most a
    million errors: a larger group counts as another call's outcome, as one nested too deep does. 20 levels ended
    before, after 2**20 reads, with the group as it was. dur-k-6: each note read counts as a visit, so 2,000 slots of
    one error with 1,000 notes end too, where they read 2,000,000 notes before. F-294: the walk runs no code, so
    plain errors with notes in a list make the shapes, and the outcome alone shows that the walk ended at its budget:
    walked to its end, either group finds nothing and passes as it is."""
    noted = ValueError("a lookup")
    noted.__notes__ = [f"retry {i}" for i in range(1000)]
    group = ExceptionGroup("tasks", [ValueError("a lookup")])
    for _ in range(20):
        group = ExceptionGroup("shared", [group, group])
    for shape in (group, ExceptionGroup("tasks", [noted] * 2000)):
        class Ts:
            def __index__(self):
                raise shape

        for name, delete in (("delete_range", lambda log: log.delete_range(0, Ts())),
                             ("delete", lambda log: log.delete(0, Ts()))):
            log = Timelog(maintenance="disabled")
            log.extend([(1, "a"), (2, "b")])
            with pytest.raises(BaseException) as ei:   # noqa: PT011 - the type is the assert's first item
                delete(log)
            got = (type(ei.value).__name__, ei.value.__cause__ is shape, len(log))
            assert got == ("TimelogError", True, 2), f"{len(shape.exceptions)} members, {name}"   # no repr of it
            log.close()


def test_f281_another_extend_s_note_on_a_group_member_comes_as_timelog_error():
    """F-281 (dur-h-1): code that runs tasks, as asyncio.TaskGroup does, lets out an exception group whose member is
    the error of another log's failed extend(), with that call's note. The write dropped another call's note only on
    the error itself, so the member kept it, and an except* loader, which reads the note on the error it is handed,
    resumed after rows never stored. A group that holds such a member at any depth now comes as TimelogError from it,
    with the call's own note, as a group with another write's busy error does (F-276). dur-i-6 to dur-i-8: the
    member right in the group, as asyncio.TaskGroup raises it; with a note of the task's own after the archive's; a
    member group the archive's extend() noted, as its input ran tasks too."""
    from timelog import TimelogError

    def bad_row():
        yield from ((10_000 + j, j) for j in range(2500))
        yield 7             # the archive's own ValueError

    def tasks_out():
        yield from ((10_000 + j, j) for j in range(2500))
        raise ExceptionGroup("archive tasks", [ValueError("an archive lookup")])   # extend() notes this group

    def annotated(e):
        e.add_note("while loading the archive")   # after the archive's note
        return e

    shapes = [("two groups down", bad_row, lambda e: [KeyError("a lookup"), ExceptionGroup("loads", [e])]),
              ("in the group", bad_row, lambda e: [e]),
              ("a later note", bad_row, lambda e: [KeyError("a lookup"), ExceptionGroup("loads", [annotated(e)])]),
              ("a noted member group", tasks_out, lambda e: [KeyError("a lookup"), e])]
    shape = list(shapes[0])

    def tasks_failed():   # a task: another log's extend() commits 2,048 rows, then its input fails, with its note
        archive = Timelog(maintenance="disabled", busy_policy="silent")
        try:
            archive.extend(shape[1]())
        except Exception as e:
            raise ExceptionGroup("tasks failed", shape[2](e)) from None
        finally:
            archive.close()

    def notes_in(g):        # every note of the group's members, at any depth
        return [n for m in g.exceptions for n in [*getattr(m, "__notes__", []),
                                                  *(notes_in(m) if isinstance(m, BaseExceptionGroup) else [])]]

    for s in shapes:
        shape[:] = s
        with pytest.raises(ExceptionGroup) as ei:
            tasks_failed()  # trigger reached: a member carries the archive's note
        assert _NOTE.format(2048) in notes_in(ei.value), s[0]

    def gen(at):
        for i in range(3000):
            if i == at:
                tasks_failed()
            yield (i, i)

    class Sized:            # the facade checks a sized input whole, before a row is stored
        def __len__(self):
            return 3000

        def __iter__(self):
            return gen(2500)

    class Ts:
        def __index__(self):
            tasks_failed()
            return 5

    writes = [("extend(generator)", lambda log: log.extend(gen(1500)), 1024),
              ("extend(generator), before a chunk", lambda log: log.extend(gen(500)), 0),
              ("extend(sized)", lambda log: log.extend(Sized()), 0),
              ("append", lambda log: log.append(Ts(), "x"), 0),
              ("delete_range", lambda log: log.delete_range(0, Ts()), 2),
              ("delete", lambda log: log.delete(0, Ts()), 2)]
    for s in shapes:
        shape[:] = s
        for name, write, left in writes:
            log = Timelog(maintenance="disabled", busy_policy="silent")
            if name.startswith("del"):
                log.extend([(1, "a"), (2, "b")])   # a delete that raised is not applied: both rows stay
            with pytest.raises(BaseException) as ei:   # noqa: PT011 - the type is the assert's first item
                write(log)
            err = ei.value
            notes = [_NOTE.format(left)] if name == "extend(generator)" else []
            assert (type(err), type(err.__cause__), len(log), getattr(err, "__notes__", [])) == \
                (TimelogError, ExceptionGroup, left, notes), f"{s[0]}, {name}"
            log.close()


def test_f281_a_member_s_notes_read_that_writes_again_never_crashes_the_walk(run_isolated):
    """F-281 (dur-i-2): the walk read a member's __notes__, as except* does, and that read could make another write
    whose error is such a group again, so walks nested, each up to 100 C frames deep. dur-h-5 had dropped the recursion
    guard for the depth bound, and 3.13 crashed on groups 95 deep. F-294 (dur-o-4): the walk runs no code now, so no
    walk nests: a member whose class defines __notes__ counts unread as another call's outcome, and the group comes as
    TimelogError raised from it. A child process: a crash must fail the test, not end pytest."""
    assert run_isolated(textwrap.dedent("""
        import json
        from timelog import Timelog
        log = Timelog(maintenance="disabled", busy_policy="silent")
        reads = [0]

        class Member(ValueError):
            @property
            def __notes__(self):
                reads[0] += 1
                log.append(Ts(), "nested")   # another write, whose timestamp lets out such a group again
                return []

        class Ts:
            def __index__(self):
                g = Member("a lookup")
                for _ in range(99):
                    g = ExceptionGroup("tasks", [g])
                raise g

        try:
            log.append(Ts(), "outer")
            got = "returned"
        except BaseException as e:
            got = f"{type(e).__name__} from {type(e.__cause__).__name__}"
        print(json.dumps([got, len(log), reads[0]]))
    """)) == ["TimelogError from ExceptionGroup", 0, 0]


def test_f282_the_facade_runs_no_code_of_a_timestamp_or_group_before_its_busy_test():
    """F-282 (dur-h-2): the facade's deletes read a timestamp's __class__ through isinstance() before their busy test,
    ran a float's __repr__ outside it, and walked a group's exceptions, which a subclass can redefine. So another
    write's TimelogBusyError from such code came out plain with the delete not applied, which reads as applied; a
    group that hides its members, or is also a TypeError, passed to except* as the delete's own; and a group whose
    exceptions names itself never ended. The facade now runs that code inside its busy test, which is the C one."""
    from timelog import TimelogBusyError, TimelogError

    busy = Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, time_unit="ms")
    for i in range(2000):
        try:
            busy.append(i, i)
        except TimelogBusyError:
            pass

    def other_write():
        busy.append(0, 0)   # stored, and raises TimelogBusyError: no worker drains the full sealed queue

    with pytest.raises(TimelogBusyError):
        other_write()       # trigger reached

    class ClassProp:        # its __class__ makes the other write; the C deletes never read it
        @property
        def __class__(self):
            other_write()
            return ClassProp

        def __index__(self):
            return 5

    class Float(float):     # no __index__: the facade's hint shows its repr, which makes the other write
        def __repr__(self):
            other_write()
            return "1.5"

    deletes = [("delete", lambda log, ts: log.delete(ts)), ("cutoff", lambda log, ts: log.cutoff(ts)),
               ("del log[ts]", lambda log, ts: log.__delitem__(ts)),
               ("del log[a:b]", lambda log, ts: log.__delitem__(slice(0, ts)))]
    for name, delete in deletes:
        log = Timelog(maintenance="disabled", time_unit="ms")
        log.extend([(1, "a"), (5, "b")])
        delete(log, ClassProp())   # applied, as delete_range(0, ClassProp()) is
        assert len(log) == 1, f"{name}: a __class__ property ran"
        with pytest.raises(TimelogError) as ei:
            delete(log, Float(1.5))
        assert (type(ei.value), type(ei.value.__cause__), len(log)) == (TimelogError, TimelogBusyError, 1), name
        log.close()

    def busy_error():
        try:
            other_write()
        except TimelogBusyError as e:
            return e

    class Hidden(ExceptionGroup):   # its exceptions hides its members; except* reads the group's own
        @property
        def exceptions(self):
            return ()

    class TypeGroup(ExceptionGroup, TypeError):
        pass

    class Itself(ExceptionGroup):   # its exceptions names itself: a walk of it never ends
        reads = 0

        @property
        def exceptions(self):
            Itself.reads += 1
            if Itself.reads > 100:
                raise RecursionError("the walk never ends")
            return (self,)

    group = [None]

    class Ts:
        def __index__(self):
            raise group[0]

    for make, want in ((lambda: Hidden("tasks", [busy_error()]), TimelogError),
                       (lambda: TypeGroup("tasks", [busy_error()]), TimelogError),
                       (lambda: Itself("tasks", [ValueError("a lookup")]), Itself)):
        for name, delete in deletes:
            group[0] = make()
            log = Timelog(maintenance="disabled", time_unit="ms")
            log.extend([(1, "a"), (5, "b")])
            with pytest.raises(BaseException) as ei:   # noqa: PT011 - the type is the assert's first item
                delete(log, Ts())
            got = (type(ei.value), ei.value.__cause__ if want is TimelogError else ei.value, len(log))
            assert got == (want, group[0], 2), f"{type(group[0]).__name__}, {name}"
            log.close()
    assert Itself.reads == 0, "the facade walked a group's exceptions"
    busy.close()


def test_f283_a_delete_drops_another_extend_s_note_as_the_c_deletes_do():
    """F-283 (verify-dur-h's v04): the facade's deletes gave an error of a bound's or a step's code only the busy test,
    so another extend()'s note on it passed on, where the C deletes drop it. They now take the notes core,
    Timelog._renote, as the C deletes do: what comes carries no other call's note, and the error the caller's code
    holds keeps its own. dur-k-4: a slice's start bound too. dur-o-5: another extend()'s TimelogError, which a busy
    error its input let out made, with that call's note: the renote reads the notes of every error it did not build."""
    from timelog import TimelogBusyError, TimelogError

    side = Timelog(maintenance="disabled", busy_policy="silent")
    with pytest.raises(ValueError) as ei:
        side.extend(iter([*((10_000 + j, j) for j in range(2500)), 7]))   # another extend(): 2,048 rows, a bad row
    side.close()
    noted = ei.value
    assert noted.__notes__ == [_NOTE.format(2048)]   # trigger reached

    busy = Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, time_unit="ms")
    for i in range(2000):
        try:
            busy.append(i, i)
        except TimelogBusyError:
            pass

    def busy_rows():   # 1,100 rows, then another write's busy error: no worker drains the full sealed queue
        yield from ((10_000 + j, j) for j in range(1100))
        busy.append(0, 0)

    side = Timelog(maintenance="disabled", busy_policy="silent")
    with pytest.raises(TimelogError) as ei:
        side.extend(busy_rows())
    side.close()
    busy.close()
    ours = ei.value
    assert ours.__notes__ == [_NOTE.format(1024)]   # trigger reached
    raised = [noted]

    class Ts:
        def __index__(self):
            raise raised[0]

    class Step(int):
        def __ne__(self, other):
            raise raised[0]

    deletes = [("delete_range", lambda log: log.delete_range(0, Ts())), ("delete", lambda log: log.delete(0, Ts())),
               ("delete(ts)", lambda log: log.delete(Ts())), ("cutoff", lambda log: log.cutoff(Ts())),
               ("del log[ts]", lambda log: log.__delitem__(Ts())),
               ("del log[a:b]", lambda log: log.__delitem__(slice(0, Ts()))),
               ("del log[ts:b]", lambda log: log.__delitem__(slice(Ts(), 10))),
               ("del log[ts:]", lambda log: log.__delitem__(slice(Ts(), None))),
               ("del log[a:b:step]", lambda log: log.__delitem__(slice(0, 10, Step(1))))]
    for held, kind, note in ((noted, ValueError, 2048), (ours, TimelogError, 1024)):
        raised[0] = held
        for name, delete in deletes:
            log = Timelog(maintenance="disabled")
            log.extend([(1, "a"), (2, "b")])
            with pytest.raises(kind) as ei:
                delete(log)
            assert (getattr(ei.value, "__notes__", []), ei.value.__cause__ is held, len(log)) == ([], True, 2), \
                f"{kind.__name__}, {name}"
            log.close()
        assert held.__notes__ == [_NOTE.format(note)], "the error the caller holds changed"


class _Wrapper(ValueError):   # a task wrapper that shows its inner error's notes, as code that wraps a cause can
    def __init__(self, inner, fail=None):
        super().__init__(inner)
        self.inner, self.fail = inner, fail

    @property
    def __notes__(self):
        fail, self.fail = self.fail, None
        if fail is not None:   # its first read fails, as at the stack's end or under memory exhaustion
            raise fail
        return self.inner.__notes__


def test_f288_a_notes_read_that_fails_hides_no_other_extend_s_note():
    """F-288 (dur-m-1): near the stack's end a wrapper's __notes__ property cannot run, and its read fails with
    RecursionError, or with MemoryError under memory exhaustion. The notes core took that for no note, so a held
    wrapper of another extend()'s error, or a group holding one, passed as is: a loader that read its notes later
    resumed after rows never stored. Notes a read missed are unknown now: such a group counts as another call's
    outcome, and such an error takes no note, so either comes as TimelogError raised from it, with no other note."""
    side = Timelog(maintenance="disabled", busy_policy="silent")
    with pytest.raises(ValueError) as ei:
        side.extend(iter([*((10_000 + j, j) for j in range(2500)), 7]))   # another extend(): 2,048 rows, a bad row
    side.close()
    inner = ei.value
    assert inner.__notes__ == [_NOTE.format(2048)]   # trigger reached

    def notes(e):   # each extend() note a loader can read on e, or on a member of it at any depth
        return [n for n in getattr(e, "__notes__", []) if n.startswith("extend()")] + [
            n for x in getattr(e, "exceptions", ()) for n in notes(x)]

    writes = {"append": lambda log, ts: log.append(ts, "x"), "delete_range": lambda log, ts: log.delete_range(0, ts),
              "delete": lambda log, ts: log.delete(0, ts)}
    for shape in ("wrapper", "group"):
        for fail in (RecursionError, MemoryError):
            for name, write in writes.items():
                held = _Wrapper(inner, fail())
                held = held if shape == "wrapper" else ExceptionGroup("tasks", [held])

                class Ts:
                    def __index__(self, held=held):
                        raise held

                log = Timelog(maintenance="disabled")
                log.extend([(1, "a"), (2, "b")])
                try:
                    write(log, Ts())
                    got = ("returned",)
                except BaseException as e:   # noqa: BLE001 - what the write raised, whatever it is
                    got = (type(e).__name__, e.__cause__ is held, notes(e), len(log))
                assert got == ("TimelogError", True, [], 2), (shape, fail.__name__, name, got)
                log.close()
    assert inner.__notes__ == [_NOTE.format(2048)], "the error the caller holds changed"


def test_f294_a_write_reads_notes_only_where_no_code_runs():
    """F-294 (dur-o-4): the notes core read an input error's __notes__ through its class's own code: a property, a
    __getattr__, a __getattribute__ or a list subclass's __iter__. Near the stack's end such code can answer [] or
    another error, and a held wrapper of another extend()'s error passed as is: a loader that read its notes later
    resumed after rows never stored. Notes are read only from an exact list in the error's own __dict__, under the
    generic attribute access; any other error's notes are unknown, so it, or a group holding it, comes as TimelogError
    raised from it, and no code of it runs, which each class here counts at a normal depth. dur-p-1: a property a base
    class defines counts too, so the check reads the whole MRO."""
    side = Timelog(maintenance="disabled", busy_policy="silent")
    with pytest.raises(ValueError) as ei:
        side.extend(iter([*((10_000 + j, j) for j in range(2500)), 7]))   # another extend(): 2,048 rows, a bad row
    side.close()
    inner = ei.value
    assert inner.__notes__ == [_NOTE.format(2048)]   # trigger reached
    calls = [0]

    class Prop(ValueError):         # a task wrapper that shows its inner error's notes
        @property
        def __notes__(self):
            calls[0] += 1
            return inner.__notes__

    class InheritsProp(Prop):       # an application's error under that wrapper: the property is a base class's
        pass

    class GetAttr(ValueError):      # one that delegates what it lacks
        def __getattr__(self, name):
            calls[0] += 1
            return getattr(inner, name)

    class GetAttribute(ValueError):
        def __getattribute__(self, name):
            calls[0] += 1
            return inner.__notes__ if name == "__notes__" else super().__getattribute__(name)

    class SetAttr(ValueError):      # its notes in its own dict, and a __setattr__ that logs each change
        def __setattr__(self, name, value):
            calls[0] += 1
            super().__setattr__(name, value)

    class IterNotes(list):          # notes a loader reads through a Python __iter__
        def __iter__(self):
            calls[0] += 1
            return iter(inner.__notes__)

    def setattr_err():
        e = SetAttr("a lookup")
        e.__dict__["__notes__"] = list(inner.__notes__)
        return e

    def iter_err():
        e = ValueError("a lookup")
        e.__notes__ = IterNotes()
        return e

    makers = {"property": lambda: Prop("a lookup"), "an inherited property": lambda: InheritsProp("a lookup"),
              "__getattr__": lambda: GetAttr("a lookup"),
              "__getattribute__": lambda: GetAttribute("a lookup"), "__setattr__": setattr_err,
              "a list subclass": iter_err}
    writes = {"append": lambda log, ts: log.append(ts, "x"), "delete_range": lambda log, ts: log.delete_range(0, ts),
              "delete": lambda log, ts: log.delete(0, ts)}
    for shape, make in makers.items():
        for group in (False, True):
            for name, write in writes.items():
                held = make()
                held = ExceptionGroup("tasks", [held]) if group else held

                class Ts:
                    def __index__(self, held=held):
                        raise held

                rows = [] if name == "append" else [(1, "a"), (2, "b")]
                log = Timelog(maintenance="disabled")
                log.extend(rows)
                calls[0] = 0
                try:
                    write(log, Ts())
                    got = ("returned",)
                except BaseException as e:   # noqa: BLE001 - what the write raised, whatever it is
                    got = (type(e).__name__, e.__cause__ is held, getattr(e, "__notes__", []), len(log) == len(rows),
                           calls[0])
                assert got == ("TimelogError", True, [], True, 0), (shape, group, name, got)
                log.close()


# Lens k's shape for the stack's end (dur-k-1, dur-k-3, dur-k-5): a write made in a json.dumps default hook nested
# `depth` lists deep, at each of the last 60 depths json reaches, so the write meets the stack's end at every depth.
# 3.13 counts C recursion: its main thread. 3.14 checks the stack itself: a 512 KiB thread, laid out alike every run.
# The hook keeps what the write raised with a dict store, which runs no call that could raise there itself.
_EDGE = textwrap.dedent("""
    import json, re, sys, threading
    from timelog import Timelog, TimelogBusyError

    NOTE = re.compile(r"extend\\(\\): (\\d+) record")

    def noted(e):   # the rows each extend() note on e names
        return [int(m[1]) for n in getattr(e, "__notes__", None) or [] if isinstance(n, str) and (m := NOTE.match(n))]

    def nest(depth, leaf):
        for _ in range(depth):
            leaf = [leaf]
        return leaf

    def fits(depth):
        try:
            json.dumps(nest(depth, 0))
            return True
        except RecursionError:
            return False

    def at_edge(rows, write):   # each (error, rows left) of write(log), log holding rows, at the last 60 depths
        lo, hi = 1, 2
        while fits(hi):
            lo, hi = hi, 2 * hi
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if fits(mid) else (lo, mid)
        out = []
        for depth in range(lo - 60, lo + 1):
            log = Timelog(maintenance="disabled", busy_policy="silent")
            log.extend(rows)
            got = {}

            def hook(_):
                try:
                    write(log)
                    got["e"] = None
                except BaseException as e:
                    got["e"] = e
                return 0
            try:
                json.dumps(nest(depth, object()), default=hook)
            except RecursionError:
                pass
            if "e" in got:
                out.append((got["e"], len(log)))
            log.close()
        return out

    def run(main):
        if sys.version_info < (3, 14):
            return main()
        threading.stack_size(512 * 1024)
        out = []
        t = threading.Thread(target=lambda: out.append(main()))
        t.start()
        t.join()
        return out[0]
""")


def test_f286_extend_keeps_its_note_at_the_stack_s_end(run_isolated):
    """F-286 (dur-k-1): extend()'s except clause ran isinstance(stream, Generator), an ABC's check, after the C stream
    raised. Near the stack's end that check raised RecursionError in place of the noted error, so a loader that read
    no note sent again the 1,024 rows stored, on 3.13 and 3.14. The clause runs no code that can raise before its
    raise."""
    out = run_isolated(_EDGE + textwrap.dedent("""
        def rows():
            yield from ((i, i) for i in range(1100))
            raise ValueError("source row 1100 bad")

        def main():
            return [(type(e).__name__, n, noted(e)) for e, n in at_edge([], lambda log: log.extend(rows()))]
        print(json.dumps(run(main)))
    """))
    assert any(n == 1024 for _, n, _ in out), "trigger not reached: no extend() stored a chunk"
    assert any(t == "RecursionError" for t, _, _ in out), "trigger not reached: no write met the stack's end"
    assert [s for s in out if s[2] != ([s[1]] if s[1] else [])] == []


def test_f287_a_write_passes_on_no_other_extend_s_note_at_the_stack_s_end(run_isolated):
    """F-287 (dur-k-5): near the stack's end on 3.14, the copy of a held error with another extend()'s note failed, and
    so did its TimelogError, and the write raised the error itself with that note: a delete not applied read as one
    that stored 2,048 rows, and a loader resumed after rows never stored. What the failed call raised, which only the
    write holds, now takes the notes, raised from the error."""
    out = run_isolated(_EDGE + textwrap.dedent("""
        def held():   # another log's extend(): 2,048 rows, then a bad row; its error, with that call's note
            side = Timelog(maintenance="disabled", busy_policy="silent")
            try:
                side.extend(iter([*((10_000 + j, j) for j in range(2500)), 7]))
            except ValueError as e:
                return e
            finally:
                side.close()

        def main():
            err = held()

            class Ts:
                def __index__(self):
                    raise err
            def queued():   # dur-m-2: an error only the raise holds, as a queue's pop() gives, whose tuple of notes
                q = ValueError("a queued task's error")   # takes no note (F-272): when TimelogError cannot be
                q.__notes__ = tuple(err.__notes__)   # built either, F-287's fallback, not the copy's, drops it
                return q

            class Queued:
                def __index__(self):
                    raise queued()
            out = [noted(err)]
            two = [(1, "a"), (2, "b")]
            for name, rows, write in (("append", [], lambda log: log.append(Ts(), "x")),
                                      ("delete_range", two, lambda log: log.delete_range(0, Ts())),
                                      ("delete", two, lambda log: log.delete(0, Ts())),
                                      ("del log[a:b]", two, lambda log: log.__delitem__(slice(0, Ts()))),
                                      ("append, queued", [], lambda log: log.append(Queued(), "x")),
                                      ("delete_range, queued", two, lambda log: log.delete_range(0, Queued())),
                                      ("delete, queued", two, lambda log: log.delete(0, Queued())),
                                      ("del log[a:b], queued", two, lambda log: log.__delitem__(slice(0, Queued())))):
                out += [(name, type(e).__name__, n == len(rows), noted(e)) for e, n in at_edge(rows, write)]
            return out
        print(json.dumps(run(main)))
    """))
    assert out[0] == [2048], "trigger not reached: the held error has no extend() note"
    assert [s for s in out[1:] if s[2:] != [True, []]] == []


def test_f288_a_wrapper_s_note_at_the_stack_s_end_is_never_the_write_s(run_isolated):
    """F-288 (dur-m-1), lens m's m02: a task wrapper whose __notes__ property shows another extend()'s note, held,
    alone or in a group as asyncio.TaskGroup raises it, is raised by a write's bound at each of the last 60 depths.
    Near the stack's end the property could not run, and the write passed the error on as is with that note. Now no
    outcome carries it, nothing is stored or applied, and a TimelogError comes from the error itself. F-294 (dur-o-4,
    dur-o-5): lens o's wrappers, whose property answers [] or LookupError there, and notes in a list subclass whose
    __iter__ is Python code, which a read that runs it can take for none. dur-p-1: an application's subclass of the
    defensive wrapper, whose property only a base class defines."""
    out = run_isolated(_EDGE + textwrap.dedent("""
        class Proxy(ValueError):   # a task wrapper that shows its inner error's notes
            def __init__(self, inner):
                super().__init__(inner)
                self.inner = inner

            @property
            def __notes__(self):
                return self.inner.__notes__

        class Quiet(Proxy):   # a defensive one: [] when anything fails, as at the stack's end
            @property
            def __notes__(self):
                try:
                    str(self.inner)
                    return self.inner.__notes__
                except Exception:
                    return []

        class Inherits(Quiet):   # an application's error under that wrapper: the property is a base class's
            pass

        class Lookup(Proxy):   # one that reports a failure as its own error type
            @property
            def __notes__(self):
                try:
                    str(self.inner)
                    return self.inner.__notes__
                except RecursionError as e:
                    raise LookupError("notes unavailable") from e

        class IterNotes(list):   # notes kept in a list subclass whose __iter__ is Python code
            def __iter__(self):
                return super().__iter__()

        def listed(inner):
            e = ValueError("a lookup")
            e.__notes__ = IterNotes(inner.__notes__)
            return e

        def held():   # another log's extend(): 2,048 rows, then a bad row; its error, with that call's note
            side = Timelog(maintenance="disabled", busy_policy="silent")
            try:
                side.extend(iter([*((10_000 + j, j) for j in range(2500)), 7]))
            except ValueError as e:
                return e
            finally:
                side.close()

        def deep(e):   # each extend() note a loader can read on e, or on a member of it at any depth
            return noted(e) + [n for x in getattr(e, "exceptions", ()) for n in deep(x)]

        def main():
            inner = held()
            out = [noted(inner)]
            two = [(1, "a"), (2, "b")]
            leaves = {"wrapper": Proxy, "quiet": Quiet, "inherited": Inherits, "lookup": Lookup,
                      "list subclass": listed}
            for shape in (*leaves, *(f"{k} in a group" for k in leaves), "wrapper in a deep group"):
                err = leaves[shape.split(" in a ")[0]](inner)
                if " in a " in shape:
                    err = ExceptionGroup("tasks", [err] if shape.endswith(" a group") else
                                         [ValueError("a lookup"), ExceptionGroup("loads", [err])])

                class Ts:
                    def __index__(self, err=err):
                        raise err
                for name, rows, write in (("append", [], lambda log: log.append(Ts(), "x")),
                                          ("delete_range", two, lambda log: log.delete_range(0, Ts())),
                                          ("delete", two, lambda log: log.delete(0, Ts()))):
                    out += [(shape, name, type(e).__name__, n == len(rows), deep(e),
                             type(e).__name__ != "TimelogError" or e.__cause__ is err) for e, n in at_edge(rows, write)]
            return out
        print(json.dumps(run(main)))
    """))
    assert out[0] == [2048], "trigger not reached: the held error has no extend() note"
    assert any(s[2] == "RecursionError" for s in out[1:]), "trigger not reached: no write met the stack's end"
    assert [s for s in out[1:] if s[3:] != [True, [], True]] == []


def test_f285_a_group_the_recursion_guard_refuses_comes_as_timelog_error(run_isolated):
    """F-285 (dur-k-3): near the stack's end the walk's recursion guard refuses to search a group further. The refusal
    counts as another call's outcome, as the depth and visit bounds do. Counted as nothing found, a group that holds
    another write's busy error 50 groups down passed, and except* TimelogBusyError read a write that stored nothing,
    or a delete not applied, as standing. Each group and error carries a note, read with no code run and no
    exception made: a notes read that fails there counts too (F-288), so only the guard may stop the walk."""
    out = run_isolated(_EDGE + textwrap.dedent("""
        busy = Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, time_unit="ms")
        for i in range(2000):
            try:
                busy.append(i, i)
            except TimelogBusyError:
                pass

        def group():   # a task's ValueError and, 50 groups down, another write's busy error
            try:
                busy.append(0, 0)
            except TimelogBusyError as e:
                g = e
            for _ in range(49):
                g = ExceptionGroup("writes", [g])
                g.add_note("a level")
            v = ValueError("a lookup")
            v.add_note("a lookup's note")
            top = ExceptionGroup("tasks", [v, g])
            top.add_note("a task's note")
            return top

        class Ts:
            def __index__(self):
                raise group()

        def taken(e):   # except* TimelogBusyError runs for e: the write reads as standing
            ran = []
            try:
                raise e
            except* TimelogBusyError:
                ran.append(1)
            except* BaseException:
                pass
            return bool(ran)

        def main():
            out = []
            for name, rows, write in (("append", [], lambda log: log.append(Ts(), "x")),
                                      ("delete_range", [(1, "a"), (2, "b")], lambda log: log.delete_range(0, Ts())),
                                      ("delete", [(1, "a"), (2, "b")], lambda log: log.delete(0, Ts()))):
                out += [(name, type(e).__name__, n == len(rows), taken(e)) for e, n in at_edge(rows, write)]
            return out
        print(json.dumps(run(main)))
    """))
    assert any(t == "TimelogError" for _, t, _, _ in out), "trigger not reached: no group converted"
    assert any(t == "RecursionError" for _, t, _, _ in out), "trigger not reached: no write met the stack's end"
    assert [s for s in out if s[2:] != [True, False]] == []


def test_f289_a_write_imports_no_module(run_isolated):
    """F-289 (MC-L-1): the notes core imported Python's copy module on the process's first copy. Made near the stack's
    end, that import could leave CPython's import lock held, and the process hung at its exit. Copy is imported with
    the module now: a write whose error takes the copy path, through C or the facade, adds no module to sys.modules,
    even in a process that never kept copy. No function of the facade imports a module but to_numpy() numpy.
    F-292 (dur-o-1): CPython's display of a write's warning imports linecache and tokenize, the same hang on 3.14; the
    package imports both, so no warning write adds a module either."""
    out = run_isolated(textwrap.dedent("""
        import json, sys, warnings
        from array import array
        from timelog import Timelog

        side = Timelog(maintenance="disabled", busy_policy="silent")
        try:
            side.extend(iter([*((10_000 + j, j) for j in range(2500)), 7]))   # another extend(): 2,048 rows
        except ValueError as e:
            held = e   # held, so a write copies it to drop that note
        side.close()

        class Ts:
            def __index__(self):
                raise held

        sys.modules.pop("copy", None)   # as a process that never imported it
        before = set(sys.modules)
        out = []
        for name, write in (("append", lambda log: log.append(Ts(), "x")), ("delete", lambda log: log.delete(0, Ts()))):
            log = Timelog(maintenance="disabled")
            try:
                write(log)
            except ValueError as e:
                out.append([name, type(e) is ValueError and e is not held and e.__cause__ is held, e.__notes__])
            log.close()
        out.append(sorted(set(sys.modules) - before))

        warnings.simplefilter("always")   # each warning is shown by CPython's own display, which a hook only counts
        show, shown = warnings.showwarning, []
        warnings.showwarning = lambda *a, **k: shown.append(a[1].__name__) or show(*a, **k)
        for name, write in (("append's time-unit warning", lambda log: log.append(10**16, "us-like")),
                            ("bulk_append's", lambda log: log.bulk_append(array("q", [10**16]), ["us-like"])),
                            ("extend's stream's", lambda log: log.extend(iter([(10**16, "us-like")]))),
                            ("insert_on_error", lambda log: log.extend([(1, "a"), ("x", "b")], insert_on_error=True)),
                            ("extend_skipped", lambda log: log.extend_skipped),
                            ("a deprecated keyword",
                             lambda log: Timelog(maintenance="disabled", adaptive_target_records=1000).close())):
            log = Timelog(maintenance="disabled")   # no time_unit: a us-like timestamp warns, once per log
            before, shown[:] = set(sys.modules), []
            write(log)
            out.append([name, bool(shown), sorted(set(sys.modules) - before)])
            log.close()
        print(json.dumps(out))
    """))
    assert out[:2] == [["append", True, []], ["delete", True, []]], f"trigger not reached: no copy made: {out}"
    assert out[2] == [], f"a write imported {out[2]}"
    assert [w for w in out[3:] if not w[1]] == [], f"trigger not reached: no warning shown: {out[3:]}"
    assert [w for w in out[3:] if w[2]] == [], f"a write's warning imported modules: {out[3:]}"
    import ast
    import pathlib

    import timelog
    for path in pathlib.Path(timelog.__file__).parent.glob("*.py"):
        late = [(f.name, [a.name for a in n.names]) for f in ast.walk(ast.parse(path.read_text(encoding="utf-8")))
                if isinstance(f, ast.FunctionDef) for n in ast.walk(f) if isinstance(n, (ast.Import, ast.ImportFrom))]
        assert late in ([], [("to_numpy", ["numpy"])]), f"{path.name}: a function imports a module: {late}"


@pytest.mark.filterwarnings("ignore::DeprecationWarning")   # adaptive alpha does nothing (F-213)
def test_f011_extreme_config_values_are_honoured_or_rejected():
    # F-011: v1.4.0 used the minimum int as "omitted": window_origin=-2**63, a valid origin, was dropped, and the
    # minimum of every other numeric option passed its range check unseen and left the default.
    def l1_segments(origin):
        log = Timelog(maintenance="disabled", window_size=3600, window_origin=origin, time_unit="s")
        try:
            for i in range(20):  # 1_700_000_000 is 800 s into an hour: one window at offset 0, two at offset 1792
                log.append(1_700_000_000 + 100 * i, i)
            log.flush()
            log.compact()
            while log.maint_step():
                pass
            return log.stats()["storage"]["segments_l1"]
        finally:
            log.close()

    assert l1_segments(-2**63 + 3600) == 2, "trigger not reached: the grid at offset 1792 splits the records"
    assert l1_segments(-2**63) == 2  # the same grid; v1.4.0 dropped the origin: 1 segment
    for kwargs in ({"memtable_max_bytes": -2**63}, {"window_size": -2**63},
                   {"adaptive": {"min_window": -2**63}}, {"compaction": {"max_inputs": -2**63}},
                   {"delete_debt_threshold": -1.0}, {"adaptive": {"alpha": -1.0}}):
        with pytest.raises(ValueError):
            Timelog(maintenance="disabled", **kwargs)


@pytest.mark.parametrize("kwargs, exc, name", [
    ({"time_unit": None}, TypeError, "time_unit"),
    ({"memtable_max_bytes": "x"}, TypeError, "memtable_max_bytes"),
    ({"memtable_max_bytes": 2**70}, OverflowError, "memtable_max_bytes"),
    ({"window_size": 2**70}, OverflowError, "window_size"),
    ({"delete_debt_threshold": "x"}, TypeError, "delete_debt_threshold"),
    ({"adaptive": {"target_records": "x"}}, TypeError, "adaptive['target_records']"),
])
def test_f125_type_and_overflow_errors_name_the_parameter(kwargs, exc, name):
    # F-125 (CP3-B-4): getargs' own text named no parameter: "Timelog() argument 1 must be str, not None" for
    # time_unit=None, "Python int too large to convert to C ssize_t" for memtable_max_bytes=2**70.
    with pytest.raises(exc, match=rf"^Timelog\(\) {re.escape(name)}: "):
        Timelog(maintenance="disabled", **kwargs)


@pytest.mark.parametrize("min_ts, exc", [("a", TypeError), (1.5, TypeError), (2**63, OverflowError)])
def test_f339_min_ts_errors_name_the_option(min_ts, exc):
    # F-339 (S4): the facade converts min_ts itself, and its errors named no option: "'str' object cannot be
    # interpreted as an integer", "timestamp 9223372036854775808 is outside int64 range [...]". The types stay.
    with pytest.raises(exc, match=r"^Timelog\(\) min_ts: ") as ei:
        Timelog(maintenance="disabled", min_ts=min_ts)
    assert ei.type is exc
    log = Timelog(maintenance="disabled")
    log.close()
    with pytest.raises(exc, match=r"^Timelog\(\) min_ts: ") as ei:
        log.reopen(min_ts=min_ts)
    assert ei.type is exc and log.closed


def test_f098_with_on_a_never_initialised_log_raises():
    # CP3-A-7: __enter__ checked only `closed`, which __new__ leaves 0, so `with Timelog.__new__(Timelog):` entered a
    # log that reports itself closed (F-101 item 4).
    log = Timelog.__new__(Timelog)
    with pytest.raises(_timelog.TimelogError, match="^Timelog is closed$"):
        with log:
            pass


# A config value whose __index__ calls reopen() while the outer reopen() parses its arguments.
_F005_REENTRANT = textwrap.dedent("""
    import json, os, threading, time
    from timelog import Timelog, TimelogError

    def threads(want=None):
        if not os.path.isdir("/proc/self/task"):
            return None
        for _ in range(100):  # a joined thread stays listed for a moment: wait up to 5 s for `want`
            n = len(os.listdir("/proc/self/task"))
            if n == want or want is None:
                break
            time.sleep(0.05)
        return n

    def base_threads():  # count once a first thread has come and gone (a TSan runtime adds a helper with it)
        t = threading.Thread(target=int)
        t.start()
        t.join()
        for _ in range(100):
            if not os.path.exists(f"/proc/self/task/{t.native_id}"):
                break
            time.sleep(0.05)
        return threads()

    base = base_threads()  # before any log: no worker yet
    log = Timelog()
    log.close()
    refused = []

    class Size:
        def __index__(self):
            try:
                log.reopen()
            except TimelogError as e:
                refused.append(str(e))
            return 1 << 20

    log.reopen(memtable_max_bytes=Size())
    opened = threads(base + 1) if base else None
    log.append(1, "x")
    rows = list(log)
    log.close()
    print(json.dumps({"refused": refused, "rows": len(rows), "threads": [base, opened, threads(base)]}))
""")


def test_f005_reentrant_reopen_from_a_conversion_is_refused():
    # F-005 (a): v1.4.0 let the inner reopen() open an engine, then the outer one overwrote it: one engine and its
    # worker thread leaked per call.
    out = _child(_F005_REENTRANT)
    assert out["refused"] == ["Timelog initialization already in progress"], out
    assert out["rows"] == 1, out  # the outer engine works
    base, opened, closed = out["threads"]
    if base is not None:  # Linux: one worker while open, none after close()
        assert (opened, closed) == (base + 1, base), out


# RLIMIT_NPROC=1: the OS refuses every new thread of this user. The first log starts its worker before the limit.
_F154_SCRIPT = textwrap.dedent("""
    import json, resource
    from timelog import Timelog

    def outcome(fn):
        try:
            fn()
            return "ok"
        except Exception as e:  # noqa: BLE001 - the parent judges the type and the text
            return f"{type(e).__name__}: {e}"

    running = Timelog()
    running.stop_maintenance()
    _, hard = resource.getrlimit(resource.RLIMIT_NPROC)
    resource.setrlimit(resource.RLIMIT_NPROC, (1, hard))
    out = {"open": outcome(Timelog), "start": outcome(running.start_maintenance),
           "enter": outcome(running.__enter__)}
    manual = Timelog(maintenance="disabled")
    manual.append(1, "x")
    out["manual_len"] = len(manual)
    manual.close()
    running.close()
    print(json.dumps(out))
""")


@pytest.mark.skipif(not sys.platform.startswith("linux"), reason="RLIMIT_NPROC limits threads only on Linux")
@pytest.mark.skipif(getattr(os, "geteuid", lambda: -1)() == 0, reason="root is exempt from RLIMIT_NPROC")
def test_f154_thread_limit_raises_timelog_error():
    # F-154: a background log whose worker thread cannot start raised SystemError("internal error").
    out = _child(_F154_SCRIPT)
    assert out["open"] != "ok", f"trigger not reached: a worker thread started under RLIMIT_NPROC=1 {out}"
    for key in ("open", "start", "enter"):
        assert out[key].startswith("TimelogError: could not start the background maintenance thread"), out
    assert out["manual_len"] == 1, out


def test_f028_stats_count_maintenance_failures():
    # F-028: stats() exposes the worker's failed flush/compaction attempts
    # (v1.4.0 had no such counter); a healthy log reports none.
    log = Timelog()
    try:
        log.extend([(i, i) for i in range(1000)])
        log.flush()
        log.compact()
        assert log.stats()["operational"]["maintenance_failures"] == 0
    finally:
        log.close()


def test_f039_stats_bounds_ignore_tombstones():
    # F-039: stats() bounds are those of the stored records. v1.4.0 included
    # tombstone extents: a log holding only cutoff(100) (the state every
    # Timelog(min_ts=100) opened with, F-127) showed [-9223372036854775808..99]
    # in stats() and repr().
    log = Timelog(maintenance="disabled")
    try:
        log.cutoff(100)
        s = log.stats()["storage"]
        assert s["tombstone_count"] == 1, "trigger not reached: no tombstone"
        assert (s["min_ts"], s["max_ts"]) == (None, None)
        assert "[" not in repr(log)
        log.extend([(150, "a"), (160, "b")])
        log.delete(1000, 2000)
        log.flush()
        s = log.stats()["storage"]
        assert (s["min_ts"], s["max_ts"]) == (150, 160)
        assert repr(log).endswith(" [150..160]>")
    finally:
        log.close()


# Payloads whose __del__ calls back into the log (max_ts takes a reader pin,
# so pin_lock) are released by the drain that follows the flush dropping them.
# A release under any internal lock deadlocks there (the binding's hard
# invariant), so the child runs under a timeout.
_REENTRANT_DEL_SCRIPT = textwrap.dedent("""
    from timelog import Timelog

    log = Timelog(maintenance="disabled")
    seen = []

    class Payload:
        def __del__(self):
            seen.append(log.max_ts())

    for t in range(100):
        log.append(t, Payload())
    log.append(1000, "kept")
    log.cutoff(100)   # deletes the 100 payload rows
    log.flush()       # drops them; the drain after it runs each __del__
    assert len(seen) == 100, ("trigger not reached: payloads released", len(seen))
    assert seen == [1000] * 100, seen[:3]
    assert len(log) == 1
    log.close()
    print("ok")
""")


def test_f143_payload_del_reenters_the_log_during_release():
    # F-143: dropped payloads are released with no internal lock held, so a
    # __del__ may use the log. A release under pin_lock deadlocks on every
    # build, but the only test of it ran on 3.14t alone.
    proc = subprocess.run([sys.executable, "-c", _REENTRANT_DEL_SCRIPT], capture_output=True,
                          text=True, timeout=60 * _SLOW, check=False)
    assert (proc.returncode, proc.stdout.strip()) == (0, "ok"), proc.stdout + proc.stderr[-2000:]


def test_f040_the_extension_carries_no_test_seams():
    """F-040: the extension links libtimelog, not the tests' timelog_hooks. nm
    reads a build tree's module; a wheel's stripped module has no symbols.
    F-490: macOS's nm never answered under Rosetta, in the x86_64 wheel's tests."""
    nm = shutil.which("nm")
    if nm is None:
        pytest.skip("no nm")
    try:
        p = subprocess.run([nm, _timelog.__file__], capture_output=True, text=True, timeout=60, check=False)
    except subprocess.TimeoutExpired:
        pytest.skip("nm did not answer in 60 s (F-490): the build tree's run checks it")
    if "no symbols" in p.stderr:
        pytest.skip("a stripped module: the build tree's run checks it")
    assert p.returncode == 0, p.stderr
    seams = sorted(set(re.findall(r" [A-Za-z] (tl_+test_\w+)$", p.stdout, re.M)))
    assert not seams, f"the extension carries the test seams {', '.join(seams)} (F-040)"


def test_f250_a_call_holds_its_keyword_arguments(run_isolated):
    # F-250 (cp12-d-1): PyArg_ParseTupleAndKeywords borrows from the call's kwargs dict, which gc.get_objects()
    # reaches, as _thread.start_new_thread's own dict is reachable. A callback inside the call clears it; the call must
    # still hold every argument it parsed.
    assert run_isolated(textwrap.dedent("""
        import array, gc, json, os
        from timelog import Timelog, _timelog
        dead = []
        class S(str):
            def __del__(self): dead.append(1)
        class A(array.array):
            def __del__(self): dead.append(1)
        class D(dict):
            def __del__(self): dead.append(1)
        class Ix:
            def __init__(self, v, keys=None): self.v, self.keys = v, keys
            def __index__(self):
                if self.keys: clear(self.keys)
                return self.v
            def __del__(self): dead.append(1)
        class Seq:
            def __len__(self): return 2
            def __getitem__(self, i):
                if i == 0: clear({"timestamps", "objects"})
                if i < 2: return i
                raise IndexError
        def clear(keys):   # the caller's d and the call's own copy of it, which also holds a group dict as read (F-301)
            for o in [o for o in gc.get_objects()
                      if type(o) is dict and keys <= o.keys() <= keys | {"adaptive, as read"}]:
                o.clear()
            if dead:
                os._exit(3)   # an argument the call still uses was freed
        log = Timelog(maintenance="disabled")
        d = dict(time_unit=S("us"), maintenance=S("disabled"),
                 adaptive=D(target_records=Ix(1000, {"time_unit", "maintenance", "adaptive"})))
        _timelog.Timelog(**d).close()
        dead.clear()
        d = dict(timestamps=A("q", [1, 2]), objects=Seq())
        log.bulk_append(**d)
        dead.clear()
        d = dict(t1=Ix(0, {"t1", "t2", "kind"}), t2=Ix(10), kind=S("segment"))
        log.page_spans(**d).close()
        print(json.dumps(len(log)))
    """)) == 2


def test_f250_a_call_parses_its_own_copy_of_the_keywords(run_isolated):
    # F-250 (cp12f-a-1): the parser looks each keyword up in the dict as it goes, while Timelog()'s converters run
    # Python. A converter that swaps a later keyword's value in the call's dict handed the parser a value nothing held,
    # and the next swap freed it. The call parses a copy no Python code can reach, filled without running Python:
    # PyDict_Copy runs a dict subclass's __getitem__, which can keep the copy and free what it returned.
    assert run_isolated(textwrap.dedent("""
        import ctypes, gc, json, os
        from timelog import Timelog, _timelog
        keys = {"memtable_max_bytes", "busy_policy", "ooo_budget_bytes"}
        class Ix:
            def __index__(self):
                for o in [o for o in gc.get_objects() if type(o) is dict and o.keys() == keys]:
                    o["busy_policy"] = "".join(("fl", "ush"))
                return 1 << 20
        log = _timelog.Timelog(memtable_max_bytes=Ix(), busy_policy="silent", ooo_budget_bytes=Ix())
        policy = log.busy_policy
        log.close()
        kept = []
        class S(str):
            def __del__(self): os._exit(3)   # the parsed kind was freed in the call
        class T:
            def __index__(self):
                for c in kept: c["kind"] = "segment"
                return 0
        class D(dict):   # passed by reference, as _thread.start_new_thread passes its dict
            def __iter__(self): return iter(list(dict.keys(self)))
            def __getitem__(self, k):
                kept.extend(o for o in gc.get_objects() if type(o) is dict and o.keys() == {"t1", "t2"})
                return S("segment") if k == "kind" else dict.__getitem__(self, k)
        call = ctypes.pythonapi.PyObject_Call
        call.restype, call.argtypes = ctypes.py_object, [ctypes.py_object] * 3
        log = Timelog(maintenance="disabled")
        call(log.page_spans, (), D(t1=T(), t2=10, kind="segment")).close()
        print(json.dumps(policy))
    """)) == "silent"


# One allocation failure at a time around Timelog(), the j-th after a full collection, in a child: a crash kills it.
# j = 0..60, and 0..120 with a deprecated keyword, whose fold allocates more. The collection empties the tuple free
# list and the tuple built after the arming takes back the one that the arming call freed, so the first two-item tuple
# the constructor asks for is allocated. warnings.warn is replaced: the sweep is of timelog's own loops, and CPython's
# warning code can crash there by itself. Its stand-in takes named parameters: a call through *args would build a
# two-item tuple and free it, and the fold's loop would take that one back with no allocation to fail.
# The third sweep does not run on a debug build of CPython 3.14 or later with a GIL. 3.14.3's aborts there by itself,
# in the text of the fold's warning: a list comprehension whose append cannot grow the list releases its new item
# where _Py_Dealloc asserts a saved stack pointer. A comprehension with no timelog aborts the same way; a release
# build and the free-threaded debug build raise MemoryError.
_F314_SCRIPT = textwrap.dedent("""
    import gc, json, warnings, _testcapi
    from timelog import Timelog

    def quiet(message, category=None, stacklevel=1, source=None, *, skip_file_prefixes=()):
        pass

    warnings.warn = quiet
    gc.disable()

    def sweep(n, **kw):
        seen = []
        for j in range(n):
            out, keep, log = "returned", None, None   # keep: the last tuple goes before the collection, not after
            gc.collect()
            _testcapi.set_nomemory(j, j + 1)
            keep = (j, out)
            try:
                log = Timelog(**kw)
            except BaseException as e:  # noqa: BLE001 - every outcome is recorded
                _testcapi.remove_mem_hooks()
                out = type(e).__name__
            _testcapi.remove_mem_hooks()
            if log is not None:
                log.close()
            seen.append(out)
        return seen

    seen = {"no option": sweep(61), "an option": sweep(61, maintenance="disabled")}
    if not (hasattr(sys, "gettotalrefcount") and sys.version_info >= (3, 14) and sys._is_gil_enabled()):
        seen["a deprecated keyword"] = sweep(121, maintenance="disabled", adaptive_target_records=500)
    print(json.dumps(seen))
""")


@pytest.mark.skipif(sys.platform == "win32", reason="resource, which turns the child's core dumps off, is POSIX only")
def test_f314_the_constructor_survives_one_allocation_failure_after_a_collection():
    """F-314: CPython 3.12 to 3.15 with a GIL releases a dict's items iterator it has not tracked yet when the
    iterator's result tuple cannot be allocated, and the process dies: a debug build aborts, a release build writes
    through a null pointer. The facade looped over a dict's items twice in every Timelog(), so one failed allocation
    in the constructor lost every open log. It walks keys now. Here one allocation fails at a time around three
    constructor calls, two on a debug build with a GIL, right after a full collection: the child lives, and each call
    raises MemoryError or returns. The child starts with core dumps off, as red it dies of a signal."""
    import resource

    _need_set_nomemory()
    proc = subprocess.run([sys.executable, "-c", _THREADS_FAIL + _F314_SCRIPT], capture_output=True, text=True,
                          timeout=120 * _SLOW, check=False,
                          preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    assert proc.returncode == 0, f"the child died (rc={proc.returncode}):\n{proc.stderr[-3000:]}"
    for how, seen in json.loads(proc.stdout.strip().splitlines()[-1]).items():
        assert set(seen) == {"MemoryError", "returned"}, f"{how}: {seen}"
        assert seen[-8:] == ["returned"] * 8, f"{how}: the sweep ended before the constructor's last allocation: {seen}"


class _LyingKey(str):
    """A dict key whose text is a known name and whose hash and equality are not str's."""

    def __hash__(self):
        return 1

    def __eq__(self, other):
        return False


@pytest.mark.parametrize("cls", [Timelog, _timelog.Timelog], ids=["facade", "_timelog"])
@pytest.mark.parametrize("group, name", [("adaptive", "target_records"), ("compaction", "max_inputs")])
def test_f301_a_group_key_is_known_by_its_whole_text(cls, group, name):
    """F-301: the binding checked a key of adaptive= or compaction= by strcmp on its UTF-8 and read its value by a
    dict lookup. A key with a NUL after a known name passed the check, and so did a str subclass whose hash and
    equality are not str's: each was accepted and its value never read. The open now checks and reads by the key's
    whole text: such a NUL key is unknown, the error shows the whole key, and a subclass key's value is read."""
    def open_with(keys):
        cls(maintenance="disabled", **{group: keys}).close()

    for key in ("\0" + name, name[:3] + "\0" + name[3:], name + "\0", name + "\0x", name + "\udc80"):
        with pytest.raises(ValueError) as exc_info:
            open_with({key: 5})
        assert str(exc_info.value) == f"Unknown key {key!r} in {group} dict", "the whole key, as repr() shows it"
    with pytest.raises(ValueError, match="^Unknown key"):
        open_with({name: 7, name + "\0x": 5})                # beside the true key too
    with pytest.raises(ValueError, match=f"^Unknown key 'nope' in {group} dict$"):
        open_with({"nope": 5})                               # a plain unknown key reads as before
    option = re.escape(f"{group}['{name}']")
    for key in (_LyingKey(name), type("Honest", (str,), {})(name)):
        with pytest.raises(TypeError, match=rf"^Timelog\(\) {option}: "):
            open_with({key: "no integer"})                   # its value is read, and refused as the plain key's is
        open_with({key: 5})
    with pytest.raises(ValueError, match=f"^Key '{name}' is in {group} dict twice$"):
        open_with({name: 7, _LyingKey(name): 5})             # two keys with one text: neither value is dropped


def test_f301_no_other_string_of_the_caller_stops_at_a_nul():
    """F-301, the same kind: the other strings the binding compares with strcmp come through getargs' "s", which
    refuses a NUL, so none is cut short there: the three str options and kind=."""
    for option, good in (("time_unit", "ms"), ("maintenance", "disabled"), ("busy_policy", "flush")):
        for value in ("\0" + good, good[:1] + "\0" + good[1:], good + "\0", good + "\0x"):
            with pytest.raises(ValueError, match=rf"^Timelog\(\) {option}: embedded null character$"):
                Timelog(**{"maintenance": "disabled", option: value})
    with pytest.raises(TypeError):
        Timelog(maintenance="disabled", **{"time_unit\0x": "ms"})   # a keyword's name is compared whole too
    with Timelog(maintenance="disabled") as log:
        for kind in ("\0segment", "seg\0ment", "segment\0", "segment\0x"):
            for method in (log.page_spans, log.views):
                with pytest.raises(ValueError, match="embedded null character"):
                    method(0, 10, kind=kind)


@pytest.mark.parametrize("act", ["close", "reopen", "append", "raise", "another thread"])
def test_f299_reopen_releases_the_kept_payloads_before_it_opens(act, monkeypatch):
    """F-299: a `with log:` body that raised under an open reader leaves the log closed with its payloads kept until
    reopen(). The open published the new engine and only then released them, so a kept payload whose __del__ called
    close() closed the new engine inside reopen(), which returned normally with the log closed; one that appended
    wrote into the new log. reopen() now releases them first: a __del__ finds a closed log, with the initialization
    guard set, and so does another thread, held here by events while the release runs."""
    import threading

    log = Timelog(maintenance="disabled")
    seen, unraisable = [], []
    in_del, sampled = threading.Event(), threading.Event()
    monkeypatch.setattr(sys, "unraisablehook", lambda u: unraisable.append(u.exc_type))

    class Payload:
        def __del__(self):
            seen.append(("closed", log.closed))
            try:
                if act == "close":
                    log.close()
                elif act == "reopen":
                    log.reopen()
                elif act == "append":
                    log.append(5, "from the finalizer")
                elif act == "raise":
                    raise RuntimeError("the finalizer fails")
                else:
                    in_del.set()
                    seen.append(("the other thread answered", sampled.wait(60)))
            except _timelog.TimelogError as e:
                seen.append(("refused", str(e)))

    def sample():
        if in_del.wait(60):
            seen.append(("another thread reads closed", log.closed))
        sampled.set()

    log.append(1, Payload())
    it = iter(log[0:10])
    with pytest.raises(RuntimeError, match="the body fails"), log:
        raise RuntimeError("the body fails")
    it.close()
    assert log.closed and not seen, "trigger not reached: the closed log keeps its payload"
    thread = threading.Thread(target=sample)
    if act == "another thread":
        thread.start()
    log.reopen()
    if act == "another thread":
        thread.join(60)
    assert not log.closed, "reopen() returned with the log closed"
    assert seen == {
        "close": [("closed", True)],
        "reopen": [("closed", True), ("refused", "Timelog initialization already in progress")],
        "append": [("closed", True), ("refused", "Timelog is closed")],
        "raise": [("closed", True)],
        "another thread": [("closed", True), ("another thread reads closed", True), ("the other thread answered", True)],
    }[act]
    assert unraisable == ([RuntimeError] if act == "raise" else [])
    assert len(log) == 0                       # empty: nothing the finalizer did reached the new engine
    log.append(2, None)
    assert len(log) == 1
    log.close()


def test_f308_an_iterator_bounded_at_ts_max_prints_its_end():
    """F-308: repr() printed the open form `[t1..)` whenever the range ended at TL_TS_MAX, so range(0, TL_TS_MAX) and
    until(TL_TS_MAX), both bounded, read as since(0) and all(). It now prints the iterator's own bound flag, the one
    len() and view() use; the open forms, a plain bounded range and a closed iterator read as before."""
    from timelog import TL_TS_MAX, TL_TS_MIN

    def shown(it):
        with it:
            return repr(it)

    log = Timelog(maintenance="disabled")
    log.extend((i, i) for i in range(3))
    for it, text in (
        (log.range(0, TL_TS_MAX), f"<TimelogIter [0..{TL_TS_MAX}) remaining=3>"),
        (log.until(TL_TS_MAX), f"<TimelogIter [{TL_TS_MIN}..{TL_TS_MAX}) remaining=3>"),
        (log[1:TL_TS_MAX], f"<TimelogIter [1..{TL_TS_MAX}) remaining=2>"),
        (log.range(TL_TS_MAX, TL_TS_MAX), f"<TimelogIter [{TL_TS_MAX}..{TL_TS_MAX}) remaining=0>"),
        (log.since(0), "<TimelogIter [0..) remaining=3>"),                       # the open forms, as before
        (log.all(), f"<TimelogIter [{TL_TS_MIN}..) remaining=3>"),
        (log[1:], "<TimelogIter [1..) remaining=2>"),
        (log.point(TL_TS_MAX), f"<TimelogIter [{TL_TS_MAX}..) remaining=0>"),
        (log.range(0, TL_TS_MAX - 1), f"<TimelogIter [0..{TL_TS_MAX - 1}) remaining=3>"),
        (log.range(0, 2), "<TimelogIter [0..2) remaining=2>"),
    ):
        assert shown(it) == text
    it = log.range(0, TL_TS_MAX)
    it.close()
    assert repr(it) == "<TimelogIter closed>"
    log.close()


# One allocation failure at a time inside next_batch(n) and inside a PageSpanIter's next(), in a child. The sweep is
# every allocation of the call from the last preallocated row on: total() finds the call's allocation count.
_F307_SCRIPT = textwrap.dedent("""
    import json, _testcapi
    from timelog import Timelog

    ROWS = 20000
    N = 5000   # next_batch() appends from row 4,097 on, on every build (F-435)

    def batch(log, fresh, n, k):
        it = log.all()
        got = err = None
        try:
            _testcapi.set_nomemory(k, k + 1)
            got = it.next_batch(n)
        except MemoryError as e:
            err = e
        finally:
            _testcapi.remove_mem_hooks()
        if err is None:
            it.close()
            return "returned" if [o for _, o in got] == fresh[:n] else "returned other rows"
        if it.closed:
            return "closed"
        return f"open, {ROWS - sum(1 for _ in it)} row(s) passed over"

    def spans(log, fresh, n, k):
        it = log.views()
        held, i, err = [None] * 64, 0, None   # the loop's own statements allocate nothing: a MemoryError is next()'s
        try:
            _testcapi.set_nomemory(k, k + 1)
            for span in it:
                held[i] = span
                i += 1
        except MemoryError as e:
            err = e
        finally:
            _testcapi.remove_mem_hooks()
        seen = sum(len(span) for span in held[:i])
        for span in held[:i]:
            span.close()
        if err is None:
            it.close()
            return "returned" if seen == ROWS else "returned other rows"
        if it.closed:
            return "closed"
        for span in it:
            seen += len(span)
            span.close()
        return f"open, {ROWS - seen} row(s) passed over"

    def total(read, log, fresh, n):   # the call's allocations: the least k at which it returns
        lo, hi = 0, 4 * ROWS
        while lo < hi:
            mid = (lo + hi) // 2
            if read(log, fresh, n, mid).startswith("returned"):
                hi = mid
            else:
                lo = mid + 1
        return lo

    def main():
        log = Timelog(maintenance="disabled")
        log.extend((i % 200, i) for i in range(ROWS))   # small timestamps: CPython allocates no int per row read
        log.flush()
        fresh = [o for _, o in log.all()]
        out = {"next_batch": {}, "views": {}}
        first = total(batch, log, fresh, 4096) - 2   # the allocations before the appends
        for read, name, ks in ((batch, "next_batch", range(first, total(batch, log, fresh, N))),
                               (spans, "views", range(total(spans, log, fresh, 0)))):
            for k in ks:
                kind = read(log, fresh, N, k)
                out[name][kind] = out[name].get(kind, 0) + 1
        log.close()
        print(json.dumps(out))

    main()
""")


def test_f307_a_reader_closes_when_an_allocation_fails_after_its_cursor_moved():
    """F-307: next_batch() fetches a row from the iterator and then stores it: past the 4,096 preallocated slots, by
    an append that can fail, on every build since F-435. The call then dropped the rows it had fetched
    and raised MemoryError with the iterator open and advanced, so a caller who caught the error and read on got the
    rows after a gap. A PageSpanIter did the same when the span object could not be allocated: a page of rows passed
    over. Both now close, as a failed row always did, and reading on yields nothing. A failure before the cursor moved
    leaves the reader open with nothing passed over."""
    _need_set_nomemory()
    out = _child(_F307_SCRIPT)
    for reader, seen in out.items():
        assert not [kind for kind in seen if kind not in ("closed", "open, 0 row(s) passed over")], f"{reader}: {seen}"
        assert seen.get("closed"), f"{reader}: no allocation failed inside the read: {seen}"


def test_f306_with_span_raises_what_close_raises_while_a_view_is_alive():
    """F-306: a `with span:` block that left a memoryview of span.timestamps alive ended normally with the span open
    and pinned, where span.close() raises BufferError and the docs said the span closes at the end of the block. A
    block that succeeded now ends in close()'s BufferError, as `with log:` ends in its own close()'s error. A block
    that raised keeps its error, and the span stays open until the view is released."""
    log = Timelog(maintenance="disabled")
    log.extend((i, i) for i in range(10))
    log.flush()
    refusal = "cannot close PageSpan: buffer is exported"

    def span_of_all():
        (span,) = log.views()
        return span

    with span_of_all() as span:                      # no view: the span closes
        assert len(span) == 10
    assert span.closed
    with span:                                       # a closed span: nothing to do
        pass
    with span_of_all() as span:                      # a view released inside the block: the span closes
        with span.timestamps as mv:
            assert mv[9] == 9
    assert span.closed

    for views in ("one", "two", "a view of a view"):
        span = span_of_all()
        with pytest.raises(BufferError) as raised:
            with span:
                held = [span.timestamps, span.timestamps][:2 if views == "two" else 1]
                if views == "a view of a view":
                    held = [held[0][2:]]
        assert str(raised.value) == refusal and raised.value.__context__ is None, views
        assert not span.closed and held[-1][0] == (2 if views == "a view of a view" else 0), views
        with pytest.raises(BufferError, match=refusal):     # the words are close()'s own
            span.close()
        for mv in held[:-1]:
            mv.release()
        assert span.__exit__(KeyError, KeyError("x"), None) is False and not span.closed, views   # one view is left
        held[-1].release()
        with span:                                          # the last view is gone: the next block's end closes it
            pass
        assert span.closed, views

    span = span_of_all()
    with pytest.raises(KeyError, match="the body's own error") as raised:
        with span:
            mv = span.timestamps
            raise KeyError("the body's own error")
    assert raised.value.__context__ is None and not span.closed and mv[9] == 9
    mv.release()
    span.close()
    log.close()


# A child: a payload that clears the error indicator upsets the interpreter itself; a debug build of CPython aborts.
_F310_SCRIPT = textwrap.dedent("""
    import ctypes, gc, json, weakref
    from timelog import Timelog

    class Sub(Timelog):
        def __del__(self):   # replaces tp_finalize: the handle context is torn down in tp_dealloc
            pass

    class Marker:
        pass

    def capsule():   # a C payload whose deallocator clears the error indicator: PyErr_Clear as a capsule's destructor
        new = ctypes.pythonapi.PyCapsule_New
        new.restype, new.argtypes = ctypes.py_object, [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_void_p]
        return new(1, None, ctypes.cast(ctypes.pythonapi.PyErr_Clear, ctypes.c_void_p).value)

    def make(cls, where):
        log = cls(maintenance="disabled", drain_batch_limit=1)
        for i in range(3):
            log.append(i, capsule())
        if where == "retired":
            log.delete_range(0, 3)
            log.flush()   # retires the three payloads; this call's drain releases one of them
            assert log.retired_queue_len == 2, log.retired_queue_len
        return log

    out = {}
    for cls in (Sub, Timelog):
        for where in ("live", "retired"):
            err = None
            try:
                make(cls, where).append("not a timestamp", None)   # the temporary log dies under this TypeError
                got = "returned"
            except BaseException as e:  # noqa: BLE001 - every outcome is recorded
                got, e.marker = type(e).__name__, Marker()   # an error takes no weak reference; its attribute does
                err = weakref.ref(e.marker)
            gc.collect()
            if err is not None and err() is not None:   # the drain gives the error back, keeping no reference
                got += ", kept alive"
            out[f"{cls.__name__}, {where}"] = got
    print(json.dumps(out))
""")


def test_f310_a_drain_keeps_the_exception_its_caller_is_raising():
    """F-310: a log that is a temporary of a failing call, make().append(bad, obj), is released under that call's
    TypeError. A subclass with __del__ has its handle context torn down in tp_dealloc, where the forced drain released
    the removed payloads with the error set and no guard: a payload of a C type whose deallocator clears the error
    indicator turned the TypeError into SystemError("error return without exception set"). The drain now sets the
    pending exception aside as the release of the live table does. The plain class and the payloads still in the log
    are the controls: they kept it before. The error comes back with no reference kept: a marker it carries is freed
    (round 2's V4: a drain that gave it back with an extra reference leaked the error, its traceback and frames)."""
    out = _child(_F310_SCRIPT)
    assert out == {"Sub, live": "TypeError", "Sub, retired": "TypeError",
                   "Timelog, live": "TypeError", "Timelog, retired": "TypeError"}


def test_f333_bulk_append_gives_the_buffer_back_before_the_callers_code_runs(run_isolated):
    """F-333 (CP12-D-3): bulk_append() held the timestamps buffer while it ran the caller's code, mostly_ordered's
    __bool__, the facade's _mostly_ordered_default and a warning hook of the unit hint, and read the buffer after it.
    Code there that moves the exporter's memory, as ctypes.resize() or numpy's resize(refcheck=False) do, made it read
    freed memory: a heap use after free under ASan, other timestamps than the caller's on a release build. It copies
    the timestamps and gives the buffer back first. A PEP 688 exporter shows the order on every build; ctypes.resize(),
    in a child, the stored rows."""
    import array
    import warnings

    class Buf:   # PEP 688: counts the buffers it has out
        def __init__(self, ts):
            self.arr, self.out, self.seen = array.array("q", ts), 0, []

        def __buffer__(self, flags):
            self.out += 1
            return memoryview(self.arr)

        def __release_buffer__(self, view):
            self.out -= 1

    class Mostly:
        def __init__(self, buf):
            self.buf = buf

        def __bool__(self):
            self.buf.seen.append(self.buf.out)
            return True

    buf1, buf2 = Buf([1, 2, 3]), Buf([4, 5, 6])

    class Log(Timelog):
        @property
        def _mostly_ordered_default(self):
            return Mostly(buf2)

        @_mostly_ordered_default.setter
        def _mostly_ordered_default(self, value):
            pass

    log = Timelog(maintenance="disabled", time_unit="ms")
    log.bulk_append(buf1, [None] * 3, mostly_ordered=Mostly(buf1))
    sub = Log(maintenance="disabled", time_unit="ms")
    sub.bulk_append(buf2, [None] * 3)
    us = 1_700_000_000_000_000
    buf3 = Buf([us, us + 1])
    hinted = Timelog(maintenance="disabled")   # no time_unit: the hint is armed
    shown = warnings.showwarning   # catch_warnings() does not restore it where warnings are context-aware (3.14t)
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("always")
            warnings.showwarning = lambda *a, **k: buf3.seen.append(buf3.out)
            hinted.bulk_append(buf3, [None] * 2)
    finally:
        warnings.showwarning = shown
    assert (buf1.seen, buf2.seen, buf3.seen) == ([0], [0], [0])   # no buffer out when the caller's code ran
    assert [[ts for ts, _ in lg] for lg in (log, sub, hinted)] == [[1, 2, 3], [4, 5, 6], [us, us + 1]]
    assert (buf1.out, buf2.out, buf3.out) == (0, 0, 0)
    for lg in (log, sub, hinted):
        lg.close()
    assert run_isolated(textwrap.dedent("""
        import ctypes, json
        from timelog import Timelog
        n = 4096   # far past ctypes' inline storage: the data is a heap block that resize() reallocates
        arr = (ctypes.c_int64 * n)(*range(n))
        class Mostly:
            def __bool__(self):
                ctypes.resize(arr, 8 * n * 64)   # frees the exported block: no flag, no error
                return True
        log = Timelog(maintenance="disabled", time_unit="ms")
        log.bulk_append(arr, [None] * n, mostly_ordered=Mostly())
        print(json.dumps([ts for ts, _ in log] == list(range(n))))
    """)) is True


@pytest.mark.skipif(sys.platform == "win32", reason="libc's raise() is reached through ctypes.CDLL(None)")
def test_f336_a_write_raises_a_pending_ctrl_c_before_it_frees_payloads(run_isolated):
    """F-336 (RC-M5-CTRLC): a Ctrl-C pending when append(), log[ts] = obj, bulk_append(), extend() or a delete ended
    was taken by the first retired payload's __del__ the write's drain ran: CPython printed it there and the call
    returned. The write now raises it before that drain, stored or applied; the payloads wait for the next drain.
    libc's raise() through ctypes leaves SIGINT pending with no bytecode after it, from a timestamp's __index__ or from
    mostly_ordered's __bool__. The raw extend() of a list drains with no check before it on the way (merge 2, owed
    item 2); the facade's extend() runs bytecode after the __index__, so the Ctrl-C comes before a row is stored."""
    out = run_isolated(textwrap.dedent("""
        import array, ctypes, functools, gc, json, signal, sys
        from timelog import Timelog, _timelog
        libc = ctypes.CDLL(None)
        trip = functools.partial(getattr(libc, "raise"), int(signal.SIGINT))   # returns 0
        trip_bool = functools.partial(ctypes.CFUNCTYPE(ctypes.c_bool, ctypes.c_int)(("raise", libc)),
                                      int(signal.SIGINT))                     # returns False
        class TS:
            __index__ = staticmethod(trip)
        class Mostly:
            __bool__ = staticmethod(trip_bool)
        class P:
            def __del__(self):
                pass
        lost = []
        sys.unraisablehook = lambda u: lost.append(type(u.exc_value).__name__)
        out = {}
        for name, call in {"append": lambda log: log.append(TS(), "x"),
                           "log[ts] = obj": lambda log: log.__setitem__(TS(), "x"),
                           "bulk_append": lambda log: log.bulk_append(array.array("q", [0]), ["x"],
                                                                      mostly_ordered=Mostly()),
                           "delete_range": lambda log: log.delete_range(TS(), 5),
                           "delete_before": lambda log: log.delete_before(TS()),
                           "raw extend": lambda log: _timelog.Timelog.extend(log, [(TS(), "x")]),
                           "raw extend, mostly_ordered": lambda log: _timelog.Timelog.extend(
                               log, [(0, "x")], mostly_ordered=Mostly()),
                           "extend": lambda log: log.extend([(TS(), "x")])}.items():
            log = Timelog(maintenance="disabled", drain_batch_limit=1, time_unit="ms")
            log.extend([(-1, "a"), (1, "b")] + [(-10 - i, P()) for i in range(6)])
            log.delete_range(-100, -1)
            log.flush()   # retires the six payloads; its drain frees one
            gc.collect()
            try:
                call(log)
                got = "returned"
            except KeyboardInterrupt:
                got = "KeyboardInterrupt"
            queued = log.retired_queue_len   # before the read below, whose own drain frees one
            out[name] = [got, [ts for ts, _ in log], queued, lost[:]]
            lost.clear()
            log.close()
        print(json.dumps(out))
    """))
    raised, stored = "KeyboardInterrupt", [-1, 0, 1]
    assert out == {"append": [raised, stored, 5, []], "log[ts] = obj": [raised, stored, 5, []],
                   "bulk_append": [raised, stored, 5, []], "delete_range": [raised, [-1], 5, []],
                   "delete_before": [raised, [1], 5, []], "raw extend": [raised, stored, 5, []],
                   "raw extend, mostly_ordered": [raised, stored, 5, []], "extend": [raised, [-1, 1], 5, []]}


_INT64_TEXT = "^timestamp is outside int64 range \\[-9223372036854775808, 9223372036854775807\\]$"


def test_f327_an_int_too_long_to_print_raises_overflow_error():
    """F-327 (codex 13): the OverflowError text printed the timestamp, and CPython refuses to print an int of more than
    sys.get_int_max_str_digits() digits: 10**5000 raised that ValueError from every method, where the docs promise
    OverflowError, and insert_on_error=True raised where it skips. An int beyond a float is no longer printed; a
    shorter one is, in C and in the facade."""
    big = 10**5000
    log = Timelog(maintenance="disabled")
    calls = {"append": lambda: log.append(big, None), "setitem": lambda: log.__setitem__(big, None),
             "extend": lambda: log.extend([(big, None)]), "extend it": lambda: log.extend(iter([(big, None)])),
             "delete": lambda: log.delete(big), "cutoff": lambda: log.cutoff(big),
             "delitem": lambda: log.__delitem__(big), "slice": lambda: log[big:], "at": lambda: log.at(big),
             "raw extend": lambda: _timelog.Timelog.extend(log, [(big, None)])}
    for name, call in calls.items():
        with pytest.raises(OverflowError, match=_INT64_TEXT):
            call()
        assert len(log) == 0, name
    for call in (lambda: log.append(2**70, None), lambda: log.delete(-2**70)):   # a printable one keeps its value
        with pytest.raises(OverflowError, match="^timestamp -?1180591620717411303424 is outside int64 range "):
            call()
    with pytest.warns(DeprecationWarning), pytest.warns(RuntimeWarning, match="skipped 1 record"):
        log.extend([(big, None), (3, None)], insert_on_error=True)
    assert len(log) == 1
    log.close()


def test_f327_an_int_too_long_to_print_imports_nothing():
    """F-327 (codex 13): with the digit limit off, the OverflowError text of a very long timestamp made CPython import
    _pylong on the write's error path, in C and in the facade. The text no longer converts such an int."""
    assert _child(textwrap.dedent("""
        import json, sys
        from timelog import Timelog
        sys.set_int_max_str_digits(0)
        log = Timelog(maintenance="disabled")
        seen = []
        for call in (lambda: log.append(10**20000, None), lambda: log.delete(10**20000)):
            try:
                call()
            except OverflowError as e:
                seen.append([len(str(e)) < 100, "_pylong" in sys.modules])
        print(json.dumps(seen))
    """)) == [[True, False], [True, False]]


def test_f327_the_raw_extend_checks_the_min_ts_floor():
    """F-327 (codex 13a, WP-13-RAW-FLOOR): append() and bulk_append() check the min_ts floor in C, extend() checked it
    in the facade alone. The raw extend() stored a row below the floor and returned, from a list and from an iterator.
    Its pair parse now checks it, with append()'s text."""
    log = Timelog(maintenance="disabled", min_ts=10)
    for rows in ([(9, "p")], iter([(9, "p")]), [(10, "p"), (-5, "p")]):
        with pytest.raises(ValueError, match="^timestamp (9|-5) is below min_ts boundary \\(10\\)$"):
            _timelog.Timelog.extend(log, rows)
        assert len(log) == 0
    _timelog.Timelog.extend(log, [(10, "p")])
    log.extend([(11, "p")])
    assert [ts for ts, _ in log] == [10, 11]
    log.close()


# One allocation failure at a time (k = 0..79) in a delete whose bound fires the unit hint: F-338's frame walk makes the
# frame objects of the facade's caller, and one that cannot be made leaves its MemoryError set. A child: a debug build
# aborts on a warning raised with an error pending.
_F338_NOMEM_SCRIPT = textwrap.dedent("""
    import json, warnings, _testcapi
    from timelog import Timelog
    NS = 1_700_000_000_000_000_000

    def inner(log, how):
        if how == "cutoff":
            log.cutoff(NS)
        else:
            del log[0:NS]

    def outer(log, how):   # frames above the facade's, for the walk to make
        inner(log, how)

    def sweep(how):
        seen = {}
        for k in range(80):
            log = Timelog(maintenance="disabled")   # no time_unit: the hint is armed
            log.append(1, "a")
            err = None
            try:
                _testcapi.set_nomemory(k, k + 1)
                outer(log, how)
            except BaseException as e:  # noqa: BLE001 - every outcome is recorded
                err = e
            finally:
                _testcapi.remove_mem_hooks()
            res = ("returned" if err is None else type(err).__name__) + (", applied" if len(log) == 0 else "")
            seen[res] = seen.get(res, 0) + 1
            log.close()
        return seen

    warnings.simplefilter("always")
    warnings.showwarning = lambda *a, **k: None
    print(json.dumps({how: sweep(how) for how in ("cutoff", "del log[a:b]")}))
""")


def test_f338_the_hints_frame_walk_keeps_a_failed_allocation_a_memory_error():
    """F-338: tl_py_caller_level() walked on when PyFrame_GetBack() could not make a frame object, and the warning
    then ran with that MemoryError pending: SystemError on 3.13 to 3.15 release builds, a fatal error on debug ones.
    The walk's error now ends the hint as any error of its does: MemoryError, and the delete is not applied."""
    _need_set_nomemory()
    out = _child(_F338_NOMEM_SCRIPT)
    for how, seen in out.items():
        assert set(seen) <= {"returned, applied", "MemoryError"}, f"{how}: {seen}"
        assert seen.get("MemoryError"), f"{how}: no allocation failed: {seen}"


_F298_RULE = "breaks the rule that close\\(\\), reopen\\(\\) and configure\\(\\) are serialized against every other use"
_F298_FLOOR = ("extend\\(\\): the log was reopened with another min_ts than the one this call checks its input "
               f"against, which {_F298_RULE}")


def _f298_log(route, act):
    """A log for one route of F-298 and the call's input: (log, rows, the rows the call commits before the change).
    The input closes the log at its row `at`, and reopens it unless act is "close"; a "drain" route does it from a
    payload's __del__ that the call's last drain runs (drain_batch_limit=1 keeps three queued)."""
    log = Timelog(maintenance="disabled", drain_batch_limit=1)
    n, at, committed = {"between": (3000, 2000, 1024), "tail": (1500, 1200, 1024), "end": (2048, 2048, 2048),
                        "drain": (1500, None, 1500), "drain_at_a_chunk_end": (2048, None, 2048),
                        "first": (3000, 10, 0)}[route]

    def change():
        log.close()
        if act == "reopen":
            log.reopen()

    if at is None:
        armed = []

        class Payload:
            def __del__(self):
                if armed:
                    armed.clear()
                    change()

        for i in range(4):
            log.append(-10 - i, Payload())
        log.delete_range(-100, -1)     # retired when flush() drops their rows
        log.flush()                    # its own drain frees one, unarmed; three stay queued
        armed.append(True)

    def rows():
        for i in range(n + 1):
            if i == at:
                change()
            if i < n:
                yield (i, None)
    return log, rows(), committed


@pytest.mark.parametrize("raw", [False, True], ids=["facade", "raw"])
@pytest.mark.parametrize("act", ["reopen", "close"])
@pytest.mark.parametrize("route", ["between", "tail", "end", "drain", "drain_at_a_chunk_end", "first"])
def test_f298_extend_raises_when_its_log_is_closed_after_its_first_commit(route, act, raw):
    """F-298: code extend() ran that closed and reopened the log after its first commit of 1,024 rows made it return
    normally with part of its rows, or none: between two chunks with 1,976 of 3,000 in the reopened log, before the
    tail's commit 476 of 1,500, at the end of a 2,048-row input or from a payload's __del__ in the last drain 0. A
    close alone there returned with the log closed. Now extend() raises TimelogError, with no note, that names the
    lifecycle rule and the rows that went with the closed log. A close alone between chunks raises "Timelog is closed"
    with the note, as before. A reopen before the first commit loses nothing: every row goes into the reopened log."""
    log, rows, committed = _f298_log(route, act)
    call = (lambda: _timelog.Timelog.extend(log, rows)) if raw else (lambda: log.extend(rows))
    if route == "first":
        if act == "reopen":
            call()
            assert len(log) == 3000
        else:
            with pytest.raises(_timelog.TimelogError, match="^Timelog is closed$") as ei:
                call()
            assert getattr(ei.value, "__notes__", None) is None
    elif act == "close" and route in ("between", "tail"):
        with pytest.raises(_timelog.TimelogError) as ei:
            call()
        assert (str(ei.value), ei.value.__notes__) == ("Timelog is closed", [_NOTE.format(committed)])
    else:
        what = "closed and reopened" if act == "reopen" else "closed"
        with pytest.raises(_timelog.TimelogError, match=f"^extend\\(\\): the log was {what} during this call, which "
                           f"{_F298_RULE} of the log: the {committed} record\\(s\\) this call stored went with the "
                           "closed log") as ei:
            call()
        assert getattr(ei.value, "__notes__", None) is None
        assert str(ei.value).endswith("reopened log holds none of this call's records") == (act == "reopen")
    assert log.closed == (act == "close")
    if not log.closed:
        assert len(log) == (3000 if route == "first" else 0), "a row of the call is in the reopened log"
        log.close()


@pytest.mark.parametrize("form", ["pairs", "iterator"])
def test_f298_a_write_that_finds_a_reopen_s_new_engine_finds_its_floor(form):
    """F-298, fin-ext's verifier: reopen(min_ts=100) published the new engine and then set its floor. Another thread's
    extend() whose first commit landed between the two had its rows, checked against the old floor, stored below the
    new one, and returned: 1 of 300 races on 3.13. A profile hook runs an extend() there, in one thread: it stored
    3,000 rows, 100 below the new floor. The floor is published with the engine now: that extend() raises ValueError
    and stores nothing."""
    log = Timelog(maintenance="disabled", min_ts=0)
    log.close()
    seen = []

    def hook(frame, event, arg):
        if not seen and frame.f_code.co_name == "_open" and not log.closed:   # the first event after the open
            sys.setprofile(None)
            rows = [(i, None) for i in range(3000)]
            try:
                log.extend(rows if form == "pairs" else iter(rows))
                seen.append("returned")
            except ValueError as e:
                seen.append(str(e))

    sys.setprofile(hook)
    try:
        log.reopen(min_ts=100)
    finally:
        sys.setprofile(None)
    assert seen == ["timestamp 0 is below min_ts boundary (100)"]
    assert (log.closed, log.min_ts_floor, len(log)) == (False, 100, 0)
    log.close()


@pytest.mark.parametrize("shape", ["generator", "list"])
def test_f298_another_thread_s_reopen_between_two_chunks_fails_the_extend(shape, monkeypatch):
    """F-298: another thread that closed and reopened the log between two of extend()'s chunks made it return
    normally with part of its rows, in 36 of 90 calls of a generator on 3.13 and 38 of 90 on 3.14t. Forced here by
    events: at row 1,500 the input, or for a list the time-unit hint's warning hook in the C stream, waits until the
    other thread has done it. The call raises TimelogError and the reopened log holds none of its rows."""
    import threading
    import warnings

    log = Timelog(maintenance="disabled")   # no time_unit: the hint is armed
    asked, cycled = threading.Event(), threading.Event()

    def cycle():
        if asked.wait(60):
            log.close()
            log.reopen()
        cycled.set()

    def wait_for_the_cycle(*args, **kwargs):
        asked.set()
        assert cycled.wait(60), "the other thread did not answer"

    def generator():
        for i in range(3000):
            if i == 1500:
                wait_for_the_cycle()
            yield (i, None)

    monkeypatch.setattr(warnings, "showwarning", wait_for_the_cycle)   # 3.14t's catch_warnings does not restore it
    rows = generator() if shape == "generator" else [(10**15 if i == 1500 else i, None) for i in range(3000)]
    thread = threading.Thread(target=cycle)
    thread.start()
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("always")
            with pytest.raises(_timelog.TimelogError, match=f"closed and reopened during this call, which {_F298_RULE}"
                               " of the log: the 1024 record\\(s\\) this call stored went with the closed log"):
                log.extend(rows)
    finally:
        asked.set()
        thread.join(60)
    assert cycled.is_set() and not log.closed and len(log) == 0
    log.close()


@pytest.mark.parametrize("form", ["pairs", "two_containers", "iterator"])
def test_f298_a_reopen_between_the_check_and_the_c_stream_stores_nothing(form):
    """F-298, fin-ext's verifier: another thread's reopen(min_ts=100) after the facade's check and its floor compare,
    before the C stream read its own floor, had all 3,000 rows of a sized input stored, 100 below the new floor, and
    extend() returned: 1 to 27 of 300 races on 3.14t. A profile hook places that reopen at the return of the facade's
    _stream, in one thread. The floor is compared at the C stream's first read now: TimelogError, nothing stored. An
    iterator, checked as the C stream reads it, raised the ValueError of a row below the new floor."""
    log = Timelog(maintenance="disabled", min_ts=0)

    def hook(frame, event, arg):
        if event == "return" and frame.f_code.co_name == "_stream":
            sys.setprofile(None)
            log.close()
            log.reopen(min_ts=100)

    sys.setprofile(hook)
    try:
        with pytest.raises(_timelog.TimelogError, match=f"^{_F298_FLOOR} of the log; nothing was stored$") as ei:
            if form == "pairs":
                log.extend([(i, None) for i in range(3000)])
            elif form == "iterator":
                log.extend((i, None) for i in range(3000))
            else:
                log.extend(list(range(3000)), [None] * 3000)
    finally:
        sys.setprofile(None)
    assert getattr(ei.value, "__notes__", None) is None
    assert (log.closed, log.min_ts_floor, len(log)) == (False, 100, 0)
    log.close()


@pytest.mark.parametrize("shape", ["pairs", "two_containers", "iterator", "raw_iterator", "objects_iterator",
                                   "objects_iter", "ts_iter", "objects_unsized"])
def test_f298_a_reopen_with_another_floor_before_the_first_commit_stores_nothing(shape):
    """F-298: rows are checked against the min_ts floor before they are stored. A row's __index__ that reopened the
    log with min_ts=100 during the facade's check of a sized input made extend() store 100 rows below the new floor
    and return; so did an iterator that did it at row 10, before the C stream's first commit, and the iterator of
    the objects in the two-argument form: the 10 rows read before it, below the new floor. The rows after it are
    above the floor, so no check of a row sees the change. The facade compares the floor around its check of a sized
    input, and the C stream at its first commit with the floor it read at its start: TimelogError, nothing stored.
    fin-ext's verifier: a sized objects container whose __iter__ did it, which the facade ran after its compare when
    it made its zip, had all 200 rows stored, 10 below the new floor, and extend() returned. The C stream's first
    read compares the floor once more. A sized timestamps container whose __iter__ did it, or an objects container
    with no len(), each before the check read the floor, raised the ValueError of a row below the new floor; with
    rows above it the first stored nothing and raised TimelogError. The check compares the call's floor first."""
    log = Timelog(maintenance="disabled", min_ts=0)

    class Ts:
        def __init__(self, v):
            self.v = v

        def __index__(self):
            if self.v == 50:
                change()
            return self.v

    def change():
        log.close()
        log.reopen(min_ts=100)

    values = list(range(10)) + list(range(100, 290))   # 10 below the new floor, read before the reopen

    def rows():
        for i, v in enumerate(values):
            if i == 10:
                change()
            yield (v, None)

    def objects():
        for i in range(200):
            if i == 10:
                change()
            yield None

    class Objects:   # sized, so the facade checks the timestamps; its __iter__ itself reopens
        def __len__(self):
            return 200

        def __iter__(self):
            change()
            return iter([None] * 200)

    class TsIter:   # sized; its __iter__, which the facade's zip calls before the check, reopens
        def __len__(self):
            return 200

        def __iter__(self):
            change()
            return iter(values)

    class ObjectsUnsized:   # no len(): the facade zips it before the check, which the C stream runs as it reads
        def __iter__(self):
            change()
            return iter([None] * 200)

    stamps = [Ts(i) for i in range(200)]
    call = {"pairs": lambda: log.extend([(ts, None) for ts in stamps]),
            "two_containers": lambda: log.extend(stamps, [None] * 200),
            "iterator": lambda: log.extend(rows()),
            "raw_iterator": lambda: _timelog.Timelog.extend(log, rows()),
            "objects_iterator": lambda: log.extend(values, objects()),
            "objects_iter": lambda: log.extend(values, Objects()),
            "ts_iter": lambda: log.extend(TsIter(), [None] * 200),
            "objects_unsized": lambda: log.extend(iter(values), ObjectsUnsized())}[shape]
    if shape in ("pairs", "two_containers", "objects_iter", "ts_iter", "objects_unsized"):
        message = f"^{_F298_FLOOR} of the log; nothing was stored$"
    else:
        message = (f"^extend\\(\\): the log was closed and reopened during this call, which {_F298_RULE} of the log: "
                   "the 0 record\\(s\\) this call stored went with the closed log, and the reopened log holds none")
    with pytest.raises(_timelog.TimelogError, match=message) as ei:
        call()
    assert getattr(ei.value, "__notes__", None) is None
    assert (log.closed, log.min_ts_floor, len(log)) == (False, 100, 0)
    log.extend([(100, None)])
    assert len(log) == 1
    log.close()


@pytest.mark.parametrize("shape", ["pairs", "two_containers", "iterator", "after_a_commit"])
def test_f298_a_reopen_that_lowers_the_floor_fails_the_extend_at_a_row_between_the_floors(shape):
    """F-298, fin-ext's second check: a reopen(min_ts=0) during the check of a call that read min_ts=100 had a row at
    50, between the two floors, raise the ValueError of the call's floor, where the docs say TimelogError. Letting
    that row on to the floor compare after the check is no fix: a second reopen that puts 100 back before it, as the
    sized shapes do at row 305, has the row stored below the floor. The check raises the F-298 error at the row while
    the floor is not the call's. After the first commit, the chunk the C stream stored went with the closed log."""
    log = Timelog(maintenance="disabled", min_ts=100)

    def change(floor):
        log.close()
        log.reopen(min_ts=floor)

    class Ts:
        def __init__(self, v):
            self.v = v

        def __index__(self):
            if self.v in (205, 305):
                change(0 if self.v == 205 else 100)
            return self.v

    def rows():
        for i in range(1100):
            if i == (1030 if shape == "after_a_commit" else 5):
                change(0)
                yield (50, None)
            yield (200 + i, None)

    stamps = [Ts(v) for v in [*range(200, 210), 50, *range(300, 400)]]
    call = {"pairs": lambda: log.extend([(ts, None) for ts in stamps]),
            "two_containers": lambda: log.extend(stamps, [None] * len(stamps)),
            "iterator": lambda: log.extend(rows()),
            "after_a_commit": lambda: log.extend(rows())}[shape]
    with pytest.raises(_timelog.TimelogError,
                       match=f"^{_F298_FLOOR} of the log; the reopened log holds none of this call's records$") as ei:
        call()
    assert getattr(ei.value, "__notes__", None) is None
    assert (log.closed, log.min_ts_floor, len(log)) == (False, 0, 0)
    log.extend([(0, None)])
    assert len(log) == 1
    log.close()


@pytest.mark.parametrize("at", [5, 1030], ids=["before_a_commit", "after_a_commit"])
def test_f298_a_raw_extend_whose_input_lowers_the_floor_fails_at_a_row_between_the_floors(at):
    """F-298, fin-ext's second check, N1 in C (merge 2, owed item 17 b): the raw extend() of an iterator that reopened
    the log with min_ts=0, then gave a row at 50, raised the parse's ValueError of the floor the call read, 100, which
    the log no longer had. The parse refuses that row as the F-298 error now: TimelogError that names the rule and the
    rows that went with the closed log, as the facade's check does at such a row."""
    log = Timelog(maintenance="disabled", min_ts=100)

    def rows():
        for i in range(1100):
            if i == at:
                log.close()
                log.reopen(min_ts=0)
                yield (50, None)
            yield (200 + i, None)

    stored = 1024 if at > 1024 else 0
    with pytest.raises(_timelog.TimelogError, match=f"^extend\\(\\): the log was closed and reopened during this call, "
                       f"which {_F298_RULE} of the log: the {stored} record\\(s\\) this call stored went with the "
                       "closed log, and the reopened log holds none of this call's records$") as ei:
        _timelog.Timelog.extend(log, rows())
    assert getattr(ei.value, "__notes__", None) is None
    assert (log.closed, log.min_ts_floor, len(log)) == (False, 0, 0)
    log.close()


@pytest.mark.parametrize("form", [list, tuple])
@pytest.mark.parametrize(("start", "new", "at", "stamps"), [
    (0, 100, 150, range(200)), (0, 100, 50, range(200)), (100, 0, 205, [*range(200, 210), 50, *range(300, 400)])],
    ids=["raised", "raised_with_rows_below_it", "lowered"])
def test_f298_the_raw_extend_of_a_list_whose_row_reopens_with_another_floor_stores_nothing(form, start, new, at,
                                                                                         stamps):
    """F-298, fin-ext's second check (merge 2, owed item 17 b): the raw extend() of a list or tuple, one engine batch,
    checked each row against the floor as it was then and had no reopen check. A row's __index__ that reopened the log
    with min_ts=100 had 200 rows stored, 100 below the new floor, and extend() returned; with rows below 100 after it,
    the first raised the ValueError of the new floor. One that lowered the floor to 0 before a row at 50 had all 111
    rows stored in the reopened log. The batch reads the floor before its rows, checks them against it and finds the
    reopen at its commit: TimelogError that names the rule, nothing stored."""
    log = Timelog(maintenance="disabled", min_ts=start)

    class Ts:
        def __init__(self, v):
            self.v = v

        def __index__(self):
            if self.v == at:
                log.close()
                log.reopen(min_ts=new)
            return self.v

    with pytest.raises(_timelog.TimelogError, match=f"^extend\\(\\): the log was closed and reopened during this call, "
                       f"which {_F298_RULE} of the log: the 0 record\\(s\\) this call stored went with the closed log, "
                       "and the reopened log holds none of this call's records$") as ei:
        _timelog.Timelog.extend(log, form((Ts(t), None) for t in stamps))
    assert getattr(ei.value, "__notes__", None) is None
    assert (log.closed, log.min_ts_floor, len(log)) == (False, new, 0)
    log.close()


@pytest.mark.parametrize("raw", [False, True], ids=["facade", "raw"])
@pytest.mark.parametrize("stop", ["input_error", "bad_row", "thread"])
def test_f298_an_error_after_a_reopen_notes_no_row(stop, raw):
    """F-298, the verifier's route: the log was closed and reopened after extend()'s first commit, by the input or by
    another thread, and then an error of the input stopped the call before its next commit. The error carried the
    note of the 1,024 rows committed to the closed log while the reopened log held none, so a retry of the rows after
    them, as the errors doc says, lost them. Now the error comes with no note."""
    import threading

    log = Timelog(maintenance="disabled")
    asked, cycled = threading.Event(), threading.Event()

    def cycle():
        if asked.wait(60):
            log.close()
            log.reopen()
        cycled.set()

    def rows():
        for i in range(1500):
            if i == 1100:
                if stop == "thread":
                    asked.set()
                    assert cycled.wait(60), "the other thread did not answer"
                else:
                    log.close()
                    log.reopen()
            if i == 1200 and stop != "bad_row":
                raise LookupError("the input's own error")
            yield None if i == 1200 else (i, None)

    thread = threading.Thread(target=cycle)
    if stop == "thread":
        thread.start()
    try:
        with pytest.raises(LookupError if stop != "bad_row" else (TypeError, ValueError)) as ei:
            _timelog.Timelog.extend(log, rows()) if raw else log.extend(rows())
    finally:
        if stop == "thread":
            asked.set()
            thread.join(60)
    assert getattr(ei.value, "__notes__", None) is None, "a note counts rows the reopened log does not hold"
    assert (log.closed, len(log)) == (False, 0)
    log.close()


@pytest.mark.parametrize("raw", [False, True], ids=["facade", "raw"])
def test_f298_a_reopen_in_the_copy_of_the_input_s_error_fails_the_extend(raw):
    """F-298, Codex 110.4: after extend()'s first commit of 1,024 rows its input raised an error that other code holds,
    so the call copied it to add its note, and the class's __copy__ closed and reopened the log. The copy came with the
    note of the 1,024 rows while the reopened log held none, so a retry of the rows after them lost them. Now extend()
    raises TimelogError that names the lifecycle rule, raised from the noted copy. 3.13t makes no copy."""
    if sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info < (3, 14):
        pytest.skip("3.13t makes no copy: every object counts as shared there")
    log = Timelog(maintenance="disabled")
    held = []

    class Held(Exception):
        def __copy__(self):
            log.close()
            log.reopen()
            return Held(*self.args)

    def rows():
        for i in range(1500):
            if i == 1200:
                held.append(Held("the input's own error"))   # other code holds it: extend() copies it
                raise held[0]
            yield (i, None)

    with pytest.raises(_timelog.TimelogError, match=f"^extend\\(\\): the log was closed and reopened during this call, "
                       f"which {_F298_RULE} of the log: the 1024 record\\(s\\) this call stored went with the closed "
                       "log, and the reopened log holds none") as ei:
        _timelog.Timelog.extend(log, rows()) if raw else log.extend(rows())
    assert getattr(ei.value, "__notes__", None) is None
    assert (type(ei.value.__cause__), ei.value.__cause__.__cause__) == (Held, held[0])
    assert ei.value.__cause__.__notes__ == [_NOTE.format(1024)]   # the noted copy (F-430, Codex 112.10)
    assert (held[0].args, getattr(held[0], "__notes__", None)) == (("the input's own error",), None)   # unchanged
    assert (log.closed, len(log)) == (False, 0)
    log.close()


@pytest.mark.parametrize("hook_raises", [False, True], ids=["returns", "raises"])
def test_f298_a_reopen_in_the_skip_warning_after_the_stream_s_error_drops_its_note(hook_raises):
    """F-298, Codex's N1, 110.4's twin in the facade: under the deprecated insert_on_error=True extend() closes its
    input after the C stream raised, and the skip warning's hook there closed and reopened the log. The stream's error,
    or the hook's own in its place, came with the note of the 1,024 rows the closed log took, while the reopened log
    held none. Now the hook's error comes with no note, and the stream's "Timelog is closed", false on the open log,
    gives way to the lifecycle rule's TimelogError (F-424)."""
    import warnings

    log = Timelog(maintenance="disabled")

    def rows():
        yield (1.5, None)        # skipped, and warned when extend() closes its input
        for i in range(3000):
            if i == 1500:
                log.close()      # after the first commit: the stream raises "Timelog is closed" with its note
            yield (i, None)

    def show(message, category, *args, **kwargs):
        if category is RuntimeWarning and log.closed:
            log.reopen()
            if hook_raises:
                raise LookupError("the hook's own error")

    shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t, whose warnings are context-aware
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            warnings.simplefilter("always", RuntimeWarning)
            warnings.showwarning = show
            with pytest.raises(LookupError if hook_raises else _timelog.TimelogError) as ei:
                log.extend(rows(), insert_on_error=True)
    finally:
        warnings.showwarning = shown
    assert not getattr(ei.value, "__notes__", None), "a note counts rows the reopened log does not hold"
    assert hook_raises or re.match(_F298_REOPENED.format(1024), str(ei.value)), str(ei.value)
    assert (log.closed, len(log)) == (False, 0)
    log.close()


def test_f395_a_reopen_in_the_copy_of_the_skip_warning_s_error_drops_its_note():
    """F-395, b3-verify's V-1: N1's route with the reopen in the copy. The skip warning's hook raised an error, which
    extend() copied to give it the C stream's note of the 1,024 rows, and the class's __copy__ reopened the log the
    input had closed. The facade's check of a reopen ran before the copy, so the copy came with that note while the
    reopened log held none. Now it comes with no note. 3.13t makes no copy."""
    if sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info < (3, 14):
        pytest.skip("3.13t makes no copy: every object counts as shared there")
    import warnings

    log = Timelog(maintenance="disabled")
    armed = []

    class Held(LookupError):
        def __copy__(self):
            if armed:
                armed.clear()
                log.reopen()     # the input closed the log; the copy reopens it
            return Held(*self.args)

    held = Held("the hook's own error")   # other code holds it: extend() copies it to note it

    def rows():
        yield (1.5, None)        # skipped, and warned when extend() closes its input
        for i in range(3000):
            if i == 1500:
                log.close()      # after the first commit: the stream raises "Timelog is closed" with its note
            yield (i, None)

    def show(message, category, *args, **kwargs):
        if category is RuntimeWarning:
            armed.append(1)
            raise held

    shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t, whose warnings are context-aware
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            warnings.simplefilter("always", RuntimeWarning)
            warnings.showwarning = show
            with pytest.raises(Held) as ei:
                log.extend(rows(), insert_on_error=True)
    finally:
        warnings.showwarning = shown
    assert not getattr(ei.value, "__notes__", None), "a note counts rows the reopened log does not hold"
    assert (log.closed, len(log)) == (False, 0)
    log.close()


@pytest.mark.parametrize("route", ["rows_iter", "generator", "raw_generator", "objects_iter"])
def test_f298_a_reopen_s_higher_floor_meets_the_commit_check_not_a_row_check(route):
    """F-298 with F-327 (merge 2, owed item 15): the C parse checked each row against the min_ts floor as it was then.
    After a reopen with a higher floor, a row below it raised the parse's ValueError, which names no rule, with 0
    rows in the open log: an input whose __iter__ reopens with min_ts=100, a generator that reopens with min_ts=2000
    after the first commit, through the facade and the raw extend(), and the objects of the two-argument form that
    reopen at row 10 with min_ts=100. The stream checks its rows against the floor it read at its start now, and the
    next commit finds the reopen: TimelogError that names the rule."""
    log = Timelog(maintenance="disabled", min_ts=0)
    floor, at = (2000, 1100) if route in ("generator", "raw_generator") else (100, 10)

    def change():
        log.close()
        log.reopen(min_ts=floor)

    class Rows:   # no len(): the facade's check reads it as the C stream does
        def __iter__(self):
            change()
            return iter([(i, None) for i in range(3000)])

    def rows():
        for i in range(3000):
            if i == at:
                change()
            yield (i, None)

    class Objects:   # sized: the facade checks the timestamps, and the C stream reads these
        def __len__(self):
            return 3000

        def __iter__(self):
            for i in range(3000):
                if i == at:
                    change()
                yield None

    call = {"rows_iter": lambda: log.extend(Rows()), "generator": lambda: log.extend(rows()),
            "raw_generator": lambda: _timelog.Timelog.extend(log, rows()),
            "objects_iter": lambda: log.extend(list(range(3000)), Objects())}[route]
    stored = 1024 if route in ("generator", "raw_generator") else 0
    with pytest.raises(_timelog.TimelogError, match=f"^extend\\(\\): the log was closed and reopened during this call, "
                       f"which {_F298_RULE} of the log: the {stored} record\\(s\\) this call stored went with the "
                       "closed log, and the reopened log holds none") as ei:
        call()
    assert getattr(ei.value, "__notes__", None) is None
    assert (log.closed, log.min_ts_floor, len(log)) == (False, floor, 0)
    log.close()


_F298_REOPENED = ("^extend\\(\\): the log was closed and reopened during this call, which " + _F298_RULE + " of the log: "
                  "the {} record\\(s\\) this call stored went with the closed log, and the reopened log holds none of "
                  "this call's records$")


@contextlib.contextmanager
def _as_extend_takes(kind, act):
    """act() once, as Timelog.extend's except clause takes an exception of type kind: sys.monitoring's
    EXCEPTION_HANDLED event, which CPython raises before the clause's first instruction, after the C stream's last
    check (Codex 112.1). A signal handler or another thread can run there too. Yields the list of act()'s results."""
    mon = sys.monitoring
    tool = next((t for t in (3, 4, 2, 0, 5) if mon.get_tool(t) is None), None)
    if tool is None:
        pytest.skip("every sys.monitoring tool id is taken")
    mon.use_tool_id(tool, "test_hardening")
    ran, me = [], threading.get_ident()   # the event is the process's, never one code object's

    def handled(code, offset, exc):
        if code is Timelog.extend.__code__ and type(exc) is kind and threading.get_ident() == me and not ran:
            ran.append(act())

    mon.register_callback(tool, mon.events.EXCEPTION_HANDLED, handled)
    mon.set_events(tool, mon.events.EXCEPTION_HANDLED)
    try:
        yield ran
    finally:
        mon.set_events(tool, 0)
        mon.register_callback(tool, mon.events.EXCEPTION_HANDLED, None)
        mon.free_tool_id(tool)


class _GenError(Exception):
    pass


@pytest.mark.parametrize("act", ["reopen", "close"])
@pytest.mark.parametrize("shape", ["generator", "sized"])
def test_f423_a_reopen_as_extend_takes_its_input_s_error_fails_the_extend(shape, act):
    """F-423, Codex 112.1: the C stream's last check of a reopen ran before it returned, and the facade read its own
    baseline in its except clause, after code that runs between the two: a sys.monitoring EXCEPTION_HANDLED callback,
    as here, a signal handler or another thread. One that closed and reopened the log there and returned left the
    input's error the note of the 1,024 rows the closed log took, with the reopened log empty; an input that is not a
    generator, such as a sized two-argument one, had no check there at all. Now extend() raises TimelogError that names
    the rule, raised from the noted error. A close alone there keeps the error and its note: the rows went with the
    closed log, and the log reads closed."""
    log = Timelog(maintenance="disabled")

    def change():
        stored = len(log)
        log.close()
        if act == "reopen":
            log.reopen()
        return stored

    def gen():
        yield from ((i, None) for i in range(1100))
        raise _GenError("the source went away")

    class Objects:   # sized: the facade checks the timestamps, and the C stream reads these through a zip
        def __len__(self):
            return 1500

        def __iter__(self):
            yield from [None] * 1100
            raise _GenError("the source went away")

    with _as_extend_takes(_GenError, change) as ran, pytest.raises(Exception) as ei:   # its class asserted below
        log.extend(gen()) if shape == "generator" else log.extend(range(1500), Objects())
    assert ran == [1024], "the callback did not run once the C stream had stored the first chunk"
    if act == "close":
        assert (type(ei.value), ei.value.__notes__, log.closed) == (_GenError, [_NOTE.format(1024)], True)
        return
    assert re.match(_F298_REOPENED.format(1024), str(ei.value)), f"{type(ei.value).__name__}: {ei.value}"
    assert not getattr(ei.value, "__notes__", None)
    assert (type(ei.value.__cause__), ei.value.__cause__.__notes__) == (_GenError, [_NOTE.format(1024)])
    assert (log.closed, len(log)) == (False, 0)
    log.close()


def test_f423_a_reopen_as_extend_takes_the_stream_s_busy_error_fails_the_extend():
    """F-423: the C stream raises its TimelogBusyError, "All records were committed", after its last check. A close
    and reopen as extend() took it, by a sys.monitoring callback as here, a signal handler or another thread, left it
    standing with the reopened log empty: a caller that never retries a busy error lost every row. Now extend() raises
    TimelogError that names the rule, raised from it."""
    log = Timelog(maintenance="disabled", busy_policy="raise", memtable_max_bytes=256, sealed_max_runs=1)

    def change():
        stored = len(log)
        log.close()
        log.reopen()
        return stored

    with _as_extend_takes(_timelog.TimelogBusyError, change) as ran, \
            pytest.raises(_timelog.TimelogError) as ei:
        log.extend((i, None) for i in range(3000))
    assert ran == [3000], "the stream raised no busy error"
    assert re.match(_F298_REOPENED.format(3000), str(ei.value)), f"{type(ei.value).__name__}: {ei.value}"
    assert type(ei.value.__cause__) is _timelog.TimelogBusyError
    assert (log.closed, len(log)) == (False, 0)
    log.close()


@pytest.mark.parametrize("hook_raises", [False, True], ids=["returns", "raises"])
def test_f423_a_reopen_cut_short_after_its_open_fails_the_extend(hook_raises):
    """F-423, Codex 112.4: the facade told a reopen by the options object each open replaces, but a reopen cut short
    after the native open, as a signal handler's exception there cuts it, leaves the log open on the new engine with
    the old options object. N1's skip-warning hook that so reopened the log the input had closed after the first
    commit, caught the exception and returned left the stream's "Timelog is closed" the note of the 1,024 rows the
    closed log took, the reopened log empty; a hook that then raised its own error had that error take the note. The
    facade compares the count of opens of the C stream's first commit now: TimelogError that names the rule, raised
    from the noted error, or the hook's error with no note."""
    import inspect
    import warnings

    log = Timelog(maintenance="disabled")
    src, first = inspect.getsourcelines(Timelog._open)
    line = first + next(i for i, s in enumerate(src) if "self._mostly_ordered_default = mostly_ordered_default" in s)
    cut = []

    def local(frame, event, arg):
        if event == "line" and frame.f_lineno == line:
            cut.append(line)
            raise TimeoutError("a signal handler's exception after the open")
        return local

    def tracer(frame, event, arg):
        return local if frame.f_code is Timelog._open.__code__ else None

    def rows():
        yield (1.5, None)        # skipped, and warned when extend() closes its input
        for i in range(3000):
            if i == 1500:
                log.close()      # after the first commit: the stream raises "Timelog is closed" with its note
            yield (i, None)

    def show(message, category, *args, **kwargs):
        if category is RuntimeWarning and log.closed:
            options, traced = log._options, sys.gettrace()
            sys.settrace(tracer)
            try:
                log.reopen()
            except TimeoutError:
                pass
            finally:
                sys.settrace(traced)
            assert (cut, log.closed, log._options is options) == ([line], False, True), "the open was not cut short"
            if hook_raises:
                raise LookupError("the hook's own error")

    shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t, whose warnings are context-aware
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            warnings.simplefilter("always", RuntimeWarning)
            warnings.showwarning = show
            with pytest.raises(LookupError if hook_raises else _timelog.TimelogError) as ei:
                log.extend(rows(), insert_on_error=True)
    finally:
        warnings.showwarning = shown
    assert cut == [line], "the hook did not run"
    assert not getattr(ei.value, "__notes__", None), "a note counts rows the reopened log does not hold"
    if not hook_raises:
        assert re.match(_F298_REOPENED.format(1024), str(ei.value)), str(ei.value)
        assert (str(ei.value.__cause__), ei.value.__cause__.__notes__) == ("Timelog is closed", [_NOTE.format(1024)])
    assert (log.closed, len(log)) == (False, 0)
    log.close()


def test_f423_a_reopen_as_the_note_is_read_leaves_no_note_the_log_does_not_hold():
    """F-423, Codex 112.5: _renote read the C stream's note off the stream's error, which can run code, such as a
    __dict__ key hashed as "__notes__" whose __eq__ runs, before it read the count of opens. N1's skip-warning hook that
    raised its own error, while such a key on the stream's error closed and reopened the log as the note was read, had
    that error take the note of the 1,024 rows the closed log took, the reopened log empty. The note comes from the C
    stream's count now, which no code of the error's type reads, against the count of opens of its first commit: the
    hook's error carries no note the open log does not hold."""
    import warnings

    log = Timelog(maintenance="disabled")   # no time_unit: the time-unit warning is armed
    armed, compared = [], []

    class Key:   # equal to nothing, hashed as "__notes__": a lookup of that name in the dict that holds it compares it
        def __hash__(self):
            return hash("__notes__")

        def __eq__(self, other):
            if armed and other == "__notes__":
                armed.clear()
                compared.append(len(log))
                log.close()
                log.reopen()
            return False

    class Held(Exception):
        def __copy__(self):
            c = Held(*self.args)
            vars(c)[Key()] = None
            return c

    held = Held("the time-unit hook's own error")   # other code holds it: extend() copies it to note it

    def rows():
        yield (1.5, None)        # skipped, and warned when extend() closes its input
        for i in range(1500):
            yield (10**15 if i == 1100 else i, None)   # the time-unit warning, after the first commit

    def show(message, category, *args, **kwargs):
        if category is UserWarning:
            raise held
        if category is RuntimeWarning:
            armed.append(True)
            raise LookupError("the skip hook's own error")

    shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t, whose warnings are context-aware
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            warnings.simplefilter("always", UserWarning)
            warnings.simplefilter("always", RuntimeWarning)
            warnings.showwarning = show
            with pytest.raises(LookupError) as ei:
                log.extend(rows(), insert_on_error=True)
    finally:
        warnings.showwarning = shown
        armed.clear()
    stored = 0 if log.closed else len(log)
    assert (getattr(ei.value, "__notes__", None) or None) == ([_NOTE.format(stored)] if stored else None), \
        f"the open log holds {stored} rows; the key reopened it at {compared}"
    log.close()


@pytest.mark.parametrize("hook_raises", [False, True], ids=["returns", "raises"])
@pytest.mark.parametrize("at", [1500, 10], ids=["after_the_first_commit", "before_it"])
def test_f424_a_reopen_in_the_input_s_close_after_the_stream_found_the_log_closed_fails_the_extend(at, hook_raises):
    """F-424, Codex 112.3: the input closed the log, so the C stream raised "Timelog is closed", with the note of the
    1,024 rows of its first commit when that came first, and a skip-warning hook reopened the log when extend() closed
    its input. The caller got "Timelog is closed" with no note on an open, empty log, where the docs promise the
    lifecycle rule's TimelogError and the count. Now that error comes, raised from the stream's; a hook that raises its
    own error after the reopen has it come, with no note."""
    import warnings

    log = Timelog(maintenance="disabled")
    committed = 1024 if at > 1024 else 0

    def rows():
        yield (1.5, None)        # skipped, and warned when extend() closes its input
        for i in range(3000):
            if i == at:
                log.close()      # the stream's next commit finds the log closed
            yield (i, None)

    def show(message, category, *args, **kwargs):
        if category is RuntimeWarning and log.closed:
            log.reopen()
            if hook_raises:
                raise LookupError("the hook's own error")

    shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t, whose warnings are context-aware
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            warnings.simplefilter("always", RuntimeWarning)
            warnings.showwarning = show
            with pytest.raises(LookupError if hook_raises else _timelog.TimelogError) as ei:
                log.extend(rows(), insert_on_error=True)
    finally:
        warnings.showwarning = shown
    assert not getattr(ei.value, "__notes__", None), "a note counts rows the reopened log does not hold"
    if not hook_raises:
        assert re.match(_F298_REOPENED.format(committed), str(ei.value)), str(ei.value)
        cause = ei.value.__cause__
        assert (str(cause), getattr(cause, "__notes__", None)) == (
            "Timelog is closed", [_NOTE.format(committed)] if committed else None)
    assert (log.closed, len(log)) == (False, 0)
    log.close()


@pytest.mark.parametrize("raw", [False, True], ids=["facade", "raw"])
@pytest.mark.parametrize("stop", [KeyboardInterrupt, SystemExit])
def test_f425_a_stop_that_the_copy_raises_after_its_reopen_comes_itself(stop, raw):
    """F-425, Codex 112.2: after extend()'s first commit its input raised an error that other code holds, and the
    class's __copy__, which extend() runs to add its note, closed and reopened the log and raised a KeyboardInterrupt or
    SystemExit. That stop came as the __cause__ of the lifecycle rule's TimelogError, which an `except Exception` takes,
    where the docs say such a stop comes in the error's place. It comes itself now, with no note, the input's error its
    __context__. 3.13t makes no copy."""
    if sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info < (3, 14):
        pytest.skip("3.13t makes no copy: every object counts as shared there")
    log = Timelog(maintenance="disabled")
    held = []

    class Held(Exception):
        def __copy__(self):
            log.close()
            log.reopen()
            raise stop("the copy's stop")

    def rows():
        for i in range(1500):
            if i == 1200:
                held.append(Held("the input's own error"))   # other code holds it: extend() copies it
                raise held[0]
            yield (i, None)

    with pytest.raises(stop) as ei:
        _timelog.Timelog.extend(log, rows()) if raw else log.extend(rows())
    assert (str(ei.value), getattr(ei.value, "__notes__", None) or None) == ("the copy's stop", None)
    assert ei.value.__context__ is held[0]
    assert (log.closed, len(log)) == (False, 0)
    log.close()


@pytest.mark.parametrize("held", [False, True], ids=["unbound", "held"])
@pytest.mark.parametrize("stop", [KeyboardInterrupt, SystemExit])
def test_f425_a_stop_the_c_stream_noted_loses_its_note_in_place_when_extend_finds_a_reopen(stop, held):
    """F-425, b4-verify N-4: after extend()'s first commit its input raised a KeyboardInterrupt or SystemExit, and the C
    stream put the note of the 1,024 rows on it in place, or on a copy of its own when other code held the stop; a
    sys.monitoring callback closed and reopened the log as extend() took it. The facade's check, in whose frame the
    stop counts as held, settled it as a copy with no note, raised from the stop that kept the note, which a traceback
    prints. The note comes off the stream's own error in place now: a stop the input raised unbound comes itself, one
    that other code holds as the stream's copy, raised from it, and neither carries a note. 3.13t makes no copy."""
    if sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info < (3, 14):
        pytest.skip("3.13t makes no copy: every object counts as shared there")
    log = Timelog(maintenance="disabled")
    kept = []

    def change():
        stored = len(log)
        log.close()
        log.reopen()
        return stored

    def gen():
        yield from ((i, None) for i in range(1100))
        if held:
            kept.append(stop("the input's stop"))   # other code holds it: the C stream notes a copy of its own
            raise kept[0]
        raise stop("the input's stop")

    with _as_extend_takes(stop, change) as ran, pytest.raises(stop) as ei:
        log.extend(gen())
    assert ran == [1024], "the callback did not run once the C stream had stored the first chunk"
    assert (str(ei.value), getattr(ei.value, "__notes__", None) or None) == ("the input's stop", None)
    if held:
        assert (ei.value is kept[0], ei.value.__cause__ is kept[0]) == (False, True)
        assert getattr(kept[0], "__notes__", None) is None
    else:
        assert ei.value.__cause__ is None, "a copy came, raised from the stop that keeps the note"
    assert (log.closed, len(log)) == (False, 0)
    log.close()


@pytest.mark.parametrize("raw", [False, True], ids=["facade", "raw"])
@pytest.mark.parametrize("at", [1500, 10], ids=["after_the_first_commit", "before_it"])
def test_f424_a_reopen_in_the_release_of_the_chunk_a_commit_found_closed_fails_the_extend(at, raw):
    """F-424: the input closed the log, so the C stream's next commit raised "Timelog is closed", and a payload's
    __del__ reopened the log as the stream released that chunk. extend() raised "Timelog is closed" with no note on
    an open, empty log; the facade's check after its input's close catches it since the stake, the raw extend(), which
    no facade checks after, only now that the stream checks after the release: the lifecycle rule's TimelogError,
    raised from its own, with the count of the rows the closed log took."""
    log = Timelog(maintenance="disabled")
    committed = 1024 if at > 1024 else 0
    armed = []

    class Payload:
        def __del__(self):
            if armed and log.closed:
                log.reopen()

    def rows():
        for i in range(3000):
            if i == at:
                log.close()      # the stream's next commit finds the log closed
                armed.append(i)
            yield (i, Payload())

    with pytest.raises(_timelog.TimelogError) as ei:
        (_timelog.Timelog.extend if raw else Timelog.extend)(log, rows())
    assert re.match(_F298_REOPENED.format(committed), str(ei.value)), str(ei.value)
    assert not getattr(ei.value, "__notes__", None)
    cause = ei.value.__cause__
    assert (str(cause), getattr(cause, "__notes__", None)) == ("Timelog is closed", None)
    assert (log.closed, len(log)) == (False, 0)
    log.close()


@pytest.mark.parametrize("form", [list, tuple])
def test_f428_the_raw_extend_of_a_list_whose_drain_reopens_the_log_fails(form):
    """F-428, Codex 112.8: the raw extend() of a list or tuple, one engine batch, checked for a reopen at its commit
    only. A payload's __del__ in its drain after the commit that closed and reopened the log had it return normally
    with the reopened log empty. It checks after the drain and the release of its rows now, as the stream does at its
    input's end: TimelogError that names the rule and the 1,500 rows that went with the closed log."""
    log, rows, committed = _f298_log("drain", "reopen")
    with pytest.raises(_timelog.TimelogError, match=_F298_REOPENED.format(committed)) as ei:
        _timelog.Timelog.extend(log, form(rows))
    assert not getattr(ei.value, "__notes__", None)
    assert (log.closed, len(log)) == (False, 0)
    log.close()


def test_f428_the_raw_extend_of_a_list_whose_release_reopens_the_log_after_a_busy_error_fails():
    """F-428, b4-verify N-6: the raw extend() of a list under busy_policy="raise", whose one batch the engine stored
    with backpressure, returned its TimelogBusyError, "All records were committed", before the check after the drain
    and the release of its rows: a __del__ in that release that closed and reopened the log left the error on the
    reopened, empty log. The check runs after a busy error now: TimelogError that names the rule and the 1,500 rows,
    raised from the busy error."""
    log = Timelog(maintenance="disabled", busy_policy="raise", memtable_max_bytes=256, sealed_max_runs=1)
    _timelog.Timelog.extend(log, [(i, None) for i in range(-1500, 0)])   # fills the one sealed run: the next is busy
    armed = []

    class Ts:   # the first row's timestamp: its __index__ leaves the call's snapshot of the list the rows' only holder
        def __index__(self):
            rows.clear()
            armed.append(True)
            return 0

        def __del__(self):
            if armed:
                armed.clear()
                log.close()
                log.reopen()

    rows = [(Ts(), None)] + [(i, None) for i in range(1, 1500)]
    with pytest.raises(_timelog.TimelogError, match=_F298_REOPENED.format(1500)) as ei:
        _timelog.Timelog.extend(log, rows)
    assert type(ei.value.__cause__) is _timelog.TimelogBusyError
    assert not getattr(ei.value, "__notes__", None)
    assert (log.closed, len(log), armed) == (False, 0, [])
    log.close()


@pytest.mark.parametrize("raw", [False, True], ids=["facade", "raw"])
@pytest.mark.parametrize("case", ["same_floor_reopen_at_row_10", "no_reopen", "held_error"])
def test_f423_an_error_with_no_reopen_since_the_first_commit_keeps_its_note(case, raw):
    """F-423, no false positive: extend() raises the lifecycle rule's error only for a reopen after its first commit. A
    reopen with the same floor before it is allowed, and the rows go into the reopened log: an input that does it at
    row 10 and raises at row 1,200 has its error carry the note of the 1,024 rows the open log holds, through the
    facade and the raw extend(); so does an error with no reopen at all, and one that other code holds comes as a copy
    with the note, the original unchanged. 3.13t makes no copy."""
    if case == "held_error" and sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info < (3, 14):
        pytest.skip("3.13t makes no copy: every object counts as shared there")
    log = Timelog(maintenance="disabled")
    held = [_GenError("the source went away")]   # other code holds it

    def rows():
        for i in range(1500):
            if i == 10 and case == "same_floor_reopen_at_row_10":
                log.close()
                log.reopen()
            if i == 1200:
                raise held[0] if case == "held_error" else _GenError("the source went away")
            yield (i, None)

    with pytest.raises(_GenError) as ei:
        _timelog.Timelog.extend(log, rows()) if raw else log.extend(rows())
    assert (ei.value.__notes__, log.closed, len(log)) == ([_NOTE.format(1024)], False, 1024)
    assert (ei.value is held[0], getattr(held[0], "__notes__", None)) == (False, None)
    log.close()


@pytest.mark.parametrize("raw", [False, True], ids=["facade", "raw"])
@pytest.mark.parametrize("at", [1500, 10], ids=["after_the_first_commit", "before_it"])
def test_f424_a_close_with_no_reopen_keeps_timelog_is_closed_and_its_note(at, raw):
    """F-424, no false positive: the input closes the log and nothing reopens it, while the facade's input close warns
    of a skipped row. "Timelog is closed" stands, with the note of the 1,024 rows that went with the closed log when
    the first commit came before the close, and with none when it did not."""
    import warnings

    log = Timelog(maintenance="disabled")

    def rows():
        yield (1.5, None)        # skipped under the facade, and warned when extend() closes its input
        for i in range(3000):
            if i == at:
                log.close()
            yield (i, None)

    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        warnings.simplefilter("ignore", RuntimeWarning)
        with pytest.raises(_timelog.TimelogError) as ei:
            _timelog.Timelog.extend(log, (r for r in rows() if r[0] != 1.5)) if raw else \
                log.extend(rows(), insert_on_error=True)
    assert (str(ei.value), getattr(ei.value, "__notes__", None) or None) == (
        "Timelog is closed", [_NOTE.format(1024)] if at > 1024 else None)
    assert log.closed


@pytest.mark.parametrize("hook", ["returns", LookupError, KeyboardInterrupt, SystemExit],
                         ids=["returns", "LookupError", "KeyboardInterrupt", "SystemExit"])
def test_f423_a_hook_s_error_after_a_close_a_reopen_and_a_close_takes_no_note(hook):
    """F-423, b4-verify N-1: the input committed 1,024 rows, closed and reopened the log at row 1,100 and closed it at
    row 1,200, so the stream's next commit raised "Timelog is closed" with no note: those rows went with the first
    closed log. The skip warning's hook, which extend() runs as it closes the input, then raised its own error, a
    LookupError or a stop, and nothing reopened the log: that error took the note of the 1,024 rows, as the stake kept
    the count of the rows stored and not of the stream's note. It takes the stream's note now, none. A hook that
    returns leaves the stream's error as it is."""
    import warnings

    log = Timelog(maintenance="disabled")

    def rows():
        yield (1.5, None)        # skipped, and warned when extend() closes its input
        for i in range(3000):
            if i == 1100:
                log.close()      # after the first commit: its rows go with the closed log
                log.reopen()
            if i == 1200:
                log.close()      # the stream's next commit finds the log closed
            yield (i, None)

    def show(message, category, *args, **kwargs):
        if category is RuntimeWarning and hook != "returns":
            raise hook("the hook's own error")

    shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t, whose warnings are context-aware
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            warnings.simplefilter("always", RuntimeWarning)
            warnings.showwarning = show
            with pytest.raises(_timelog.TimelogError if hook == "returns" else hook) as ei:
                log.extend(rows(), insert_on_error=True)
    finally:
        warnings.showwarning = shown
    assert not getattr(ei.value, "__notes__", None), "a note counts rows that went with the closed log"
    assert (str(ei.value), ei.value.__cause__) == (
        "Timelog is closed" if hook == "returns" else "the hook's own error", None)
    assert log.closed


@pytest.mark.parametrize("where", ["rows_iter", "objects_len", "mostly_ordered"])
def test_f424_a_reopen_as_extend_takes_timelog_is_closed_from_before_its_stream_fails_the_extend(where):
    """F-424, b4-verify N-2: code that extend() runs before the C stream, a sized input's __iter__ in the facade's check,
    the objects' __len__ or mostly_ordered's __bool__, closed the log, so the C _extend raised "Timelog is closed" and
    left no stake; a sys.monitoring callback that reopened the log as extend() took that error left it on an open log.
    Now the error leaves the stake as a commit that finds the log closed does, and extend() raises the lifecycle rule's
    TimelogError with no rows stored, raised from it."""
    log = Timelog(maintenance="disabled")

    class Rows:   # one argument, sized: the facade's check iterates it
        def __len__(self):
            return 3

        def __iter__(self):
            log.close()
            return iter([(1, None), (2, None), (3, None)])

    class Objects:   # the two-argument form's objects: the facade reads their len()
        def __len__(self):
            log.close()
            return 3

        def __iter__(self):
            return iter([None] * 3)

    class Ordered:
        def __bool__(self):
            log.close()
            return True

    def change():
        log.reopen()
        return "reopened"

    with _as_extend_takes(_timelog.TimelogError, change) as ran, pytest.raises(_timelog.TimelogError) as ei:
        if where == "rows_iter":
            log.extend(Rows())
        elif where == "objects_len":
            log.extend([1, 2, 3], Objects())
        else:
            log.extend([(1, None)], mostly_ordered=Ordered())
    assert ran == ["reopened"], "the callback did not run as extend() took the error"
    assert re.match(_F298_REOPENED.format(0), str(ei.value)), str(ei.value)
    assert (str(ei.value.__cause__), log.closed, len(log)) == ("Timelog is closed", False, 0)
    log.close()


@pytest.mark.parametrize("where", ["rows_iter", "objects_len", "mostly_ordered"])
def test_f424_a_close_with_no_reopen_from_before_extend_s_stream_keeps_timelog_is_closed(where):
    """F-424, b4-verify N-2 and its probe P7: the same code closes the log before the C stream and nothing reopens it.
    The stake that "Timelog is closed" leaves names the open the log still counts, so the facade's last check finds no
    reopen: the error stands as the C _extend raised it, with no note and no cause, and the log stays closed."""
    log = Timelog(maintenance="disabled")

    class Rows:
        def __len__(self):
            return 3

        def __iter__(self):
            log.close()
            return iter([(1, None), (2, None), (3, None)])

    class Objects:
        def __len__(self):
            log.close()
            return 3

        def __iter__(self):
            return iter([None] * 3)

    class Ordered:
        def __bool__(self):
            log.close()
            return True

    with pytest.raises(_timelog.TimelogError) as ei:
        if where == "rows_iter":
            log.extend(Rows())
        elif where == "objects_len":
            log.extend([1, 2, 3], Objects())
        else:
            log.extend([(1, None)], mostly_ordered=Ordered())
    assert (str(ei.value), ei.value.__cause__, getattr(ei.value, "__notes__", None)) == (
        "Timelog is closed", None, None)
    assert "_CTimelog._extend(" in (traceback.extract_tb(ei.value.__traceback__)[-1].line or "")
    assert log.closed


def test_f424_a_log_closed_before_extend_keeps_the_facade_s_timelog_is_closed():
    """F-424, no false positive: a log closed before extend() is called raises "Timelog is closed" from the facade's
    entry check, the binding's min_ts() error, before any row is read; that error is not one extend()
    takes, so a callback that would reopen the log as extend() takes an error does not run, and the error and the
    closed log stand."""
    log = Timelog(maintenance="disabled")
    log.close()
    read = []

    def rows():
        read.append(1)
        yield (1, None)

    def change():
        log.reopen()
        return "reopened"

    with _as_extend_takes(_timelog.TimelogError, change) as ran, pytest.raises(_timelog.TimelogError) as ei:
        log.extend(rows())
    assert (str(ei.value), ei.value.__cause__, read, ran, log.closed) == ("Timelog is closed", None, [], [], True)


def test_f444_a_reopen_between_extend_s_closed_check_and_the_binding_s_read_stores_the_rows():
    """F-444, Codex 113.3: extend()'s entry check read the log closed, called the binding's min_ts() for its error,
    and raised "Timelog is closed" when that read returned, that is, found the log open. A line callback, as a
    debugger's, that closed the log at the check and reopened it before the read had extend() raise "Timelog is
    closed" on the open log, where a reopen one step later stores the rows. Now the call goes on and stores them; a
    log that stays closed keeps the binding's error (test_f424_a_log_closed_before_extend_keeps_the_facade_s_...)."""
    import inspect

    mon = sys.monitoring
    tool = next((t for t in (3, 4, 2, 0, 5) if mon.get_tool(t) is None), None)
    if tool is None:
        pytest.skip("every sys.monitoring tool id is taken")
    log = Timelog(maintenance="disabled")
    code = Timelog.extend.__code__
    src, first = inspect.getsourcelines(Timelog.extend)
    check = first + next(i for i, s in enumerate(src) if "if self.closed:" in s)
    assert "_CTimelog.min_ts(self)" in src[check + 1 - first], "the read no longer follows the check"
    seen, me = [], threading.get_ident()

    def line(c, lineno):   # the event is the process's: this thread, this code
        if c is code and threading.get_ident() == me:
            if lineno == check and not seen:
                log.close()
                seen.append("closed at the check")
            elif lineno == check + 1 and seen == ["closed at the check"]:
                log.reopen()
                seen.append("reopened before the read")

    mon.use_tool_id(tool, "test_hardening")
    mon.register_callback(tool, mon.events.LINE, line)
    mon.set_local_events(tool, code, mon.events.LINE)
    try:
        log.extend((i, None) for i in range(3))
    finally:
        mon.set_local_events(tool, code, 0)
        mon.register_callback(tool, mon.events.LINE, None)
        mon.free_tool_id(tool)
    assert seen == ["closed at the check", "reopened before the read"], seen
    assert (log.closed, [t for t, _ in log]) == (False, [0, 1, 2])
    log.close()


@pytest.mark.parametrize("act", ["reopen", "reopen_in_the_release", "close"])
@pytest.mark.parametrize("error", ["input", "own_read_of_the_closed_log", "row_below_the_floor"])
def test_f445_a_reopen_as_extend_takes_an_error_before_its_first_commit_fails_the_extend(error, act):
    """F-445, Codex 114.1: the C stream staked no open for an error it took before its first commit, so a close and
    reopen as extend() took it, by a sys.monitoring callback, as here, another thread, or a payload's __del__ as the
    stream released the rows it had not stored, left that error on the reopened, empty log: "Timelog is closed" from
    the input's own read of the log it closed, or a ValueError that names the floor the reopen took away. The stream
    stakes the open it took the error in now, before the release: the lifecycle rule's TimelogError, raised from the
    error, with 0 rows. A close alone keeps the error, the log closed. The finalizer records the line of extend() it
    ran under: the C stream's release runs no frame of its own, so that is the native call's."""
    log = Timelog(maintenance="disabled", min_ts=10 if error == "row_below_the_floor" else None)
    armed, fired = [], []

    def change():
        if not log.closed:
            log.close()
        if act != "close":
            log.reopen(min_ts=None)

    class Payload:
        def __del__(self):
            if armed:
                armed.clear()
                fired.append(traceback.extract_stack(sys._getframe(1), limit=1)[0].line)
                change()

    def rows():
        for i in range(10):
            yield (1000 + i, Payload())
        armed.extend([1] if act == "reopen_in_the_release" else [])
        if error == "input":
            raise _GenError("the source went away")
        if error == "own_read_of_the_closed_log":
            log.close()
            log.max_ts()   # "Timelog is closed", which the input lets out
        yield (5, None)    # below min_ts=10: the facade's check raises its ValueError

    kind = {"input": _GenError, "own_read_of_the_closed_log": _timelog.TimelogError,
            "row_below_the_floor": ValueError}[error]
    text = {"input": "the source went away", "own_read_of_the_closed_log": "Timelog is closed",
            "row_below_the_floor": "timestamp 5 is below min_ts boundary (10)"}[error]
    release = act == "reopen_in_the_release"
    takes = contextlib.nullcontext(fired) if release else _as_extend_takes(kind, change)
    with takes as ran, pytest.raises(Exception) as ei:   # its class asserted below
        log.extend(rows())
    want = ["_CTimelog._extend(self, stream, mostly_ordered, stake)"] if release else [None]
    assert (ran, armed) == (want, []), "the log was not changed as planned"
    if act == "close":
        assert (type(ei.value), str(ei.value), getattr(ei.value, "__notes__", None), log.closed) == (
            kind, text, None, True)
        return
    assert type(ei.value) is _timelog.TimelogError, f"{type(ei.value).__name__}: {ei.value}"
    assert re.match(_F298_REOPENED.format(0), str(ei.value)), f"{type(ei.value).__name__}: {ei.value}"
    assert not getattr(ei.value, "__notes__", None)
    cause = ei.value.__cause__
    assert (type(cause), str(cause), getattr(cause, "__notes__", None)) == (kind, text, None)
    assert (log.closed, len(log), log.min_ts_floor) == (False, 0, None)
    log.close()


def test_f446_a_reopen_s_floor_never_lands_on_the_engine_of_a_later_reopen():
    """F-446, Codex 114.3: reopen() published its engine with its min_ts floor, then stored that floor again, with no
    lock and no open counted. Another thread's reopen(min_ts=100), held between the two as a preemption holds it, here
    by a trace hook, while extend()'s input closed that engine and reopened the log with no floor: the late store put
    floor 100 on the input's engine after extend()'s first commit, and extend() returned with 10 rows stored below
    it. The open alone sets the floor now: the log keeps no floor, and every row is above any floor in force. The
    schedule is asserted too: B is let go, not timed out, after the first 1,024 rows landed, and ends before the
    input's last 10 rows."""
    import inspect

    log = Timelog(maintenance="disabled")
    src, first = inspect.getsourcelines(Timelog._open)
    held_at = first + next(i for i, s in enumerate(src) if "self._mostly_ordered_default = mostly_ordered_default" in s)
    published, go, b_out, waited, seen = threading.Event(), threading.Event(), [], [], []

    def local(frame, event, arg):
        if event == "line" and frame.f_lineno == held_at:   # B's engine and its floor 100 are published
            published.set()
            waited.append(go.wait(60))
        return local

    def tracer(frame, event, arg):
        return local if frame.f_code is Timelog._open.__code__ else None

    def b():
        sys.settrace(tracer)
        try:
            log.reopen(min_ts=100)
            b_out.append("returned")
        except Exception as e:   # noqa: BLE001 - asserted below
            b_out.append(repr(e))
        finally:
            sys.settrace(None)

    tb = threading.Thread(target=b)

    def rows():
        log.close()
        tb.start()
        assert published.wait(60), "B's reopen did not reach its hold"
        log.close()                  # B's engine
        log.reopen(min_ts=None)      # the input's engine: no floor
        yield from ((1000 + i, None) for i in range(1024))   # the first commit
        seen.append(len(log))
        go.set()
        tb.join(60)                  # B's reopen() ends on the input's engine
        seen.append(tb.is_alive())
        yield from ((i, None) for i in range(10))

    try:
        log.extend(rows())
    finally:
        go.set()
        if tb.ident is not None:
            tb.join(60)
    floor = log.min_ts_floor
    assert (b_out, waited, seen) == (["returned"], [True], [1024, False])
    assert (floor, len(log), [t for t, _ in log][:10]) == (None, 1034, list(range(10)))
    log.close()


@pytest.mark.parametrize("raw", [False, True], ids=["facade", "raw"])
@pytest.mark.parametrize("act", ["reopen", "close"])
@pytest.mark.parametrize("error", ["own_read_of_the_closed_log", "input"])
def test_f452_a_reopen_in_the_release_after_the_first_commit_fails_the_extend(error, act, raw):
    """F-452, Codex 116.8: after the C stream's first commit the input lets out an error, "Timelog is closed" from its
    own read of the log it closed, or its own, and a payload's __del__ closes and reopens the log as the stream releases
    the rows it had not stored. That reopen dropped the note and the open the stream staked, so the error stood on the
    reopened, empty log, the 1,024 rows the call stored gone with the closed log. The stream keeps the first commit's
    open when the log was still in it as the stream took the error: the lifecycle rule's TimelogError, raised from the
    error, with the 1,024 rows. A close alone keeps the error and its note, the log closed."""
    log = Timelog(maintenance="disabled")
    armed, events = [], []

    class Payload:
        def __del__(self):
            if armed:
                armed.clear()
                events.append("released, the log closed" if log.closed else "released, the log open")
                if not log.closed:
                    log.close()
                if act == "reopen":
                    log.reopen()

    def rows():
        yield from ((i, None) for i in range(1024))   # the first commit
        yield (1024, Payload())   # a temporary pair: once the stream reads the next row, only it holds the payload
        yield (1025, None)
        armed.append(1)
        if error == "own_read_of_the_closed_log":
            log.close()
            log.max_ts()   # "Timelog is closed", which the input lets out
        raise _GenError("the source went away")

    kind, text, state = ((_timelog.TimelogError, "Timelog is closed", "closed") if error == "own_read_of_the_closed_log"
                         else (_GenError, "the source went away", "open"))
    with pytest.raises(Exception) as ei:   # its class asserted below
        (_timelog.Timelog.extend if raw else Timelog.extend)(log, rows())
    assert (armed, events) == ([], [f"released, the log {state}"]), "the release did not run the change"
    if act == "close":
        assert (type(ei.value), str(ei.value), getattr(ei.value, "__notes__", None), log.closed) == (
            kind, text, [_NOTE.format(1024)], True)
        return
    assert type(ei.value) is _timelog.TimelogError, f"{type(ei.value).__name__}: {ei.value}"
    assert re.match(_F298_REOPENED.format(1024), str(ei.value)), str(ei.value)
    assert not getattr(ei.value, "__notes__", None)
    cause = ei.value.__cause__
    assert (type(cause), str(cause), getattr(cause, "__notes__", None)) == (kind, text, None)
    assert (log.closed, len(log)) == (False, 0)
    log.close()


@pytest.mark.parametrize("act", ["reopen", "close"])
@pytest.mark.parametrize("lead", [0, 1024], ids=["before_the_first_commit", "after_it"])
def test_f453_a_reopen_in_the_release_of_the_row_the_raw_extend_refused_fails_the_extend(lead, act):
    """F-453, Codex 116.6: the raw extend()'s stream refused a row below the min_ts floor, a temporary pair only it
    held, and released that row before it read the open it took the ValueError in: the payload's __del__ there, which
    closed the log and reopened it with no floor, left that ValueError, naming a floor the log no longer has, on the
    reopened, empty log. The stream holds the row until it has read the open now: the lifecycle rule's TimelogError,
    raised from the ValueError, with the count of the rows the closed log took. A close alone keeps the ValueError. The
    facade's extend() checks the floor in Python first and never hands the stream such a row."""
    log = Timelog(maintenance="disabled", min_ts=10)
    armed, events = [], []

    class Payload:
        def __del__(self):
            if armed:
                armed.clear()
                events.append("released")
                log.close()
                if act == "reopen":
                    log.reopen(min_ts=None)

    def rows():
        yield from ((100 + i, None) for i in range(lead))
        armed.append(1)
        yield (5, Payload())   # below the floor, a temporary pair: only the stream holds it

    with pytest.raises(Exception) as ei:   # its class asserted below
        _timelog.Timelog.extend(log, rows())
    assert (armed, events) == ([], ["released"]), "the release did not run the change"
    text = "timestamp 5 is below min_ts boundary (10)"
    if act == "close":
        assert (type(ei.value), str(ei.value), getattr(ei.value, "__notes__", None), log.closed) == (
            ValueError, text, [_NOTE.format(lead)] if lead else None, True)
        return
    assert type(ei.value) is _timelog.TimelogError, f"{type(ei.value).__name__}: {ei.value}"
    assert re.match(_F298_REOPENED.format(lead), str(ei.value)), str(ei.value)
    assert not getattr(ei.value, "__notes__", None)
    cause = ei.value.__cause__
    assert (type(cause), str(cause), getattr(cause, "__notes__", None)) == (ValueError, text, None)
    assert (log.closed, len(log), log.min_ts_floor) == (False, 0, None)
    log.close()


def test_f453_the_raw_extend_releases_the_refused_row_before_the_rows_it_had_not_stored():
    """F-453, cx7-verify-code A: the raw extend()'s stream holds the row it refused until it has read the open, then
    releases it before the rows of the chunk it had not stored, as it did at the parse before F-453. The refused row's
    payload closes the log and a stored-not row's payload reopens it: the lifecycle rule's TimelogError, raised from
    the ValueError, on the open, empty log with its floor. Released after those rows, the refused row's payload closed
    the log last, and its ValueError stood on the closed log."""
    log = Timelog(maintenance="disabled", min_ts=10)
    events = []

    class Reopen:
        def __del__(self):
            events.append("reopen")
            if log.closed:
                log.reopen()

    class Close:
        def __del__(self):
            events.append("close")
            if not log.closed:
                log.close()

    def rows():
        yield (20, Reopen())   # a temporary pair: once the stream reads the next row, only it holds the payload
        yield (5, Close())     # below the floor: refused

    with pytest.raises(Exception) as ei:   # its class asserted below
        _timelog.Timelog.extend(log, rows())
    assert (events, type(ei.value), log.closed) == (["close", "reopen"], _timelog.TimelogError, False), str(ei.value)
    assert re.match(_F298_REOPENED.format(0), str(ei.value)), str(ei.value)
    cause = ei.value.__cause__
    assert (type(cause), str(cause)) == (ValueError, "timestamp 5 is below min_ts boundary (10)")
    assert (len(log), log.min_ts_floor) == (0, 10)
    log.close()


_F459_T = 10**15   # above the unit bound: a log opened without time_unit warns on it


def _f459_write(call, ts, floor, first_floor=None):
    """call writes the rows ts into a log opened with min_ts=first_floor and no time_unit, whose time-unit warning's
    hook closes the log and reopens it with min_ts=floor, at its first run. Returns the call's error (the lifecycle
    rule's TimelogError by name), the hook's runs, then the log's state: closed, rows, floor, each payload's refcount
    change and how many payloads gc reaches through the log, which reports those of its live-handle table."""
    import array
    import gc
    import operator
    import warnings

    log = Timelog(maintenance="disabled", min_ts=first_floor)
    objs = [object() for _ in ts]
    base = [sys.getrefcount(o) for o in objs]
    ran, err = [], None

    def show(*args, **kwargs):
        ran.append(1)
        if len(ran) == 1:
            log.close()
            log.reopen(min_ts=floor)

    write = {"append": lambda: log.append(ts[0], objs[0]), "setitem": lambda: operator.setitem(log, ts[0], objs[0]),
             "bulk_append": lambda: log.bulk_append(array.array("q", ts), objs),
             "extend": lambda: log.extend(list(zip(ts, objs)))}[call]
    shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t, whose warnings are context-aware
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("always", UserWarning)
            warnings.showwarning = show
            try:
                write()
            except (ValueError, _timelog.TimelogError) as e:
                lifecycle = re.match(_F298_REOPENED.format(0), str(e))
                err = "the lifecycle rule's" if lifecycle else f"{type(e).__name__}: {e}"
    finally:
        warnings.showwarning = shown
    gc.collect()
    after = [sys.getrefcount(o) for o in objs]   # counted as base was: no zip tuple holds o
    seen = sum(any(r is o for r in gc.get_referents(log)) for o in objs)
    out = (err, len(ran), log.closed, [t for t, _ in log], log.min_ts_floor, [a - b for a, b in zip(after, base)], seen)
    log.close()
    return out


def test_f459_a_reopen_in_the_unit_warning_s_hook_meets_the_floor_of_the_log_the_rows_go_into():
    """F-459, Codex 116.3, panel P-1: append(), log[ts] = obj and bulk_append() compared each row with the min_ts floor
    they read before the time-unit warning, whose hook runs the caller's code. A hook that closed the log and reopened
    it with a floor above a row had the call store that row below the floor of the log that holds it, and return. The
    calls compare the row, or the batch's smallest timestamp, with the floor published with the engine they store
    into, under the lock that publishes it: a row below it raises the ValueError that names that floor, the log stays
    open and empty, and each payload's reference and live-table entry are given back. Two batches have their smallest
    row before the row that warns, the second at index 1; two have a row below the new floor after it, where the row
    loop, which reads the floor again after a warning, refuses that row before its own warning. The error names the
    first row below the floor, in [5, T, 5] the one checked before the reopen raised it. A reopen with a lower floor or
    none stores the rows. extend(), the control, keeps the lifecycle rule's TimelogError for a floor change and stores
    the rows when the floor stays."""
    T = _F459_T
    got = {(call, tuple(ts), floor): _f459_write(call, ts, floor)
           for call, ts in (("append", [T]), ("setitem", [T]), ("bulk_append", [T]), ("bulk_append", [5, T]),
                            ("bulk_append", [7, 5, T]), ("bulk_append", [T + 5, T]), ("bulk_append", [5, T, 5]),
                            ("extend", [T]))
           for floor in (min(ts) + 1, 1, None)}
    one = f"ValueError: timestamp {T} is below min_ts boundary ({T + 1})"
    bulk = "ValueError: bulk_append() timestamp {} at index {} is below min_ts {}"
    want = {}
    for call in ("append", "setitem", "bulk_append", "extend"):
        refused = {"bulk_append": bulk.format(T, 0, T + 1), "extend": "the lifecycle rule's"}.get(call, one)
        want[call, (T,), T + 1] = (refused, 1, False, [], T + 1, [0], 0)
        want[call, (T,), 1] = (("the lifecycle rule's", 1, False, [], 1, [0], 0) if call == "extend" else
                               (None, 1, False, [T], 1, [1], 1))
        want[call, (T,), None] = (None, 1, False, [T], None, [1], 1)
    want["bulk_append", (5, T), 6] = (bulk.format(5, 0, 6), 1, False, [], 6, [0, 0], 0)
    want["bulk_append", (7, 5, T), 6] = (bulk.format(5, 1, 6), 1, False, [], 6, [0, 0, 0], 0)
    want["bulk_append", (T + 5, T), T + 1] = (bulk.format(T, 1, T + 1), 1, False, [], T + 1, [0, 0], 0)
    want["bulk_append", (5, T, 5), 6] = (bulk.format(5, 0, 6), 1, False, [], 6, [0, 0, 0], 0)
    # the reopen arms the warning again: in [T + 5, T] the row at T warns once more
    for ts, runs in (((5, T), 1), ((7, 5, T), 1), ((T + 5, T), 2), ((5, T, 5), 1)):
        for floor in (1, None):
            want["bulk_append", ts, floor] = (None, runs, False, sorted(ts), floor, [1] * len(ts), len(ts))
    assert got == want


def test_f459_bulk_append_checks_the_rows_after_the_unit_warning_against_the_floor_its_hook_left():
    """F-459, the mirror: bulk_append() checked every row against the min_ts floor it read before its first row. On a
    log with min_ts=T, the row at T warned, the warning's hook reopened the log with a lower floor or none, and the
    next row, 5, raised a ValueError that named T, a floor the log no longer had, with nothing stored. The floor is
    read again after a row's unit check now: with no floor or floor 1 both rows are stored; with floor 6 the row at 5
    is refused by the ValueError that names 6. A row below the floor still raises before its own warning, also under
    -W error, and leaves the warning armed."""
    import array
    import warnings

    T = _F459_T
    got = {floor: _f459_write("bulk_append", [T, 5], floor, first_floor=T) for floor in (None, 1, 6)}
    refused = "ValueError: bulk_append() timestamp 5 at index 1 is below min_ts 6"
    assert got == {None: (None, 1, False, [5, T], None, [1, 1], 2), 1: (None, 1, False, [5, T], 1, [1, 1], 2),
                   6: (refused, 1, False, [], 6, [0, 0], 0)}
    log = Timelog(maintenance="disabled", min_ts=T)
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        with pytest.raises(ValueError, match=f"^bulk_append\\(\\) timestamp {T - 1} at index 0 is below min_ts {T}$"):
            log.bulk_append(array.array("q", [T - 1, T]), [None, None])
        with pytest.raises(UserWarning, match="looks like microseconds"):
            log.bulk_append(array.array("q", [T]), [None])
    assert len(log) == 0
    log.close()


class _SaysLen:
    """A sized container whose len() says `says` while its iteration yields `items`."""

    def __init__(self, items, says):
        self.items, self.says = list(items), says
        self.lens, self.iterated = [], False   # per len() call: had its iteration begun

    def __len__(self):
        self.lens.append(self.iterated)
        return self.says

    def __iter__(self):
        self.iterated = True
        return iter(self.items)


@pytest.mark.parametrize(("form", "yields", "says"), [
    ("pairs", 2, 1), ("pairs", 1, 2), ("pairs", 2000, 3000), ("pairs", 3000, 2000),
    ("two_containers", 1, 2), ("two_containers", 2, 1), ("two_containers", 2000, 3000),
    ("pairs_one_skipped", 3, 4), ("two_containers_one_skipped", 3, 2)])
def test_f007_a_sized_input_whose_len_differs_from_its_rows_stores_nothing(form, yields, says):
    """F-007, finding M9: the facade checks a sized input whole and holds its rows before it stores one, but did not
    compare their count with len(). An input that declared 2 and yielded 1 returned normally with 1 row; in the
    two-argument form two containers that both did so too. Now extend() raises ValueError that names the rule, with
    nothing stored. Under the deprecated insert_on_error=True a skipped row counts as read."""
    import warnings

    skip = form.endswith("skipped")
    ts = [("bad" if skip and i == 0 else i) for i in range(yields)]
    log = Timelog(maintenance="disabled")
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        warnings.simplefilter("ignore", RuntimeWarning)   # the skip's own warning
        with pytest.raises(ValueError, match=f"^extend\\(\\): the input's len\\(\\) is {says} but it yields {yields} "
                           "row\\(s\\); a sized input's len\\(\\) must match what it yields; nothing was stored$"):
            if form.startswith("pairs"):
                ins = [_SaysLen([(t, None) for t in ts], says)]
            else:
                ins = [_SaysLen(ts, says), _SaysLen([None] * yields, says)]
            log.extend(*ins, insert_on_error=True if skip else None)
        assert len(log) == 0
        # fin-ext's verifier: each len() is read once, before the check, as a __len__ that reopens the log after the
        # floor compare would put rows below the new floor
        assert [i.lens for i in ins] == [[False]] * len(ins)
        # the controls: a true len() stores every row, and a skipped row counts as read
        log.extend(_SaysLen([(i, None) for i in range(3)], 3))
        log.extend(_SaysLen(range(3, 6), 3), _SaysLen([None] * 3, 3))
        log.extend(_SaysLen([("bad", None), (6, None), (7, None)], 3), insert_on_error=True)
    assert len(log) == 8
    log.close()


@pytest.mark.parametrize("form", ["pairs", "two_containers"])
def test_f007_an_input_whose_class_sets_len_to_none_is_streamed(form):
    """F-007, the verifier's route: a class that sets __len__ = None says it has no len(), as the data model has it.
    The facade's check called len() on any input with a __len__ attribute, so extend() of such an iterable raised
    TypeError "'NoneType' object is not callable" and stored nothing. 1.4.0 stored the rows of both forms, TIP those
    of the one-argument form. It is not sized: extend() streams it."""

    class NoLen:
        __len__ = None

        def __init__(self, items):
            self.items = items

        def __iter__(self):
            return iter(self.items)

    log = Timelog(maintenance="disabled")
    if form == "pairs":
        log.extend(NoLen([(i, None) for i in range(3000)]))
    else:
        log.extend(NoLen(list(range(3000))), NoLen([None] * 3000))
    assert len(log) == 3000
    log.close()


@pytest.mark.parametrize("act", ["cut_the_checked_list", "reopen_with_another_floor"])
def test_f320_mostly_ordered_is_read_before_the_input_is_checked(act):
    """F-320, codex-verify-c's claim on mostly_ordered: extend() handed the C stream its checked rows, and the C parse
    of mostly_ordered then ran the caller's __bool__. That code could reach the checked list through extend()'s frame
    and cut it: extend() returned with 100 of 1,100 rows. Or it could reopen the log with min_ts=100 after the facade
    compared the floor: 100 rows were stored below it. extend() now reads mostly_ordered with bool() first, so the
    rows are checked against the floor of the log they go to."""
    import gc

    log = Timelog(maintenance="disabled", min_ts=0)
    seen = []

    class Flag:
        def __bool__(self):
            stream = sys._getframe(1).f_locals.get("stream")   # extend()'s frame: the checked rows' iterator
            seen.append(stream is not None)
            if act == "reopen_with_another_floor":
                log.close()
                log.reopen(min_ts=100)
            elif stream is not None:
                del gc.get_referents(stream)[0][100:]
            return True

    rows = [(i, None) for i in range(1100)]
    if act == "reopen_with_another_floor":
        with pytest.raises(ValueError, match=r"^timestamp 0 is below min_ts boundary \(100\)$"):
            log.extend(rows, mostly_ordered=Flag())
        assert len(log) == 0
    else:
        log.extend(rows, mostly_ordered=Flag())
        assert len(log) == 1100
    assert seen == [False], "mostly_ordered's __bool__ ran after the check"
    log.close()


def test_f101_extend_skipped_of_a_log_never_opened_reads_0():
    """F-101, EXIT row RC-EXTEND-SKIPPED: extend_skipped of a Timelog.__new__ object whose __init__ never ran raised
    AttributeError naming the private slot _extend_skipped, where its sibling counters busy_events, alloc_failures
    and retired_queue_len read 0. It reads 0 too now, with its DeprecationWarning."""
    log = Timelog.__new__(Timelog)
    assert (log.busy_events, log.alloc_failures, log.retired_queue_len) == (0, 0, 0)
    with pytest.warns(DeprecationWarning, match="^extend_skipped is deprecated"):
        assert log.extend_skipped == 0
