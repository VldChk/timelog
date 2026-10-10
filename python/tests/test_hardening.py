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
import os
import subprocess
import sys
import textwrap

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
                          text=True, timeout=60, check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr[-2000:]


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
                          text=True, timeout=60, check=False)
    assert (proc.returncode, proc.stdout.strip()) == (0, "ok"), proc.stdout + proc.stderr[-2000:]
