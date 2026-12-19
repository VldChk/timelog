#!/usr/bin/env python3
"""No-data-loss harness: realistic timelog programs, each checked against its own ledger after every phase.

    python3 demo/ci/durability.py --seed S [--modes M,...]                  replay one program here, phases printed
    python3 demo/ci/durability.py --first S --count N [--modes M,...] [--jobs J] [--stop] [--floors]

A seed draws an application family, a cell of preset, busy policy and maintenance mode (round robin), every other
option and 10 to 40 phases. After each phase the log must hold exactly the ledger's rows, each once, with its timestamp
and the very payload object, through every read surface. A payload must live while a row or an open reader holds it,
and a held one's refcount must be its baseline plus the references tp_traverse reports for the log. What a call stored
follows docs/python-api.md and docs/errors-and-retry-semantics.md. Modes add adversity: threads (reader threads checked
against commit windows; multi-writer phases on a free-threaded build), faults (a hook build's Timelog._test_alloc_faults
fails a share of engine and binding allocations and iterator steps), interrupts (Ctrl-C in an extend generator, at a
timer, during reads, and on a hook build in a backpressure wait and a busy flush), nomem (3.13+ with _testcapi:
CPython's own allocations fail in windows once a write's input has raised), subinterp (3.14+: programs in concurrent
subinterpreters), soak (a bounded live set must plateau) and rlimit (RLIMIT_AS pressure, a smoke).
A failure prints FAILED durability:<seed>:<family>:<phase> - <why> and its replay line; the summary prints counts only.
"""
from __future__ import annotations

import _thread
import argparse
import builtins
import concurrent.futures as cf
import ctypes
import dataclasses
import gc
import importlib.util
import itertools
import json
import math
import operator
import os
import random
import re
import signal
import subprocess
import sys
import sysconfig
import threading
import time
import traceback
import warnings
import weakref
from array import array
from asyncio import CancelledError
from bisect import bisect_left, bisect_right
from collections import Counter
from opcode import opmap

import timelog
from timelog import TL_TS_MAX, TL_TS_MIN, Timelog, TimelogBusyError, TimelogError

M64 = (1 << 64) - 1
CHUNK = 1024                 # extend() commits this many rows at a time
HB = 1 << 47                 # the band hostile __del__ writes in, [HB, HB + 2**32): no other write goes there
MB = 1 << 44                 # the bands of multi-writer threads, 2**32 apart
HOOKS = bool(getattr(timelog._timelog, "_TEST_HOOKS", False))
IMPORT_NAME = opmap["IMPORT_NAME"]   # the opcode an import statement runs: the stack-end rule counts it (F-388)
TIMERS = hasattr(signal, "setitimer")   # SIGALRM's timer, which stream_ki, timer_ki and long_ki run on: where
                                        # it is missing p_ki draws none of them and their floors do not apply
FT = not getattr(sys, "_is_gil_enabled", lambda: True)()
MAIN = threading.get_ident()
FREED: list[int] = []        # pids of P payloads whose __del__ ran
PIDS = [itertools.count(1)]  # payload ids, from the seed: a program draws the same alone or in a batch (run_one)
EXPORT_CHUNK = timelog._EXPORT_CHUNK   # the rows an export reads per step; odd seeds read 7 (run_one)
ACT: list = [None]           # what a hostile __del__ does while a call runs, else None
DELIBERATE = "a hostile __del__ raised"
TIMER = "timer_ki's Ctrl-C"  # the args of the KeyboardInterrupt timer_ki's handler raises: counted apart (dur-l-12)
FRAMESIG = "frame_ki's Ctrl-C"   # and frame_ki's, raised in the facade's except clause (dur-q-8)
UNRAISABLE: list[str] = []   # what a __del__ let out but the expected (unraisable(), dur-a-9)
GC = [False]                 # a collection runs: its __del__ may come before the call's engine work, so it is idle
gc.callbacks.append(lambda phase, info: GC.__setitem__(0, phase == "start"))
FAMILIES = ("stream", "ooo", "bulk", "retention", "upsert", "lifecycle", "policies", "readers", "hostile", "errors")
PHASES = {"append": 6, "ooo": 2, "extend": 4, "bulk": 3, "edge": 1, "delete": 4, "upsert": 2, "cutoff": 1,
          "flush": 3, "compact": 2, "stopstart": 1, "gc": 1, "hold": 2, "finish": 2, "reads": 2, "spans": 1,
          "reopen": .3, "with": .2, "finalize": .2, "second": .3, "hostile": 0, "errors": .5, "share": 1}
BOOST = {"stream": {"append": 10, "hold": 3, "finish": 3}, "ooo": {"ooo": 12, "extend": 3},
         "bulk": {"bulk": 10, "extend": 6, "compact": 4, "flush": 4},
         "retention": {"cutoff": 6, "append": 6, "hold": 2}, "upsert": {"upsert": 10, "delete": 6},
         "lifecycle": {"reopen": 3, "with": 2, "finalize": 2, "stopstart": 4, "second": 2},
         "policies": {"append": 8, "extend": 4, "bulk": 4, "stopstart": 2},
         "readers": {"hold": 8, "finish": 6, "reads": 6, "spans": 3}, "hostile": {"hostile": 8, "gc": 3},
         "errors": {"errors": 8, "edge": 6}}
MODE_PHASES = {"threads": {"threads": 5}, "faults": {"faults": 5}, "interrupts": {"ki": 5}, "nomem": {"nomem": 10}}
# Reach floors per program of a batch (--floors), about a third of the lowest rate measured in 100 to 200 programs of
# each mode: (counter, rate, the modes that must reach it, "+"-joined; "hooks" is a hook build, "timers" a platform
# with signal.setitimer: a floor applies where its draw can happen, by the draw's own test). Every run checks each
# floor at its rate times the programs, rounded up, the slice too: a seam that never fires fails it (dur-j-6). A run
# of fewer than 100 programs skips a floor only on the builds SLICE_SKIP names for it, where an unmutated slice missed
# it (dur-n-12): a build in the same words, its modes and "hooks", sorted and "+"-joined, "" for plain. A counter
# counts outcomes, not draws (dur-j-9). stackends, edge_recursions and ki_long: at most a third of their lowest rate in
# the slices below; ki_long's is 2 in 400 programs of the 3.13 hook build (dur-n-2, dur-n-7). ki_wait and ki_flush are
# wait_ki's two windows, counted apart, and backpressure holds the waits of its log: a product whose writes never wait,
# or whose busy flush never runs, fails a floor where no program fails (dur-q-5). ki_busy: a handler's busy error that
# came out of either window as it is (dur-q-2). ki_frame: frame_ki's Ctrl-C in the facade's except clause, a third of
# the lower rate of the 3.13 and 3.14t hook slices, 7 in 40 programs on each (dur-q-8). The nomem counters: a third of
# the lower rate of 150 programs on the 3.13 and 3.14t hook builds; nomem_shared counts CPython's shared MemoryError in
# an outcome's place (dur-q-3).
FLOORS = [("rows", 1000, ""), ("checks", 8, ""), ("busy", .3, ""), ("notes", .02, ""), ("deletes", 3, ""),
          ("held_finished", .3, ""), ("spans", .2, ""), ("reopens", .05, ""), ("finalizer_closes", .01, ""),
          ("second_logs", .01, ""), ("reentrant_del", .3, ""), ("fold_exact", .9, ""), ("every_op", 10, ""),
          ("stopstart", .05, ""), ("worker_races", .04, ""), ("capture_races", .04, ""), ("pop_races", .04, ""),
          ("flush_races", .04, ""), ("shares", .1, ""), ("g6_effects", .02, ""),
          ("seals", 3, ""), ("flushes", 3, ""),
          ("point_wide", .05, ""),
          ("compactions", 1, ""), ("concurrent_reads", 50, "threads"), ("faults", 2, "faults"),
          ("ki", .25, "interrupts"), ("plateau_checks", 1, "soak"), ("rlimit_memerrors", 1, "rlimit"),
          ("append_obj", .015, ""), ("del_reopens", .15, ""), ("teardown_reopens", .2, ""), ("caller_busy", .015, ""),
          ("skip_warnings", .005, ""), ("nomem", .5, "faults"), ("stream_ki", .05, "interrupts+timers"),
          ("ki_wait", .025, "interrupts+hooks"), ("ki_flush", .025, "interrupts+hooks"),
          ("ki_busy", .025, "interrupts+hooks"), ("backpressure", .1, "interrupts+hooks"),
          ("ki_timer", .05, "interrupts+timers"), ("stackends", .1, ""),
          ("nomem_sweeps", 1, "nomem"), ("nomem_windows", 25, "nomem"), ("nomem_memerrors", 15, "nomem"),
          ("nomem_shared", 6, "nomem"), ("nomem_deletes", 4, "nomem"), ("nomem_open", .25, "nomem"),
          ("edge_recursions", .8, ""), ("ki_long", .001, "interrupts+hooks+timers"), ("ki_frame", .05, "interrupts")]
# Ten unmutated slices on each build that runs one with floors (verify-dur-n), and #26's CI on macOS (F-393): the
# misses, by build.
SLICE_SKIP = {"backpressure": {"faults+hooks+interrupts"},             # 3.13 hooks: 3 in programs 1 to 40, 22 before
              "caller_busy": {"faults+hooks+interrupts", "faults+hooks+interrupts+threads"},   # both, see below
              "capture_races": {"faults+hooks+interrupts+threads"},   # 3.14t hooks, 1 of 10
              "del_reopens": {"faults+hooks+interrupts", "faults+hooks+interrupts+threads", "interrupts"},   # 3.13
              # Release, 1 of 10; both hook builds, see below: the closes of hostile drains, 0 to 278 a slice
              "flush_races": {"faults+hooks+interrupts", "faults+hooks+interrupts+threads"},   # 3.14t hooks, 4 of 10
              "ki_busy": {"faults+hooks+interrupts", "faults+hooks+interrupts+threads"},   # a fifth of wait_ki's draws
              "ki_long": {"faults+hooks+interrupts", "faults+hooks+interrupts+threads"},   # 3.13 hooks, 8 of 10;
              # 3.14t hooks: 2 to 4 in programs 1 to 40, then 0 once p_ki drew frame_ki too (dur-q-8)
              "ki_timer": {"faults+hooks+interrupts", "faults+hooks+interrupts+threads"}   # both, see below; on macOS
              | ({"interrupts", "interrupts+threads"} if sys.platform == "darwin" else set()),   # the Release ones too
              "ki_wait": {"faults+hooks+interrupts+threads"},   # 3.14t hooks, see below
              "point_wide": {"faults+hooks+interrupts+threads"},   # 3.14t hooks, see below
              "pop_races": {"faults+hooks+interrupts+threads", "interrupts+threads"},
              "second_logs": {"faults+hooks+interrupts+threads"},    # 3.14t hooks: 5 of 39 at 1, no margin (dur-q-11)
              "skip_warnings": {"faults+hooks+interrupts", "faults+hooks+interrupts+threads", "interrupts",
                                "interrupts+threads"},   # 3.14t Release 7, 3.14t-debug 10 of 10; 3.13 Release: 0 in
              # programs 1 to 40 once caller() drew dur-q-8's kinds, 1 to 2 before
              "teardown_reopens": {"faults+hooks+interrupts", "faults+hooks+interrupts+threads", "interrupts",
                                   "interrupts+threads"},
              "worker_races": {"faults+hooks+interrupts", "faults+hooks+interrupts+threads"}}   # both, see below
# pop_races: 3.14t hooks 1, 3.14t Release 6 and 3.14t-debug 9 of 10. teardown_reopens: 3.14t hooks 3; 3.12, 3.13 and
# 3.14 Release 2, 1 and 2; 3.14t Release 2 of 10. No miss on 3.14 ASan or 3.14-debug, the py-asan and py-dbg builds.
# harness-q's ten slices per hook build, seeds 5,000,000 to 5,009,039 at bcb7128: 3.13 hooks missed flush_races (1 < 2),
# skip_warnings (0 < 1) and teardown_reopens (1 < 8; 1 to 208 a slice) once each, 3.14t hooks skip_warnings 4 times.
# backpressure counts the waits of wait_ki's busy log, which follow the maintenance thread's pace: programs 1 to 40 at
# 8f8ba46 counted 22 in one run on the 3.13 hook build and 3 < 4 in the next, the matrix's py-313-hooks leg; the ten
# slices 22 to 25,023. 300 programs there: 93 to 333 against a floor of 30.
# harness-q verify's 20 slices per hook build at 0668bb7, seeds 90,417,000 + 1,000k: 3.13 hooks missed del_reopens 4
# times (0 to 2 < 6), 3.14t hooks del_reopens, ki_timer (1 < 2) and point_wide (0 < 2) once each, and ki_wait (0 < 1)
# once in a second run of one of them. Programs 1 to 40 on 3.13 hooks count del_reopens 7 and 8 against 6.
# harness-q round 2's ten slices per hook build, seeds 93,000,000 + 1,000k: 3.14t hooks missed worker_races (0 < 2) at
# 93,000,000, 1 at 0668bb7's harness there, 3 to 11 in about 80 other slices: a draw of p_stopstart, 0.3 of its calls.
# Ten more there, 94,000,000 + 1,000k: caller_busy 0 < 1 at 94,001,000, 14 at 0668bb7's harness. It counts caller(),
# which p_errors draws at 0.3 of its calls: about 3 a slice, in the errors family's 4 programs, and by the weights none
# in 4 to 5 percent of hook slices, 2 to 3 percent of the others. verify's 20 slices on 3.13 hooks at TIP's harness
# missed both: caller_busy 0 < 1 at 90,431,000 and worker_races 1 < 2 at 90,424,000.
# harness-q verify 2's 20 slices per hook build at 17caa25, seeds 98,765,000 + 1,000k: 3.13 hooks missed ki_timer at
# 98,765,000 (0 < 2, twice) and 98,779,000 (1 < 2), and 0668bb7's harness misses both (0 < 2): a timer's Ctrl-C counts
# only where it lands inside the call, which the machine's pace sets.
# #26's CI at 1b257018 (run 49055785194): macOS's hosted runners missed ki_timer in programs 1 to 40 on 3.12, 3.13 and
# 3.14 Release (0, 1 and 1 < 2; 6 and 3 on 3.12 and 3.14 at a6343d2a, the same timer_ki), with ki 219 to 285,
# stream_ki 7 and 8 and ki_frame 10 and 11: their SIGALRM lands late, mostly after timer_ki's write or delete. The
# same slice on Linux counts ki_timer 7 on 3.13 and 8 on 3.14t (F-393).


class Loss(AssertionError):
    """A broken guarantee: a row lost, extra, doubled or swapped, a payload freed early, a refcount off, a wrong
    outcome."""


class P:
    """A mortal payload: an identity (k), a peer for cycles, a weakref; its __del__ logs k."""
    __slots__ = ("k", "peer", "__weakref__")

    def __init__(self, k):
        self.k, self.peer = k, None

    def __float__(self):
        return float(self.k)

    def __del__(self):
        FREED.append(self.k)


class H(P):
    """A hostile payload: its __del__ also calls back into the log, on the thread whose call drains it."""
    __slots__ = ()

    def __del__(self):
        FREED.append(self.k)
        act = ACT[0]
        if act is not None and not GC[0] and threading.get_ident() == MAIN:   # from a drain: after the engine work
            act(self.k)


class GenError(Exception):
    """Raised by an extend() input on purpose."""


class Signal(Exception):
    """What a signal handler of the program raises in place of a Ctrl-C (dur-j-13)."""


class Fetch(Exception):
    """An input's error copy.copy cannot rebuild: its __init__ takes other arguments than its args."""

    def __init__(self, url, status):
        super().__init__(f"{url}: {status}")


class Halt(BaseException):
    """A framework's stop, not an Exception, that copy.copy cannot rebuild either (F-275)."""

    def __init__(self, why, code):
        super().__init__(why)
        self.code = code


class CopyOther(Exception):
    """An error whose copy has another type, which a handler of its own type misses (F-270-q1)."""

    def __copy__(self):
        return ValueError("another type")


class Cached(Exception):
    """A flyweight: its copy is the one cached instance, which only its class holds (F-273)."""

    def __copy__(self):
        return type(self).one


class Reduced(Cached):
    """The same through the lookup its __reduce_ex__ names, which copy.copy takes when __copy__ is None."""
    __copy__ = None

    def __reduce_ex__(self, protocol):
        return getattr, (Reduced, "one")


Cached.one, Reduced.one = Cached("the cached instance"), Reduced("the cached instance")


class CopyStops(Exception):
    """An error whose copy raises stop, as a Ctrl-C or a SIGTERM handler can there: a class, so one made there (F-274),
    or an instance other code keeps (F-275)."""

    def __init__(self, msg, stop):
        super().__init__(msg)
        self.stop = stop

    def __copy__(self):
        raise self.stop


@dataclasses.dataclass(frozen=True)
class Frozen(Exception):
    """F-272: errors that cannot take a note. Every setattr raises, add_note()'s too."""
    msg: str


class Tupled(Exception):
    """A __notes__ that is not a list, which add_note() refuses: a tuple, or a str."""

    def __init__(self, msg, notes=("the caller's context",)):
        super().__init__(msg)
        self.__notes__ = notes


class ReadOnly(Exception):
    """A read-only __notes__."""
    __notes__ = property(lambda self: ["the caller's context"])


class Drops(Exception):
    """A __setattr__ that drops the write."""

    def __setattr__(self, name, value):
        pass


class SelfCopy(Exception):
    """dur-q-8: a __copy__ that returns the error itself, so no copy can take a note."""

    def __copy__(self):
        return self


class Refuses(KeyboardInterrupt):
    """dur-q-8, the model's CRX: a stop whose __setattr__ drops every write, as a held error's copy can raise it."""

    def __setattr__(self, name, value):
        pass


def plain_group(msg):
    """dur-q-8: what asyncio.TaskGroup lets out, a group of ordinary errors: not another call's."""
    return ExceptionGroup("tasks failed", [GenError(msg), ValueError("a lookup")])


def deep_group(msg):
    """dur-q-8: a group nested one level past the walk's bound, TL_PY_GROUP_DEPTH: too deep to search (docs)."""
    e = GenError(msg)
    for _ in range(101):
        e = ExceptionGroup("a level", [e])
    return e


def wide_group(msg):
    """dur-q-8: a group whose tuples share one member, so its walk reads 1,003,003 errors, past TL_PY_GROUP_VISITS:
    too large to search (docs)."""
    inner = ExceptionGroup("loads", [GenError(msg)] * 1001)
    return ExceptionGroup("tasks failed", [inner] * 1001)


NOTELESS = (Frozen, Tupled, lambda msg: Tupled(msg, "the caller's context"), ReadOnly, Drops)
MINE = "extend(): the source went away"   # a note of the caller's own that starts as extend()'s
# caller()'s kinds; FOREIGN: another call's outcome, which comes as TimelogError raised from it; the "+" kinds carry
# another extend()'s note. The stack's end draws one of FOREIGN at one site and a "+" kind at each site (p_stackend).
KINDS = ("busy", "group", "groupnote", "proxy", "nested", "mine", "future", "future+", "fetch", "fetch+", "memory",
         "memory+", "other+", "cached+", "noteless", "queued+", "stop+", "kept+", "groupok", "selfcopy+", "crx+",
         "deep", "wide", "surrogate+", "keptbare+")
FOREIGN = ("busy", "group", "groupnote", "proxy", "deep", "wide")
SURROGATE = "while loading \ud800 archive 7"   # a note UTF-8 cannot hold: kept as any note of the holder's (dur-q-8)
TOOL_ID = 4   # frame_ki's sys.monitoring tool: not the debugger's, coverage's, profiler's or optimizer's


class Proxy(ValueError):
    """A task wrapper whose __notes__ show its inner error's, as code that wraps a cause can (F-288). Its next read
    fails with fail, as at the stack's end or under memory exhaustion: notes a read missed are unknown, not none."""

    def __init__(self, inner, fail=None):
        super().__init__(inner)
        self.inner, self.fail = inner, fail

    @property
    def __notes__(self):
        fail, self.fail = self.fail, None
        if fail is not None:
            raise fail
        return self.inner.__notes__


class Hidden(ExceptionGroup):
    """A group whose `exceptions` hides its members from code that reads the attribute (F-282)."""
    exceptions = property(lambda self: ())


class TypeGroup(ExceptionGroup, TypeError):
    """A group that is also a TypeError, which an `except TypeError` takes first (F-282)."""


def shared_memory_error():
    """CPython's last-resort MemoryError: PyErr_NoMemory() hands it out while 16 MemoryErrors live (F-264). Called
    through ctypes, as no allocation too large then runs, which ASan reports (dur-l-10)."""
    keep = [MemoryError() for _ in range(16)]
    try:
        ctypes.pythonapi.PyErr_NoMemory()
    except MemoryError as e:
        return e
    finally:
        del keep


def unshared(e):
    """CPython's shared MemoryError as no write may leave it (F-264, dur-r-1): with no note of a call and no cause.
    CPython notes it itself where it cannot build an error some code raised, "Normalization failed: ..." (3.13.12 and
    3.14.3, with no timelog code running); those notes, its context and its traceback go, for the next call."""
    ns = [n for n in getattr(e, "__notes__", ()) if not str(n).startswith("Normalization failed: ")]
    cause, e.__cause__, e.__context__, e.__traceback__, e.__suppress_context__ = e.__cause__, None, None, None, False
    if hasattr(e, "__notes__"):
        del e.__notes__
    expect(not ns and cause is None, f"CPython's shared MemoryError changed: it took the notes {ns} and the cause "
                                     f"{cause!r}")


def unhandle(e=None):
    """The thread's handled exception, sys.exception(), back to e: what CPython 3.13 left set goes (sweep())."""
    ctypes.pythonapi.PyErr_SetHandledException(ctypes.py_object(e))


FAR = 4096   # sweep(): the counting call's window opens after this many allocations, past any call's own
COUNT = tuple(range(FAR))   # ints that exist: walking them allocates nothing


def spare():
    """How many allocations _testcapi.set_nomemory's open window still lets through: object() is one request, and
    the loop makes none after its iterator, nor its return. FAR where no window is set."""
    j = -1
    try:
        for j in COUNT:
            object()
    except MemoryError:
        return j if j > 0 else 0
    return FAR


def memory_plus(msg):
    """dur-q-1: a MemoryError that carries another extend()'s note, as a nested extend() out of memory lets out."""
    e = MemoryError(msg)
    e.add_note(NOTE.format(2048))
    return e


def expect(ok, why):
    if not ok:
        raise Loss(why)


def unsized(c, r):
    """c's items through an iterator or a generator: no len()."""
    return iter(c) if r.random() < .5 else (x for x in c)


def nest(depth, leaf):
    for _ in range(depth):
        leaf = [leaf]
    return leaf


def fits(depth):
    """json.dumps reaches depth lists on this thread's stack."""
    try:
        json.dumps(nest(depth, 0))
        return True
    except RecursionError:
        return False


def same(held, notes):
    expect(list(getattr(held, "__notes__", ())) == notes,
           f"an error other code holds changed: notes {notes} became {getattr(held, '__notes__', None)}")


def unreadable(x):
    """F-294: timelog reads an error's notes only from a list in its own __dict__, under the generic attribute access
    with no __notes__ in its class's MRO; any other error comes as TimelogError raised from it, even with no note to
    add or drop."""
    t = type(x)
    return (t.__getattribute__ is not BaseException.__getattribute__ or hasattr(t, "__getattr__")
            or t.__setattr__ is not BaseException.__setattr__ or t.__delattr__ is not BaseException.__delattr__
            or any("__notes__" in vars(c) for c in t.__mro__) or type(vars(x).get("__notes__", [])) is not list)


def kept(held, notes, e, m, want):
    """F-264, F-270, F-272, F-273, F-275: timelog changes no error other code holds. A note to add (the call stored m
    rows) or another extend()'s to drop goes on a copy of its type raised from it or a fresh MemoryError, or, when no
    copy can take it, on TimelogError raised from it: want; else the error itself is raised."""
    same(held, notes)
    if not (m or any(NOTE_RE.fullmatch(n) for n in notes)):
        expect(e is held or (unreadable(held) and type(e) is TimelogError and e.__cause__ is held),
               f"{type(e).__name__} raised, not the input's error, with no note to add or drop")
    else:
        expect(type(e) is want and e is not held and e.__cause__ is held,
               f"{type(e).__name__} raised from {e.__cause__!r}: want a {want.__name__} raised from {held!r}")


def edge_then(then, foreign):
    """then at the stack's end (dur-n-2): stored() and delete() judge a RecursionError alone. The input's own raise can
    end in one there, which comes as TimelogError raised from it, as its notes cannot be read; and an error that is
    not another call's may come as TimelogError raised from it, as its copy or its notes read can fail there (docs)."""
    def judge(e, m):
        cause = e.__cause__ if type(e) is TimelogError else None
        if not (isinstance(e, RecursionError) or isinstance(cause, RecursionError)
                or not foreign and cause is not None and type(cause) is not TimelogError) and then is not None:
            then(e, m)
    return judge


def window_then(then, foreign):
    """then under failing allocations (dur-q-3, D6): stored() and delete() read the rows back and judge the note. A
    MemoryError or a SystemError may come in the outcome's place. An error that is not another call's may come as a
    copy or as TimelogError raised from it: its copy or its notes write can fail, and where the write cannot list the
    notes to keep, all go, so that another call's does not stay. Where the call's note went missing the input's error
    may come as it is (docs)."""
    def judge(e, m):
        while type(e) is TimelogError and type(e.__cause__) is TimelogError:   # the write could not read the notes of
            e = e.__cause__   # its own TimelogError, so one more takes them, raised from it
        if not (isinstance(e, (MemoryError, SystemError)) or not foreign and e.__cause__ is not None
                or m and note_of(e) is None) and then is not None:
            then(e, m)
    return judge


def _rc(d, k):
    return sys.getrefcount(d[k])   # one expression for every measurement: the same temporaries each time


def unraisable(u):
    """sys.unraisablehook: CPython prints and ignores what a __del__ lets out. Expected are the deliberate ValueError,
    what a timer's or a kick's handler raised there and a MemoryError; anything else fails the program at its next
    check."""
    e = u.exc_value
    if not (isinstance(e, (KeyboardInterrupt, SystemExit, Signal, MemoryError))
            or (type(e) is ValueError and str(e) == DELIBERATE)):
        UNRAISABLE.append(f"{type(e).__name__}: {e}")
        sys.__unraisablehook__(u)


NOTE = "extend(): {} record(s) from this iterable were committed before this error; later records were not inserted"
NOTE_RE = re.compile(re.escape(NOTE).replace(r"\{\}", r"(\d+)"))
# the notes of a "+" kind: another extend()'s alone, after a note of the holder's own or before a later one (dur-q-3)
PLUS = ((NOTE.format(2048),), ("while loading archive 7", NOTE.format(2048)), (NOTE.format(2048), "a retry's note"))


def note_of(e):
    """N of extend()'s note, matched whole, else None, read on the error and every member of a group, as an except*
    loader reads them. An error carries only its call's own (7.1.1, F-266, F-281): two are a loss."""
    ns, todo = [], [e]
    while todo:
        x = todo.pop()
        ns += [int(m.group(1)) for n in getattr(x, "__notes__", ())
               if isinstance(n, str) and (m := NOTE_RE.fullmatch(n))]
        if isinstance(x, BaseExceptionGroup):   # its own tuple, which a subclass's `exceptions` cannot hide
            todo += BaseExceptionGroup.exceptions.__get__(x)
    if len(ns) > 1:
        raise Loss(f"{type(e).__name__} carries {len(ns)} extend() notes: {ns}")
    return ns[0] if ns else None


class Ledger:
    """What one log holds: rows by timestamp (eager deletes), live rows per payload, a multiset hash, and the
    deleted rows a flushed segment may still show until a compaction reclaims them."""

    def __init__(self):
        self.rows: dict[int, list[int]] = {}
        self.live: Counter = Counter()
        self.dead: Counter = Counter()
        self.n = self.h = 0
        self._keys: list[int] | None = None

    def keys(self):
        if self._keys is None:
            self._keys = sorted(self.rows)
        return self._keys

    def add(self, ts, pid):
        r = self.rows.get(ts)
        if r is None:
            self.rows[ts] = [pid]
            self._keys = None
        else:
            r.append(pid)
        self.live[pid] += 1
        self.n += 1
        self.h = (self.h + hash((ts, pid))) & M64

    def delete(self, t1, t2):
        ks = self.keys()
        i, j = bisect_left(ks, t1), bisect_left(ks, t2)
        for ts in ks[i:j]:
            for pid in self.rows.pop(ts):
                self.live[pid] -= 1
                if not self.live[pid]:   # gone with its last row: the ledger holds the live payloads, never every one
                    del self.live[pid]   # written (a soak wrote a million and failed on its own growth, ft-soak)
                self.n -= 1
                self.h = (self.h - hash((ts, pid))) & M64
                self.dead[(ts, pid)] += 1
        if i < j:
            self._keys = ks[:i] + ks[j:]

    def count(self, t1=TL_TS_MIN, t2=TL_TS_MAX):
        ks = self.keys()
        return sum(len(self.rows[ts]) for ts in ks[bisect_left(ks, t1):bisect_left(ks, t2)])

    def state(self, t1=TL_TS_MIN, t2=TL_TS_MAX):
        """Sorted (ts, pid) of the rows in [t1, t2)."""
        ks, out = self.keys(), []
        for ts in ks[bisect_left(ks, t1):bisect_left(ks, t2)]:
            out += [(ts, p) for p in sorted(self.rows[ts])]
        return out


class Store:
    """One open log, its ledger and how it was opened."""

    def __init__(self, log, opts):
        self.log, self.L, self.opts = log, Ledger(), opts
        self.mode = log.maintenance_mode
        self.policy = log.busy_policy
        self.stopped = False
        self.closed = False     # the harness's view, never the flag of the log under test (dur-a-5)
        self.leaks = 0          # drop callbacks whose node allocation failed: a payload kept until close (E10)


class Held:
    """An open reader and the state it must yield: an iterator, or page spans opened right after a flush."""

    def __init__(self, kind, it, s, t1, t2, want, dead=None):
        self.kind, self.it, self.s, self.t1, self.t2, self.want, self.dead = kind, it, s, t1, t2, want, dead
        self.got: list = []
        self.pids = {p for _, p in want}


class Program:
    def __init__(self, seed, modes=(), verbose=False):
        self.seed, self.modes, self.verbose = seed, set(modes), verbose
        r = self.rng = random.Random(seed)
        cell = seed * 7 % 240   # 7 is prime to 240: any 240 consecutive seeds walk every cell once
        self.family = FAMILIES[cell % 10]
        self.preset = ("", "for_streaming", "for_bulk_ingest", "for_low_latency")[cell // 10 % 4]
        self.policy = ("raise", "silent", "flush")[cell // 40 % 3]
        self.mmode = ("background", "disabled")[cell // 120]
        self.every_op = r.random() < 1 / 3
        self.numeric = r.random() < .5
        self.c: Counter = Counter()
        self.phase = "open"
        self.pays: dict = {}           # pid -> weakref of an unheld P, else the object (held, immortal)
        self.base: dict = {}           # pid -> refcount baseline of a held mortal payload
        self.idpid: dict = {}          # id -> pid of the held and immortal payloads that are not P
        self.held: list[Held] = []
        self.queue: list = []          # effects of hostile __del__, booked after the call that ran them
        self.faulting, self.faulted = 0, False   # the seam's permille in a faults phase
        self.inflight = False
        self.waitki = False            # wait_ki's writes: a Ctrl-C comes from their wait or busy flush
        self.closing = False           # close() runs: a hostile __del__ of its teardown may reopen the log
        self.states = None             # threads phases: (n, h) per commit, and the window [done, started]
        self.win = [0, 0]
        self.ok: tuple = ()            # exceptions the running write may raise by design
        self.depth = None              # the stack's end: armed() makes the call this many json levels deep (edge())
        self.window = None             # p_nomem: set_nomemory's (start, stop) once the input's error is raised;
        self.opened, self.spare = False, None   # it was raised; what the counting call left of FAR allocations
        self.mem = self.lastresort = None   # (set_nomemory, remove_mem_hooks); CPython's shared MemoryError
        self.target = self.shape = None     # the sweep's log, and (rows, the row whose read raises) of each call
        self.stores: list[Store] = []
        self.act = self.hostile if self.family == "hostile" else None
        kinds = ["p", "p", "hp", "int", "imm", "h" if self.family == "hostile" else "p"]
        self.kinds = kinds if self.numeric else kinds + ["tuple", "str"]
        for o in (None, True, 7, ()):  # immortal: no lifetime to check, an identity to compare
            k = next(PIDS[0])
            self.pays[k], self.idpid[id(o)] = o, k
        self.imm_pids = set(self.pays)
        self.imms = list(self.pays.values())[:3 if self.numeric else 4]
        self.start = r.choice((0, 0, 1_700_000_000_000, -(1 << 40), TL_TS_MIN + 10))
        self.cur = self.start
        self.hot = None                # the timestamp of the last burst tss() drew, which surfaces() reads (dur-j-8)
        self.floor = None
        self.nphases = r.randint(10, 25 if self.every_op else 40)
        w = Counter(PHASES)
        w.update(BOOST[self.family])
        for m in sorted(self.modes):   # a set's order varies by process; the program may not
            w.update(MODE_PHASES.get(m, {}))
        if "threads" in self.modes and FT:
            w.update({"multi": 2, "trim": 1})
        self.names, self.weights = list(w), list(w.values())

    # ---- options and opening ------------------------------------------------------------------------------------
    def options(self):
        r, o = self.rng, {}
        o["busy_policy"], o["maintenance"] = self.policy, self.mmode
        if r.random() < .7:
            o["time_unit"] = r.choice(("s", "ms", "us", "ns"))
        tiny = self.family == "policies" or r.random() < .2
        o["memtable_max_bytes"] = r.choice((256, 512, 1024) if tiny else (0, 4096, 65536, 1 << 20))
        o["sealed_max_runs"] = r.choice((1, 1, 2) if tiny else (0, 1, 2, 4))
        o["sealed_wait_ms"] = r.choice((0, 1, 20))
        o["target_page_bytes"] = r.choice((0, 256, 512, 4096))
        o["drain_batch_limit"] = r.choice((0, 0, 1, 64))
        o["ooo_budget_bytes"] = r.choice((0, 256, 4096))
        o["maintenance_wakeup_ms"] = r.choice((0, 1, 10))
        o["max_delta_segments"] = r.choice((0, 1, 2, 4))
        o["window_size"] = r.choice((0, 0, 64, 4096, 1 << 20))
        o["window_origin"] = r.choice((0, 0, 7, -1000))
        o["delete_debt_threshold"] = r.choice((0.0, 0.0, 0.1, 0.5))
        o["mostly_ordered_default"] = r.random() < .5
        if r.random() < .4:
            lo = r.choice((0, 0, 16, 1024))
            o["adaptive"] = {"target_records": r.choice((0, 16, 256, 4096)), "min_window": lo,
                             "max_window": r.choice((0, lo, lo + 1 << 20)), "window_quantum": r.choice((0, 0, 8))}
        if r.random() < .4:
            o["compaction"] = {"target_bytes": r.choice((0, 0, 4096)), "max_inputs": r.choice((0, 2)),
                               "max_windows": r.choice((0, 1, 2))}
        if r.random() < .15:
            o["min_ts"] = self.floor = self.start - r.randrange(4)
        elif r.random() < .1:   # a deprecated flat keyword, as a 1.4 caller passes it
            o["max_compaction_inputs"] = r.choice((0, 2))
            o.pop("compaction", None)
        if self.preset:
            for k in {"for_streaming": ("maintenance",), "for_bulk_ingest": ("maintenance", "memtable_max_bytes"),
                      "for_low_latency": ("maintenance", "memtable_max_bytes", "sealed_wait_ms")}[self.preset]:
                if r.random() < .7:
                    o.pop(k)    # the preset's own value
        return o

    def open(self, opts=None):
        opts = opts if opts is not None else self.options()
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            log = getattr(Timelog, self.preset)(**opts) if self.preset else Timelog(**opts)
        s = Store(log, opts)
        self.stores.insert(0, s)
        self.say(f"open {self.preset or 'Timelog'}({opts}) -> {s.mode}, {s.policy}")
        return s

    @property
    def s(self):
        return self.stores[0]

    def say(self, msg):
        if self.verbose:
            print(f"  {msg}", flush=True)

    # ---- payloads and timestamps --------------------------------------------------------------------------------
    def pay(self, kind=None):
        """A new payload. An unheld P has the caller's reference only: once written, the log holds the only one. A
        held one is also in self.pays, its refcount baseline taken now (minus the local o)."""
        kind = kind or self.rng.choice(self.kinds)
        if kind == "imm":
            return self.rng.choice(self.imms)
        k = next(PIDS[0])
        if kind in ("p", "h"):
            o = (H if kind == "h" else P)(k)
            self.pays[k] = weakref.ref(o)
            return o
        o = P(k) if kind == "hp" else (k, "t") if kind == "tuple" else 10 ** 20 + k if kind == "int" else f"s{k}"
        self.pays[k] = o
        if kind != "hp":
            self.idpid[id(o)] = k
        self.base[k] = _rc(self.pays, k) - 1
        return o

    def pid_of(self, o):
        return o.k if type(o) in (P, H) else self.idpid.get(id(o), 0)

    def obj(self, pid):
        o = self.pays.get(pid)
        return o() if type(o) is weakref.ref else o

    def shared(self, s):
        """The payload of a random live row: stored again, it is a payload many rows hold."""
        ks = s.L.keys()
        return self.obj(self.rng.choice(s.L.rows[self.rng.choice(ks)])) if ks else self.pay()

    def size(self):
        r = self.rng
        if self.every_op:
            return r.randint(1, 30)
        # past 2**18 records: the branchy lower_bound of one run. Not under faults: 300,000 armed appends can each wait
        # for a flush the seam fails, and a correct program then outlives its limit (dur-a-10)
        if self.family == "bulk" and r.random() < 1 / 10 and not self.faulting:
            return 300_000
        return int(math.exp(r.uniform(0, math.log(3000))))

    def tss(self, n, ooo=False):
        """n timestamps: in order with small steps from cur, or out of order back to the start. Now and then a burst
        of up to 1,000 on one timestamp: past 256 matches a point lookup streams (TL_POINT_EAGER_MAX, dur-j-8)."""
        r, lo = self.rng, self.start if self.floor is None else max(self.floor, self.start)
        if ooo:
            out = [r.randint(lo, max(lo, self.cur)) for _ in range(n)]
        else:
            out = []
            for _ in range(n):
                self.cur += r.choice((0, 1, 1, 2, 3))
                out.append(self.cur)
        if n > 1 and r.random() < .1:   # in order stays in order: the burst takes its first timestamp
            k = min(n, r.choice((r.randint(2, 256), r.randint(257, 1000))))
            i = r.randrange(n - k + 1)
            out[i:i + k] = [out[i]] * k
            self.hot = out[i]
        return out

    @property
    def lo(self):
        return TL_TS_MIN if self.floor is None else self.floor

    def pick(self, s):
        """A delete or read bound: a stored timestamp, maybe one off, or a fresh one."""
        r, ks = self.rng, s.L.keys()
        t = r.choice(ks) + r.choice((-1, 0, 0, 1)) if ks and r.random() < .9 else r.randint(self.start, self.cur + 2)
        return min(max(t, TL_TS_MIN), TL_TS_MAX - 1)

    # ---- outcomes -----------------------------------------------------------------------------------------------
    def flushq(self, s):
        """Book the hostile __del__ effects queued so far: they ran after the engine work of the call before. A close
        empties the log, and the harness reopens one a __del__ left closed."""
        q, self.queue, s = self.queue, [], self.s
        for what, a, b in q:
            if what == "add":
                s.L.add(a, b)
            elif what == "del":
                s.L.delete(a, b)
            elif what == "close":
                s.L, s.closed, s.leaks = Ledger(), True, 0
            else:   # "open"
                s.closed = False
            self.commit(s)
        if s.closed and not self.closing:   # a __del__ closed it, its reopen failed
            if not s.log.closed:
                raise Loss("the log reads open, the harness and the __del__ effects it booked left it closed")
            s.log.reopen()
            s.closed = False

    def announce(self, k):
        if self.states is not None:
            self.win[1] = len(self.states) - 1 + k

    def commit(self, s):
        if self.states is not None and s is self.s:
            self.states.append((s.L.n, s.L.h))

    def settle(self, s):
        if self.states is not None:
            while len(self.states) - 1 < self.win[1]:
                self.states.append(self.states[-1])
            self.win[0] = self.win[1] = len(self.states) - 1
        if self.every_op and self.states is None and s is self.s and self.depth is None:   # not at each depth of
            self.c["every_op"] += 1                                                          # the stack's end: its
            self.exact(s)                                                                    # caller() checks after

    def write(self, s, rows, call, extend=False, valid=True, ok=(), done=None, then=None):
        """Run one write and book what it stored: every row on return or TimelogBusyError; after an error, for extend()
        the prefix its note names, else nothing. A valid write may fail only by design: MemoryError under faults or
        rlimit, a Ctrl-C (read back), or what ok= names; an invalid one must raise and store nothing. then(error,
        rows stored) checks an error further."""
        done = done or [0]
        self.flushq(s)
        self.announce(max(1, -(-len(rows) // CHUNK)) if extend else 1)
        m, closes = len(rows), self.c["del_reopens"]   # a __del__ that closes the log during the call (F-298)
        try:
            self.armed(call)
            if not valid:
                raise Loss(f"an invalid write of {len(rows)} row(s) was accepted")
            if self.opened:   # its input raised and the call returned
                raise Loss(f"a write under failing allocations returned: its input's error is lost, "
                           f"{self.readback(s, rows, done[0])} of {len(rows)} rows stored")
        except TimelogBusyError:
            self.c["busy"] += 1
            self.c["busy_" + s.policy] += 1
        except Loss:
            raise
        except BaseException as e:
            m = self.stored(s, rows, e, extend, valid, ok, done[0], self.c["del_reopens"] != closes)
            if then is not None:
                then(e, m)
        for i in range(done[0], m, CHUNK if extend else max(1, m)):
            for ts, o in rows[i:min(m, i + (CHUNK if extend else m))]:
                s.L.add(ts, self.pid_of(o))
            self.commit(s)
        done[0] = max(done[0], m)
        self.c["rows"] += m
        self.flushq(s)
        self.settle(s)

    def stored(self, s, rows, e, extend, valid, ok, booked, closed=False):
        n, note = len(rows), note_of(e)
        if note is not None and not extend:   # only extend() has a note, and an error carries only its call's (dur-n-9)
            raise Loss(f"a write of {n} row(s) raised {type(e).__name__} with an extend() note: another call's")
        if self.opened:   # dur-q-3 (D6; docs, memory exhaustion): CPython may put a MemoryError or a
            # SystemError in the outcome's place, and a note may be missing, never another call's: the rows are read
            # back whatever comes, and a note is the call's own count
            if not isinstance(e, ok + (KeyboardInterrupt,)):
                raise Loss(f"a write of {n} row(s) raised {type(e).__name__}: {e}") from e
            m = self.readback(s, rows, booked)
            if (m != note if note is not None else m % CHUNK and m != n) if extend else m not in (0, n):
                raise Loss(f"a {type(e).__name__} under failing allocations left {m} of {n} rows stored, note {note}")
            self.c["nomem_memerrors"] += isinstance(e, MemoryError)
            self.c["nomem_shared"] += e is self.lastresort
            return m
        if self.depth is not None and isinstance(e, RecursionError):   # the stack's end, in place of the error it would
            self.c["edge_recursions"] += 1   # raise, with the call's note or none (docs): read back, extend() by chunks
            m = self.readback(s, rows, booked)
            if (m != note if note is not None else m % CHUNK and m != n) if extend else m not in (0, n):
                raise Loss(f"a RecursionError at the stack's end left {m} of {n} rows stored, note {note}")
            return m
        if isinstance(e, KeyboardInterrupt) or self.waitki and isinstance(e, (SystemExit, Signal)):
            self.c["ki"] += 1
            self.c["ki_timer"] += TIMER in e.args
            self.c["ki_frame"] += FRAMESIG in e.args
            m = self.readback(s, rows, booked)
            # 7.1.4: an extend() Ctrl-C carries the note of what it stored, or none when it stored nothing or came just
            # after the call (dur-d-4). One from a write's wait or busy flush comes after its insert (7.1.1): the write
            # is stored, an extend() at least to the chunk that waited (dur-a-1). A handler's own exception there is
            # one too (dur-j-13).
            if extend:   # frame_ki's comes after the input's error, which took the note: whole chunks (dur-q-8)
                bad = (m != note if note is not None else m not in (0, n) and FRAMESIG not in e.args) or (
                    self.waitki and not m)
            else:
                bad = m != n if self.waitki else m not in (0, n)
            if bad or (m % CHUNK and m != n):
                raise Loss(f"a {type(e).__name__}{' in a wait' * self.waitki} left {m} of {n} rows stored, note {note}")
            return m
        if isinstance(e, MemoryError) and isinstance(e.__context__, TimelogBusyError):
            return n   # CPython could not build a stored write's busy error's traceback (F-263): stored
        if extend and closed and type(e) is TimelogError and s is self.s:
            # F-298 (docs): a __del__ hostile() ran during the call closed the log after a commit. The error counts
            # the rows that went with the closed log; the close, booked after them, empties the ledger.
            got = re.search(r"the (\d+) record\(s\) this call stored went with the closed log", str(e))
            m = int(got.group(1)) if got else -1
            if note is not None or not booked <= m <= n or m % CHUNK and m != n:
                raise Loss(f"a write of {n} row(s) raised TimelogError after a __del__ closed its log: {e}") from e
            self.c["reopen_errors"] += 1
            return m
        allowed = ok + ((MemoryError,) if self.faulting else ()) + (
            () if valid else (ValueError, TypeError, OverflowError))
        if not isinstance(e, allowed):   # before its note: a note on the wrong error is the wrong outcome (F-270)
            raise Loss(f"a write of {n} row(s) raised {type(e).__name__}: {e}") from e
        if extend and note is not None:
            self.c["notes"] += 1
            return note
        if extend and isinstance(e, MemoryError):   # D6: the note itself can fail to allocate
            self.c["d6"] += 1
            m = self.readback(s, rows, booked)
            if m % CHUNK and m != n:
                raise Loss(f"extend() raised MemoryError with {m} of {n} rows stored: not whole chunks")
            return m
        if booked:
            raise Loss(f"extend() raised {type(e).__name__} without a note after committing {booked} rows")
        return 0

    def readback(self, s, rows, booked):
        """How many of a call's rows the log holds (the first `booked` are already in the ledger); a prefix."""
        if not rows:
            return 0
        a, b = min(t for t, _ in rows), max(t for t, _ in rows) + 1
        have = Counter(self.rows_of(s.log[a:b])) - Counter(s.L.state(a, b))
        m = booked
        while m < len(rows) and have[(rows[m][0], self.pid_of(rows[m][1]))] > 0:
            have[(rows[m][0], self.pid_of(rows[m][1]))] -= 1
            m += 1
        if +have:
            raise Loss(f"a call's rows are stored out of order or twice: {sorted(+have)[:3]}")
        return m

    def delete(self, s, t1, t2, call, valid=True, ok=(), then=None):
        """Run one delete and apply it when it returned or raised TimelogBusyError (MemoryError under faults or what
        ok= names: not applied; Ctrl-C, or RecursionError at the stack's end: read back, half applied is a loss).
        then(error, 0) checks an error further, as write()'s does: a delete stores no row (dur-q-12)."""
        self.flushq(s)
        self.announce(1)
        applied = True
        try:
            self.armed(call)
            if not valid:
                raise Loss(f"an invalid delete [{t1}, {t2}) was accepted")
            if self.opened:   # its bound or step raised
                raise Loss(f"delete [{t1}, {t2}) under failing allocations returned: its input's error is lost")
        except TimelogBusyError:
            self.c["busy"] += 1
        except Loss:
            raise
        except BaseException as e:
            if note_of(e) is not None:   # a delete has no note of its own: another call's (F-283, dur-l-7)
                raise Loss(f"delete [{t1}, {t2}) raised {type(e).__name__} with an extend() note") from e
            edge = self.depth is not None and isinstance(e, RecursionError)   # the stack's end, as a Ctrl-C (dur-n-2)
            win = self.opened   # under failing allocations whatever comes is read back too (dur-q-3)
            if win and not isinstance(e, ok + (KeyboardInterrupt,)):
                raise Loss(f"delete [{t1}, {t2}) raised {type(e).__name__}: {e}") from e
            if isinstance(e, KeyboardInterrupt) or edge or win:
                self.c["edge_recursions" if edge else "nomem_deletes" if win else "ki"] += 1
                self.c["ki_timer"] += TIMER in e.args
                # whole or not at all, each followed by what its drain queued, which ran after it (dur-n-1)
                got = self.rows_of(s.log[t1:t2])
                gone, kept = self.queued([], t1, t2), self.queued(s.L.state(t1, t2), t1, t2)
                if got not in (gone, kept):
                    raise Loss(f"a {type(e).__name__} half applied delete [{t1}, {t2}): {len(got)} rows read, "
                               f"{len(gone)} if applied, {len(kept)} if not")
                applied = got == gone
            elif (isinstance(e, MemoryError) and self.faulting) or isinstance(e, ok) or (
                    not valid and isinstance(e, (ValueError, TypeError, OverflowError))):
                applied = False
            else:
                raise Loss(f"delete [{t1}, {t2}) raised {type(e).__name__}: {e}") from e
            if then is not None:
                then(e, 0)
        if applied:
            s.L.delete(t1, t2)
            self.c["deletes"] += 1
            self.commit(s)
        self.flushq(s)
        self.settle(s)

    def queued(self, rows, t1, t2):
        """rows, sorted (ts, pid) of [t1, t2), after the hostile effects queued so far, in their order."""
        c = Counter(rows)
        for what, a, b in self.queue:
            if what == "add" and t1 <= a < t2:
                c[(a, b)] += 1
            elif what == "del":
                for k in [k for k in c if a <= k[0] < b]:
                    del c[k]
            elif what == "close":
                c.clear()
        return sorted(c.elements())

    def maint(self, s, call):
        """flush(), compact(), maint_step(): never a change of rows; MemoryError only under faults."""
        self.flushq(s)
        try:
            return self.armed(call)
        except MemoryError:
            if not self.faulting:
                raise
        finally:
            self.flushq(s)
        return True

    def armed(self, call, on=True):
        """Run the call under test with the hostile __del__ actions and, in a faults phase, the allocator seam armed
        for it alone: the harness's own reads and bookkeeping never meet an injected fault. on=False runs harness code
        that a call under test runs, an extend() input's effect, unarmed. The state around it comes back after, so a
        nested call leaves the outer one armed (dur-l-13)."""
        was = ACT[0], self.inflight
        self.arm(self.act if on else None, on)
        try:
            return call() if self.depth is None else self.at_depth(call)
        finally:   # no Ctrl-C of a timer's lands in the restore: it would leave the hostile action armed (dur-n-1)
            self.inflight = False
            if self.window is not None and not was[1]:   # p_nomem: what the counting call left of its FAR
                try:                                      # allocations (sweep()); then no failure outlives the call,
                    if self.window[0] == FAR:             # and nothing here allocates before that
                        self.spare = spare()
                finally:
                    self.mem[1]()
            self.arm(*was)

    def at_depth(self, call):
        """call() made in json.dumps's default hook self.depth lists deep, near the stack's end. What it raised comes
        again here, at normal depth, so write() and delete() judge it as any outcome (dur-n-2); a dict store keeps
        it, which runs no call that could raise there itself. A hook that never ran called nothing."""
        got = {}

        def hook(_):
            try:
                got["r"] = call()
            except BaseException as e:   # noqa: BLE001 - raised again below
                got["e"] = e
            return 0
        try:
            json.dumps(nest(self.depth, object()), default=hook)
        except RecursionError:
            if not got:
                raise
        if "e" in got:
            raise got["e"]
        return got["r"]

    def edge(self, each):
        """each() at each of the last 61 depths json reaches, its call made there (at_depth). 3.12 and 3.13 count C
        recursion: this thread. 3.14+ checks the stack itself: a 512 KiB thread, laid out alike every run. No module
        may be imported there: cut off, an import can leave CPython's lock held, and the process hangs at exit
        (F-289), so every module this path reaches is imported before, and a new one fails the program. So does
        every import statement the package's own code runs there, of a module loaded or not: an earlier program of
        the child may have loaded it, a user's process may not (dur-q-10). An import statement calls __import__ from
        a frame that runs IMPORT_NAME. CPython also calls it from C with the current frame's globals, as its display
        of a warning does: that is no statement of the package, and a module such a call loads fails by sys.modules
        (F-388)."""
        def sweep():
            lo, hi = 1, 2
            while fits(hi):
                lo, hi = hi, 2 * hi
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (mid, hi) if fits(mid) else (lo, mid)
            for d in range(lo - 60, lo + 1):
                self.depth = d
                each()
        mods, err, ran, real = set(sys.modules), [], [], builtins.__import__

        def spy(name, globals=None, *args, **kw):
            if str((globals or {}).get("__name__", "")).partition(".")[0] == "timelog":
                f = sys._getframe(1)   # the caller: a statement's frame runs IMPORT_NAME, CPython's C calls do not
                if f.f_code.co_code[f.f_lasti] == IMPORT_NAME:
                    ran.append(name)
            return real(name, globals, *args, **kw)
        builtins.__import__ = spy
        try:
            if sys.version_info < (3, 14):
                sweep()
            else:
                def target():
                    try:
                        sweep()
                    except BaseException as e:   # noqa: BLE001 - raised on the program's thread
                        err.append(e)
                t, size = threading.Thread(target=target), threading.stack_size(512 << 10)
                try:
                    t.start()
                finally:
                    threading.stack_size(size)
                t.join()
                if err:
                    raise err[0]
        finally:
            self.depth, builtins.__import__ = None, real
        self.c["stackends"] += 1
        expect(not ran and set(sys.modules) <= mods,
               f"a call at the stack's end imported {sorted({*ran} | set(sys.modules) - mods)}")

    def arm(self, act, on):
        ACT[0], self.inflight = act, on   # a timer's Ctrl-C lands only in the call
        if self.faulting:   # on: a fresh seed; off: the faults it fired, counted
            self.c["faults"] += Timelog._test_alloc_faults(self.seed * 7919 + self.c["arms"] if on else 0,
                                                          self.faulting if on else 0)
            self.c["arms"] += on

    # ---- the checks ---------------------------------------------------------------------------------------------
    def rows_of(self, rows):
        """A read's rows as sorted (ts, pid). The read yields them by timestamp, equal ones in any order (dur-j-12)."""
        rows = list(rows)
        i = next((i for i, (x, y) in enumerate(itertools.pairwise(rows)) if x[0] > y[0]), None)
        if i is not None:
            raise Loss(f"a read yields timestamp {rows[i + 1][0]} after {rows[i][0]}, its row {i + 2}")
        return sorted((ts, self.pid_of(o)) for ts, o in rows)

    def consume(self, it, k=None):
        """Rows of an iterator through list(), next(), or next_batch() of a drawn size."""
        r, out = self.rng.random(), []
        if r < .3:   # past 4096 a batch outgrows its preallocated rows (dur-l-3); True reads one row, 0 none
            n, zero = self.rng.choice((1, 7, 1000, 5000, sys.maxsize, True)), self.rng.random() < .3
            while k is None or len(out) < k:
                if zero and it.next_batch(0):
                    raise Loss("next_batch(0) returned rows")
                b = it.next_batch(n if k is None else min(n, k - len(out)))
                if not b:
                    break
                out += b
        elif k is None and r < .7:
            out = list(it)
        else:
            for row in it:
                out.append(row)
                if k is not None and len(out) >= k:
                    break
        return self.rows_of(out)

    def form(self, s, t1, t2):
        """An iterator over [t1, t2) in a drawn form; an end at TL_TS_MIN or TL_TS_MAX draws the open forms too."""
        log, f = s.log, self.rng.randrange(7)
        if f == 0 and t1 == TL_TS_MIN and t2 == TL_TS_MAX:
            return iter(log) if self.rng.random() < .5 else log.all()
        if f == 1 and t1 == TL_TS_MIN:
            return log[:t2] if t2 != TL_TS_MAX else log[:]
        if f == 2 and t2 == TL_TS_MAX:
            return log[t1:] if self.rng.random() < .5 else log.since(t1)
        if f == 3:
            return log.until(t2) if t1 == TL_TS_MIN else log.range(t1, t2)
        return log.range(t1, t2) if f == 4 else log[t1:t2]

    def read(self, s, t1, t2):
        """The rows of [t1, t2) through a drawn read form, sorted (ts, pid)."""
        it = self.form(s, t1, t2)
        try:
            return self.consume(it)
        finally:
            it.close()

    def ends(self, s, a, b):
        """[a, b) and its two open ends, [a, TL_TS_MAX) and [TL_TS_MIN, b): since(), until() and the open slices count,
        export and view them only with an end inside the data (dur-l-6)."""
        return self.rng.choice(((a, b), (a, TL_TS_MAX), (TL_TS_MIN, b)))

    def exact(self, s):
        if ACT[0] is not None:   # its reads drain: a hostile action armed here writes rows no ledger books (MC-M-1)
            raise RuntimeError("the harness checks a log with a hostile __del__ action armed")
        if s.log.closed != s.closed:   # dur-a-5: what the harness and the __del__ effects it booked left
            raise Loss(f"the log reads {('open', 'closed')[s.log.closed]}, the harness left it "
                       f"{('open', 'closed')[s.closed]}")
        if s.closed:
            return
        want, got = s.L.state(), self.read(s, TL_TS_MIN, TL_TS_MAX)
        if got != want:
            raise Loss("the log differs from its ledger: " + diff(got, want))
        n = len(s.log)
        if n != s.L.n or bool(s.log) != (n > 0):
            raise Loss(f"len(log) is {n}, the ledger holds {s.L.n}")

    def check(self, full=True, fold=False):
        if ACT[0] is not None:   # one a phase left armed: this cleared it, so exact()'s guard never saw it (dur-q-7)
            raise RuntimeError("the harness checks a log with a hostile __del__ action armed")
        if UNRAISABLE:
            raise Loss(f"a __del__ let out {UNRAISABLE[0]}")
        self.flushq(self.s)   # the effects of an armed read are booked by no write
        self.c["checks"] += 1
        self.check_freed()
        if full or fold:
            self.check_refs(fold)
        for s in self.stores:
            self.exact(s)
        if full:
            self.surfaces(self.s)

    def check_freed(self):
        """A payload freed while a row holds it, or while an open reader can yield it, is the loss feared most."""
        freed = FREED[:]
        del FREED[:len(freed)]
        for k in freed:
            n = sum(s.L.live[k] for s in self.stores if not s.closed)
            if n or any(k in h.pids for h in self.held):
                raise Loss(f"payload {k} was freed while {n} live row(s) or an open reader hold it")
        for s in self.stores:
            for k, n in s.L.live.items() if not s.closed else ():
                if n and type(self.pays.get(k)) is weakref.ref and self.pays[k]() is None:
                    raise Loss(f"payload {k} of {n} live row(s) is dead")

    def check_refs(self, fold=False):
        """G1: each held payload's refcount is its baseline plus the log's references (tp_traverse visits each once),
        and the log references each payload at least once per live row; after a fold, exactly once (but for the
        payloads whose drop node could not be allocated, E10)."""
        gc.collect()   # a caught exception's traceback can keep a payload in a cycle for a while
        table: Counter = Counter()
        for s in self.stores:   # a log a finalizer closed under an open reader still reports its payloads (V-MEM-6)
            table.update(map(id, gc.get_referents(s.log)))
        for k, base in self.base.items():
            got = _rc(self.pays, k) - base
            if got != table[id(self.pays[k])]:
                raise Loss(f"payload {k}: refcount {got} above its baseline, the log reports "
                           f"{table[id(self.pays[k])]} references")
        live: Counter = Counter()   # every open log's live rows per payload, summed once: a caller() phase holds
        for s in self.stores:       # dozens of logs, and each of their closes runs this check
            if not s.closed:
                live.update(s.L.live)
        excess = 0
        for k in list(self.pays):
            o = self.obj(k)
            if o is None or k in self.imm_pids:
                continue
            n, t = live[k], table[id(o)]
            if t < n:
                raise Loss(f"payload {k} has {n} live row(s), the log holds {t} references")
            excess += t - n
        if fold and not self.held and excess > sum(s.leaks for s in self.stores):   # a failed node: <= 1 each
            raise Loss(f"after a fold the log holds {excess} references to payloads of no live row, "
                       f"{sum(s.leaks for s in self.stores)} kept by failed drop nodes")
        self.c["fold_exact"] += fold

    def surfaces(self, s):
        """Every read surface, sampled, against the ledger."""
        log, L, r = s.log, s.L, self.rng
        if s.closed:
            return
        ks = L.keys()
        probes = {TL_TS_MIN, TL_TS_MAX - 1} | {min(max(self.pick(s), TL_TS_MIN), TL_TS_MAX - 1) for _ in range(3)}
        for ts in probes | ({self.hot} if self.hot is not None else set()):   # and the last burst (dur-j-8)
            want = sorted(L.rows.get(ts, ()))
            if sorted(map(self.pid_of, log[ts] if r.random() < .5 else log.at(ts))) != want:
                raise Loss(f"log[{ts}] differs from the ledger's {len(want)} rows {want[:5]}")
            if (ts in log) != bool(want) or [p for _, p in self.consume(log.point(ts))] != want or [
                    p for _, p in self.consume(log.equal(ts))] != want:
                raise Loss(f"`{ts} in log`, point({ts}) or equal({ts}) differs from the ledger's {len(want)} rows "
                           f"{want[:5]}")
            if len(log.point(ts)) != len(want) or len(log.equal(ts)) != len(want):   # dur-j-1
                raise Loss(f"len() of point({ts}) or equal({ts}) differs from the ledger's {len(want)} rows")
            d = log.to_dict(ts, ts + 1) if ts < TL_TS_MAX - 1 or r.random() < .5 else log.to_dict(ts, None)
            if list(d) != [ts] * bool(want) or (want and self.pid_of(d[ts]) not in want):
                raise Loss(f"to_dict over the point {ts} is {d}, the ledger holds {len(want)} rows {want[:5]}")
            del d
            i = bisect_right(ks, ts)
            if log.next_ts(ts) != (ks[i] if i < len(ks) else None):
                raise Loss(f"next_ts({ts}) is {log.next_ts(ts)}")
            j = bisect_left(ks, ts)
            if log.prev_ts(ts) != (ks[j - 1] if j else None):
                raise Loss(f"prev_ts({ts}) is {log.prev_ts(ts)}")
            self.c["point_wide"] += len(want) > 256   # read past TL_POINT_EAGER_MAX: the lookup streams (F-049)
        if (log.min_ts(), log.max_ts()) != ((ks[0], ks[-1]) if ks else (None, None)):
            raise Loss(f"min_ts, max_ts are {log.min_ts()}, {log.max_ts()}")
        a, b = sorted((self.pick(s), self.pick(s)))
        for t1, t2 in ((a, b), (a, TL_TS_MAX), (TL_TS_MIN, b)):   # ends inside the data, open ones too (dur-l-6)
            if len(self.form(s, t1, t2)) != L.count(t1, t2):
                raise Loss(f"len() of [{t1}, {t2}) differs from the ledger's {L.count(t1, t2)} rows")
        if a < b:   # reversed bounds read nothing, as a list's slice does, and export nothing
            with log[b:a] as it:
                if len(it) or self.consume(it) or log.to_dict(b, a):
                    raise Loss(f"log[{b}:{a}] or to_dict({b}, {a}), reversed, is not empty")
        t1, t2 = self.ends(s, a, b)
        want = L.state(t1, t2)
        if self.read(s, t1, t2) != want:
            raise Loss(f"[{t1}, {t2}) differs from the ledger's {len(want)} rows")
        if r.random() < .3:
            t1, t2 = r.choice(((None, None), (a, b), (a, TL_TS_MAX), (None, b), (a, None)))
            want = L.state(TL_TS_MIN if t1 is None else t1, TL_TS_MAX if t2 is None else t2)
            if self.exported(L, log.to_dict(t1, t2)) != [(t, True) for t in dict.fromkeys(t for t, _ in want)]:
                raise Loss(f"to_dict({t1}, {t2}) differs from the ledger")
            np = numpy()
            dt = r.choice((None, "float64", "float32"))   # the values' dtype, keyword-only
            if np is not None and self.numeric and (
                    self.numpy_rows(*log.to_numpy(t1, t2, dtype=dt), dt) != self.numpy_want(want, dt)):
                raise Loss(f"to_numpy({t1}, {t2}, dtype={dt}) differs from the ledger's {len(want)} rows")

    def exported(self, L, d):
        """to_dict's items in its order, by timestamp (dur-j-12), as (ts, its payload is one of the ledger's there)."""
        return [(t, self.pid_of(o) in L.rows.get(t, ())) for t, o in d.items()]

    def numpy_rows(self, ts, vals, dt=None):
        """to_numpy's timestamps in order, and its (ts, value) pairs sorted: equal timestamps have no order; its
        values' dtype."""
        return ts.tolist(), sorted(zip(ts.tolist(), map(nan0, vals.tolist()))), str(vals.dtype)

    def numpy_want(self, want, dt=None):
        cast = numpy().dtype(dt or "float64").type
        wv = [(t, float("nan") if self.obj(p) is None else float(cast(float(self.obj(p))))) for t, p in want]
        return [t for t, _ in wv], sorted((t, nan0(v)) for t, v in wv), dt or "float64"

    def fault_reads(self, s):
        """G3 under the seam (dur-j-2): each read surface armed on its own, so a fault can meet each where it counts or
        exports. It returns exact or raises MemoryError. No hostile drain writes between two of them."""
        log, L, r = s.log, s.L, self.rng
        a, b = self.ends(s, *sorted((self.pick(s), self.pick(s))))   # an end open now and then (dur-l-6)
        e1, e2 = None if a == TL_TS_MIN else a, None if b == TL_TS_MAX else b   # the exports' open ends
        t = self.hot if self.hot is not None and r.random() < .3 else self.pick(s)
        ks, want, at = L.keys(), L.state(a, b), sorted(L.rows.get(t, ()))
        i, j = bisect_right(ks, t), bisect_left(ks, t)
        reads = {"read": (lambda: self.read(s, a, b), want), "len": (lambda: len(self.form(s, a, b)), len(want)),
                 "len of point and equal": (lambda: (len(log.point(t)), len(log.equal(t))), (len(at),) * 2),
                 "to_dict": (lambda: self.exported(L, log.to_dict(e1, e2)),
                             [(x, True) for x in dict.fromkeys(x for x, _ in want)]),
                 "next_ts and prev_ts": (lambda: (log.next_ts(t), log.prev_ts(t)),
                                         (ks[i] if i < len(ks) else None, ks[j - 1] if j else None)),
                 "in": (lambda: t in log, bool(at)), "log[ts]": (lambda: sorted(map(self.pid_of, log[t])), at),
                 "min_ts and max_ts": (lambda: (log.min_ts(), log.max_ts()), (ks[0], ks[-1]) if ks else (None,) * 2),
                 "len and bool of the log": (lambda: (len(log), bool(log)), (L.n, L.n > 0))}   # dur-l-5
        if self.numeric and numpy() is not None:
            reads["to_numpy"] = (lambda: self.numpy_rows(*log.to_numpy(e1, e2)), self.numpy_want(want))
        if r.random() < .3:   # page spans show flushed rows (dur-l-5)
            log.flush()

            def views():   # every live row, and as extras only deleted rows a compaction has not reclaimed
                g, w = Counter(self.views_of(s, a, b)), Counter(want)
                return not (w - g or (g - w) - L.dead)
            reads["views"] = (views, True)
        act, self.act, pm = self.act, None, self.faulting
        try:
            for name, (read, w) in reads.items():
                self.faulting = r.choice((pm, 200))   # a read changes nothing: half of them meet 200 permille, where
                try:                                  # a count's or an open's own allocation fails too
                    got = self.armed(read)
                except MemoryError:
                    continue
                if got != w:
                    raise Loss(f"{name} of [{a}, {b}) or at {t} under faults differs from the ledger")
        finally:
            self.act, self.faulting = act, pm

    def spans(self, s, exact):
        """Page spans: after a flush every live row with its payload, extras only deleted rows not yet reclaimed;
        after a fold exactly the live rows."""
        r = self.rng
        a, b = (TL_TS_MIN, TL_TS_MAX) if r.random() < .6 else self.ends(s, *sorted((self.pick(s), self.pick(s))))
        if r.random() < .2:   # a point's view, one timestamp's rows (dur-j-1)
            a = self.hot if self.hot is not None and r.random() < .5 else self.pick(s)
            b = a + 1
        self.c["spans"] += 1
        self.compare_spans(self.views_of(s, a, b), s.L.state(a, b), None if exact else s.L.dead, f"spans [{a}, {b})")

    def views_of(self, s, a, b):
        """The rows of [a, b)'s page spans, sorted, through a drawn form: views(), page_spans(), the view() of an
        iterator over [a, b), of point(a) or equal(a) for a point; each span's own counts and bounds checked."""
        r, got, f = self.rng, [], self.rng.randrange(4)
        it = (s.log.views() if f == 0 and (a, b) == (TL_TS_MIN, TL_TS_MAX) else s.log.views(a, b) if f < 2 else
              s.log.page_spans(a, None if b == TL_TS_MAX else b) if f == 2 else
              ((s.log.point if r.random() < .5 else s.log.equal)(a) if b == a + 1 and r.random() < .5
               else self.form(s, a, b)).view())
        with it:
            for span in it:
                with span:
                    with span.timestamps if r.random() < .5 else memoryview(span) as mv:   # one export, two ways
                        ts = mv.tolist() if r.random() < .5 else span.copy_timestamps()
                    v = span.objects()
                    objs = [v[i] for i in range(len(v))] if r.random() < .5 else (v.copy(), list(v))[r.random() < .5]
                    got += self.span_rows(span, ts, objs)
        return sorted(got)

    def span_rows(self, span, ts, objs):
        """A span's rows. Its timestamps, objects and length agree, its timestamps are sorted and start_ts and end_ts
        name its first and last, before any compare: zip() would cut off a timestamp past its rows (dur-j-3)."""
        if not len(ts) == len(objs) == len(span) or any(x > y for x, y in itertools.pairwise(ts)) or ts and (
                span.start_ts, span.end_ts, span.last_ts) != (ts[0], ts[-1], ts[-1]):
            raise Loss(f"a span of {len(span)} rows shows {len(ts)} timestamps and {len(objs)} objects, its timestamps "
                       f"out of order, or its start_ts and end_ts not its first and last")
        return zip(ts, map(self.pid_of, objs))

    def compare_spans(self, got, want, dead, what):
        if dead is None:
            if got != want:
                raise Loss(f"{what} differ from the live rows: " + diff(got, want))
            return
        g, w = Counter(got), Counter(want)
        if w - g or (g - w) - dead:
            raise Loss(f"{what}: {sum((w - g).values())} live rows missing, extras that are no deleted row: "
                       f"{sorted((g - w) - dead)[:3]}")

    # ---- held readers -------------------------------------------------------------------------------------------
    def p_hold(self):
        s, r = self.s, self.rng
        if len(self.held) >= 3:
            return self.p_finish()
        # all the log, or [a, b) or one of its open ends with an end inside the data (dur-l-6)
        a, b = (TL_TS_MIN, TL_TS_MAX) if r.random() < .3 else self.ends(s, *sorted((self.pick(s), self.pick(s))))
        if r.random() < .25 and not self.faulting:   # page spans of the state right after a flush
            self.flushq(s)
            s.log.flush()
            it = (s.log.views() if (a, b) == (TL_TS_MIN, TL_TS_MAX) else s.log.views(a, b) if r.random() < .5 else
                  self.form(s, a, b).view())
            h = Held("span", it, s, a, b, s.L.state(a, b), Counter(s.L.dead))
        else:
            it = self.form(s, a, b)
            h = Held("iter", it, s, a, b, s.L.state(a, b))
            if r.random() < .5:
                h.got = self.consume(it, r.randrange(len(h.want) + 1))
        self.held.append(h)

    def p_finish(self, h=None):
        if not self.held:
            return self.p_hold()
        h = h or self.held.pop(self.rng.randrange(len(self.held)))
        if h in self.held:
            self.held.remove(h)
        if h.kind == "span":
            got = []
            with h.it:
                for span in h.it:
                    with span:
                        got += self.span_rows(span, span.copy_timestamps(), span.objects().copy())
            self.compare_spans(sorted(got), h.want, h.dead, "held spans")
        else:   # repr() counts as len() does, on first use, and reads no row
            rp = repr(h.it) if self.rng.random() < .5 else None
            left = len(h.it)
            shown = rp is None or rp.endswith(f" remaining={left}>") or rp == "<TimelogIter closed>" and not left
            if left != len(h.want) - len(h.got) or not shown:
                raise Loss(f"len() of a held iterator is {left}, {len(h.want) - len(h.got)} rows are left; repr {rp}")
            got = sorted(h.got + self.consume(h.it))
            h.it.close()
            if got != h.want:
                raise Loss("a held reader differs from its state at opening: " + diff(got, h.want))
        self.c["held_finished"] += 1

    def finish_all(self):
        while self.held:
            self.p_finish(self.held[-1])

    # ---- write phases -------------------------------------------------------------------------------------------
    def p_append(self, ooo=False):
        s, r = self.s, self.rng
        if r.random() < .03 and self.states is None:   # append(obj): the clock stamps it, read around the call
            o = self.pay("p")
            k, unit = o.k, 10 ** {"s": 9, "ms": 6, "us": 3, "ns": 0}[s.log.time_unit]
            self.flushq(s)
            lo, stored = (time.time_ns() - 10 ** 9) // unit, True   # a second of slack: CLOCK_REALTIME can step
            try:   # armed as append(ts, obj) is: faults, and a drain's hostile actions, meet it too
                self.armed(lambda: s.log.append(o))
            except TimelogBusyError:
                self.c["busy"] += 1
            except (MemoryError, ValueError) as e:   # the clock in the log's unit can lie below the min_ts floor
                if not (self.faulting if isinstance(e, MemoryError) else self.floor is not None):
                    raise
                stored = False
            hi = (time.time_ns() + 10 ** 9) // unit
            del o
            # read before the queued effects are booked: a close among them empties the log after the row
            got = [t for t, p in self.rows_of(s.log[TL_TS_MIN:]) if p == k]
            if len(got) != (stored and ("close", 0, 0) not in self.queue) or not all(lo <= t <= hi for t in got):
                raise Loss(f"append(obj) {'returned' if stored else 'raised'} and stored its payload at {got}, the "
                           f"clock read [{lo}, {hi}]")   # dur-d-9: returned means stored
            for t in got:
                s.L.add(t, k)
            self.flushq(s)
            self.c["append_obj"] += 1
            return self.settle(s)
        for ts in self.tss(self.size(), ooo):
            o, f = self.pay(), r.random()
            call = ((lambda: s.log.append(ts, o)) if f < .5 else (lambda: s.log.append(o, ts=ts)) if f < .7 else
                    (lambda: operator.setitem(s.log, ts, o)))
            self.write(s, [(ts, o)], call)

    def p_ooo(self):
        r = self.rng.random()
        if r < .5:
            return self.p_append(ooo=True)
        if r < .75:
            return self.p_extend(ooo=True)
        return self.p_bulk(ooo=True)

    def p_extend(self, ooo=False):
        s, r = self.s, self.rng
        rows = [(t, self.pay()) for t in self.tss(self.size(), ooo or r.random() < .2)]
        if r.random() < .3:
            rows.reverse()
        mo = r.choice((None, True, False))
        f = r.randrange(7)
        if f == 0:
            self.write(s, rows, lambda: s.log.extend(rows, mostly_ordered=mo), extend=True)
        elif f == 1:
            self.write(s, rows, lambda: s.log.extend(tuple(rows)), extend=True)
        elif f in (2, 3):
            np = numpy()
            ts = (np.array([t for t, _ in rows], dtype=np.int64) if np is not None and f == 3
                  else array("q", [t for t, _ in rows]) if f == 3 else [t for t, _ in rows])
            objs = [o for _, o in rows]
            objs = objs if r.random() < .5 else tuple(objs)
            k = r.randrange(4)   # either container unsized, an iterator or a generator: the zip path (dur-n-6)
            ts, objs = (unsized(ts, r) if k & 1 else ts), (unsized(objs, r) if k & 2 else objs)
            self.write(s, rows, lambda: s.log.extend(ts, objs), extend=True)
        elif f == 4:
            self.write(s, rows, lambda: s.log.extend(iter(rows)), extend=True)
        else:
            self.g6(s, rows)

    def g6(self, s, rows):
        """G6: an extend() generator that deletes, flushes or reads between its yields; the rows of a chunk land at its
        commit, after the effects of its yields, so the ledger books each chunk before each effect."""
        r, done = self.rng, [0]
        fx = set(r.sample(range(len(rows)), min(len(rows), r.randint(0, 3)))) if self.states is None else set()

        def effect(i):   # harness code inside the call, unarmed; its delete, flush or read armed as calls of its own
            for ts, o in rows[done[0]:i // CHUNK * CHUNK]:
                s.L.add(ts, self.pid_of(o))
            done[0] = max(done[0], i // CHUNK * CHUNK)
            self.c["g6_effects"] += 1
            e = r.randrange(3)
            if e == 0:
                a, b = sorted((self.pick(s), self.pick(s)))
                self.delete(s, a, b, lambda: s.log.delete(a, b))
            elif e == 1:
                self.maint(s, s.log.flush)
            else:   # what its drain's __del__ did comes before the chunks still to commit, a close too (dur-l-1)
                self.armed(lambda: len(s.log))
                self.flushq(s)

        def gen():
            for i, row in enumerate(rows):
                if i in fx:
                    self.armed(lambda: effect(i), on=False)
                yield row
        g = gen()
        try:
            self.write(s, rows, lambda: s.log.extend(g), extend=True, done=done)
        finally:
            g.close()

    def p_bulk(self, ooo=False):
        s, r = self.s, self.rng
        # under faults now and then past 4096 rows: their payloads registered before the insert's lock (F-211)
        rows = [(t, self.pay()) for t in self.tss(r.randint(4097, 6000) if self.faulting and r.random() < .1
                                                  else self.size(), ooo)]
        tl = [t for t, _ in rows]
        np, f = numpy(), r.randrange(5)
        ts = np.array(tl, dtype=np.int64) if f in (0, 3) and np is not None else (
            memoryview(array("q", tl)) if f in (1, 3) else array("q", tl))
        if f == 3:   # read-only, stored as any other (dur-l-4)
            ts = memoryview(ts).toreadonly()
        elif f == 4:   # every second item: refused, nothing stored, but one row, which is contiguous (dur-l-4)
            w = array("q", [x for t in tl for x in (t, 0)])
            ts = memoryview(w)[::2] if np is None or r.random() < .5 else np.frombuffer(w, dtype=np.int64)[::2]
        objs = [o for _, o in rows]
        objs = tuple(objs) if r.random() < .3 else objs
        if len(rows) > 4096 and self.faulting and r.random() < .5:   # its second registration chunk fails
            os.environ["TL_PY_TEST_NOTE_FAIL_CHUNK"] = "2"                # (F-211's seam): nothing may stay
        try:
            self.write(s, rows, lambda: s.log.bulk_append(ts, objs, mostly_ordered=r.choice((None, True, False))),
                       valid=f != 4 or len(rows) == 1, ok=(BufferError,) * (f == 4 and len(rows) > 1))
        finally:
            os.environ.pop("TL_PY_TEST_NOTE_FAIL_CHUNK", None)
        if len(rows) > 1 << 18:   # point reads inside that one run, before a flush cuts it into pages
            self.surfaces(s)

    def p_edge(self):
        """Rows at TL_TS_MIN and TL_TS_MAX - 1 through each write; TL_TS_MAX and a row below the floor refused."""
        s, r = self.s, self.rng
        lo = TL_TS_MIN if self.floor is None else self.floor
        for ts in (lo, TL_TS_MAX - 1):
            o = self.pay()
            f = r.randrange(3)
            call = ((lambda: s.log.append(ts, o)) if f == 0 else (lambda: s.log.extend([(ts, o)])) if f == 1 else
                    (lambda: s.log.bulk_append(array("q", [ts]), [o])))
            self.write(s, [(ts, o)], call, extend=f == 1)
        o = self.pay()
        bad = [TL_TS_MAX] + ([self.floor - 1] if self.floor is not None and self.floor > TL_TS_MIN else [])
        for ts in bad:
            f = r.randrange(3)
            call = ((lambda: s.log.append(ts, o)) if f == 0 else (lambda: s.log.extend([(ts, o)])) if f == 1 else
                    (lambda: s.log.bulk_append(array("q", [ts]), [o])))
            self.write(s, [(ts, o)], call, valid=False)
        a = self.pick(s)
        self.delete(s, TL_TS_MIN, a, lambda: s.log.delete(TL_TS_MIN, a) if r.random() < .5 else s.log.cutoff(a))

    def p_errors(self):
        """Refused inputs store nothing; an iterator's bad row keeps the chunks before it, as its note says."""
        s, r = self.s, self.rng
        f = r.randrange(10)
        if f >= 6:   # on logs of their own, which close (the G1 check) before this phase holds a payload
            return self.caller() if f < 9 else self.skip_warning()
        rows = [(t, self.pay()) for t in self.tss(r.randint(1, 3 * CHUNK))]
        i = r.randrange(len(rows))
        bad = r.choice((1.5, True, "x", None, 2 ** 63, TL_TS_MAX, "pair"))
        broken = rows[:i] + [bad if bad == "pair" else (bad, P(-1))] + rows[i:]
        if f == 0:   # sized: checked whole, nothing stored
            self.write(s, rows, lambda: s.log.extend(broken), extend=True, valid=False)
        elif f == 1:   # an iterator: the chunks before the bad row stay, the note says how many
            self.write(s, rows[:i], lambda: s.log.extend(iter(broken)), extend=True,
                       ok=(ValueError, TypeError, OverflowError))
        elif f == 2:   # a generator that raises an error only it holds: that very error comes, the note on it (F-270)
            made = []

            def fresh():   # no frame of the input keeps it: a local of gen would make it shared
                e = GenError("the input failed")
                made.append(id(e))   # an id holds no reference
                return e

            def gen():
                yield from rows[:i]
                raise fresh()
            self.write(s, rows[:i], lambda: s.log.extend(gen()), extend=True, ok=(GenError,),
                       then=lambda e, m: expect(id(e) == made[0], "the input's own error was copied"))
        elif f == 3 and bad not in ("pair",):   # deprecated insert_on_error=True skips a non-integer timestamp, and
            got = []                            # extend_skipped, the docs' signal of skipped rows, counts it

            def call():
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore")
                    k = s.log.stats()["operational"]["extend_skipped"]
                    s.log.extend(broken, insert_on_error=True)
                    got.append(s.log.stats()["operational"]["extend_skipped"] - k)
            self.write(s, rows, call, extend=True)
            expect(got in ([], [1]), f"extend() skipped 1 row and extend_skipped counted {got}")
        elif f == 4 and r.random() < .5:   # two containers whose len() lies: the chunks before the mismatch stay
            class Lying(list):
                def __len__(self):
                    return len(rows) + 1
            objs = Lying(o for _, o in rows)
            self.write(s, rows, lambda: s.log.extend([t for t, _ in rows] + [self.cur + 1], objs), extend=True,
                       ok=(ValueError,))
        elif f == 4:   # unsized ones of unequal length must raise, with the note of the chunks before (dur-n-6)
            ts, objs = [t for t, _ in rows], [o for _, o in rows]
            ts, objs = (ts + [self.cur + 1], objs) if r.random() < .5 else (ts, objs + [P(-1)])
            ts, objs = (unsized(ts, r), objs) if r.random() < .5 else (ts, unsized(objs, r))
            self.write(s, rows, lambda: s.log.extend(ts, objs), extend=True, valid=False)
        elif f in (3, 5):   # bad appends and deletes; buffers bulk_append refuses: a non-native byte order, 2-D,
            o, ts = self.pay(), self.cur   # misaligned (dur-n-4)
            np, raw = numpy(), array("q", [ts, ts])
            odd = bytearray(17)
            odd[1:] = raw.tobytes()
            for buf in (np.array(raw, dtype=">i8") if np is not None else (ctypes.c_int64.__ctype_be__ * 2)(*raw),
                        memoryview(raw * 2).cast("B").cast("q", [2, 2]), memoryview(odd)[1:].cast("q")):
                self.write(s, [(ts, o)] * 2, lambda: s.log.bulk_append(buf, [o, o]), valid=False)
            for call in (lambda: s.log.append(1.5, o), lambda: s.log.append(TL_TS_MAX, o),
                         lambda: s.log.append(ts, o, ts=ts), lambda: s.log.bulk_append(array("q", [ts, ts]), [o]),
                         lambda: s.log.bulk_append(array("i", [1]), [o]), lambda: s.log.bulk_append([ts], [o])):
                self.write(s, [(ts, o)], call, valid=False)
            self.delete(s, 5, 4, lambda: s.log.delete(5, 4), valid=False)
            self.delete(s, TL_TS_MAX, TL_TS_MAX, lambda: s.log.delete(TL_TS_MAX), valid=False)
        for form, call in (("append()", lambda u: u.append(1 << 48, None)),   # the unit warning as an error on a log
                           ("bulk_append()", lambda u: u.bulk_append(array("q", [1 << 48, 1 << 48]), [None] * 2))):
            u = Timelog(maintenance="disabled", busy_policy="silent")   # of its own: no draw, and it fires once per
            try:                                                        # open log: the program's may have spent it
                with warnings.catch_warnings():
                    warnings.simplefilter("error", UserWarning)
                    call(u)
            except UserWarning:
                expect(len(u) == 0, f"{form} raised the time-unit warning as an error with {len(u)} row(s) stored "
                                    "(dur-n-8)")
            finally:
                u.close()
        if self.s.opts.get("time_unit") is None and r.random() < .3:   # the unit warning raised under -W error, by
            o, f = self.pay(), r.randrange(3)   # each write (dur-n-8)
            rows = [(1 << 48, o), ((1 << 48) + 1, o)][:1 if f == 0 else 2]
            call = ((lambda: s.log.append(*rows[0])) if f == 0 else
                    (lambda: s.log.bulk_append(array("q", [t for t, _ in rows]), [o, o])) if f == 1 else
                    (lambda: s.log.extend(rows)))

            def warned():
                with warnings.catch_warnings():
                    warnings.simplefilter("error", UserWarning)
                    call()
            self.write(s, rows, warned, ok=(UserWarning,), extend=f == 2)

    def p_stackend(self):
        """The stack's end, once per errors program (dur-n-2): another call's outcome raised by code a write or a
        delete calls (caller_site), and an error with another extend()'s note raised by an extend() input, a sized
        input's __iter__, a bulk_append objects sequence, an append's timestamp, a delete's step and a delete's bound,
        each made at each of the last 61 depths json reaches. The docs' rule holds there: RecursionError may come in
        place of the error, with the call's own note or none, and the call is read back; an error no other code holds
        may come as a held one does; no other call's note reaches it."""
        r, plus = self.rng, [k for k in KINDS if k.endswith("+")]
        sites = (0, 1, 2, 3, 4, 7)   # the writes and the deletes; not the warning hooks, logs of their own (5, 6)
        self.caller(edge=((r.choice(FOREIGN), r.choice(sites)), *((r.choice(plus), k) for k in sites)))

    def skip_warning(self):
        """F-269, on a log of its own without time_unit: under insert_on_error=True the time-unit warning, an error
        here, stops the C stream at row j. extend() then closes its input, and the skip's warning, an error too, takes
        the stream's error: it must carry the stream's note."""
        r = self.rng
        u = Store(Timelog(maintenance="disabled", busy_policy="silent"), {})
        self.stores.append(u)
        bad, j = r.choice((1.5, True, "x", None, 2 ** 63, TL_TS_MAX)), r.randrange(3 * CHUNK)
        rows = [(1 << 50 if k == j else k, self.pay()) for k in range(j + 1)]

        def call():
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", DeprecationWarning)
                warnings.simplefilter("error", UserWarning)
                warnings.simplefilter("error", RuntimeWarning)
                u.log.extend(iter([(bad, P(-1))] + rows), insert_on_error=True)
        self.write(u, rows, call, extend=True, ok=(RuntimeWarning,))
        self.c["skip_warnings"] += 1
        rows = None
        self.check(full=False)
        self.stores.remove(u)
        self.close(u)

    def caller(self, edge=(), windows=()):
        """Code a write calls lets an error out (dur-d-6), each kind at each site of caller_site in turn, or at the
        stack's end each (kind, site) of edge (p_stackend). The error: another write's TimelogBusyError, alone or two
        or fifty exception groups deep (F-265, F-276, F-285), in a group subclass that hides its members or is also a
        TypeError (F-282), or beside a cancelled task (dur-h-6); a failing extend() of another log with its note, or
        its source's Ctrl-C (F-266), alone or in a task group as lens i's i07 draws it (F-281); a task wrapper that
        shows another extend()'s note, whose notes read fails (F-288); the input's own, with a note of the caller's
        that starts as extend()'s (F-266); one that cannot take a note, made in the raise or held (F-272), or made with
        another extend()'s note in its tuple (F-287); one other code holds: a failed Future's or one copy.copy cannot
        rebuild, with a note of its own (F-270-q4) or kept with another extend()'s, one whose copy has another type
        (F-270-q1), is a cached instance (F-273) or raises a Ctrl-C or an exit, made there or kept (F-274, F-275), or
        CPython's shared MemoryError (F-264, F-270), or a MemoryError with another extend()'s note, as a nested extend()
        out of memory lets out, held or made in the raise (dur-q-1); a plain group of ordinary errors, held or made;
        one whose __copy__ returns itself; one whose copy raises a stop that refuses the note; a group 101 deep, or
        one whose walk reads a million errors, at one site a call; a note UTF-8 cannot hold; a kept stop without its
        note (dur-q-8). The write stores nothing but the rows its own note names, another write's busy error or a
        group with another extend()'s note comes as TimelogError raised from it, and an error other code holds stays
        as it was. windows (p_nomem): one kind at one site, under each
        window of failing allocations that starts between its raise and the call's end."""
        none, bt = self.pid_of(None), [0]
        b = Store(Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, busy_policy="raise"), {})
        a = Store(Timelog(maintenance="disabled", busy_policy="silent"), {})
        self.stores += [b, a]
        side = [b, a]   # and a log per warning hook: closed at the end, when no frame holds a payload of this phase
        shared = self.lastresort = shared_memory_error()   # CPython's: no write may change it (unshared())
        try:
            unshared(shared)
        except Loss:   # what a failed program before this one left on it
            pass
        if windows:   # the sweep's writes go to a log of its own, each with the same few rows; no hostile __del__ acts
            kind0, site0, width, pinned, self.shape = windows
            self.target = Store(Timelog(maintenance="disabled", busy_policy="silent"), {})
            hostile, self.act = self.act, None
            self.stores.append(self.target)
            side.append(self.target)
        while not b.log.busy_events:   # its sealed queue full, no worker: each append is stored and raises busy
            bt[0] += 1
            self.write(b, [(bt[0], None)], lambda: b.log.append(bt[0], None))

        def busy():
            bt[0] += 1
            b.L.add(bt[0], none)
            b.log.append(bt[0], None)

        def group():   # the tasks that ran that write let out a group, its busy error two or fifty groups deep (F-276,
            try:       # F-285): a subclass that hides its members or is also a TypeError (F-282), or beside a
                busy()  # cancelled task. Each group and error is noted: a read of them then runs no code and makes no
            except TimelogBusyError as e:   # error, so at the stack's end only the walk's guard stops it (F-288)
                g, w = self.rng.randrange(4), e
                first = CancelledError() if g == 3 else GenError("a lookup")
                first.add_note("a lookup's note")
                for _ in range(self.rng.choice((1, 49))):
                    w = ExceptionGroup("writes", [w])
                    w.add_note("a level")
                top = (ExceptionGroup, Hidden, TypeGroup, BaseExceptionGroup)[g]("tasks failed", [first, w])
                top.add_note("a task's note")
                raise top from None

        def nested(grouped=False):   # another log's extend() stores a chunk of 1,500 rows, then its source fails
            rows = [(a.L.n + k, None) for k in range(1500)]

            def source():
                yield from rows
                e = stop("the archive's source failed")
                raise BaseExceptionGroup("lookups", [e]) if grouped else e   # its own tasks failed (i07 p3)
            try:
                a.log.extend(source())
            except BaseException as e:
                for t, _ in rows[:note_of(e) or 0]:
                    a.L.add(t, none)
                raise

        def groupnote():   # F-281, lens i's i07: the tasks that ran that extend() let out a group whose member, or a
            shape = self.rng.randrange(3)   # member group, carries that call's note, maybe with a later one
            try:
                nested(shape == 2)
            except BaseException as e:   # noqa: BLE001 - raised again, in a group
                if shape == 1:
                    e.add_note("while loading archive 7")   # the task's own note, after the archive's
                raise BaseExceptionGroup("tasks failed", [e]) from None

        def mine():
            e = GenError("the source went away")
            e.add_note(MINE)
            raise e

        def throw():
            raise held

        def made():   # only the input holds it: it takes a note in place, if it can (F-272)
            raise make("upstream down")

        def popped():   # the same, made before the call, as a queue's pop() gives it: no __init__ runs at the edge
            raise queue.pop()

        def proxied():   # its next notes read fails, as at the stack's end or under memory exhaustion (F-288)
            w.fail = fail and fail()
            raise held
        for kind, at in edge or ([(kind0, site0)] if windows else [   # a million-error walk: at one site (dur-q-8)
                (k, self.rng.choice((0, 1, 2, 3, 4, 7)) if k == "wide" else None) for k in KINDS]):
            held = fut = then = keep = w = knotes = None   # keep: a stop other code holds, which held's copy raises
            r, stop, notes = self.rng, self.rng.choice((GenError, KeyboardInterrupt)), []   # (F-275)
            if kind in ("busy", "group", "groupnote"):
                act, ok, cause = {"busy": (busy, (TimelogError,), TimelogBusyError),
                                  "group": (group, (TimelogError,), BaseExceptionGroup),
                                  "groupnote": (groupnote, (TimelogError,), BaseExceptionGroup)}[kind]
                then = lambda e, m: expect(type(e) is TimelogError and isinstance(e.__cause__, cause),
                                           f"another call's outcome came as {type(e).__name__} from {e.__cause__!r}")
                if edge:   # made here: a write of the busy or the archive log there could fail unbooked
                    try:
                        act()
                    except BaseException as x:   # noqa: BLE001 - what the tasks let out, raised at the stack's end
                        held, act = x, throw
                    notes = list(getattr(held, "__notes__", ()))
            elif kind == "proxy":   # F-288: a task wrapper that shows another extend()'s note, alone or in a group,
                inner = GenError("upstream down")   # each group and error noted; its notes read fails, as at the
                inner.add_note(NOTE.format(2048))   # stack's end or under memory exhaustion, or meets the stack's end
                w, shape, fail = Proxy(inner), r.randrange(3), None if edge else r.choice((None, RecursionError,
                                                                                            MemoryError))
                held = w if shape == 0 else ExceptionGroup("tasks", [w] if shape == 1 else [
                    GenError("a lookup"), ExceptionGroup("loads", [w])])
                for x in (held,) * bool(shape) + (held.exceptions if shape == 2 else ()):
                    x.add_note("a task's note")
                notes = list(getattr(held, "__notes__", ()))
                act, ok = proxied, (TimelogError,)
                then = lambda e, m: expect(type(e) is TimelogError and e.__cause__ is held,
                                           f"a wrapper of another extend()'s error came as {type(e).__name__} from "
                                           f"{e.__cause__!r}")
            elif kind == "nested":
                act, ok = nested, (GenError,)
            elif kind == "mine":
                act, ok = mine, (GenError,)
                then = lambda e, m: expect(MINE in getattr(e, "__notes__", ()), "the caller's own note is gone")
            elif kind == "memory+" and r.random() < .5:   # dur-q-1: made in the raise, as a nested extend() out of
                make, cls, queue = memory_plus, MemoryError, []   # memory lets out: a fresh one comes, raised from it,
                act, ok = popped if edge else made, (MemoryError,)   # with this call's note or none (F-264)
                then = lambda e, m: expect(type(e) is MemoryError and type(e.__cause__) is MemoryError,
                                           f"a MemoryError with another extend()'s note came as {type(e).__name__} "
                                           f"raised from {e.__cause__!r}")
            elif kind in ("deep", "wide"):   # too deep or too large to search: TimelogError raised from it (docs)
                make, cls, queue = deep_group if kind == "deep" else wide_group, ExceptionGroup, []
                act, ok = popped if edge else made, (TimelogError,)
                then = lambda e, m: expect(type(e) is TimelogError and type(e.__cause__) is ExceptionGroup,
                                           f"a group too deep or large to search came as {type(e).__name__} raised "
                                           f"from {e.__cause__!r}")
            elif kind == "groupok" and r.random() < .5:   # made in the raise, a TaskGroup's: never another call's,
                make, cls, queue = plain_group, ExceptionGroup, []   # so itself with the note, or where the facade's
                act, ok = popped if edge else made, (ExceptionGroup,)   # except clause holds it a copy raised from it
                then = lambda e, m: expect(   # (F-270; sites 5 and 6)
                    type(e) is ExceptionGroup and (e.__cause__ is None or type(e.__cause__) is ExceptionGroup),
                    f"a plain group came as {type(e).__name__} raised from {e.__cause__!r}")
            elif kind == "noteless" and r.random() < .5 or kind == "queued+":   # made in the raise: TimelogError takes
                make = r.choice(NOTELESS) if kind == "noteless" else (   # a note from it; F-287-raised: one whose
                    lambda msg: Tupled(msg, ("the caller's context", NOTE.format(2048))))   # tuple holds another's
                cls, queue = type(make("")), []
                act, ok = popped if edge else made, (cls, TimelogError)
                then = lambda e, m, plus=kind == "queued+" or unreadable(make("")): expect(
                    (type(e), type(e.__cause__)) == ((TimelogError, cls) if m or plus else (cls, type(None))),
                    f"the input's {cls.__name__}, which cannot take a note, came as {type(e).__name__} raised from "
                    f"{e.__cause__!r} after {m} rows")
            else:
                act = throw
                if kind.startswith("future"):   # every caller of result() raises the one stored exception
                    fut = cf.Future()
                    fut.set_exception(GenError("upstream down"))
                    held, act = fut.exception(), fut.result
                elif kind.startswith("fetch"):
                    held = Fetch("s3://bucket/x", 503)
                elif kind == "memory":
                    held = shared_memory_error()
                elif kind == "memory+":   # dur-q-1: one other code holds, with the note of the extend() that raised it
                    held = MemoryError("upstream down")
                elif kind == "other+":
                    held = CopyOther("upstream down")
                elif kind == "cached+":
                    held = r.choice((Cached, Reduced))("upstream down")
                elif kind == "noteless":
                    held = r.choice(NOTELESS)("upstream down")
                elif kind == "stop+":   # its copy raises a Ctrl-C or an exit made there (F-274)
                    held = CopyStops("upstream down", r.choice((KeyboardInterrupt, SystemExit)))
                elif kind == "groupok":   # dur-q-8: a TaskGroup's, which a copy of its type takes the note on
                    held = plain_group("upstream down")
                elif kind == "selfcopy+":
                    held = SelfCopy("upstream down")
                elif kind == "crx+":   # its copy raises a stop made there that refuses the note
                    held = CopyStops("upstream down", Refuses)
                elif kind == "surrogate+":
                    held = GenError("upstream down")
                    held.add_note(SURROGATE)
                else:   # its copy raises one other code keeps, with the note of the call it stopped (F-275) or without
                    keep = r.choice((KeyboardInterrupt(), SystemExit(3), Halt("shutting down", 3)))   # (dur-q-8)
                    if kind == "kept+":
                        keep.add_note(NOTE.format(2048))
                    held = CopyStops("upstream down", keep)
                if kind.endswith("+"):   # kept for a report, with the note of the extend() that raised it first,
                    for n in r.choice(PLUS):   # alone, after a note of its own or before a later one (dur-q-3)
                        held.add_note(n)
                elif kind in ("future", "fetch"):   # with a note of its own, a list its copy shares (F-270-q4)
                    held.add_note("while loading archive 7")
                notes = list(getattr(held, "__notes__", ()))
                # a copy of its type takes a note; TimelogError where copy.copy cannot rebuild it, its copy has another
                # type (F-270-q1) or is shared (F-273), or no note can go on it (F-272)
                want = type(held) if type(held) in (GenError, MemoryError, ExceptionGroup) else TimelogError
                ok, then = (type(held), want), lambda e, m: kept(held, notes, e, m, want)
                if kind == "surrogate+":   # what comes keeps the holder's own notes, then the call's (docs)
                    ok, then = ok, lambda e, m: (kept(held, notes, e, m, want), expect(
                        e is held or getattr(e, "__notes__", None) == [n for n in notes if not NOTE_RE.fullmatch(n)]
                        + [NOTE.format(m)] * bool(m), f"the holder's notes {notes} came as "
                                                      f"{getattr(e, '__notes__', None)}"))
                if kind == "stop+":   # in its place, chained to it; at the stack's end it can count as held: then a
                    ok, then = (held.stop,), lambda e, m: (same(held, notes), expect(   # copy raised from it (docs)
                        type(e) is held.stop and (e.__context__ is held or (
                            bool(edge) and type(e.__cause__) is held.stop and e.__cause__.__context__ is held)),
                        f"{type(e).__name__} came for the {held.stop.__name__} the copy raised"))
                elif kind == "crx+":   # it cannot take the note: TimelogError raised from it, the input's error its
                    ok, then = (TimelogError,), lambda e, m: (same(held, notes), expect(   # context (docs, F-274)
                        type(e) is TimelogError and type(e.__cause__) is Refuses and e.__cause__.__context__ is held,
                        f"a stop that refuses the note came as {type(e).__name__} raised from {e.__cause__!r}"))
                elif keep is not None:   # in its place, as any error other code holds
                    knotes = list(getattr(keep, "__notes__", ()))
                    kwant = TimelogError if type(keep) is Halt else type(keep)
                    ok, then = (type(keep), kwant), lambda e, m: (same(held, notes), kept(keep, knotes, e, m, kwant))
            popper = act is popped
            if edge:   # a RecursionError there is judged by stored() and delete(); an error that is not another call's
                ok, then = ok + (TimelogError,), edge_then(then, kind in FOREIGN)   # may come as TimelogError (docs)
            elif windows:   # a MemoryError or CPython's SystemError may come in the outcome's place (window_then)
                ok, then = ok + (TimelogError, MemoryError, SystemError), window_then(then, kind in FOREIGN)
            act = act if edge else self.counted("caller_" + kind, act)   # at the edge no frame comes between the
            # raise and the write: with counting frames there, no raise reached the depths where neither a copy nor
            # TimelogError can be built (F-287)

            if windows:   # the window opens when the input's error leaves act
                act = self.opening(act)

            def one(site):   # every kind at every site: a delete's error never carries a note (F-283, dur-l-7)
                if popper:   # made on the thread that raises it: 3.14t counts one another thread made as held
                    queue[:] = [make("upstream down")]
                was = [(x, xs, x.__cause__, x.__suppress_context__, x.__context__)
                       for x, xs in ((held, notes), (keep, knotes)) if x is not None]
                # p_nomem, half of its sweeps: 16 MemoryErrors live, so CPython's free list of them is empty and a
                # failed allocation raises its shared one (tl_py_made's branch for it, dur-r-1); and 2,100 tuples of
                # each length up to 3, past CPython's free lists of them, so tl_py_notes' copy of a short list of
                # notes allocates, and a window can fail it
                pins = [MemoryError() for _ in range(16)] + [tuple([i] * n) for n in (1, 2, 3) for i in range(2100)] \
                    if windows and pinned else None
                side.extend(self.caller_site(site, act if edge else self.counted(f"caller_site{site}", act), ok, then))
                del pins
                if w is not None:
                    w.fail = None
                ctx = held.__context__ if held is shared else None
                unshared(shared)
                if held is shared and not windows:   # the context a raise gave it stays for the check below; under a
                    held.__context__ = ctx           # window CPython raises it anew, in whatever is handled then
                # An error other code holds stays as it was: its notes, and its cause and context too (dur-q-4).
                # F-274-p2: no write sets a context on one. Python does where a raise runs in an except clause: the
                # copy's own raise of a stop in the facade's (1, 4, 6, 7), a warning hook's raise of the error in 6.
                for x, xs, cause, sup, ctx in was:
                    same(x, xs)
                    expect(x.__cause__ is cause and x.__suppress_context__ is sup,
                           f"an error other code holds changed: its __cause__ became {x.__cause__!r}, "
                           f"__suppress_context__ {x.__suppress_context__}")
                    expect(x.__context__ is ctx or site in ((1, 4, 6, 7) if x is keep else (6,)),
                           f"{'a stop' if x is keep else 'an error'} other code holds changed: its __context__ became "
                           f"{x.__context__!r}")
                # a raise left the frames of that write and their rows on them; object's setattr, as an error's own may
                # refuse or drop the write (F-272)
                for x in (held, keep):
                    if x is not None:
                        object.__setattr__(x, "__traceback__", None)
                        object.__setattr__(x, "__context__", None)
            if windows:
                self.sweep(lambda: one(at), width)
            for site in () if windows else range(8) if at is None else (at,):
                self.edge(lambda: one(site)) if edge else one(site)
        held = fut = act = then = keep = w = None
        if windows:
            self.target, self.shape, self.act = None, None, hostile
        self.check(full=False)
        for t in side:
            self.stores.remove(t)
            self.close(t)

    def p_nomem(self):
        """dur-q-3 (D6): one write or delete of caller(), a kind at a site, whose input's error leaves it while
        CPython's allocations fail (_testcapi.set_nomemory): one, two or three in a row, or all to the call's end,
        from each start between the raise and the call's end. The notes core, the facade's except clauses and CPython's
        own unwinding run there. Whatever comes, the rows are read back: a note is the call's own count or missing,
        an error other code holds and CPython's shared MemoryError stay as they were, and the process lives. The call:
        most often an extend() generator that stored a chunk, whose error takes its note; else a few rows and no note.
        Half of the sweeps run with CPython's free list of MemoryErrors empty (caller()). main() refuses the mode
        before 3.13 and without _testcapi."""
        try:
            from _testcapi import remove_mem_hooks, set_nomemory
        except ImportError:   # main() refuses the mode there
            return
        r, self.mem = self.rng, (set_nomemory, remove_mem_hooks)
        kind = r.choice([k for k in KINDS if k != "wide"])   # a walk of a million errors under each window: too slow
        site = r.choice((0, 0, 0, 1, 2, 3, 4, 7))   # not the warning hooks: logs of their own
        shape = (CHUNK + 2, CHUNK + 1) if site == 0 and r.random() < .7 else (r.randint(2, 6), 1)
        width = r.choice((1, 2, 3, 0))
        self.caller(windows=(kind, site, width, r.random() < .5, shape))

    def sweep(self, each, width):
        """each() under every window of width failing allocations, 0 for all to the call's end, that starts in the
        call: at each allocation it makes after the raise, which a first call counts (armed()), at most 512."""
        def under(k, w):
            self.window, self.spare = (k, k + w if w else 0), None
            try:
                each()
            except Loss as e:
                raise Loss(f"{e} [allocations {k + 1} to {k + w if w else 'the end'} after the raise fail]"
                           if k < FAR else str(e)) from e
            finally:
                self.window, self.opened = None, False
            self.c["nomem_windows"] += k < FAR
            if sys.exception() is not handled:   # CPython 3.13 leaves the thread's handled exception set where an
                self.c["nomem_handled"] += 1     # except clause past code unit 256 re-raises and an allocation fails,
                unhandle(handled)                # with no timelog code running: the next raise would take it as context
        handled = sys.exception()
        under(FAR, 0)   # the counting call: its window opens past it, and armed() reads what it left
        n = FAR - self.spare if self.spare is not None else 0
        self.c["nomem_capped"] += n > 512
        for k in range(min(n, 512) + 1):
            under(k, width)
        self.c["nomem_sweeps"] += 1
        self.c["nomem_open"] += not width

    def opening(self, act):
        """act, whose error opens the window as it leaves: the allocations after the first self.window[0] fail, up to
        the self.window[1]-th or, at 0, to the call's end, as _testcapi.set_nomemory counts them from here."""
        def run():
            try:
                act()
            except BaseException:
                self.opened = True
                self.mem[0](*self.window)
                raise
        return run

    def counted(self, key, f):
        """f, counted under key each time it runs: a reach counter of outcomes, not draws (dur-j-9)."""
        def run():
            self.c[key] += 1
            return f()
        return run

    def caller_site(self, site, act, ok, then):
        """One write of the main log whose code runs act() at row i: an extend() generator (0: the chunks before i
        are stored, its note says how many), a sized input's __iter__ (1: checked whole, nothing stored), a bulk_append
        objects sequence (2), a timestamp's __index__ (3), del log[a:b:step] with an int subclass step, whose __ne__
        it runs, or for a step of 2 its __repr__ (4, dur-h-7), or on a log of its own without time_unit, returned for
        the caller to close, the time-unit warning's hook inside the C stream (5) or, under insert_on_error=True, the
        hook of the warning of a skipped row at extend()'s close, after the unit warning, an error, stopped the stream
        at row i (6, F-269, F-271); or a facade delete whose bound runs it from its __class__, which isinstance()
        reads, or its __index__ (7, F-282)."""
        s, r = self.target or self.s, self.rng
        # an append's timestamp, a step or a bound: one row, as each depth of the stack's end makes its own
        k = 1 if site in (3, 4, 7) else self.shape[0] if self.shape else r.randint(1, 3 * CHUNK)
        rows = [(t, self.pay()) for t in self.tss(k)]
        i = min(self.shape[1], len(rows) - 1) if self.shape else r.randrange(len(rows))
        if site == 0:
            def gen():
                yield from rows[:i]
                act()
                yield from rows[i:]
            g = gen()
            self.write(s, rows, lambda: s.log.extend(g), extend=True, ok=ok, then=then)
            g.close()
        elif site == 1:
            class Sized:
                def __len__(self):
                    return len(rows)

                def __iter__(self):
                    yield from rows[:i]
                    act()
            self.write(s, rows, lambda: s.log.extend(Sized()), extend=True, ok=ok, then=then)
        elif site == 2:
            class Objects:
                def __len__(self):
                    return len(rows)

                def __getitem__(self, k):
                    if k >= len(rows):
                        raise IndexError(k)
                    if k == i:
                        act()
                    return rows[k][1]
            tl = array("q", [t for t, _ in rows])
            self.write(s, rows, lambda: s.log.bulk_append(tl, Objects()), ok=ok, then=then)
        elif site == 3:
            class Ts:
                def __index__(self):
                    act()
                    return rows[0][0]
            self.write(s, rows[:1], lambda: s.log.append(Ts(), rows[0][1]), ok=ok, then=then)
        elif site == 4:
            class Step(int):
                def __ne__(self, other):
                    if int(self) == 1:
                        act()
                    return int(self) != other

                def __repr__(self):   # a bad step's, in the delete's ValueError
                    act()
                    return int.__repr__(self)
            x, y = sorted((self.pick(s), self.pick(s)))
            step = Step(r.choice((1, 2)))
            self.delete(s, x, y, lambda: operator.delitem(s.log, slice(x, y, step)), ok=ok, then=then)
        elif site == 7:
            how = r.randrange(2)

            class Bound:
                def __init__(self, v):
                    self.v = v

                def __index__(self):
                    if how:
                        act()
                    return self.v

                @property
                def __class__(self):
                    if not how:
                        act()
                    return Bound
            x, y = sorted((self.pick(s), self.pick(s)))
            a, b = (Bound(x), y) if r.random() < .5 else (x, Bound(y))   # at every position of every form (dur-n-3)
            t1, t2, call = [(x, y, lambda: s.log.delete(a, b)), (x, y, lambda: s.log.delete_range(a, b)),
                            (x, y, lambda: operator.delitem(s.log, slice(a, b))),
                            (x, x + 1, lambda: s.log.delete(Bound(x))),
                            (x, x + 1, lambda: operator.delitem(s.log, Bound(x))),
                            (TL_TS_MIN, y, lambda: s.log.cutoff(Bound(y))),
                            (TL_TS_MIN, y, lambda: s.log.delete_before(Bound(y))),
                            (x, TL_TS_MAX, lambda: operator.delitem(s.log, slice(Bound(x), None))),
                            (TL_TS_MIN, y, lambda: operator.delitem(s.log, slice(None, Bound(y))))][r.randrange(9)]
            self.delete(s, t1, t2, call, ok=ok, then=then)
        else:
            u = Store(Timelog(maintenance="disabled", busy_policy="silent"), {})   # its time-unit warning: once
            self.stores.append(u)
            urows = [(1 << 50 if k == i else k, o) for k, (_, o) in enumerate(rows)]
            shown = warnings.showwarning   # catch_warnings does not restore it on 3.14t

            def call():
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", DeprecationWarning)   # insert_on_error's own
                    warnings.simplefilter("always" if site == 5 else "error", UserWarning)
                    warnings.simplefilter("always", RuntimeWarning)       # the skip's, which extend()'s close warns
                    warnings.showwarning = lambda *x, **k: act()
                    try:
                        if site == 5:
                            u.log.extend(urows)
                        else:
                            u.log.extend(iter([(None, P(-1))] + urows), insert_on_error=True)
                    finally:
                        warnings.showwarning = shown
            self.write(u, urows, call, extend=True, ok=ok, then=then)
            return [u]
        return []

    # ---- deletes ------------------------------------------------------------------------------------------------
    def p_delete(self):
        s, r = self.s, self.rng
        for _ in range(r.randint(1, 4)):
            f = r.randrange(12)
            a, b = sorted((self.pick(s), self.pick(s)))
            if f < 3:
                c = (lambda: s.log.delete(a)) if f == 0 else (lambda: s.log.delete(a, None)) if f == 1 else (
                    lambda: operator.delitem(s.log, a))
                self.delete(s, a, a + 1, c)
            elif f < 7:
                c = (lambda: s.log.delete(a, b)) if f == 3 else (lambda: s.log.delete_range(a, b)) if f == 4 else (
                    lambda: operator.delitem(s.log, slice(a, b)))
                self.delete(s, a, b, c)
                if f == 6 and b >= self.lo:   # a touching delete after a rewrite between them (unequal seqs)
                    c2 = min(b + r.randint(1, 50), TL_TS_MAX)
                    o = self.pay()
                    self.write(s, [(b, o)], lambda: s.log.append(b, o))
                    self.delete(s, b, c2, lambda: s.log.delete(b, c2))
            elif f == 7:
                self.delete(s, a, TL_TS_MAX, lambda: operator.delitem(s.log, slice(a, None)))
            elif f == 8:
                self.delete(s, TL_TS_MIN, b, lambda: operator.delitem(s.log, slice(None, b)))
            elif f == 9:
                self.delete(s, TL_TS_MIN, b, lambda: s.log.cutoff(b) if r.random() < .5 else s.log.delete_before(b))
            elif f == 10 and r.random() < .1:
                self.delete(s, TL_TS_MIN, TL_TS_MAX, lambda: operator.delitem(s.log, slice(None)))
            else:
                self.delete(s, a, a, lambda: s.log.delete(a, a))   # empty: a no-op

    def p_upsert(self):
        """del log[ts] then log[ts] = obj: a new payload, the same one, or one many rows hold."""
        s, r = self.s, self.rng
        for _ in range(r.randint(1, 30)):
            ts = max(self.pick(s), self.lo) if r.random() < .8 else self.tss(1)[0]
            self.delete(s, ts, ts + 1, lambda: operator.delitem(s.log, ts))
            o = self.shared(s) if r.random() < .3 else self.pay()
            for _ in range(2 if r.random() < .2 else 1):
                self.write(s, [(ts, o)], lambda: operator.setitem(s.log, ts, o))
            del o

    def p_cutoff(self):
        """A retention tick: cut what is older than a window, flush, then rows arrive late into the cut range."""
        s, r = self.s, self.rng
        cut = max(TL_TS_MIN, self.cur - r.randint(0, 2000))
        self.delete(s, TL_TS_MIN, cut, lambda: s.log.cutoff(cut))
        if r.random() < .5:
            self.maint(s, s.log.flush)
        self.p_append(ooo=True)

    # ---- maintenance and lifecycle ------------------------------------------------------------------------------
    def p_flush(self):
        if self.rng.random() < .3:
            self.p_spans()
        else:
            self.maint(self.s, self.s.log.flush)

    def p_spans(self):
        if not self.faulting:
            self.flushq(self.s)
            self.s.log.flush()   # no hostile write may land after it: the spans must show every live row
            self.spans(self.s, exact=False)

    def p_reads(self):
        self.surfaces(self.s)

    def p_compact(self):
        s = self.s
        self.maint(s, s.log.compact)
        if s.mode == "disabled":
            for _ in range(self.rng.choice((1, 3, 10000))):
                if not self.maint(s, s.log.maint_step):
                    break

    def p_stopstart(self):
        """Stop the worker, write until runs are sealed, start it, maybe stop it again while it flushes them: a stop
        waits for the step in flight and leaves the other sealed runs in place."""
        s, r = self.s, self.rng
        if r.random() < .3:
            self.worker_race()
        if r.random() < .3:
            self.capture_race()
        if r.random() < .3:
            self.pop_race()
        if r.random() < .3:
            self.flush_race()
        if s.mode != "background":
            return self.p_compact()
        self.c["stopstart"] += 1
        for _ in range(r.randint(1, 4)):
            if not s.stopped:
                s.log.stop_maintenance()
                s.stopped = True
            for _ in range(r.randint(1, 3)):
                self.p_extend() if r.random() < .5 else self.p_append()
            s.log.start_maintenance()
            s.stopped = False
            time.sleep(r.choice((0, 0.00005, 0.0002, 0.001)))
            if r.random() < .5:
                s.log.stop_maintenance()
                s.stopped = True
        if s.stopped and r.random() < .7:
            s.log.start_maintenance()
            s.stopped = False

    def worker_race(self):
        """The same race on a log of its own, sized for it: four sealed runs of 64 records, then a start and a stop
        after a pause, 20 to 60 times."""
        r = self.rng
        t = Store(Timelog(sealed_max_runs=4, memtable_max_bytes=1024, busy_policy="silent", sealed_wait_ms=0), {})
        self.stores.append(t)
        self.c["worker_races"] += 1
        for _ in range(r.randint(20, 60)):
            t.log.stop_maintenance()
            for _ in range(r.randint(2, 6)):
                rows = [(ts, None) for ts in self.tss(r.randint(64, 128))]
                self.write(t, rows, lambda: t.log.extend(rows), extend=True)
            t.log.start_maintenance()
            time.sleep(r.choice((0, 0.00005, 0.0002, 0.001)))
            t.log.stop_maintenance()
            t.log.start_maintenance()
        self.check(full=False)
        self.stores.remove(t)
        self.close(t)

    def capture_race(self):
        """M09b's race on a log of its own: the worker's capture for a compaction sorts a fresh unsorted out-of-order
        head off the writer lock, and a delete lands there; no later read may use that capture, which lacks the
        delete. A Python read holds core_lock through its whole capture and a delete waits for it, so only the
        worker's capture can be overtaken. 3 to 10 times."""
        r = self.rng
        t = Store(Timelog(busy_policy="silent", memtable_max_bytes=64 << 20, ooo_budget_bytes=8 << 20), {})
        self.stores.append(t)
        self.c["capture_races"] += 1
        base = 0
        for _ in range(r.randint(3, 10)):
            t.log.flush()   # an empty head, which takes up to 16,384 rows
            n = r.randint(1000, 16000)
            self.write(t, [(base + n, None)], lambda: t.log.append(base + n, None))
            rows = [(base + n - 1 - i, None) for i in range(n)]   # descending: the head stays unsorted
            self.write(t, rows, lambda: t.log.extend(rows), extend=True)
            t.log.compact()   # the worker wakes, captures and sorts its copy of the head
            time.sleep(r.choice((0, 0, 0.0001, 0.0005, 0.002)))
            self.delete(t, base, base + n, lambda: t.log.delete(base, base + n))
            self.exact(t)   # each read a capture of its own, or the cached one
            self.exact(t)
            base += n + 1
        self.check(full=False)
        self.stores.remove(t)
        self.close(t)

    def pop_race(self):
        """M09a's race on a log of its own: the worker flushes a sealed memrun while reads, each after a write, capture
        an unsorted out-of-order head and sort it off the writer lock; no later read may use a capture that the
        flush's pop overtook, which still holds the memrun. Half the trials hit it on a mutant. 2 to 6 times."""
        r = self.rng
        t = Store(Timelog(busy_policy="silent", memtable_max_bytes=1 << 20, ooo_budget_bytes=8 << 20), {})
        self.stores.append(t)
        self.c["pop_races"] += 1
        ts = 0
        for _ in range(r.randint(2, 6)):
            t.log.stop_maintenance()
            while not t.log.stats()["memtable"]["sealed_runs"]:   # a sealed memrun of in-order rows
                rows = [(ts + i, None) for i in range(4096)]
                self.write(t, rows, lambda: t.log.extend(rows), extend=True)
                ts += 4096
            n = r.randint(4000, 16000)
            self.write(t, [(ts + n, None)], lambda: t.log.append(ts + n, None))
            rows = [(ts + n - 1 - i, None) for i in range(n)]   # descending: the head stays unsorted
            self.write(t, rows, lambda: t.log.extend(rows), extend=True)
            ts += n + 1
            t.log.start_maintenance()
            for _ in range(10_000):
                self.write(t, [(ts, None)], lambda: t.log.append(ts, None))   # the next read captures afresh
                ts += 1
                if len(t.log) != t.L.n or len(t.log) != t.L.n:
                    raise Loss(f"a read beside the worker's flush counts {len(t.log)} rows, the ledger {t.L.n}")
                if not t.log.stats()["memtable"]["sealed_runs"]:
                    break
        self.check(full=False)
        self.stores.remove(t)
        self.close(t)

    def flush_race(self):
        """PL-38's and PL-39's race on a log of its own: reader threads count while the worker flushes 256 or 1024 small
        sealed memruns and nothing is written, so every count is the ledger's; a flush whose swap and pop take two
        writer-lock holds shows a memrun twice or not at all to a read between them. 2 to 5 times."""
        r = self.rng
        runs = r.choice((256, 1024))
        t = Store(Timelog(busy_policy="silent", memtable_max_bytes=256, sealed_max_runs=runs), {})
        self.stores.append(t)
        self.c["flush_races"] += 1
        ts = 0
        for _ in range(r.randint(2, 5)):
            t.log.stop_maintenance()
            while t.log.stats()["memtable"]["sealed_runs"] < runs:
                rows = [(ts + i, None) for i in range(4)]
                self.write(t, rows, lambda: t.log.extend(rows), extend=True)
                ts += 4
            stop, bad = threading.Event(), []

            def reader():
                try:
                    while not stop.is_set() and not bad:
                        n = len(t.log)
                        if n != t.L.n:
                            bad.append(f"counts {n} rows, the ledger {t.L.n}")
                except BaseException as e:   # noqa: BLE001 - reported by the main thread
                    bad.append(f"raised {type(e).__name__}: {e}")
            rs = [threading.Thread(target=reader) for _ in range(r.randint(1, 3))]
            for x in rs:
                x.start()
            t.log.start_maintenance()
            try:
                for _ in range(1_000_000):
                    if not t.log.stats()["memtable"]["sealed_runs"] or bad:
                        break
                else:
                    raise Loss(f"the worker did not flush {runs} sealed memruns")
            finally:
                stop.set()
                for x in rs:
                    x.join()
            if bad:
                raise Loss(f"a read beside the worker's flushes {bad[0]}")
        self.check(full=False)
        self.stores.remove(t)
        self.close(t)

    def p_share(self):
        """F-103's shared pages on a log of its own, as its C tests build them: an L1 segment of full pages (256 bytes,
        16 rows each), then rows past it in its window that a delete removes before the compaction (the window gets
        no row: the segment stays), or a delete of exactly its first or its last row (DC-P1: the page that holds it
        must not be kept) and rows past it."""
        r = self.rng
        t = Store(Timelog(maintenance="disabled", window_size=1000, target_page_bytes=256, busy_policy="silent"), {})
        self.stores.append(t)
        self.c["shares"] += 1

        def compact():
            t.log.flush()
            t.log.compact()
            while t.log.maint_step():
                pass
        rows = [(100 + i, self.pay(r.choice(("p", "hp")))) for i in range(16 * r.randint(1, 4))]
        late = [(200 + i, self.pay(r.choice(("p", "hp")))) for i in range(r.randint(1, 10))]
        self.write(t, rows, lambda: t.log.extend(rows), extend=True)
        compact()
        f = r.randrange(3)
        if f == 0:
            self.write(t, late, lambda: t.log.extend(late), extend=True)
            t.log.flush()
            self.delete(t, 200, 300, lambda: t.log.delete(200, 300))
        else:
            x = 100 if f == 1 else rows[-1][0]
            self.delete(t, x, x + 1, lambda: t.log.delete(x))
            self.write(t, late, lambda: t.log.extend(late), extend=True)
        rows = late = []   # the log holds the only references to the unheld payloads
        compact()
        self.check(full=False)
        self.stores.remove(t)
        self.close(t)

    def p_gc(self):
        gc.collect()
        self.c["collections"] += 1

    def close(self, s):
        """close(), then the G1 check: every held payload back at its baseline plus what the open logs hold. A hostile
        __del__ its teardown runs may reopen the log and write (dur-d-7): then it must be open with those rows, and
        closes again."""
        for h in [h for h in self.held if h.s is s]:
            self.p_finish(h)
        self.flushq(s)
        if s is self.s:
            self.queue.append(("close", 0, 0))   # booked before the effects of its teardown
        ACT[0], self.closing = self.act, True
        try:
            s.log.close()
        finally:
            ACT[0] = None
        s.closed = True
        try:
            self.flushq(s)
        finally:
            self.closing = False
        if not s.closed:
            self.exact(s)
            s.log.close()
            s.closed = True
        self.after_close(s)

    def after_close(self, s):
        gc.collect()
        self.check_freed()
        self.check_refs()
        kept = {id(o): o for t in self.stores if not t.closed for o in gc.get_referents(t.log)}
        todo = list(kept.values())
        while todo:   # a hostile payload's peer lives as long as the payload
            p = getattr(todo.pop(), "peer", None)
            if p is not None and id(p) not in kept:
                kept[id(p)] = p
                todo.append(p)
        for k, o in list(self.pays.items()):
            if type(o) is weakref.ref:
                if o() is not None and id(o()) not in kept and not any(k in h.pids for h in self.held):
                    raise Loss(f"payload {k} outlived the close of the last log that held it (a leak)")
                if o() is None:
                    del self.pays[k]

    def refused(self, s):
        """A closed log refuses with TimelogError a write of each kind, a delete and a read, and keeps no reference to
        the payload it was given (check_refs): rows a write took there would be lost (dur-n-11)."""
        o, ts = self.pay(), self.cur
        for call in (lambda: s.log.append(ts, o), lambda: s.log.append(o, ts=ts),
                     lambda: operator.setitem(s.log, ts, o), lambda: s.log.extend([(ts, o)]),
                     lambda: s.log.extend(iter([(ts, o)])),
                     lambda: s.log.extend([ts], [o]), lambda: s.log.bulk_append(array("q", [ts]), [o]),
                     lambda: s.log.delete(ts), lambda: list(s.log[TL_TS_MIN:]),
                     *[lambda: s.log.append(o)] * (self.floor is None)):   # the clock can read below a floor, which
            try:                                                           # a write checks before the closed state
                call()
            except TimelogError:
                continue
            raise Loss("a call on a closed log returned: what it took is gone")
        del o
        self.check_refs()

    def p_reopen(self):
        s, r = self.s, self.rng
        for h in [h for h in self.held if h.s is s]:
            self.p_finish(h)
        try:   # an open log refuses both and stays as it is: no caller can wipe it by mistake (dur-n-5)
            r.choice((s.log.reopen, s.log.configure))()
        except TimelogError:
            self.exact(s)
        else:
            raise Loss("reopen() or configure() of an open log returned")
        self.close(s)
        self.refused(s)
        self.c["reopens"] += 1
        changes = {k: v for k, v in self.options().items() if r.random() < .3}
        changes.pop("min_ts", None)
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            (s.log.reopen if r.random() < .5 else s.log.configure)(**changes)
        self.stores[0] = t = Store(s.log, {**s.opts, **changes})
        self.floor = s.log.min_ts_floor
        self.say(f"reopen({changes}) -> {t.mode}, {t.policy}")

    def p_with(self):
        s = self.s
        self.finish_all()
        with s.log:
            self.p_append()
        s.closed = True
        self.after_close(s)
        self.refused(s)
        self.c["reopens"] += 1
        s.log.reopen()
        self.stores[0] = Store(s.log, s.opts)

    def p_finalize(self):
        """A with-block that raises while a reader is open closes the log as its finalizer does: the reader still reads
        its snapshot, the payloads live until a second close()."""
        s = self.s
        self.finish_all()
        a, b = sorted((self.pick(s), self.pick(s)))
        h = Held("iter", s.log[a:b], s, a, b, s.L.state(a, b))
        self.held.append(h)
        try:
            with s.log:
                raise GenError("the body failed")
        except GenError:
            pass
        if not s.log.closed:
            raise Loss("a with-block that raised under an open reader left the log open")
        s.closed = True
        self.c["finalizer_closes"] += 1
        gc.collect()
        self.check_freed()
        self.check_refs()
        self.p_finish(h)
        s.log.close()
        self.after_close(s)
        s.log.reopen()
        self.stores[0] = Store(s.log, s.opts)

    def p_second(self):
        """G5: a second log stores payloads of the first; deletes in one while the other reads, then it closes."""
        s, r = self.s, self.rng
        t = Store(Timelog(maintenance="disabled", busy_policy=r.choice(("raise", "silent", "flush"))), {})
        self.stores.append(t)
        self.c["second_logs"] += 1
        for _ in range(r.randint(2, 8)):
            f = r.randrange(4)
            if f == 0:
                rows = [(ts, self.shared(s) if r.random() < .5 else self.pay()) for ts in self.tss(r.randint(1, 300))]
                self.write(t, rows, lambda: t.log.extend(rows), extend=True)
                del rows
            elif f == 1:
                a, b = sorted((self.pick(s), self.pick(s)))
                self.delete(s, a, b, lambda: s.log.delete(a, b))
                self.maint(s, s.log.flush)
            elif f == 2:
                a, b = sorted((self.pick(t), self.pick(t)))
                self.delete(t, a, b, lambda: t.log.delete(a, b))
                self.maint(t, t.log.flush)
                self.maint(t, t.log.compact)
                while self.maint(t, t.log.maint_step):
                    pass
            else:
                self.check(full=False)
        self.check()
        self.stores.remove(t)
        self.close(t)

    # ---- adversity ----------------------------------------------------------------------------------------------
    def hostile(self, k):
        """What a payload's __del__ does while a call or close() drains it: write, delete or read in the band HB,
        flush, collect, open a reader, raise, stop and start the worker, close and reopen the log (dur-d-7). Effects are
        queued in the engine's order: a drain runs after the engine work of its call, a close's teardown after the
        close, and one nests only in another log's drain (the guard is per log); a collection's __del__ is idle (GC)."""
        s, r = self.s, random.Random(self.seed * 1_000_003 + k)
        self.c["reentrant_del"] += 1
        a, was, self.inflight = 10 if r.random() < 1 / 32 else r.randrange(10), self.inflight, False   # a timer's
        at = len(self.queue)   # Ctrl-C waits for the call. A drain this effect runs in another log runs its effects
        try:                   # after it: they queue behind
            if a in (0, 1, 8):
                rows = [(HB + r.randrange(1 << 20), self.pay("p")) for _ in range(1 if a == 0 else r.randint(2, 40))]
                tl, objs, shut = array("q", [t for t, _ in rows]), [o for _, o in rows], s.log.closed
                try:
                    s.log.append(*rows[0]) if a == 0 else s.log.extend(rows) if a == 1 else s.log.bulk_append(tl, objs)
                except TimelogBusyError:
                    pass
                if shut:   # it returned on a closed log: its rows are gone, and nothing says so (dur-n-11)
                    raise Loss(f"a write of {len(rows)} row(s) returned on a closed log")
                self.queue[at:at] = [("add", ts, self.pid_of(o)) for ts, o in rows]
                del objs
            elif a == 9:
                if s.mode == "background" and not s.stopped and not self.faulting:
                    s.log.stop_maintenance()
                    s.log.start_maintenance()
            elif a == 10:
                self.queue.insert(at, ("close", 0, 0))   # before the effects of its teardown
                try:
                    s.log.close()
                except TimelogError:   # refused: open readers pin the log
                    del self.queue[at]
                    raise
                self.c["teardown_reopens" if self.closing else "del_reopens"] += 1   # a close that ran (dur-l-8)
                if s.log.closed:   # a __del__ of the teardown may have reopened it
                    s.log.reopen()
                    self.queue.append(("open", 0, 0))
            elif a == 2:
                t1 = HB + r.randrange(1 << 20)
                t2 = t1 + r.randrange(1, 1 << 16)
                try:
                    s.log.delete(t1, t2)
                except TimelogBusyError:
                    pass
                self.queue.insert(at, ("del", t1, t2))
            elif a == 3:
                len(s.log)
                list(s.log[HB:HB + 100])
            elif a == 4:
                s.log.flush()
            elif a == 5:
                gc.collect()
            elif a == 6:
                it = s.log[:]
                next(it, None)
                it.close()
            else:
                raise ValueError(DELIBERATE)
        except (MemoryError, TimelogError):
            pass
        finally:
            self.inflight = was

    def p_hostile(self):
        """Payloads whose __del__ calls back into the log, in cycles and through the log, then their rows deleted and
        reclaimed so that drains run them; a low collector threshold."""
        s, r = self.s, self.rng
        old = gc.get_threshold()
        gc.set_threshold(r.choice((10, 100, 700)))
        try:
            rows = [(t, self.pay("h")) for t in self.tss(r.randint(1, 200))]
            for (_, a), (_, b) in zip(rows, rows[1:]):
                a.peer = b if r.random() < .5 else s.log if r.random() < .1 else None
            self.write(s, rows, lambda: s.log.extend(rows), extend=True)
            a, b = rows[0][0], rows[-1][0] + 1
            del rows
            self.delete(s, a, b, lambda: s.log.delete(a, b))
            self.maint(s, s.log.flush)
            self.p_compact()
            gc.collect()
        finally:
            gc.set_threshold(*old)

    def p_faults(self):
        """A burst of operations with the allocator seam armed: each outcome as the retry table says; a read that
        returns is exact (G3)."""
        if not HOOKS:
            raise Loss("faults mode needs a hook build (-DTL_PY_MODULE_TEST_HOOKS)")
        s, r = self.s, self.rng
        self.faulting, self.faulted = r.choice((2, 5, 10, 20)), True   # permille
        try:
            for _ in range(r.randint(5, 25)):
                f = r.randrange(11)
                if f < 5:
                    getattr(self, "p_" + ("append", "extend", "bulk", "delete", "upsert")[f])()
                elif f == 5:
                    self.maint(s, s.log.flush)
                elif f == 6:
                    self.p_compact()
                elif f == 9:
                    self.held_seal(s)
                elif f == 10:
                    self.nomem_busy()
                elif f == 8:
                    self.flushq(s)
                    self.fault_reads(s)
                else:
                    a, b = sorted((self.pick(s), self.pick(s)))
                    self.flushq(s)   # what earlier reads' drains did came before this read's snapshot
                    try:
                        got = self.armed(lambda: self.read(s, a, b))
                    except MemoryError:
                        continue
                    if got != s.L.state(a, b):
                        raise Loss(f"a read of [{a}, {b}) under faults returned wrong rows: "
                                   + diff(got, s.L.state(a, b)))
        finally:
            self.faulting = 0
        s.leaks = s.log.alloc_failures   # the engine's own count: a hostile reopen starts it again

    def nomem_busy(self):
        """F-263: one failed Python allocation (_testcapi.set_nomemory) inside a write to a busy log of its own under
        busy_policy="raise". A stored write returns, raises TimelogBusyError, or a MemoryError whose __context__ is
        that error (CPython could not build its traceback); a plain MemoryError means nothing stored."""
        try:
            from _testcapi import remove_mem_hooks, set_nomemory
        except ImportError:
            return
        r = self.rng
        b = Store(Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, busy_policy="raise"), {})
        self.stores.append(b)
        pm, self.faulting, t = self.faulting, 0, 0   # the seam stays off: a failure here is CPython's
        try:
            while not b.log.busy_events:
                t += 1
                self.write(b, [(t, None)], lambda: b.log.append(t, None))
            def failed(e, m):   # an outcome, not a draw: the failed allocation fell inside the write (dur-j-9)
                self.c["nomem"] += isinstance(e, MemoryError)
            for _ in range(3):
                t, k, f = t + 1, r.randrange(6), r.randrange(3)
                tl, objs = array("q", [t]), [None]

                def failing():   # no frame between the hook and the write, and this one's object exists: CPython
                    sys._getframe()   # drops the error it unwinds when it cannot allocate a frame object
                    set_nomemory(k, k + 1)
                    try:
                        if f == 0:
                            b.log.append(t, None)
                        elif f == 1:
                            b.log[t] = None
                        else:
                            b.log.bulk_append(tl, objs)
                    finally:
                        remove_mem_hooks()
                self.write(b, [(t, None)], failing, ok=(MemoryError,), then=failed)
        finally:
            self.faulting = pm
        self.check(full=False)
        self.stores.remove(b)
        self.close(b)

    def held_seal(self, s):
        """A seal under a held reader with a delete over some rows of the active run, which the reader shares: the
        copy of the rows the seal keeps can fail (300 permille for that flush); a failed seal keeps the run whole."""
        rows = [(t, self.pay()) for t in self.tss(self.rng.randint(4, 200))]
        self.write(s, rows, lambda: s.log.extend(rows), extend=True)
        h = Held("iter", s.log[:], s, TL_TS_MIN, TL_TS_MAX, s.L.state())
        h.got = self.consume(h.it, 1)
        self.held.append(h)
        t = rows[-2][0]
        self.delete(s, t, t + 1, lambda: s.log.delete(t, t + 1))
        pm, self.faulting = self.faulting, 300
        try:
            self.maint(s, s.log.flush)
        finally:
            self.faulting = pm
        self.p_finish(h)   # the reader still yields its state at opening (dur-j-11)

    def p_ki(self):
        """Ctrl-C: inside an extend() generator, at a timer during a write or a delete, during a read; on a hook build
        in a backpressure wait and in the flush of busy_policy="flush"."""
        s, r = self.s, self.rng
        f = r.choice([0, 2, 6] + [1, 5] * TIMERS + [3, 4] * HOOKS)
        where = ("in a generator", "at a timer", "in a read", "in a wait", "in a busy flush", "in a C stream",
                 "in the facade's except clause")[f]
        self.say(f"Ctrl-C {where}")
        if f == 0:
            rows = [(t, self.pay()) for t in self.tss(r.randint(1, 4 * CHUNK))]
            k = r.randrange(len(rows) + 1)

            def gen():
                for i, row in enumerate(rows):
                    if i == k:
                        _thread.interrupt_main()
                    yield row
            g = gen()
            try:
                self.write(s, rows, lambda: s.log.extend(g), extend=True)
            finally:
                g.close()
        elif f == 1:
            self.timer_ki(s)
        elif f == 2:
            it = s.log[:]
            try:
                for i, _ in enumerate(it):
                    if i == 3:
                        _thread.interrupt_main()
                time.sleep(0)   # takes a pending Ctrl-C here, inside the try
            except KeyboardInterrupt:
                self.c["ki_read"] += 1   # no write: not in the ki floor (dur-a-7)
            it.close()
        elif f == 5:
            self.stream_ki()
        elif f == 6:
            self.frame_ki(s)
        else:
            self.wait_ki(busyflush=f == 4)

    def frame_ki(self, s):
        """dur-q-8, the model's FrameSig: a Ctrl-C in the facade's except clause after an extend() input's error, once
        the C part stored its chunks: sys.monitoring's EXCEPTION_HANDLED, set for the call alone, raises it as the
        facade's extend() takes the input's error. It comes with no note: the rows are read back, whole chunks
        (docs, Ctrl-C). Where another tool holds TOOL_ID, as a coverage run's may, nothing is drawn."""
        mon, code = sys.monitoring, Timelog.extend.__code__
        try:
            mon.use_tool_id(TOOL_ID, "durability")
        except ValueError:
            return
        rows = [(t, self.pay()) for t in self.tss(self.rng.randint(1, 3 * CHUNK))]
        i = self.rng.randrange(len(rows) + 1)

        def gen():
            yield from rows[:i]
            raise GenError("the source went away")

        me = threading.get_ident()   # the events are the process's: another thread's extend() runs on

        def handled(c, _, e):
            if c is code and type(e) is GenError and threading.get_ident() == me:
                raise KeyboardInterrupt(FRAMESIG)

        def call():
            mon.set_events(TOOL_ID, mon.events.EXCEPTION_HANDLED)
            try:
                return s.log.extend(gen())
            finally:
                mon.set_events(TOOL_ID, 0)
        mon.register_callback(TOOL_ID, mon.events.EXCEPTION_HANDLED, handled)
        try:   # GenError, its note on it, where the Ctrl-C did not land: ki_frame's floor sees it
            self.write(s, rows, call, extend=True, ok=(GenError,))
        finally:
            mon.register_callback(TOOL_ID, mon.events.EXCEPTION_HANDLED, None)
            mon.free_tool_id(TOOL_ID)

    def stream_ki(self):
        """F-267: a Ctrl-C while a sized extend()'s C stream runs, which runs no bytecode, stops it at its next chunk,
        with its note. On a log of its own without time_unit, the time-unit warning's hook runs inside the stream at
        row j and sets a timer of a tenth of a millisecond. The timer may land late, as it does on macOS's hosted
        runners, even in the last chunk, and then the stream stores the whole input. So no one stop is judged:
        stream_ki counts the stops before the input's end, and its floor fails a stream that always waits for its end,
        as F-267's plant does."""
        r = self.rng
        t = Store(Timelog(maintenance="disabled", busy_policy="silent"), {})
        self.stores.append(t)
        j, n = r.randrange(4 * CHUNK), 64 * CHUNK
        rows = [(1 << 50 if k == j else k, None) for k in range(n)]

        def handler(signum, frame):
            if self.inflight:
                self.inflight = False
                raise KeyboardInterrupt
        def stopped(e, m):   # stored() took only a Ctrl-C: count a stop before the end, an outcome (dur-j-9)
            self.c["stream_ki"] += m < n   # a stop in the last chunk stores n, as F-267's plant always does
        old, shown = signal.signal(signal.SIGALRM, handler), warnings.showwarning
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("always", UserWarning)
                warnings.showwarning = lambda *x, **k: signal.setitimer(signal.ITIMER_REAL, 1e-4)
                self.write(t, rows, lambda: t.log.extend(rows), extend=True, then=stopped)
        finally:
            warnings.showwarning = shown   # catch_warnings does not restore it on 3.14t
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, old)
        rows = None
        self.check(full=False)
        self.stores.remove(t)
        self.close(t)

    def timer_ki(self, s):
        """A Ctrl-C at a random moment of a write, a delete or a long engine call: it lands only inside the call
        (armed)."""
        r = self.rng

        def handler(signum, frame):
            if self.inflight:
                self.inflight = False
                raise KeyboardInterrupt(TIMER)
        old = signal.signal(signal.SIGALRM, handler)
        try:
            for _ in range(r.randint(1, 5)):
                if r.random() < .2:
                    self.long_ki(s)
                elif r.random() < .7:
                    rows = [(t, self.pay()) for t in self.tss(r.randint(1, 20000))]
                    ext = r.random() < .5
                    tl = array("q", [t for t, _ in rows])
                    objs = [o for _, o in rows]
                    signal.setitimer(signal.ITIMER_REAL, r.uniform(1e-5, 2e-3))
                    self.write(s, rows, (lambda: s.log.extend(rows)) if ext else (lambda: s.log.bulk_append(tl, objs)),
                               extend=ext)
                    del rows, objs
                else:
                    a, b = sorted((self.pick(s), self.pick(s)))
                    signal.setitimer(signal.ITIMER_REAL, r.uniform(1e-5, 2e-3))
                    self.delete(s, a, b, lambda: s.log.delete(a, b))
                signal.setitimer(signal.ITIMER_REAL, 0)
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, old)

    def long_ki(self, s):
        """dur-n-7: a reader held over rows a delete just covered, whose drops wait for it; then the timer's Ctrl-C in
        flush(), compact(), maint_step() or stop_maintenance(), which a hook build holds open (TL_PY_TEST_CALL_HOLD_US).
        The call changes no row and frees no payload the reader can still yield (check_freed, then the reader's rows);
        the next call drains them."""
        r = self.rng
        rows = [(t, self.pay("p")) for t in self.tss(r.randint(1, 200))]
        self.write(s, rows, lambda: s.log.extend(rows), extend=True)
        a, b = rows[0][0], rows[-1][0] + 1
        rows = None
        h = Held("iter", s.log[a:b], s, a, b, s.L.state(a, b))
        self.held.append(h)
        self.delete(s, a, b, lambda: s.log.delete(a, b))
        self.maint(s, s.log.flush)   # the drops wait for the reader
        name = r.choice(["flush", "compact"] + ["maint_step"] * (s.mode == "disabled")
                        + ["stop_maintenance"] * (s.mode == "background" and not s.stopped))
        os.environ["TL_PY_TEST_CALL_HOLD_US"] = str(r.choice((500, 2000)))
        signal.setitimer(signal.ITIMER_REAL, r.uniform(1e-5, 2e-3))
        try:
            self.maint(s, getattr(s.log, name))
        except KeyboardInterrupt as e:
            self.c["ki_long"] += TIMER in e.args
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            os.environ.pop("TL_PY_TEST_CALL_HOLD_US", None)
        s.stopped = s.stopped or name == "stop_maintenance"
        self.check_freed()
        self.p_finish(h)

    def wait_ki(self, busyflush):
        """F-002's windows, on a log of their own: its drop callback parks the flush (TL_PY_TEST_DROP_HOLD_US, read at
        each drop), a write waits for backpressure relief or runs the busy flush, and a Ctrl-C lands there (one that
        comes after the write returned is dropped), or what a server's handler raises: SystemExit, or an error of its
        own (dur-j-13). The write, an append, a bulk_append or an extend(), is stored, an extend() up to its note
        (stored()). Or the handler writes to a busy log of its own and lets that write's TimelogBusyError out
        (dur-q-2): from an append's, a bulk_append's or a delete's wait or busy flush it comes as it is, and the write
        is stored or the delete applied (docs); an extend()'s is the facade's to convert, so none is drawn there. The
        two windows count apart, ki_wait and ki_flush, and the waits of this log count as backpressure (dur-q-5)."""
        r, done, errs, raised = self.rng, threading.Event(), [], [0]
        n = r.choice((1, 64, 1500))   # append, bulk_append, extend(): 1,500 rows are a chunk and a tail
        stop = r.choice((KeyboardInterrupt, KeyboardInterrupt, SystemExit, Signal, TimelogBusyError))
        none, bt = self.pid_of(None), [0]
        if stop is TimelogBusyError:   # its sealed queue full, no worker: each append is stored and raises busy
            n = r.choice((1, 64, 0))   # 0: deletes, delete_range() or the facade's del log[a:b], whose tombstones seal
            dl = n == 0 and r.random() < .5
            b = Store(Timelog(maintenance="disabled", sealed_max_runs=1, memtable_max_bytes=256, busy_policy="raise"),
                      {})
            self.stores.append(b)
            while not b.log.busy_events:
                bt[0] += 1
                self.write(b, [(bt[0], None)], lambda: b.log.append(bt[0], None))

        def handler(signum, frame):
            if self.inflight:
                self.inflight = False
                while frame is not None and frame.f_code.co_name != "__del__":   # a drain's __del__ takes it there
                    frame = frame.f_back
                raised[0] += frame is None
                if stop is TimelogBusyError:
                    bt[0] += 1
                    b.L.add(bt[0], none)
                    b.log.append(bt[0], None)
                raise stop
        hold = r.choice((50_000, 200_000))   # deletes: 4,096 delete() calls to the seal outlast 0.2 s; the flush
        os.environ["TL_PY_TEST_DROP_HOLD_US"] = str(hold if n or busyflush else 2_000_000)   # must still be parked
        old = signal.signal(signal.SIGINT, handler)
        try:
            t = Store(Timelog(busy_policy="silent" if not busyflush else "flush", sealed_max_runs=1,
                              memtable_max_bytes=64 << 10, sealed_wait_ms=20_000,
                              maintenance="disabled" if busyflush else "background"), {})
            self.stores.append(t)
            if not busyflush:
                t.log.stop_maintenance()
            d = self.pay("p")
            self.write(t, [(0, d)], lambda: t.log.append(0, d))
            del d
            ts = 1
            while t.log.stats()["memtable"]["sealed_runs"] == 0:
                rows = [(x, None) for x in range(ts, ts + 1000)]
                self.write(t, rows, lambda: t.log.extend(rows), extend=True)
                ts += 1000
            self.delete(t, 0, 1, lambda: t.log.delete_range(0, 1))   # the flush of that run drops record 0: it parks
            ev = "busy_events" if busyflush else "backpressure_waits"

            def kick():
                try:
                    while not done.wait(0.001):
                        if Timelog._test_holds() > holds and t.log.stats()["operational"][ev] > 0:
                            time.sleep(0.02)
                            _thread.interrupt_main(signal.SIGINT)   # Windows has no pthread_kill (COORD-33)
                            return
                except BaseException as e:   # noqa: BLE001 - reported by the main thread (dur-j-7)
                    errs.append(f"{type(e).__name__}: {e}")

            def waited(e, m):   # an outcome, not a draw: the call it interrupted waited (dur-j-9)
                hit = t.log.stats()["operational"][ev] > ev0
                self.c["ki_flush" if busyflush else "ki_wait"] += hit
                self.c["ki_busy"] += hit and isinstance(e, TimelogBusyError)

            def asis(call):   # write() takes a TimelogBusyError as the write's own, stored: here it is the handler's
                def run():
                    r0 = raised[0]
                    try:
                        call()
                    except TimelogBusyError as e:
                        waited(e, n)
                        raise
                    if raised[0] > r0:   # the handler raised in the call's own frames: it comes out of the call (docs)
                        raise Loss(f"wait_ki's handler raised {stop.__name__} in a {'write' if n else 'delete'} "
                                   f"that then returned: the exception is lost")
                return run
            holds = Timelog._test_holds()
            k = threading.Thread(target=kick)
            k.start()
            if not busyflush:
                t.log.start_maintenance()
            try:
                self.waitki = True
                # A write waits by about the 6,000th row or never: one that runs past the one parked flush meets no
                # wait, and the loop held up to 30,000,000 rows (COORD-28). A budget of 60,000 rows ends it.
                for _ in range(min(20_000, 60_000 // (n or 1))):
                    ev0 = t.log.stats()["operational"][ev]
                    if not n:   # a delete waits too, at its 4,096th tombstone: applied, its busy error as it is
                        x = ts
                        self.delete(t, x, x + 1, asis((lambda x=x: t.log.delete_range(x, x + 1)) if dl else
                                                      (lambda x=x: t.log.__delitem__(slice(x, x + 1)))))
                        ts += 1
                    else:
                        rows = [(ts + j, self.pay()) for j in range(n)]
                        tl, objs = array("q", [x for x, _ in rows]), [o for _, o in rows]   # built before the call
                        self.write(t, rows, asis((lambda: t.log.append(*rows[0])) if n == 1 else
                                                 (lambda: t.log.bulk_append(tl, objs)) if n == 64 else
                                                 (lambda: t.log.extend(rows))), extend=n == 1500, then=waited)
                        ts += n
                    if t.log.stats()["operational"][ev]:
                        break
                else:   # no write waited: a miss, not a loss
                    self.c["ki_miss"] += 1
            finally:
                self.waitki = False
                done.set()
                k.join()
                rows = objs = None
            if errs:
                raise Loss(f"wait_ki's kick thread raised {errs[0]}")
        finally:
            del os.environ["TL_PY_TEST_DROP_HOLD_US"]
            signal.signal(signal.SIGINT, old)
        self.c["backpressure"] += t.log.stats()["operational"]["backpressure_waits"]
        self.check()
        for x in (t, b) if stop is TimelogBusyError else (t,):
            self.stores.remove(x)
            self.close(x)

    # ---- threads ------------------------------------------------------------------------------------------------
    def p_threads(self):
        """Reader threads beside the writer: each read must equal the ledger at a commit between the last one done
        before it began and the last one started when it ended (an extend commits per chunk). On 3.14t a collector
        runs too."""
        s, r = self.s, self.rng
        self.act = None
        self.states, self.win = [(s.L.n, s.L.h)], [0, 0]
        stop, out, errs = threading.Event(), [], []

        def reader(i):
            rr = random.Random(self.seed * 131 + i)
            try:
                while not stop.is_set():
                    lo = self.win[0]
                    if rr.random() < .25:   # a full read, its multiset hash compared (dur-a-8), in order (dur-j-12),
                        n = h = 0           # in a form and by batches the main thread draws (dur-l-9)
                        f, last = rr.randrange(5), TL_TS_MIN
                        it = (s.log[:] if f == 0 else s.log.all() if f == 1 else s.log.since(TL_TS_MIN) if f == 2 else
                              s.log.until(TL_TS_MAX) if f == 3 else s.log.range(TL_TS_MIN, TL_TS_MAX))
                        pause, k = rr.randrange(1000), rr.choice((0, 7, 1000, 5000, sys.maxsize))   # 0: by next()
                        batches = iter(lambda: it.next_batch(k), [])   # read in this pass
                        for j, (ts, o) in enumerate(itertools.chain.from_iterable(batches) if k else it):
                            n += 1
                            h = (h + hash((ts, self.pid_of(o)))) & M64
                            if ts < last:
                                errs.append(f"a full read yields timestamp {ts} after {last}")
                            last = ts
                            if j == pause:
                                time.sleep(0.0005)
                        it.close()
                    else:
                        n, h = len(s.log), None
                    out.append((lo, self.win[1], n, h))
            except BaseException as e:   # noqa: BLE001 - reported by the writer
                errs.append(f"{type(e).__name__}: {e}")
        def collector():   # at most a fifth of the time: on a big heap each collection stops the world for long
            pause = 0.002
            while not stop.wait(pause):
                t0 = time.perf_counter()
                gc.collect()
                pause = max(0.002, 4 * (time.perf_counter() - t0))
        ts = [threading.Thread(target=reader, args=(i,)) for i in range(r.randint(1, 3))]
        if FT:
            ts.append(threading.Thread(target=collector))
        for t in ts:
            t.start()
        try:
            for _ in range(r.randint(5, 40)):
                getattr(self, "p_" + r.choice(("append", "extend", "bulk", "delete", "upsert", "flush", "compact")))()
        finally:
            stop.set()
            for t in ts:
                t.join()
            states, self.states = self.states, None
            self.act = self.hostile if self.family == "hostile" else None
        if errs:
            raise Loss(f"a reader thread raised {errs[0]}")
        for lo, hi, n, h in out:
            if not any(states[j][0] == n and (h is None or states[j][1] == h) for j in range(lo, hi + 1)):
                raise Loss(f"a concurrent read saw {n} rows{' (hash differs)' if h else ''}: no commit between "
                           f"{lo} and {hi} had them ({[st[0] for st in states[lo:hi + 1]][:5]})")
        self.c["concurrent_reads"] += len(out)

    def p_multi(self):
        """G10, 3.14t: writers in threads, each in a band of its own (deletes too), then one exact check."""
        s, r = self.s, self.rng
        lock, errs = threading.Lock(), []

        def writer(i):
            rr = random.Random(self.seed * 977 + i)
            base = MB + (i << 32) + (self.c["multi"] << 24)
            try:
                for _ in range(rr.randint(5, 30)):
                    with lock:
                        tl = [base + rr.randrange(1 << 20) for _ in range(rr.randint(1, 500))]
                        rows = [(t, self.pay()) for t in tl]
                    f, a = rr.randrange(4), base + rr.randrange(1 << 20)
                    b = a + rr.randrange(1 << 16)
                    try:
                        if f == 0:
                            s.log.extend(rows)
                        elif f == 1:
                            s.log.bulk_append(array("q", tl), [o for _, o in rows])
                        elif f == 2:
                            for t, o in rows:
                                try:
                                    s.log.append(t, o)
                                except TimelogBusyError:
                                    pass
                        else:
                            s.log.delete(a, b)
                    except TimelogBusyError:
                        pass
                    with lock:   # the bands are disjoint: bookings of different threads commute
                        if f == 3:
                            s.L.delete(a, b)
                        else:
                            for t, o in rows:
                                s.L.add(t, self.pid_of(o))
                    del rows
            except BaseException as e:   # noqa: BLE001
                errs.append(f"{type(e).__name__}: {e}")
        self.c["multi"] += 1
        ws = [threading.Thread(target=writer, args=(i,)) for i in range(r.randint(2, 4))]
        for w in ws:
            w.start()
        for w in ws:
            w.join()
        if errs:
            raise Loss(f"a writer thread raised {errs[0]}")

    def p_trim(self):
        """F-092's shape, 3.14t: a second thread deletes the tail of a large bulk_append the moment it is visible and
        flushes. Each payload's refcount must stay its baseline plus the log's references, and the log must hold
        exactly the rows before the tail, each with its object (dur-j-7)."""
        s, r = self.s, self.rng
        n, tail = 200_000, 1000
        tl = self.tss(n)
        objs = [object() for _ in range(n)]
        before = [sys.getrefcount(o) for o in objs]
        want, back, errs = s.L.n + n, threading.Event(), []

        def trimmer():
            try:
                while len(s.log) < want and not back.is_set():
                    pass
                try:
                    s.log.delete_range(tl[-tail], tl[-1] + 1)
                except TimelogBusyError:   # applied
                    pass
                s.log.flush()
            except BaseException as e:   # noqa: BLE001 - reported by the main thread (dur-j-7)
                errs.append(f"{type(e).__name__}: {e}")
        t = threading.Thread(target=trimmer)
        t.start()
        try:
            s.log.bulk_append(array("q", tl), objs)
        except TimelogBusyError:
            pass
        finally:
            back.set()
            t.join()
        if errs:
            raise Loss(f"the trimmer thread raised {errs[0]}")
        table = Counter(map(id, gc.get_referents(s.log)))
        after = [sys.getrefcount(o) for o in objs]
        bad = sum(1 for o, a, b in zip(objs, after, before) if a - b != table[id(o)])
        if bad:
            raise Loss(f"{bad} payloads of a trimmed bulk_append are off their baseline plus the log's references")
        mine, cut = {id(o) for o in objs}, tl[-tail]   # the tail's first timestamp: the trimmer deleted from there
        rows = list(s.log[tl[0]:tl[-1] + 1])
        stay = sorted((x, id(o)) for x, o in zip(tl, objs) if x < cut)
        if (sorted((x, id(o)) for x, o in rows if id(o) in mine) != stay
                or self.rows_of((x, o) for x, o in rows if id(o) not in mine) != s.L.state(tl[0], tl[-1] + 1)):
            raise Loss(f"after a trim the log holds {len(rows)} rows of [{tl[0]}, {tl[-1] + 1}), not the rows below "
                       f"{cut} with their objects")
        rows = None
        for x in tl:   # booked, so the delete below takes them as the log does
            if x < cut:
                s.L.add(x, 0)
        self.delete(s, tl[0], tl[-1] + 1, lambda: s.log.delete(tl[0], tl[-1] + 1))
        s.L.dead.update((t, 0) for t in tl)   # untracked payloads (pid 0): spans may show them until a compaction
        self.c["trims"] += 1
        del objs

    # ---- the program --------------------------------------------------------------------------------------------
    def fold(self, s):
        """Flush, compact and let maintenance finish: no memtable row, no L0 segment, no pending delete (G2). No fault
        is armed here: a worker step that fails, but for one an earlier fault left in flight, fails the program."""
        log = s.log
        if s.stopped:
            log.start_maintenance()
            s.stopped = False
        limit = log.stats()["operational"]["maintenance_failures"] + 1 if self.faulted else 0
        log.flush()
        log.compact()
        for i in range(100_000):
            if s.mode == "disabled":
                if not log.maint_step():
                    break
            else:
                st = log.stats()
                folded = not st["storage"]["segments_l0"] and not st["storage"]["tombstone_count"]
                if folded or st["operational"]["maintenance_failures"] > limit:
                    break
                log.compact()   # the worker drops a request whose compaction failed
                time.sleep(min(0.05, 0.0001 * (i + 1)))
        if s.mode == "background":   # joins the worker: its last publish's drop callbacks have all run
            log.stop_maintenance()
            s.stopped = True
        st = log.stats()
        bad = {k: st["storage"][k] for k in ("segments_l0", "tombstone_count") if st["storage"][k]}
        if st["operational"]["maintenance_failures"] > limit:
            bad["maintenance_failures"] = st["operational"]["maintenance_failures"]
        if bad:
            raise Loss(f"maintenance did not fold the log: {bad}")
        stuck = 0
        while log.retired_queue_len and stuck < 100:   # reads do not drain; a flush drains drain_batch_limit nodes
            n = log.retired_queue_len
            log.flush()
            stuck = stuck + 1 if log.retired_queue_len >= n else 0
        if log.retired_queue_len:
            raise Loss(f"{log.retired_queue_len} retired payloads are never released")

    def run(self):
        r = self.rng
        self.open()
        edge = r.randrange(self.nphases) if self.family == "errors" else None   # the stack's end, once (dur-n-2)
        for i in range(self.nphases):
            name = "stackend" if i == edge else r.choices(self.names, self.weights)[0]
            self.phase = f"{name}#{i}"
            self.say(f"phase {self.phase}")
            getattr(self, "p_" + name)()
            self.check(full=self.every_op or r.random() < .5)
            if r.random() < .1:
                self.s.log.validate()
        self.phase = "end"
        self.finish_all()
        s = self.s
        self.fold(s)
        s.log.validate()
        self.check(full=True, fold=True)
        self.spans(s, exact=True)
        st = s.log.stats()["operational"]
        for k in ("seals_total", "flushes_total", "compactions_total", "compaction_publish_ebusy",
                  "backpressure_waits"):
            self.c[k.split("_")[0] if k != "compaction_publish_ebusy" else "rebases"] += st[k]
        self.close(s)


def numpy():
    """numpy when it may be used here (not in a subinterpreter: it does not support them), else None."""
    if os.environ.get("TL_DUR_NO_NUMPY"):
        return None
    try:
        import numpy as np
        return np
    except ImportError:
        return None


def nan0(v):
    return float("-inf") if v != v else v


def diff(got, want):
    g, w = Counter(got), Counter(want)
    miss, extra = sorted((w - g).elements()), sorted((g - w).elements())
    return (f"{len(got)} rows read, {len(want)} in the ledger; missing {len(miss)} {miss[:3]}, extra {len(extra)} "
            f"{extra[:3]}")


def statm(i):
    """Linux: the process's virtual (0) or resident (1) bytes."""
    import resource
    with open("/proc/self/statm") as f:
        return int(f.read().split()[i]) * resource.getpagesize()


class MallInfo2(ctypes.Structure):   # glibc 2.33+
    _fields_ = [(k, ctypes.c_size_t) for k in ("arena", "ordblks", "smblks", "hblks", "hblkhd", "usmblks", "fsmblks",
                                              "uordblks", "fordblks", "keepcost")]


def c_heap():
    """Bytes glibc's malloc holds in use: the engine's and the binding's C heap, beside what CPython takes from malloc
    itself (little on a free-threaded build, whose allocator is mimalloc). None where glibc's malloc is not the
    process's: no mallinfo2 (macOS, Windows, musl), or another malloc preloaded in its place, as ASan's, under which
    mallinfo2 reads 0 (F-433)."""
    lib = ctypes.CDLL(None) if os.name == "posix" else None
    f = getattr(lib, "mallinfo2", None)
    if f is None:
        return None
    used, glibc = (ctypes.cast(x.malloc, ctypes.c_void_p).value for x in (lib, ctypes.CDLL("libc.so.6")))
    if used != glibc:   # another malloc in its place
        return None
    f.restype = MallInfo2
    m = f()
    return m.uordblks + m.hblkhd


def blocks():
    """CPython's allocated blocks: pymalloc's count, mimalloc's on a free-threaded build. None where objects come from
    malloc, which counts none: PYTHONMALLOC=malloc (the matrix's ASan soak) or malloc_debug, or a build without
    pymalloc, where it reads 0 (F-433)."""
    n = sys.getallocatedblocks()
    nocount = os.environ.get("PYTHONMALLOC") in ("malloc", "malloc_debug") or (
        not FT and sysconfig.get_config_var("WITH_PYMALLOC") == 0)
    return None if nocount and not n else n


# The soak's measures: (what, share, slack, its reading of a store), the reading None where the platform has no such
# measure. Resident bytes need Linux's /proc.
MEASURES = (("resident bytes", .2, 16 << 20, lambda s: statm(1) if sys.platform == "linux" else None),
            ("pages", .2, 64, lambda s: s.log.stats()["storage"]["pages_total"]),
            ("retired nodes", .2, 4096, lambda s: s.log.retired_queue_len),
            ("allocated blocks", .02, 4096, lambda s: blocks()), ("C heap bytes", .05, 2 << 20, lambda s: c_heap()))


def plateau(c, samples):
    """The soak's verdict on its samples, one column per MEASURES row: the last third may not top the middle third's
    maximum by more than the share plus the slack. A column with a None, a measure this platform lacks, counts as
    unmeasured_<what> and is judged by nothing. Each other counts as plateau_<what>, and its middle third, the baseline
    the last is held to, must read above 0 but for retired nodes, which drain to 0: a measure the platform provides
    that reads 0 does not work, and fails the program (F-433)."""
    third, bad = len(samples) // 3, []
    for i, (what, share, slack, _) in enumerate(MEASURES):
        col, key = [x[i] for x in samples], what.replace(" ", "_")
        if None in col:
            c["unmeasured_" + key] += 1
            continue
        c["plateau_" + key] += 1
        mid, last = max(col[third:2 * third]), max(col[2 * third:])
        if not mid and what != "retired nodes":
            bad.append(f"{what} read 0 in the middle third: the platform's measure does not work")
        elif last > mid * (1 + share) + slack:
            bad.append(f"{what} {mid} in the middle third, {last} in the last")
    if bad:
        raise Loss("did not plateau: " + "; ".join(bad))
    c["plateau_checks"] += 1


def soak(seed, total=2_000_000):
    """G8: millions of rows through a bounded live set, many compactions, a long reader on a shared payload now and
    then. Five measures must plateau (plateau()): the last third of the samples may not top the middle third's maximum
    by more than a share plus a slack. Resident bytes (a fifth plus 16 MiB), pages (a fifth plus 64) and retired nodes
    (a fifth plus 4096) are coarse: resident bytes move only past some 100 bytes a row, and on a free-threaded build
    mimalloc keeps freed memory resident a while. CPython's allocated blocks (a fiftieth plus 4096) are an early sign of
    payloads kept; after_close() counts the payloads a closed log keeps exactly, the shared one too (F-426). glibc's
    bytes in use (a twentieth plus 2 MiB) are the engine's and the binding's C heap, and the one measure that sees a C
    leak (ft-soak). Without a leak, the blocks stay within about half a percent and the C heap within 1 MiB on 3.13 and
    3.14t. A measure the platform lacks is counted as unmeasured, not judged: under the matrix's ASan soak, with
    PYTHONMALLOC=malloc, the blocks and the C heap (F-433)."""
    numpy()   # its lazy import, some 40,000 blocks once, comes before the first sample, never inside a third
    p = Program(seed)
    p.every_op, r = False, p.rng
    s = p.open({"maintenance": r.choice(("background", "disabled")), "busy_policy": "flush",
                "memtable_max_bytes": 1 << 16, "target_page_bytes": r.choice((0, 256))})
    cap, tick, samples, shared, reader = 100_000, 5000, [], p.pay("p"), None   # its weakref is in p.pays (F-426)
    while p.c["rows"] < total:
        rows = [(t, shared if i % 97 == 0 else p.pay(r.choice(("p", "imm")))) for i, t in enumerate(p.tss(tick))]
        tl = array("q", [t for t, _ in rows])
        p.write(s, rows, lambda: s.log.bulk_append(tl, [o for _, o in rows]))
        del rows
        if len(s.L.keys()) > cap:   # the newest cap timestamps stay
            cut = s.L.keys()[-cap]
            p.delete(s, TL_TS_MIN, cut, lambda: s.log.cutoff(cut))
        p.maint(s, s.log.flush)
        p.p_compact()
        n = p.c["rows"] // tick
        if n % 50 == 0 and reader is None:
            reader = s.log[:]
            next(reader, None)
        elif n % 50 == 20 and reader is not None:
            reader.close()
            reader = None
        if n % 10 == 0:   # the harness's own memory stays bounded: no entry of a dead payload, no deleted row kept
            s.L.dead.clear()
            for k in [k for k, o in p.pays.items() if type(o) is weakref.ref and o() is None]:
                del p.pays[k]
            samples.append([read(s) for *_, read in MEASURES])
        if n % 50 == 25:
            p.check()
    if reader is not None:
        reader.close()
    del shared   # the log's rows hold it alone: a close that keeps it fails after_close() (F-426)
    plateau(p.c, samples)
    p.fold(s)
    p.check(fold=True)
    p.close(s)
    return p


def rlimit(seed):
    """D7, a smoke: writes under RLIMIT_AS until memory errors, then relief; the log must hold exactly what each call
    reported. Everything the calls need is built before the limit, so the writes are the only allocations."""
    p = Program(seed)
    r = p.rng
    s = p.open({"maintenance": r.choice(("background", "disabled")), "busy_policy": "silent",
                "memtable_max_bytes": 1 << 20})
    n, blk = 200_000, 2000
    rows = [(t, p.pay("p")) for t in p.tss(n)]
    tl = array("q", [t for t, _ in rows])
    objs = [o for _, o in rows]
    calls = n // blk
    outcome, notes = [0] * calls, [None] * calls
    import resource
    vm = statm(0)
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS, (vm + (r.choice((8, 16, 32, 64)) << 20), hard))
    c = 0
    try:
        while c < calls:
            a = c * blk
            try:
                if c % 3 == 0:
                    s.log.bulk_append(tl[a:a + blk], objs[a:a + blk])
                elif c % 3 == 1:
                    s.log.extend(iter(rows[a:a + blk]))
                else:
                    for i in range(a, a + blk):
                        s.log.append(*rows[i])
                        outcome[c] = -(i - a + 1)
                outcome[c] = 1
            except MemoryError as e:
                outcome[c] = 2 if outcome[c] == 0 else outcome[c]
                notes[c] = getattr(e, "__notes__", None)
            c += 1
    except MemoryError:
        pass
    finally:
        resource.setrlimit(resource.RLIMIT_AS, (soft, hard))
    def book(i, m):
        p.c["rlimit_memerrors"] += outcome[i] != 1
        for ts, pid in [(t, p.pid_of(o)) for t, o in rows[i * blk:i * blk + m]]:   # no loop variable keeps a payload
            s.L.add(ts, pid)                                                       # alive

    late = []   # extend() calls with a MemoryError and no note (D6): read back once every other call is booked, as
    for i in range(c):   # the next call's first row can share their last timestamp (dur-n-13)
        if outcome[i] == 1:
            book(i, blk)
        elif outcome[i] < 0:   # appends: the ones before the failing row
            book(i, -outcome[i])
        elif i % 3 == 1:
            note = note_of(type("E", (), {"__notes__": notes[i] or ()})())
            p.c["notes"] += note is not None
            if note is None:
                late.append(i)
            else:
                book(i, note)
        else:
            book(i, 0)
    for i in late:
        book(i, p.readback(s, rows[i * blk:(i + 1) * blk], 0))
    del rows, objs
    p.check()
    p.close(s)
    return p


def run_one(seed, modes=(), verbose=False):
    """One program: ('', counters), or (the failure line, counters). It draws the same alone or after other programs
    of a batch child: its payload ids start from its seed, and what earlier programs left dies before it starts, with
    no hostile action armed (dur-l-2)."""
    p, modes = None, tuple(m for m in modes if m != "subinterp")
    if "nomem" in modes:   # what a failed program before this one left set (sweep())
        unhandle()
    PIDS[0] = itertools.count((seed << 32) + 1)
    gc.collect()
    FREED.clear()
    UNRAISABLE.clear()
    sys.unraisablehook = unraisable
    timelog._EXPORT_CHUNK = 7 if seed % 2 else EXPORT_CHUNK   # an export of more rows reads several chunks
    try:
        if "soak" in modes:
            p = soak(seed)
        elif "rlimit" in modes:
            p = rlimit(seed)
        else:
            p = Program(seed, modes, verbose)
            p.run()
        if UNRAISABLE:
            raise Loss(f"a __del__ let out {UNRAISABLE[0]}")
        return "", p.c
    except BaseException as e:   # noqa: BLE001 - every failure is reported with its seed
        tb = traceback.extract_tb(e.__traceback__)
        why = str(e) if isinstance(e, Loss) else f"{type(e).__name__}: {e} (at line {tb[-1].lineno if tb else '?'})"
        if verbose:
            traceback.print_exc()
    finally:
        ACT[0] = None
        timelog._EXPORT_CHUNK = EXPORT_CHUNK
        if HOOKS:
            Timelog._test_alloc_faults(0, 0)
    fam = p.family if p else FAMILIES[seed * 7 % 240 % 10]
    return f"FAILED durability:{seed}:{fam}:{p.phase if p else 'open'} - {why}", p.c if p else Counter()


def replay(seed, modes):
    return f"replay: python3 demo/ci/durability.py --seed {seed}" + " --modes " * bool(modes) + ",".join(sorted(modes))


def child(modes, seeds, stop):
    """A batch's child: START, then DONE with the counters or the FAILED line, per program; past a failure the next
    program, unless stop (dur-l-11)."""
    if "subinterp" in modes:
        from concurrent import interpreters   # 3.14+
        os.environ["TL_DUR_NO_NUMPY"] = "1"
        print("START " + " ".join(map(str, seeds)), flush=True)
        res = {}

        def one(seed):
            it, q = interpreters.create(), interpreters.create_queue()
            try:
                it.prepare_main(seed=seed, modes=",".join(modes), here=os.path.dirname(os.path.abspath(__file__)), q=q)
                it.exec("import json, sys\nsys.path.insert(0, here)\nimport durability\n"
                        "line, c = durability.run_one(seed, modes.split(','))\nq.put(json.dumps([line, c]))")
                res[seed] = json.loads(q.get(timeout=60))
            except Exception as e:   # noqa: BLE001
                res[seed] = [f"FAILED durability:{seed}:{FAMILIES[seed * 7 % 240 % 10]}:subinterp - {e}", {}]
            finally:
                it.close()
        with cf.ThreadPoolExecutor(len(seeds)) as ex:
            list(ex.map(one, seeds))
        rc = 0
        for seed in seeds:
            line, c = res[seed]
            print(f"{line}\n{replay(seed, modes)}" if line else f"DONE {seed} {json.dumps(c)}", flush=True)
            rc = rc or bool(line)
        return rc
    rc = 0
    for seed in seeds:
        print(f"START {seed}", flush=True)
        line, c = run_one(seed, modes)
        if line:
            print(f"{line}\n{replay(seed, modes)}", flush=True)
            if stop:
                return 1
            rc = 1
        else:
            print(f"DONE {seed} {json.dumps(c)}", flush=True)
    return rc


def batch(a, modes):
    """Programs first..first+count-1 in child processes, --jobs at a time; one FAILED line and a replay line per
    failing program (a child that dies or hangs names the program it was running)."""
    seeds = list(range(a.first, a.first + a.count))
    per = 2 if "subinterp" in modes else 1 if modes & {"soak", "rlimit"} else 10   # subinterp: 2 at once per child
    chunks = [seeds[i:i + per] for i in range(0, len(seeds), per)]
    total, fails, done, failed, stop = Counter(), [], [], [], threading.Event()

    def go(ch):
        got = Counter()   # this chunk's reach, summed on the calling thread: two workers' Counter.update lose counts
        if stop.is_set():
            return got
        cmd = [sys.executable, os.path.abspath(__file__), "--child", ",".join(sorted(modes)) or "-", str(int(a.stop)),
               *map(str, ch)]
        try:
            p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=a.timeout * len(ch))
            out, rc = p.stdout.decode(errors="replace"), p.returncode
        except subprocess.TimeoutExpired as e:
            out, rc = (e.stdout or b"").decode(errors="replace"), "hung"
        lines, ended = out.splitlines(), []
        for ln in lines:   # ended takes this child's seed, never the last one another worker appended (F-454)
            if ln.startswith("DONE "):
                _, seed, js = ln.split(" ", 2)
                got.update(json.loads(js))
                ended.append(int(seed))
                done.append(ended[-1])
            elif ln.startswith("FAILED durability:"):
                ended.append(int(ln.split(":")[1]))
                failed.append(ended[-1])
        bad = [ln for ln in lines if ln.startswith(("FAILED ", "replay: "))]
        started = [int(x) for ln in lines if ln.startswith("START ") for x in ln.split()[1:]]
        running = next((x for x in started if x not in ended), None)
        if rc and (running is not None or not bad):   # a child that died or hung names the program it was running
            seed = running if running is not None else started[-1] if started else ch[0]
            how = "hung" if rc == "hung" else f"the process died (rc {rc})"
            bad += [f"FAILED durability:{seed}:{FAMILIES[seed * 7 % 240 % 10]}:crash - {how}", replay(seed, modes)]
            failed.append(seed)
        if bad:   # and the chunk's: a program can draw otherwise after the ones before it in its child (VF-DUR-L-1)
            bad.append(f"chunk: python3 demo/ci/durability.py --first {ch[0]} --count {len(ch)}"
                       + " --modes " * bool(modes) + ",".join(sorted(modes)))
            fails.append("\n".join(bad + ["  " + ln for ln in lines[-12:] if not ln.startswith(("DONE", "START"))]))
            if a.stop:
                stop.set()
        return got
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for got in ex.map(go, chunks):
            total.update(got)
    for f in fails:
        print(f, flush=True)
    # a child that ends early, with any exit status, leaves programs that never ran (dur-l-11); --stop skips them
    ended = {*done, *failed}
    unrun = [x for x in seeds if x not in ended]
    if unrun and not (a.stop and failed):
        print(f"FAILED durability:batch - {len(unrun)} of {len(seeds)} programs never finished: {unrun[:10]}")
    fams = Counter(FAMILIES[s * 7 % 240 % 10] for s in done)
    print(f"durability: {len(done)} programs passed, {len(set(failed))} failed, modes "
          f"{','.join(sorted(modes)) or 'plain'}, build {'free-threaded' if FT else 'GIL'}"
          f"{' with hooks' if HOOKS else ''}; families " + ", ".join(f"{k} {v}" for k, v in sorted(fams.items())))
    print("reach: " + ", ".join(f"{k} {v}" for k, v in sorted(total.items())))
    own, build = modes & {"soak", "rlimit"}, "+".join(sorted(modes | {"hooks"} if HOOKS else modes))   # own: not
    has = {"hooks": HOOKS, "timers": TIMERS}                                           # programs, only their floors
    low = [f"{k} {total[k]} < {math.ceil(rate * len(done))}" for k, rate, m in FLOORS
           if (m in own if own else all(x in modes or has.get(x) for x in m.split("+") if x))
           and not (len(done) < 100 and build in SLICE_SKIP.get(k, ())) and total[k] < math.ceil(rate * len(done))]
    if a.floors and low and not (a.stop and failed):   # a run --stop cut short judges no floor: it ran a part
        print("FAILED durability:floors - reach below its floor: " + "; ".join(low))
    return 1 if fails or unrun and not (a.stop and failed) or (a.floors and low) else 0


def main():
    if sys.argv[1:2] == ["--child"]:
        return child({m for m in sys.argv[2].split(",") if m != "-"}, [int(x) for x in sys.argv[4:]],   # MODES STOP
                     sys.argv[3] == "1")
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--seed", type=int, help="replay one program in this process, its phases printed")
    ap.add_argument("--first", type=int, default=1)
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--modes", default="",
                    help="comma list: threads, faults, interrupts, nomem, subinterp, soak, rlimit")
    ap.add_argument("--jobs", type=int, default=1, help="child processes at once")
    ap.add_argument("--stop", action="store_true", help="stop at the first failing program")
    ap.add_argument("--floors", action="store_true", help="fail when a reach counter is below its floor")
    ap.add_argument("--timeout", type=int, default=600, help="seconds a program may take before it counts as hung")
    a = ap.parse_args()
    modes = {m for m in a.modes.split(",") if m}
    unknown = modes - {"threads", "faults", "interrupts", "nomem", "subinterp", "soak", "rlimit"}
    if unknown:
        ap.error(f"unknown modes {sorted(unknown)}")
    if sysconfig.get_config_var("Py_GIL_DISABLED") and sys.version_info < (3, 14):
        print("FAILED durability:setup - a free-threaded build needs 3.14 or later: before it an error that must "
              "change comes as TimelogError, which the docs allow and the oracle reads as a loss")
        return 1
    if "faults" in modes and not HOOKS or "subinterp" in modes and sys.version_info < (3, 14):
        print(f"FAILED durability:setup - modes {sorted(modes)} need a hook build and 3.14+ for subinterp")
        return 1
    if "nomem" in modes and (sys.version_info < (3, 13) or importlib.util.find_spec("_testcapi") is None):
        # 3.12 never returns from an except clause past code unit 256 while every allocation fails (CPython 3.12.13,
        # Python/ceval.c, exception_unwind: the failed int of the handler's lasti jumps back to it), and kept a
        # write's input error alive past the call under two failing allocations, which 3.13 and 3.14t do not
        print("FAILED durability:setup - mode nomem needs CPython 3.13 or later with its _testcapi module "
              "(set_nomemory)")
        return 1
    if a.seed is not None:
        line, c = run_one(a.seed, modes, verbose=True)
        print(line or f"durability: program {a.seed} passed; " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())))
        if line:
            print(replay(a.seed, sorted(modes)))
        return 1 if line else 0
    return batch(a, modes)


if __name__ == "__main__":
    sys.exit(main())
