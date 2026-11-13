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
timer, during reads, and on a hook build in a backpressure wait and a busy flush), subinterp (3.14+: programs in
concurrent subinterpreters), soak (a bounded live set must plateau) and rlimit (RLIMIT_AS pressure, a smoke).
A failure prints FAILED durability:<seed>:<family>:<phase> - <why> and its replay line; the summary prints counts only.
"""
from __future__ import annotations

import _thread
import argparse
import concurrent.futures as cf
import gc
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
import threading
import time
import traceback
import warnings
import weakref
from array import array
from bisect import bisect_left, bisect_right
from collections import Counter

import timelog
from timelog import TL_TS_MAX, TL_TS_MIN, Timelog, TimelogBusyError, TimelogError

M64 = (1 << 64) - 1
CHUNK = 1024                 # extend() commits this many rows at a time
HB = 1 << 47                 # the band hostile __del__ writes in, [HB, HB + 2**32): no other write goes there
MB = 1 << 44                 # the bands of multi-writer threads, 2**32 apart
HOOKS = bool(getattr(timelog._timelog, "_TEST_HOOKS", False))
FT = not getattr(sys, "_is_gil_enabled", lambda: True)()
MAIN = threading.get_ident()
FREED: list[int] = []        # pids of P payloads whose __del__ ran
PIDS = itertools.count(1)    # payload ids, unique in the process: a program's payloads can die in a later one
ACT: list = [None]           # what a hostile __del__ does while a call runs, else None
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
MODE_PHASES = {"threads": {"threads": 5}, "faults": {"faults": 5}, "interrupts": {"ki": 5}}
# Reach floors per program of a batch (--floors), about a third of the lowest rate measured in 100 to 200 programs of
# each mode: (counter, rate, the mode that must reach it)
FLOORS = [("rows", 1000, ""), ("checks", 8, ""), ("busy", .3, ""), ("notes", .02, ""), ("deletes", 3, ""),
          ("held_finished", .3, ""), ("spans", .2, ""), ("reopens", .05, ""), ("finalizer_closes", .01, ""),
          ("second_logs", .01, ""), ("reentrant_del", .3, ""), ("fold_exact", .9, ""), ("every_op", 10, ""),
          ("stopstart", .05, ""), ("worker_races", .04, ""), ("capture_races", .04, ""), ("pop_races", .04, ""),
          ("flush_races", .04, ""), ("shares", .1, ""), ("g6_effects", .02, ""),
          ("seals", 3, ""), ("flushes", 3, ""),
          ("compactions", 1, ""), ("concurrent_reads", 50, "threads"), ("faults", 2, "faults"),
          ("ki", .25, "interrupts"), ("plateau_checks", 1, "soak"), ("rlimit_memerrors", 1, "rlimit")]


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


def _rc(d, k):
    return sys.getrefcount(d[k])   # one expression for every measurement: the same temporaries each time


def note_of(e):
    """N of extend()'s note 'extend(): N record(s) ... were committed before this error', else None."""
    for n in getattr(e, "__notes__", ()):
        m = re.match(r"extend\(\): (\d+) record", n)
        if m:
            return int(m.group(1))
    return None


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
                self.n -= 1
                self.h = (self.h - hash((ts, pid))) & M64
                self.dead[(ts, pid)] += 1
        if i < j:
            self._keys = ks[:i] + ks[j:]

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
        self.states = None             # threads phases: (n, h) per commit, and the window [done, started]
        self.win = [0, 0]
        self.ok: tuple = ()            # exceptions the running write may raise by design
        self.stores: list[Store] = []
        self.act = self.hostile if self.family == "hostile" else None
        kinds = ["p", "p", "hp", "int", "imm", "h" if self.family == "hostile" else "p"]
        self.kinds = kinds if self.numeric else kinds + ["tuple", "str"]
        for o in (None, True, 7, ()):  # immortal: no lifetime to check, an identity to compare
            k = next(PIDS)
            self.pays[k], self.idpid[id(o)] = o, k
        self.imm_pids = set(self.pays)
        self.imms = list(self.pays.values())[:3 if self.numeric else 4]
        self.start = r.choice((0, 0, 1_700_000_000_000, -(1 << 40), TL_TS_MIN + 10))
        self.cur = self.start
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
        k = next(PIDS)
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
        if self.family == "bulk" and r.random() < 1 / 10:
            return 300_000          # past 2**18 records: the branchy lower_bound of one run
        return int(math.exp(r.uniform(0, math.log(3000))))

    def tss(self, n, ooo=False):
        """n timestamps: in order with small steps from cur, or out of order back to the start."""
        r, lo = self.rng, self.start if self.floor is None else max(self.floor, self.start)
        if ooo:
            return [r.randint(lo, max(lo, self.cur)) for _ in range(n)]
        out = []
        for _ in range(n):
            self.cur += r.choice((0, 1, 1, 2, 3))
            out.append(self.cur)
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
        """Book the hostile __del__ effects queued so far: they ran after the engine work of the call before."""
        q, self.queue = self.queue, []
        for what, a, b in q:
            if what == "add":
                self.s.L.add(a, b)
            else:
                self.s.L.delete(a, b)
            self.commit(self.s)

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
        if self.every_op and self.states is None and s is self.s:
            self.c["every_op"] += 1
            self.exact(s)

    def write(self, s, rows, call, extend=False, valid=True, ok=(), done=None):
        """Run one write and book what it stored: every row on return or TimelogBusyError; after an error, for extend()
        the prefix its note names, else nothing. A valid write may fail only by design: MemoryError under faults or
        rlimit, a Ctrl-C (read back), or what ok= names; an invalid one must raise and store nothing."""
        done = done or [0]
        self.flushq(s)
        self.announce(max(1, -(-len(rows) // CHUNK)) if extend else 1)
        m = len(rows)
        try:
            self.armed(call)
            if not valid:
                raise Loss(f"an invalid write of {len(rows)} row(s) was accepted")
        except TimelogBusyError:
            self.c["busy"] += 1
            self.c["busy_" + s.policy] += 1
        except Loss:
            raise
        except BaseException as e:
            m = self.stored(s, rows, e, extend, valid, ok, done[0])
        for i in range(done[0], m, CHUNK if extend else max(1, m)):
            for ts, o in rows[i:min(m, i + (CHUNK if extend else m))]:
                s.L.add(ts, self.pid_of(o))
            self.commit(s)
        done[0] = max(done[0], m)
        self.c["rows"] += m
        self.flushq(s)
        self.settle(s)

    def stored(self, s, rows, e, extend, valid, ok, booked):
        n, note = len(rows), note_of(e)
        if isinstance(e, KeyboardInterrupt):
            self.c["ki"] += 1
            m = self.readback(s, rows, booked)
            if (note is not None and m != note) or (not extend and m not in (0, n)) or (m % CHUNK and m != n):
                raise Loss(f"a Ctrl-C left {m} of {n} rows stored, note {note}: not a whole prefix")
            return m
        if extend and note is not None:
            self.c["notes"] += 1
            return note
        allowed = ok + ((MemoryError,) if self.faulting else ()) + (
            () if valid else (ValueError, TypeError, OverflowError))
        if not isinstance(e, allowed):
            raise Loss(f"a write of {n} row(s) raised {type(e).__name__}: {e}") from e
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
        have = Counter((t, self.pid_of(o)) for t, o in s.log[a:b]) - Counter(s.L.state(a, b))
        m = booked
        while m < len(rows) and have[(rows[m][0], self.pid_of(rows[m][1]))] > 0:
            have[(rows[m][0], self.pid_of(rows[m][1]))] -= 1
            m += 1
        if +have:
            raise Loss(f"a call's rows are stored out of order or twice: {sorted(+have)[:3]}")
        return m

    def delete(self, s, t1, t2, call, valid=True):
        """Run one delete and apply it when it returned or raised TimelogBusyError (MemoryError under faults: not
        applied; Ctrl-C: read back, half applied is a loss)."""
        self.flushq(s)
        self.announce(1)
        applied = True
        try:
            self.armed(call)
            if not valid:
                raise Loss(f"an invalid delete [{t1}, {t2}) was accepted")
        except TimelogBusyError:
            self.c["busy"] += 1
        except Loss:
            raise
        except BaseException as e:
            if isinstance(e, KeyboardInterrupt):
                self.c["ki"] += 1
                want, got = s.L.state(t1, t2), self.rows_of(s.log[t1:t2])
                if got and got != want:
                    raise Loss(f"a Ctrl-C half applied delete [{t1}, {t2}): {len(got)} of {len(want)} rows left")
                applied = not got
            elif (isinstance(e, MemoryError) and self.faulting) or (
                    not valid and isinstance(e, (ValueError, TypeError, OverflowError))):
                applied = False
            else:
                raise Loss(f"delete [{t1}, {t2}) raised {type(e).__name__}: {e}") from e
        if applied:
            s.L.delete(t1, t2)
            self.c["deletes"] += 1
            self.commit(s)
        self.flushq(s)
        self.settle(s)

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

    def armed(self, call):
        """Run the call under test with the hostile __del__ actions and, in a faults phase, the allocator seam armed
        for it alone: the harness's own reads and bookkeeping never meet an injected fault."""
        ACT[0] = self.act
        if self.faulting:
            Timelog._test_alloc_faults(self.seed * 7919 + self.c["arms"], self.faulting)
            self.c["arms"] += 1
        self.inflight = True   # a timer's Ctrl-C lands only in the call
        try:
            return call()
        finally:
            self.inflight = False
            ACT[0] = None
            if self.faulting:
                self.c["faults"] += Timelog._test_alloc_faults(0, 0)

    # ---- the checks ---------------------------------------------------------------------------------------------
    def rows_of(self, rows):
        return sorted((ts, self.pid_of(o)) for ts, o in rows)

    def consume(self, it, k=None):
        """Rows of an iterator through list(), next(), or next_batch() of a drawn size."""
        r, out = self.rng.random(), []
        if r < .3:
            n = self.rng.choice((1, 7, 1000))
            while k is None or len(out) < k:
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

    def read(self, s, t1, t2):
        """The rows of [t1, t2) through a drawn read form, sorted (ts, pid)."""
        log, f = s.log, self.rng.randrange(7)
        if f == 0 and t1 == TL_TS_MIN and t2 == TL_TS_MAX:
            it = iter(log) if self.rng.random() < .5 else log.all()
        elif f == 1 and t1 == TL_TS_MIN:
            it = log[:t2] if t2 != TL_TS_MAX else log[:]
        elif f == 2 and t2 == TL_TS_MAX:
            it = log[t1:] if self.rng.random() < .5 else log.since(t1)
        elif f == 3:
            it = log.until(t2) if t1 == TL_TS_MIN else log.range(t1, t2)
        elif f == 4:
            it = log.range(t1, t2)
        else:
            it = log[t1:t2]
        try:
            return self.consume(it)
        finally:
            it.close()

    def exact(self, s):
        if s.log.closed:
            return
        want, got = s.L.state(), self.read(s, TL_TS_MIN, TL_TS_MAX)
        if got != want:
            raise Loss("the log differs from its ledger: " + diff(got, want))
        n = len(s.log)
        if n != s.L.n or bool(s.log) != (n > 0):
            raise Loss(f"len(log) is {n}, the ledger holds {s.L.n}")

    def check(self, full=True, fold=False):
        ACT[0] = None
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
            n = sum(s.L.live[k] for s in self.stores if not s.log.closed)
            if n or any(k in h.pids for h in self.held):
                raise Loss(f"payload {k} was freed while {n} live row(s) or an open reader hold it")
        for s in self.stores:
            for k, n in s.L.live.items() if not s.log.closed else ():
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
        excess = 0
        for k in list(self.pays):
            o = self.obj(k)
            if o is None or k in self.imm_pids:
                continue
            n, t = sum(s.L.live[k] for s in self.stores if not s.log.closed), table[id(o)]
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
        if log.closed:
            return
        ks = L.keys()
        probes = {TL_TS_MIN, TL_TS_MAX - 1} | {min(max(self.pick(s), TL_TS_MIN), TL_TS_MAX - 1) for _ in range(3)}
        for ts in probes:
            want = sorted(L.rows.get(ts, ()))
            if sorted(map(self.pid_of, log[ts] if r.random() < .5 else log.at(ts))) != want:
                raise Loss(f"log[{ts}] differs from the ledger's {want}")
            if (ts in log) != bool(want) or [p for _, p in self.consume(log.point(ts))] != want:
                raise Loss(f"`{ts} in log` or point({ts}) differs from the ledger's {want}")
            d = log.to_dict(ts, ts + 1) if ts < TL_TS_MAX - 1 or r.random() < .5 else log.to_dict(ts, None)
            if list(d) != [ts] * bool(want) or (want and self.pid_of(d[ts]) not in want):
                raise Loss(f"to_dict over the point {ts} is {d}, the ledger holds {want}")
            del d
            i = bisect_right(ks, ts)
            if log.next_ts(ts) != (ks[i] if i < len(ks) else None):
                raise Loss(f"next_ts({ts}) is {log.next_ts(ts)}")
            j = bisect_left(ks, ts)
            if log.prev_ts(ts) != (ks[j - 1] if j else None):
                raise Loss(f"prev_ts({ts}) is {log.prev_ts(ts)}")
        if (log.min_ts(), log.max_ts()) != ((ks[0], ks[-1]) if ks else (None, None)):
            raise Loss(f"min_ts, max_ts are {log.min_ts()}, {log.max_ts()}")
        a, b = sorted((self.pick(s), self.pick(s)))
        want = L.state(a, b)
        if len(log[a:b]) != len(want) or self.read(s, a, b) != want:
            raise Loss(f"[{a}, {b}) differs from the ledger's {len(want)} rows")
        if r.random() < .3:
            t1, t2 = (None, None) if r.random() < .3 else (a, b if r.random() < .8 else TL_TS_MAX)
            want = L.state(TL_TS_MIN if t1 is None else t1, TL_TS_MAX if t2 is None else t2)
            d = log.to_dict(t1, t2)
            if sorted(d) != sorted({t for t, _ in want}) or any(
                    self.pid_of(o) not in L.rows.get(t, ()) for t, o in d.items()):
                raise Loss(f"to_dict({t1}, {t2}) differs from the ledger")
            del d
            np = numpy()
            if np is not None and self.numeric:
                ts, vals = log.to_numpy(t1, t2)
                wv = [(t, float("nan") if self.obj(p) is None else float(self.obj(p))) for t, p in want]
                if ts.tolist() != [t for t, _ in wv] or sorted(zip(ts.tolist(), map(nan0, vals.tolist()))) != sorted(
                        (t, nan0(v)) for t, v in wv):
                    raise Loss(f"to_numpy({t1}, {t2}) differs from the ledger's {len(want)} rows")

    def spans(self, s, exact):
        """Page spans: after a flush every live row with its payload, extras only deleted rows not yet reclaimed;
        after a fold exactly the live rows."""
        r, got = self.rng, []
        full = r.random() < .6
        a, b = (TL_TS_MIN, TL_TS_MAX) if full else sorted((self.pick(s), self.pick(s)))
        f = r.randrange(4)
        it = (s.log.views() if full and f == 0 else s.log.views(a, b) if f < 2 else
              s.log.page_spans(a, None if b == TL_TS_MAX else b) if f == 2 else s.log.range(a, b).view())
        with it:
            for span in it:
                with span:
                    with span.timestamps as mv:
                        ts = mv.tolist() if r.random() < .5 else span.copy_timestamps()
                    v = span.objects()
                    objs = [v[i] for i in range(len(v))] if r.random() < .5 else (v.copy(), list(v))[r.random() < .5]
                    got += zip(ts, map(self.pid_of, objs))
        self.c["spans"] += 1
        self.compare_spans(sorted(got), s.L.state(a, b), None if exact else s.L.dead, f"spans [{a}, {b})")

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
        if r.random() < .25 and not self.faulting:   # page spans of the state right after a flush
            self.flushq(s)
            s.log.flush()
            h = Held("span", s.log.views(), s, TL_TS_MIN, TL_TS_MAX, s.L.state(), Counter(s.L.dead))
        else:
            a, b = sorted((self.pick(s), self.pick(s)))
            a, b = (TL_TS_MIN, TL_TS_MAX) if r.random() < .3 else (a, b)
            f = r.randrange(4)
            it = (s.log.range(a, b) if f == 1 else (s.log[:] if b == TL_TS_MAX else s.log[:b])
                  if f == 2 and a == TL_TS_MIN else s.log.since(a) if f == 3 and b == TL_TS_MAX else s.log[a:b])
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
                        got += zip(span.copy_timestamps(), map(self.pid_of, span.objects().copy()))
            self.compare_spans(sorted(got), h.want, h.dead, "held spans")
        else:
            left = len(h.it)
            if left != len(h.want) - len(h.got):
                raise Loss(f"len() of a held iterator is {left}, {len(h.want) - len(h.got)} rows are left")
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
        if r.random() < .03 and self.states is None:   # append(obj): the clock stamps it; find it to book it
            o = self.pay("p")
            k = o.k
            self.flushq(s)
            try:
                s.log.append(o)
            except TimelogBusyError:
                self.c["busy"] += 1
            except (MemoryError, ValueError) as e:   # the clock in the log's unit can lie below the min_ts floor
                if not (self.faulting if isinstance(e, MemoryError) else self.floor is not None):
                    raise
            del o
            got = [t for t, p in self.rows_of(s.log[TL_TS_MIN:]) if p == k]
            if len(got) > 1:
                raise Loss(f"append(obj) stored its payload {len(got)} times")
            for t in got:
                s.L.add(t, k)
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
            self.write(s, rows, lambda: s.log.extend(ts, objs if r.random() < .5 else tuple(objs)), extend=True)
        elif f == 4:
            self.write(s, rows, lambda: s.log.extend(iter(rows)), extend=True)
        else:
            self.g6(s, rows)

    def g6(self, s, rows):
        """G6: an extend() generator that deletes, flushes or reads between its yields; the rows of a chunk land at its
        commit, after the effects of its yields, so the ledger books each chunk before each effect."""
        r, done = self.rng, [0]
        fx = set(r.sample(range(len(rows)), min(len(rows), r.randint(0, 3)))) if self.states is None else set()

        def gen():
            for i, row in enumerate(rows):
                if i in fx:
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
                    else:
                        len(s.log)
                yield row
        g = gen()
        try:
            self.write(s, rows, lambda: s.log.extend(g), extend=True, done=done)
        finally:
            g.close()

    def p_bulk(self, ooo=False):
        s, r = self.s, self.rng
        rows = [(t, self.pay()) for t in self.tss(self.size(), ooo)]
        tl = [t for t, _ in rows]
        np, f = numpy(), r.randrange(3)
        ts = np.array(tl, dtype=np.int64) if f == 0 and np is not None else (
            memoryview(array("q", tl)) if f == 1 else array("q", tl))
        objs = [o for _, o in rows]
        objs = tuple(objs) if r.random() < .3 else objs
        self.write(s, rows, lambda: s.log.bulk_append(ts, objs, mostly_ordered=r.choice((None, True, False))))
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
        rows = [(t, self.pay()) for t in self.tss(r.randint(1, 3 * CHUNK))]
        i = r.randrange(len(rows))
        bad = r.choice((1.5, True, "x", None, 2 ** 63, TL_TS_MAX, "pair"))
        broken = rows[:i] + [bad if bad == "pair" else (bad, P(-1))] + rows[i:]
        f = r.randrange(6)
        if f == 0:   # sized: checked whole, nothing stored
            self.write(s, rows, lambda: s.log.extend(broken), extend=True, valid=False)
        elif f == 1:   # an iterator: the chunks before the bad row stay, the note says how many
            self.write(s, rows[:i], lambda: s.log.extend(iter(broken)), extend=True,
                       ok=(ValueError, TypeError, OverflowError))
        elif f == 2:   # a generator that raises
            def gen():
                yield from rows[:i]
                raise GenError("the input failed")
            self.write(s, rows[:i], lambda: s.log.extend(gen()), extend=True, ok=(GenError,))
        elif f == 3 and bad not in ("pair",):   # deprecated insert_on_error=True skips a non-integer timestamp
            def call():
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore")
                    s.log.extend(broken, insert_on_error=True)
            if bad in ("x", None, True, 1.5, 2 ** 63, TL_TS_MAX):
                self.write(s, rows, call, extend=True)
        elif f == 4:   # two containers whose len() lies: the chunks before the mismatch stay
            class Lying(list):
                def __len__(self):
                    return len(rows) + 1
            objs = Lying(o for _, o in rows)
            self.write(s, rows, lambda: s.log.extend([t for t, _ in rows] + [self.cur + 1], objs), extend=True,
                       ok=(ValueError,))
        else:   # bad appends and deletes
            o, ts = self.pay(), self.cur
            for call in (lambda: s.log.append(1.5, o), lambda: s.log.append(TL_TS_MAX, o),
                         lambda: s.log.append(ts, o, ts=ts), lambda: s.log.bulk_append(array("q", [ts, ts]), [o]),
                         lambda: s.log.bulk_append(array("i", [1]), [o]), lambda: s.log.bulk_append([ts], [o])):
                self.write(s, [(ts, o)], call, valid=False)
            self.delete(s, 5, 4, lambda: s.log.delete(5, 4), valid=False)
            self.delete(s, TL_TS_MAX, TL_TS_MAX, lambda: s.log.delete(TL_TS_MAX), valid=False)
        if self.s.opts.get("time_unit") is None and r.random() < .3:   # the unit warning raised under -W error
            o, ts = self.pay(), 1 << 48
            def warned():
                with warnings.catch_warnings():
                    warnings.simplefilter("error", UserWarning)
                    s.log.append(ts, o)
            self.write(s, [(ts, o)], warned, ok=(UserWarning,))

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
        no row: the segment stays), or a delete of exactly its first row and rows past it (no page may be kept)."""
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
        if r.random() < .5:
            self.write(t, late, lambda: t.log.extend(late), extend=True)
            t.log.flush()
            self.delete(t, 200, 300, lambda: t.log.delete(200, 300))
        else:
            self.delete(t, 100, 101, lambda: t.log.delete(100))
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
        """close(), then the G1 check: every held payload back at its baseline plus what the open logs hold."""
        for h in [h for h in self.held if h.s is s]:
            self.p_finish(h)
        self.flushq(s)
        s.log.close()
        self.after_close(s)

    def after_close(self, s):
        gc.collect()
        self.check_freed()
        self.check_refs()
        kept = {id(o): o for t in self.stores if t is not s and not t.log.closed for o in gc.get_referents(t.log)}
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

    def p_reopen(self):
        s, r = self.s, self.rng
        self.close(s)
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
        self.after_close(s)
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
        """What a payload's __del__ does while a call drains it: write, delete or read in the band HB, flush, collect,
        open a reader, raise. Effects are queued in the engine's order: a drain runs after the engine work of its
        call, and one nests only in another log's drain (the guard is per log); a collection's __del__ is idle (GC)."""
        s, r = self.s, random.Random(self.seed * 1_000_003 + k)
        self.c["reentrant_del"] += 1
        a, was, self.inflight = r.randrange(8), self.inflight, False   # a timer's Ctrl-C waits for the call
        at = len(self.queue)   # a drain this effect runs in another log runs its effects after it: they queue behind
        try:
            if a < 2:
                rows = [(HB + r.randrange(1 << 20), self.pay("p")) for _ in range(1 if a == 0 else r.randint(2, 40))]
                try:
                    s.log.append(*rows[0]) if a == 0 else s.log.extend(rows)
                except TimelogBusyError:
                    pass
                self.queue[at:at] = [("add", ts, self.pid_of(o)) for ts, o in rows]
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
                raise ValueError("a hostile __del__ raised")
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
        before = s.log.alloc_failures
        try:
            for _ in range(r.randint(5, 25)):
                f = r.randrange(10)
                if f < 5:
                    getattr(self, "p_" + ("append", "extend", "bulk", "delete", "upsert")[f])()
                elif f == 5:
                    self.maint(s, s.log.flush)
                elif f == 6:
                    self.p_compact()
                elif f == 9:
                    self.held_seal(s)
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
        s.leaks += s.log.alloc_failures - before

    def held_seal(self, s):
        """A seal under a held reader with a delete over some rows of the active run, which the reader shares: the
        copy of the rows the seal keeps can fail (300 permille for that flush); a failed seal keeps the run whole."""
        rows = [(t, self.pay()) for t in self.tss(self.rng.randint(4, 200))]
        self.write(s, rows, lambda: s.log.extend(rows), extend=True)
        it = s.log[:]
        next(it, None)
        t = rows[-2][0]
        self.delete(s, t, t + 1, lambda: s.log.delete(t, t + 1))
        pm, self.faulting = self.faulting, 300
        try:
            self.maint(s, s.log.flush)
        finally:
            self.faulting = pm
            it.close()

    def p_ki(self):
        """Ctrl-C: inside an extend() generator, at a timer during a write or a delete, during a read; on a hook build
        in a backpressure wait and in the flush of busy_policy="flush"."""
        s, r = self.s, self.rng
        f = r.choice([0, 2] + [1] * hasattr(signal, "setitimer") + [3, 4] * HOOKS)
        self.say(f"Ctrl-C {('in a generator', 'at a timer', 'in a read', 'in a wait', 'in a busy flush')[f]}")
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
                self.c["ki"] += 1
            it.close()
        else:
            self.wait_ki(busyflush=f == 4)

    def timer_ki(self, s):
        """A Ctrl-C at a random moment of a write or a delete: it lands only inside the call (armed)."""
        r = self.rng

        def handler(signum, frame):
            if self.inflight:
                self.inflight = False
                raise KeyboardInterrupt
        old = signal.signal(signal.SIGALRM, handler)
        try:
            for _ in range(r.randint(1, 5)):
                if r.random() < .7:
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

    def wait_ki(self, busyflush):
        """F-002's windows, on a log of their own: its drop callback parks the flush (TL_PY_TEST_DROP_HOLD_US, read at
        each drop), a write waits for backpressure relief or runs the busy flush, and a Ctrl-C lands there (one that
        comes after the write returned is dropped). The write's record is stored."""
        r, done = self.rng, threading.Event()

        def handler(signum, frame):
            if self.inflight:
                self.inflight = False
                raise KeyboardInterrupt
        os.environ["TL_PY_TEST_DROP_HOLD_US"] = str(r.choice((50_000, 200_000)))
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
                while not done.wait(0.001):
                    if Timelog._test_holds() > holds and t.log.stats()["operational"][ev] > 0:
                        time.sleep(0.02)
                        signal.pthread_kill(MAIN, signal.SIGINT)
                        return
            holds = Timelog._test_holds()
            k = threading.Thread(target=kick)
            k.start()
            if not busyflush:
                t.log.start_maintenance()
            try:
                for i in range(20_000):
                    o = self.pay()
                    self.write(t, [(ts + i, o)], lambda: t.log.append(ts + i, o))
                    if t.log.stats()["operational"][ev]:
                        break
            finally:
                done.set()
                k.join()
                o = None
        finally:
            del os.environ["TL_PY_TEST_DROP_HOLD_US"]
            signal.signal(signal.SIGINT, old)
        self.check()
        self.stores.remove(t)
        self.close(t)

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
                    if rr.random() < .125:
                        n = h = 0
                        it = s.log[:]
                        pause = rr.randrange(1000)
                        for j, (ts, o) in enumerate(it):
                            n += 1
                            h = (h + hash((ts, self.pid_of(o)))) & M64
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
        flushes. Each payload's refcount must stay its baseline plus the log's references."""
        s, r = self.s, self.rng
        n, tail = 200_000, 1000
        tl = self.tss(n)
        objs = [object() for _ in range(n)]
        before = [sys.getrefcount(o) for o in objs]
        want, back = s.L.n + n, threading.Event()

        def trimmer():
            while len(s.log) < want and not back.is_set():
                pass
            try:
                s.log.delete_range(tl[-tail], tl[-1] + 1)
            except TimelogBusyError:   # applied
                pass
            s.log.flush()
        t = threading.Thread(target=trimmer)
        t.start()
        try:
            s.log.bulk_append(array("q", tl), objs)
        except TimelogBusyError:
            pass
        finally:
            back.set()
            t.join()
        table = Counter(map(id, gc.get_referents(s.log)))
        after = [sys.getrefcount(o) for o in objs]
        bad = sum(1 for o, a, b in zip(objs, after, before) if a - b != table[id(o)])
        if bad:
            raise Loss(f"{bad} payloads of a trimmed bulk_append are off their baseline plus the log's references")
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
        for i in range(self.nphases):
            name = r.choices(self.names, self.weights)[0]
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


def soak(seed, total=2_000_000):
    """G8: millions of rows through a bounded live set, many compactions, a long reader on a shared payload now and
    then. Resident bytes, pages and retired nodes must plateau: the last third of the samples may not top the middle
    third's maximum by more than a fifth (plus 16 MiB of bytes, 64 pages, 4096 nodes)."""
    p = Program(seed)
    p.every_op, r = False, p.rng
    s = p.open({"maintenance": r.choice(("background", "disabled")), "busy_policy": "flush",
                "memtable_max_bytes": 1 << 16, "target_page_bytes": r.choice((0, 256))})
    cap, tick, samples, shared, reader = 100_000, 5000, [], P(0), None
    p.pays[0] = shared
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
            samples.append((statm(1), s.log.stats()["storage"]["pages_total"], s.log.retired_queue_len))
        if n % 50 == 25:
            p.check()
    if reader is not None:
        reader.close()
    third = len(samples) // 3
    for i, (what, slack) in enumerate((("resident bytes", 16 << 20), ("pages", 64), ("retired nodes", 4096))):
        mid, last = max(x[i] for x in samples[third:2 * third]), max(x[i] for x in samples[2 * third:])
        if last > mid * 1.2 + slack:
            raise Loss(f"{what} did not plateau: {mid} in the middle third, {last} in the last")
    p.c["plateau_checks"] += 1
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
    for i in range(c):
        part = rows[i * blk:(i + 1) * blk]
        if outcome[i] == 1:
            m = blk
        elif outcome[i] < 0:   # appends: the ones before the failing row
            m = -outcome[i]
        elif i % 3 == 1:
            note = note_of(type("E", (), {"__notes__": notes[i] or ()})())
            m = note if note is not None else p.readback(s, part, 0)
            p.c["notes"] += note is not None
        else:
            m = 0
        p.c["rlimit_memerrors"] += outcome[i] != 1
        for ts, pid in [(t, p.pid_of(o)) for t, o in part[:m]]:   # no loop variable keeps a payload alive
            s.L.add(ts, pid)
    del rows, objs, part
    p.check()
    p.close(s)
    return p


def run_one(seed, modes=(), verbose=False):
    """One program: ('', counters), or (the failure line, counters)."""
    p, modes = None, tuple(m for m in modes if m != "subinterp")
    try:
        if "soak" in modes:
            p = soak(seed)
        elif "rlimit" in modes:
            p = rlimit(seed)
        else:
            p = Program(seed, modes, verbose)
            p.run()
        return "", p.c
    except BaseException as e:   # noqa: BLE001 - every failure is reported with its seed
        tb = traceback.extract_tb(e.__traceback__)
        why = str(e) if isinstance(e, Loss) else f"{type(e).__name__}: {e} (at line {tb[-1].lineno if tb else '?'})"
        if verbose:
            traceback.print_exc()
    finally:
        ACT[0] = None
        if HOOKS:
            Timelog._test_alloc_faults(0, 0)
    fam = p.family if p else FAMILIES[seed * 7 % 240 % 10]
    return f"FAILED durability:{seed}:{fam}:{p.phase if p else 'open'} - {why}", p.c if p else Counter()


def replay(seed, modes):
    return f"replay: python3 demo/ci/durability.py --seed {seed}" + " --modes " * bool(modes) + ",".join(sorted(modes))


def child(modes, seeds):
    """A batch's child: START, then DONE with the counters or the FAILED line, per program."""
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
    for seed in seeds:
        print(f"START {seed}", flush=True)
        line, c = run_one(seed, modes)
        if line:
            print(f"{line}\n{replay(seed, modes)}", flush=True)
            return 1
        print(f"DONE {seed} {json.dumps(c)}", flush=True)
    return 0


def batch(a, modes):
    """Programs first..first+count-1 in child processes, --jobs at a time; one FAILED line and a replay line per
    failing program (a child that dies or hangs names the program it was running)."""
    seeds = list(range(a.first, a.first + a.count))
    per = 2 if "subinterp" in modes else 1 if modes & {"soak", "rlimit"} else 10   # subinterp: 2 at once per child
    chunks = [seeds[i:i + per] for i in range(0, len(seeds), per)]
    total, fails, done, stop = Counter(), [], [], threading.Event()

    def go(ch):
        if stop.is_set():
            return
        cmd = [sys.executable, os.path.abspath(__file__), "--child", ",".join(sorted(modes)) or "-", *map(str, ch)]
        try:
            p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=a.timeout * len(ch))
            out, rc = p.stdout.decode(errors="replace"), p.returncode
        except subprocess.TimeoutExpired as e:
            out, rc = (e.stdout or b"").decode(errors="replace"), "hung"
        lines = out.splitlines()
        for ln in lines:
            if ln.startswith("DONE "):
                _, seed, js = ln.split(" ", 2)
                total.update(json.loads(js))
                done.append(int(seed))
        bad = [ln for ln in lines if ln.startswith(("FAILED ", "replay: "))]
        if rc and not bad:
            seed = int(next((ln.split()[1] for ln in reversed(lines) if ln.startswith("START ")), ch[0]))
            how = "hung" if rc == "hung" else f"the process died (rc {rc})"
            bad = [f"FAILED durability:{seed}:{FAMILIES[seed * 7 % 240 % 10]}:crash - {how}", replay(seed, modes)]
        if bad:
            fails.append("\n".join(bad + ["  " + ln for ln in lines[-12:] if not ln.startswith(("DONE", "START"))]))
            if a.stop:
                stop.set()
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(go, chunks))
    for f in fails:
        print(f, flush=True)
    fams = Counter(FAMILIES[s * 7 % 240 % 10] for s in done)
    print(f"durability: {len(done)} programs passed, {len(fails)} failed, modes {','.join(sorted(modes)) or 'plain'}, "
          f"build {'free-threaded' if FT else 'GIL'}{' with hooks' if HOOKS else ''}; families "
          + ", ".join(f"{k} {v}" for k, v in sorted(fams.items())))
    print("reach: " + ", ".join(f"{k} {v}" for k, v in sorted(total.items())))
    own = modes & {"soak", "rlimit"}   # not programs: only their own floors
    low = [f"{k} {total[k]} < {math.ceil(rate * len(done))}" for k, rate, m in FLOORS
           if (m in own if own else not m or m in modes) and total[k] < math.ceil(rate * len(done))]
    if a.floors and low:
        print("FAILED durability:floors - reach below its floor: " + "; ".join(low))
    return 1 if fails or (a.floors and low) else 0


def main():
    if sys.argv[1:2] == ["--child"]:
        return child({m for m in sys.argv[2].split(",") if m != "-"}, [int(x) for x in sys.argv[3:]])
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--seed", type=int, help="replay one program in this process, its phases printed")
    ap.add_argument("--first", type=int, default=1)
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--modes", default="", help="comma list: threads, faults, interrupts, subinterp, soak, rlimit")
    ap.add_argument("--jobs", type=int, default=1, help="child processes at once")
    ap.add_argument("--stop", action="store_true", help="stop at the first failing program")
    ap.add_argument("--floors", action="store_true", help="fail when a reach counter is below its floor")
    ap.add_argument("--timeout", type=int, default=600, help="seconds a program may take before it counts as hung")
    a = ap.parse_args()
    modes = {m for m in a.modes.split(",") if m}
    unknown = modes - {"threads", "faults", "interrupts", "subinterp", "soak", "rlimit"}
    if unknown:
        ap.error(f"unknown modes {sorted(unknown)}")
    if "faults" in modes and not HOOKS or "subinterp" in modes and sys.version_info < (3, 14):
        print(f"FAILED durability:setup - modes {sorted(modes)} need a hook build and 3.14+ for subinterp")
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
