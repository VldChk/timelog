#!/usr/bin/env python3
"""Binding-lock acceptance probes: the CP4 exit gate (PLAN v3), run again at CP6 and CP11.

    python3 benchmarks/lock_probes.py [--runs 20] [--jobs 2] [--only a,b] [--skip a,b]

The review's lock repros that cannot become plain tests (review-scratch f001-variant/probes,
verify-f001-variant/probes, fixstack-b/convoy_bench2.py; scratchpad rv-cp1-b r6 and r15b for the holds), as one
script with its pass thresholds below. Every run of a probe is a child interpreter (this file, --child) under a
timeout, so a hang is a FAIL, not a stuck gate. The thresholds are in-process ratios and counts, never a wall-clock
bound (PLAN 4a), and generous: the defects they catch are 10-1000x off. A probe that needs the test seams
(-DTL_PY_MODULE_TEST_HOOKS) or a GIL SKIPs elsewhere and says why. --only/--skip take name prefixes.
Exit status 1 if any run FAILs.
"""
import argparse
import gc
import json
import os
import random
import subprocess
import sys
import threading
import time
import types
import weakref
from array import array
from concurrent.futures import ThreadPoolExecutor

from timelog import Timelog, TimelogError, _timelog

STARVE_WAIT = 10     # starve_*: a waiter's longest wait (one in progress counts) < 10x the longest engine call
STARVE_CALLS = 0.1   # starve_*: every waiter completes at least one call per 10 engine calls
CONVOY = 0.1         # convoy: a core_lock getter completes >= 0.1x the calls of a pure-Python getter beside it
STALL = 0.5          # stall: an unrelated thread's longest gap <= 0.5x the engine call another thread waits for
HOLD = 10            # hold_gate, hold_exit: pin_lock's longest hold (holder CPU time) grows < 10x for 100x the nodes,
                     # the shortest of 3 runs per size: other processes' memory traffic now and then stretches one
                     # 4096-node hold of a 1M run past 10x; CP1's exit, one O(nodes) hold, measures 44-123x this way
HOLD_READERS = 20    # hold_readers: ... and < 20x for 1,000x the open readers (the gate walks the pin list once per
                     # 4096-node chunk, O(pins) per hold by design; the defect, O(nodes x pins), is ~1000x)

FT = not getattr(sys, "_is_gil_enabled", lambda: True)()
HOOKS = bool(getattr(_timelog, "_TEST_HOOKS", False))
pc = time.perf_counter
PROBES = {}


def probe(finding, needs="", timeout=120, **env):
    def reg(fn):
        PROBES[fn.__name__] = (fn, finding, needs, timeout, env)
        return fn
    return reg


def emit(ok, detail):
    print(json.dumps({"ok": bool(ok), "detail": detail}), flush=True)


def spawn(fn, *args, daemon=True):
    th = threading.Thread(target=fn, args=args, daemon=daemon)
    th.start()
    return th


def run_for(seconds, *fns):
    """Run each fn in its own thread with a shared stop event; returns after all joined."""
    stop = threading.Event()
    ths = [spawn(fn, stop, daemon=False) for fn in fns]
    time.sleep(seconds)
    stop.set()
    for th in ths:
        th.join()


LONG_CALL_US = 2_000_000   # exit_longcall, stall: the call-hold seam keeps maint_step() inside the engine this long


def long_calls():
    """From here on every flush/compact/maint_step of this process stays in the engine, detached, LONG_CALL_US longer
    (the TL_PY_TEST_CALL_HOLD_US seam, read on every call; the call holds the op token, not core_lock: F-002).
    ooo_log()'s maint_step was long only through F-047's quadratic manifest check, which CP5 fixed; set this before
    the threads start, so no getenv races the setenv."""
    os.environ["TL_PY_TEST_CALL_HOLD_US"] = str(LONG_CALL_US)


def ooo_log(n, log=None):
    """n out-of-order records, flushed, with a compaction requested: the next maint_step is the engine call."""
    log = Timelog(maintenance="disabled", busy_policy="silent") if log is None else log
    rnd = random.Random(1)
    log.bulk_append(array("q", [rnd.getrandbits(40) for _ in range(n)]), [None] * n)
    log.flush()
    log.compact()
    return log


# --- exit: a module-teardown hook touches a log whose daemon threads CPython froze at exit (F-001, F-167) ----------

STORE = '''
import json, os
from timelog import Timelog
log = Timelog(maintenance="disabled", busy_policy="silent")


class Closer:                      # module teardown runs it, after CPython froze the daemon threads
    def __init__(self, hook, expect):
        self.log, self.hook, self.expect, self.it, self.why = log, hook, expect, None, "main did not finish"
        self.w, self.dumps = os.write, json.dumps    # the module's globals are gone by then

    def __del__(self):
        try:
            if self.hook == "len":
                r = len(self.log)          # core_lock, then pin_lock
            elif self.hook == "drop":
                self.it = None             # the reader's pin exit takes pin_lock
                r = "dropped"
            else:
                self.log.close()
                r = "closed"
        except Exception as e:             # a close refused for a frozen daemon's open reader is an answer
            r = type(e).__name__
        ok = self.why is None and self.expect in (None, r)
        detail = self.why or ("teardown hook %s: %s" % (self.hook, r))
        self.w(1, (self.dumps({"ok": ok, "detail": detail}) + "\\n").encode())
'''


def exit_setup(hook, expect=None):
    store = types.ModuleType("store")          # a module of its own: torn down at exit (the daemons hold no ref)
    sys.modules["store"] = store
    exec(STORE, store.__dict__)
    store.closer = store.Closer(hook, expect)
    return store.log, store.closer


def exit_after(closer, prog, seconds=1.5):
    time.sleep(seconds)
    idle = [k for k, v in prog.items() if v == 0]
    closer.why = f"trigger not reached: no progress from {idle}" if idle else None
    emit(False, "trigger not reached: the teardown hook did not run")   # the hook's line comes after this one


def d_holder(lg, prog):                         # long engine calls back to back: the op token held, detached
    base, n = 0, 200_000
    while True:
        prog["holder"] += 1
        lg.bulk_append(array("q", range(base, base + n)), [None] * n)
        base += n
        lg.flush()
        lg.compact()
        lg.maint_step()


def d_len(lg, prog):
    while True:
        len(lg)
        prog["len"] += 1


def d_writer(lg, prog, b):                      # payload drops: every flush's drain takes pin_lock
    base = 0
    while True:
        prog["writer"] += 1
        lg.bulk_append(array("q", range(base, base + b)), [object() for _ in range(b)])
        lg.delete_range(base, base + b // 2)
        lg.flush()
        base += b


def d_range(lg, prog, k):
    i = k
    while True:
        for _ in lg.range(i, i + 50):
            pass
        i = (i + 997) % 1_000_000
        prog["range"] += 1


def exit_holder(hook):                          # f001-variant v0 (close) and v3_teardown_len (len)
    lg, closer = exit_setup(hook)
    prog = {"holder": 0, "len": 0}
    spawn(d_holder, lg, prog)
    for _ in range(4):
        spawn(d_len, lg, prog)
    exit_after(closer, prog)


def exit_pins(hook, readers=4, ranges=2, batch=20_000):   # f001-variant v5_pins, verify-f001-variant v6_pinhook
    lg, closer = exit_setup(hook)
    prog = {"writer": 0, "len": 0, "range": 0}
    spawn(d_writer, lg, prog, batch)
    for _ in range(readers):
        spawn(d_len, lg, prog)
    for k in range(ranges):
        spawn(d_range, lg, prog, k)
    if hook == "drop":
        closer.it = lg.range(0, 1 << 62)          # a live reader, dropped by the hook
    exit_after(closer, prog)


@probe("F-001", timeout=60)
def exit_holder_close(run):
    exit_holder("close")


@probe("F-001", timeout=60)
def exit_holder_len(run):
    exit_holder("len")


@probe("F-167", timeout=60)
def exit_pins_heavy(run):                       # natural: no seam, the review's heavy shape
    exit_pins("close", readers=8, ranges=4, batch=100_000)


@probe("F-167", needs="hooks", timeout=60, TL_PY_TEST_DRAIN_HOLD_US="2000")
def exit_pins_close(run):                       # forced: every drain holds pin_lock 2 ms
    exit_pins("close")


@probe("F-167", needs="hooks", timeout=60, TL_PY_TEST_DRAIN_HOLD_US="2000")
def exit_pins_len(run):
    exit_pins("len")


@probe("F-167", needs="hooks", timeout=60, TL_PY_TEST_DRAIN_HOLD_US="2000")
def exit_pins_drop(run):
    exit_pins("drop")


@probe("F-001", needs="hooks", timeout=90)
def exit_longcall(run):                         # verify-f001-variant v7: a healthy daemon is inside maint_step
    lg, closer = exit_setup("close", expect="closed")
    ooo_log(100_000, lg)
    long_calls()
    prog, done = {"call": 0}, []

    def worker():
        prog["call"] += 1
        lg.maint_step()                         # the op token held, detached: the hook's close() waits for it
        done.append(1)
    spawn(worker)
    exit_after(closer, prog, seconds=0.5)
    if done:
        closer.why = "trigger not reached: maint_step ended before the exit"


# --- starvation, convoy, stall: core_lock waiters against long engine calls (F-001, F-002) --------------------------

def starve(w, seconds=2.0, batch=200_000):     # f001-variant fair_bench.py, op retired_queue_len
    log = Timelog(maintenance="disabled", busy_policy="silent")
    eng, res, cur = [], [None] * w, [None] * w

    def engine(stop):
        base, i, objs = 0, 0, [None] * batch
        while not stop.is_set():
            ts = array("q", range(base, base + batch))
            base += batch
            t0 = pc()
            log.bulk_append(ts, objs)
            t1 = pc()
            log.flush()
            eng.extend((t1 - t0, pc() - t1))
            if i % 4 == 3:
                t0 = pc()
                log.compact()
                log.maint_step()
                eng.append(pc() - t0)
            i += 1

    def waiter(k, stop):
        n, mx = 0, 0.0
        while not stop.is_set():
            cur[k] = t0 = pc()
            log.retired_queue_len
            d = pc() - t0
            cur[k] = None
            n, mx = n + 1, max(mx, d)
        res[k] = (n, mx)

    stop = threading.Event()
    ths = [spawn(engine, stop, daemon=False)] + [spawn(waiter, k, stop, daemon=False) for k in range(w)]
    time.sleep(seconds)
    now = pc()
    waiting = [now - c for c in cur if c is not None]
    stop.set()
    for th in ths:
        th.join()
    log.close()
    if len(eng) < 4:
        return emit(False, f"trigger not reached: {len(eng)} engine calls")
    longest, fewest = max(eng), min(n for n, _ in res)
    worst = max([mx for _, mx in res] + waiting)
    emit(worst < STARVE_WAIT * longest and fewest >= STARVE_CALLS * len(eng),
         f"longest wait {worst / longest:.2f}x the longest engine call; fewest calls {fewest} for {len(eng)} "
         f"engine calls")


@probe("F-001,F-002")
def starve_1(run):
    starve(1)


@probe("F-001,F-002")
def starve_4(run):
    starve(4)


@probe("F-002", needs="gil")
def convoy(run, seconds=2.0, batch=5000):       # f001-variant convoy_min.py, fixstack-b convoy_bench2.py
    log, plain, n = Timelog(maintenance="disabled", busy_policy="silent"), types.SimpleNamespace(x=0), {}

    def engine(stop):                           # flush: the op token held, thread state detached
        base, objs, k = 0, [None] * batch, 0
        while not stop.is_set():
            log.bulk_append(array("q", range(base, base + batch)), objs)
            base += batch
            log.flush()
            k += 1
        n["engine"] = k

    def getter(key, f):
        def run(stop):
            k = 0
            while not stop.is_set():
                f()
                k += 1
            n[key] = k
        return run

    def burner(stop):                           # pure-Python CPU: competes for the GIL only
        x = 0
        while not stop.is_set():
            for _ in range(1000):
                x += 1

    run_for(seconds, engine, getter("lock", lambda: log.retired_queue_len), getter("plain", lambda: plain.x),
            burner, burner)
    log.close()
    if n["engine"] < 10:
        return emit(False, f"trigger not reached: {n['engine']} engine iterations")
    ratio = n["lock"] / max(n["plain"], 1)
    emit(ratio >= CONVOY, f"core_lock getter {ratio:.2f}x the pure-Python getter's calls; "
                          f"{n['engine']} engine iterations")


def stall_once(op, n):
    log, t = ooo_log(n), {}
    long_calls()
    started, done = threading.Event(), threading.Event()

    def worker():
        t["c0"] = pc()
        started.set()
        log.maint_step()                        # the op token held, thread state detached
        t["c1"] = pc()
        done.set()

    def waiter():
        started.wait()
        time.sleep(0.05)
        t["w0"] = pc()
        if op == "append":
            log.append(1, None)
        elif op == "len":
            len(log)
        else:
            log.retired_queue_len

    def ticker():                               # an unrelated pure-Python thread
        started.wait()
        worst, last = 0.0, pc()
        while not done.is_set():
            now = pc()
            worst, last = max(worst, now - last), now
        t["gap"] = max(worst, pc() - last)

    def collector():                            # an unrelated gc.collect(): stops the world on 3.14t
        started.wait()
        time.sleep(0.1)
        t["g0"] = pc()
        gc.collect()
        t["g1"] = pc()

    for th in [spawn(f, daemon=False) for f in (worker, waiter, ticker, collector)]:
        th.join()
    del os.environ["TL_PY_TEST_CALL_HOLD_US"]
    log.close()
    return t


@probe("F-002", needs="hooks")
def stall(run, n=100_000):                      # f001-variant e1_gil_stall.py
    bad, worst = [], 0.0
    # A second writer next to another thread's long call is outside the single-writer contract: it waits for the
    # call, and on GIL builds it waits holding the GIL, as in 1.4.0 (an attached wait cannot be starved, F-002's
    # design), so the unrelated thread stalls by design. Only a free-threaded build, where it waits detached, checks it.
    for op in ("len", "retired_queue_len") + (("append",) if FT else ()):
        t = stall_once(op, n)
        if not t["c0"] < t["w0"] < t["c1"]:
            return emit(False, f"trigger not reached ({op}): the engine call ended first")
        ratio = t["gap"] / (t["c1"] - t["c0"])
        worst = max(worst, ratio)
        if ratio > STALL:
            bad.append(f"{op}: an unrelated thread stalled {ratio:.2f}x the engine call")
        if t["g1"] >= t["c1"]:
            bad.append(f"{op}: gc.collect() waited for the engine call")
    emit(not bad, "; ".join(bad) or f"worst stall {worst:.3f}x the engine call; gc.collect() never waited")


@probe("F-001,F-167")
def stw(run, seconds=3.0):                      # verify-f001-variant mix_gc2.py and e2_ft_deadlock.py
    log, c = Timelog(busy_policy="silent"), {"read": 0, "gc": 0}

    def appender(k):
        def go(stop):
            t = k * 10**12
            while not stop.is_set():
                log.append(t, object())
                t += 1
        return go

    def bulker(stop):
        t = 5 * 10**15
        while not stop.is_set():
            log.bulk_append(array("q", range(t, t + 500)), [object() for _ in range(500)])
            t += 500

    def reader(kind):
        def go(stop):
            i = kind
            while not stop.is_set():
                if kind == 0:
                    len(log)
                elif kind == 1:
                    for _ in log.range(i * 1000, i * 1000 + 64):
                        pass
                    i = (i + 7919) % 10**6
                else:
                    log.min_ts()
                c["read"] += 1
        return go

    def getter(stop):
        while not stop.is_set():
            log.retired_queue_len
            log.alloc_failures

    def flusher(stop):
        k = 0
        while not stop.is_set():
            log.delete_range(-(1 << 62), 1 << 62)
            log.flush()
            k += 1
            if k % 8 == 0:
                log.compact()

    def collector(stop):
        while not stop.is_set():
            gc.collect()
            c["gc"] += 1

    stop, stalls, prev = threading.Event(), 0, -1
    fns = [appender(0), appender(1), bulker, reader(0), reader(0), reader(1), reader(1), reader(2), getter, flusher,
           collector]
    ths = [spawn(f, stop, daemon=False) for f in fns]
    for _ in range(int(seconds / 0.5)):
        time.sleep(0.5)
        stalls += c["read"] == prev
        prev = c["read"]
    stop.set()
    for th in ths:
        th.join()
    log.close()
    if c["gc"] == 0:
        return emit(False, "trigger not reached: no collection ran")
    emit(stalls == 0, f"{stalls} half-second periods without a read; {c['gc']} collections")


# --- holds: pin_lock's longest hold must not grow with the nodes or the readers (F-167 acceptance, F-171) ------------

def hold_blocked(n):                            # scratchpad rv-cp1-b r6_pin_exit_stall.py
    log = Timelog(maintenance="disabled", busy_policy="silent")
    log.bulk_append(array("q", range(n)), [object() for _ in range(n)])
    reader = iter(log[0:1])                     # opened after the inserts: its pin blocks their release
    log.delete_range(0, n)
    log._lock_stats(True)
    log.flush()                                 # drops the n records; the drain gates n nodes, all blocked
    gate, pending = log._lock_stats(True)["pin_lock"][1], log.retired_queue_len
    reader.close()                              # the pin exit hands the n blocked nodes over
    leave, left = log._lock_stats(True)["pin_lock"][1], log.retired_queue_len
    log.close()
    if pending != n or left != 0:
        raise SystemExit(f"trigger not reached: {pending} of {n} nodes blocked, {left} left after the exit")
    return gate, leave


@probe("F-167", needs="hooks")
def hold_gate(run):
    small, big = (min(hold_blocked(n)[0] for _ in range(3)) for n in (10_000, 1_000_000))
    emit(big < HOLD * small, f"a drain gating 1M nodes holds pin_lock {big / small:.2f}x as long as one gating "
                             f"10k ({big / 1e3:.0f} us CPU)")


@probe("F-171", needs="hooks")
def hold_exit(run):
    small, big = (min(hold_blocked(n)[1] for _ in range(3)) for n in (10_000, 1_000_000))
    emit(big < HOLD * small, f"a reader exit with 1M blocked nodes holds pin_lock {big / small:.2f}x as long as one "
                             f"with 10k ({big / 1e3:.0f} us CPU)")


def hold_young(readers, n=100_000):             # scratchpad rv-cp1-b r15b_gate_walk.py
    log = Timelog(busy_policy="silent")
    log.stop_maintenance()
    log.bulk_append(array("q", range(n)), [object() for _ in range(n)])
    log.flush()
    log.delete_range(0, n)
    log.flush()
    log.compact()                               # requested only: the worker is stopped
    log.start_maintenance()                     # the worker compacts and drops the n records; nobody drains
    end = time.monotonic() + 30
    while log.retired_queue_len < n and time.monotonic() < end:
        time.sleep(0.01)
    pending = log.retired_queue_len
    its = [iter(log[n:n + 1]) for _ in range(readers)]   # younger than every node: the gate walks past them
    log._lock_stats(True)
    log.append(n + 5, None)                     # one drain gates the n nodes
    hold, left = log._lock_stats(True)["pin_lock"][1], log.retired_queue_len
    for it in its:
        it.close()
    log.close()
    if pending != n or left != 0:
        raise SystemExit(f"trigger not reached: {pending} of {n} nodes pending, {left} left after the drain")
    return hold


@probe("F-167,F-171", needs="hooks")
def hold_readers(run):
    small, big = hold_young(1), hold_young(1000)
    emit(big < HOLD_READERS * small, f"a drain with 1,000 open readers holds pin_lock {big / small:.2f}x as long as "
                                     f"with one ({big / 1e3:.0f} us CPU)")


# --- exactly once: every payload released once, none leaked, under every thread kind (f001-variant d4_stress.py) ---

@probe("F-167")
def exact_once(run, seconds=3.0):
    seed = int(run)
    maint = ("background", "disabled")[seed % 2]

    class P:
        __slots__ = ("ts", "__weakref__")

        def __init__(self, ts):
            self.ts = ts

    sent = [object() for _ in range(4)]          # shared payloads, stored many times
    rc0 = [sys.getrefcount(sent[i]) for i in range(4)]
    refs, sent_of, alive, errors, top, n_live = {}, {}, bytearray(1 << 22), [], [1], [0]

    def check(t, o, where):
        i = sent_of.get(t)
        if (o is not sent[i]) if i is not None else (type(o) is not P or o.ts != t):
            errors.append(f"{where}: ts={t} got {type(o).__name__}")

    log = Timelog(maintenance=maint, busy_policy="silent", memtable_max_bytes=256 * 1024)
    parked = log.range(0, 1 << 62)               # a reader parked from the start to the end

    def writer(stop):
        rnd, ts = random.Random(seed), 1
        while not stop.is_set() and ts < len(alive) - 5000:
            batch = list(range(ts, ts + 256))
            ts += 256
            rnd.shuffle(batch)
            objs = []
            for t in batch:
                if rnd.random() < 0.02:
                    sent_of[t] = rnd.randrange(4)
                    objs.append(sent[sent_of[t]])
                else:
                    objs.append(P(t))
                    refs[t] = weakref.ref(objs[-1])
            k = rnd.random()
            if k < 0.3:
                for t, o in zip(batch, objs):
                    log.append(t, o)
            elif k < 0.6:
                log.extend(list(zip(batch, objs)))
            else:
                log.bulk_append(array("q", batch), objs)
            for t in batch:
                alive[t] = 1
            n_live[0] += len(batch)
            top[0] = ts
            if rnd.random() < 0.5 and ts > 3000:
                a = rnd.randrange(1, ts - 1000)
                b = a + rnd.randrange(1, 700)
                log.delete_range(a, b)
                for t in range(a, b):
                    if alive[t]:
                        alive[t] = 0
                        n_live[0] -= 1
            r = rnd.random()
            if r < 0.08:
                log.flush()
            elif maint == "disabled" and r < 0.12:
                log.compact()
                log.maint_step()

    def reader(kind):
        def go(stop):
            rnd = random.Random(seed * 100 + kind)
            while not stop.is_set():
                if top[0] < 600:
                    time.sleep(0.001)
                    continue
                a = rnd.randrange(1, top[0])
                b = a + rnd.randrange(1, 3000)
                if kind == 0:
                    with log.range(a, b) as it:
                        for j, (t, o) in enumerate(it):
                            check(t, o, "range")
                            if j == 50 and rnd.random() < 0.1:
                                time.sleep(0.003)          # hold the pin
                else:
                    for sp in log.views(a, b):
                        with sp.timestamps as mv:
                            tsl = mv.tolist()
                        for t, o in zip(tsl, sp.objects()):
                            check(t, o, "span")
                        sp.close()
        return go

    def getter(stop):
        while not stop.is_set():
            log.retired_queue_len
            len(log)
            (top[0] // 2) in log
            log.min_ts()
            log.stats()

    def collector(stop):
        class Node:
            def __init__(self):
                self.me = self
        while not stop.is_set():
            for _ in range(300):
                Node()
            gc.collect()
            time.sleep(0.01)

    run_for(seconds, writer, reader(0), reader(1), getter, collector)
    try:
        log.close()
        errors.append("close() with a parked reader was accepted")
    except TimelogError:
        pass
    parked.close()
    log.flush()
    live = [t for t in range(1, top[0]) if alive[t]]
    if any(t in refs and refs[t]() is None for t in live):
        errors.append("over-release: a live record's payload was freed")
    if [t for t, _ in log.all()] != live:
        errors.append("full scan != model")
    if len(log) != n_live[0]:
        errors.append(f"len {len(log)} != model {n_live[0]}")
    log.close()
    gc.collect()
    leaked = sum(r() is not None for r in refs.values())
    if leaked:
        errors.append(f"{leaked} payloads alive after close")
    rc = [sys.getrefcount(sent[i]) - rc0[i] for i in range(4)]
    if any(rc):
        errors.append(f"shared payload refcount deltas {rc}")
    emit(not errors, "; ".join(errors[:5]) or f"seed {seed} {maint}: {len(refs)} payloads, model == log, no leak")


# --- driver -------------------------------------------------------------------------------------------------------

def run_one(name, run):
    _, _, needs, timeout, env = PROBES[name]
    if needs == "hooks" and not HOOKS:
        return "SKIP", "needs a -DTL_PY_MODULE_TEST_HOOKS build (its seams and Timelog._lock_stats)"
    if needs == "gil" and FT:
        return "SKIP", "no GIL: a convoy needs threads queued for the GIL"
    env = {**os.environ, **env, **({"PYTHON_GIL": "0"} if FT else {})}
    try:
        p = subprocess.run([sys.executable, os.path.abspath(__file__), "--child", name, str(run)],
                           capture_output=True, text=True, env=env, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return "FAIL", f"hung: no exit within {timeout} s"
    lines = [ln for ln in p.stdout.splitlines() if ln.startswith("{")]
    if p.returncode != 0 or not lines:
        return "FAIL", f"rc={p.returncode}: {(p.stderr.strip() or p.stdout.strip())[-400:]}"
    r = json.loads(lines[-1])
    return ("PASS" if r["ok"] else "FAIL"), r["detail"]


def main():
    if sys.argv[1:2] == ["--child"]:
        PROBES[sys.argv[2]][0](sys.argv[3])
        return 0
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--runs", type=int, default=20)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--only", default="")
    ap.add_argument("--skip", default="")
    a = ap.parse_args()
    only, skip = [s for s in a.only.split(",") if s], [s for s in a.skip.split(",") if s]
    names = [n for n in PROBES if (not only or n.startswith(tuple(only))) and not (skip and n.startswith(tuple(skip)))]
    print(f"lock_probes: python {sys.version.split()[0]} {'free-threaded' if FT else 'GIL'}"
          f"{', test hooks' if HOOKS else ''}; {a.runs} runs of {len(names)} probes, {a.jobs} at a time", flush=True)
    def one(job):
        status, detail = run_one(*job)
        print(f"    {job[0]} run {job[1]}: {status} {detail}", flush=True)   # every run, for the margins
        return job[0], status, detail
    with ThreadPoolExecutor(a.jobs) as ex:
        out = list(ex.map(one, [(n, r) for r in range(a.runs) for n in names]))
    failed = []
    for n in names:
        rs = [(s, d) for m, s, d in out if m == n]
        counts = {s: sum(x == s for x, _ in rs) for s in ("PASS", "FAIL", "SKIP")}
        bad = [d for s, d in rs if s == "FAIL"]
        if bad:
            failed.append(n)
        tally = " ".join(f"{s} {c}" for s, c in counts.items() if c)
        print(f"  {n:18s} {PROBES[n][1]:12s} {tally:16s} {bad[0] if bad else rs[-1][1]}")
    print("RESULT:", f"FAIL ({', '.join(failed)})" if failed else "PASS")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
