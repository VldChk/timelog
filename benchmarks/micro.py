#!/usr/bin/env python3
"""Binding micro-benchmarks for interleaved A/B runs (benchmarks/ab.py), on the timelog package found on sys.path.

    python3 benchmarks/micro.py --list     one line per benchmark: <name> <findings> <unit>
    python3 benchmarks/micro.py <name>     run it and print one number, lower is better (SKIP when not applicable)

Each benchmark is tagged with the review finding(s) it measures; shapes follow the review's harnesses
(review-scratch/perf/retired.py, ft_scale.py, bpstall.py, tomb.py, sparse.py; sec/pin_leak_bg.py).
ab.py runs these against every tag from v1.4.0 on, so they use v1.4.0's facade; a benchmark of a newer method returns
ABSENT where the method is missing (printed "SKIP absent": ab.py reports the benchmark as new).
"""
import array
import gc
import os
import statistics
import subprocess
import sys
import sysconfig
import threading
import time
import weakref

from timelog import Timelog

pc = time.perf_counter
BENCH = {}
ABSENT = "absent"


def gil_off():
    """Whether the GIL is off. On a free-threaded build a GIL that is on was asked for by the module (a lost
    Py_mod_gil slot): an error, not a SKIP that ab.py would drop (F-184)."""
    if not getattr(sys, "_is_gil_enabled", lambda: True)():
        return True
    if sysconfig.get_config_var("Py_GIL_DISABLED"):
        raise SystemExit("the GIL is enabled on a free-threaded build: the module re-enabled it")
    return False


def bench(tags, unit):
    def reg(fn):
        BENCH[fn.__name__] = (tags, unit, fn)
        return fn
    return reg


class P:
    """A payload that can be counted: alive while the binding still holds it."""
    __slots__ = ("__weakref__",)


def manual(**kw):
    return Timelog(maintenance="disabled", busy_policy="flush", **kw)


def settle(log):
    log.flush()
    log.compact()
    while log.maint_step():
        pass


def ints(n, start=0):
    return array.array("q", range(start, start + n))


@bench("F-092,F-152,F-167,F-173,F-002", "ns/op")
def py_append():
    log, objs = manual(memtable_max_bytes=64 << 20), [P() for _ in range(200_000)]
    ap = log.append
    t0 = pc()
    for i, o in enumerate(objs):
        ap(i, o)
    return (pc() - t0) / len(objs) * 1e9


@bench("F-107", "ns/op")
def py_setitem():
    log, objs = manual(memtable_max_bytes=64 << 20), [P() for _ in range(200_000)]
    t0 = pc()
    for i, o in enumerate(objs):
        log[i] = o
    return (pc() - t0) / len(objs) * 1e9


@bench("F-092,F-091,F-152,F-107,F-173", "ns/record")
def py_extend():
    log, pairs = manual(memtable_max_bytes=64 << 20), [(i, P()) for i in range(200_000)]
    t0 = pc()
    log.extend(pairs)
    return (pc() - t0) / len(pairs) * 1e9


@bench("F-092,F-152,F-167,F-173", "ns/record")
def py_bulk_append():
    log, objs = manual(memtable_max_bytes=64 << 20), [P() for _ in range(500_000)]
    ts = ints(len(objs))
    t0 = pc()
    log.bulk_append(ts, objs)
    return (pc() - t0) / len(objs) * 1e9


@bench("F-002", "ms")
def py_read_in_flush():
    """The slowest retired_queue_len read of a thread while the main thread runs one flush() of 2M records:
    1.4.0 held core_lock across the detached flush, so the read waited for the whole call."""
    n = 2_000_000
    log, worst, stop, ready = manual(memtable_max_bytes=1 << 30), [0.0], threading.Event(), threading.Event()
    log.bulk_append(ints(n), [1.0] * n)

    def reader():
        ready.set()
        while not stop.is_set():
            a = pc()
            _ = log.retired_queue_len
            worst[0] = max(worst[0], pc() - a)
    th = threading.Thread(target=reader)
    th.start()
    ready.wait()
    log.flush()
    stop.set()
    th.join()
    log.close()
    return worst[0] * 1e3


@bench("F-003", "ms")
def py_bp_stall():
    """The longest stall of an unrelated thread while a writer outpaces the background worker (shuffled batches,
    review-scratch/perf/bpstall.py random): with a GIL a pure-Python ticker's longest gap, free-threaded the longest
    gc.collect(). 1.4.0 waited for backpressure relief inside the write call, holding the GIL and core_lock."""
    import gc
    import random
    n, chunk, ft = 1_000_000, 1_000, gil_off()
    ts = ints(n)
    random.Random(5).shuffle(ts)
    log, worst, stop = Timelog(busy_policy="silent", memtable_max_bytes=64 << 10), [0.0], threading.Event()

    def watcher():
        last = pc()
        while not stop.is_set():
            if ft:
                a = pc()
                gc.collect()
                worst[0] = max(worst[0], pc() - a)
                time.sleep(0.001)
            else:
                now = pc()
                worst[0], last = max(worst[0], now - last), now
    th = threading.Thread(target=watcher)
    th.start()
    for i in range(0, n, chunk):
        log.bulk_append(ts[i:i + chunk], [1.0] * chunk)
    stop.set()
    th.join()
    log.close()
    return worst[0] * 1e3


def loaded(n=100_000, **kw):
    log = manual(memtable_max_bytes=64 << 20, **kw)
    log.bulk_append(ints(n), [1.0] * n)
    settle(log)
    return log


@bench("F-152,F-089,F-167", "us/op")
def py_iter_small():
    log, q = loaded(), 20_000
    t0 = pc()
    for k in range(0, 5 * q, 5):
        for _ in log[k:k + 10]:
            pass
    return (pc() - t0) / q * 1e6


@bench("F-096", "ns/row")
def py_next_batch():
    """next_batch(4096) through 100,000 rows, 10 times: F-096 allocates for the rows returned and must keep 1.4.0's
    per-row cost at this batch size (the brief's gate: within 5 %)."""
    log = loaded()
    t0 = pc()
    for _ in range(10):
        it = log[:]
        while it.next_batch(4096):
            pass
    return (pc() - t0) / 1_000_000 * 1e9


@bench("F-152,F-167", "us/op")
def py_point():
    log, q = loaded(), 50_000
    t0 = pc()
    for k in range(q):
        it = log.point(k)
        next(it)
        it.close()
    return (pc() - t0) / q * 1e6


@bench("F-167", "us/op")
def py_min_ts():
    """A reader that opens and closes a pinned snapshot: two pin_lock holds per call."""
    log, q = loaded(), 50_000
    t0 = pc()
    for _ in range(q):
        log.min_ts()
    return (pc() - t0) / q * 1e6


@bench("F-049", "us/op")
def py_contains():
    log, q = loaded(), 50_000
    t0 = pc()
    for k in range(q):
        if k not in log:
            raise SystemExit("missing record")
    return (pc() - t0) / q * 1e6


def many_l1(n=20_000):
    log = manual(memtable_max_bytes=64 << 20, window_size=1)
    log.bulk_append(ints(n), [1.0] * n)
    settle(log)
    return log


@bench("F-089", "us/op")
def py_len_l1():
    log, q = many_l1(), 200
    t0 = pc()
    for _ in range(q):
        len(log)
    return (pc() - t0) / q * 1e6


@bench("F-228", "us/op")
def py_views_late_l1():
    """views() over the last two of 20,000 one-record L1 windows: the span read seeks the first L1 segment that reaches
    t1; 1.4.0 stepped over every earlier one (F-228)."""
    log, q, n = many_l1(), 2_000, 20_000
    t0 = pc()
    for _ in range(q):
        with log.views(n - 2, n) as spans:
            for span in spans:
                span.close()
    return (pc() - t0) / q * 1e6


@bench("F-089", "us/op")
def py_iter_l1():
    log, q = many_l1(), 2_000
    t0 = pc()
    for k in range(q):
        log[k:k + 1].close()
    return (pc() - t0) / q * 1e6


@bench("F-089", "us/op")
def py_since_l1():
    """An unbounded iterator, log[k:], created and closed at 20,000 L1 segments: 1.4.0 also counted every segment
    from k on at creation (len() counts on first use since F-089), and the plan's per-segment sources are the core's
    half of F-089."""
    log, q = many_l1(), 200
    t0 = pc()
    for k in range(q):
        log[k:].close()
    return (pc() - t0) / q * 1e6


def retention_ticks(log, ticks, per_tick, keep=None):
    """Append per_tick fresh payloads, delete them, flush and compact; returns the weakrefs."""
    refs, t = [], 1_000
    for _ in range(ticks):
        objs = [P() for _ in range(per_tick)]
        refs += [weakref.ref(o) for o in objs]
        log.bulk_append(ints(per_tick, t), objs)
        del objs
        t += per_tick
        log.cutoff(t)
        settle(log)
        log.append(t, None)   # an engine entry point after the publish: drains what may be released
    return refs


@bench("F-152", "ns/payload")
def py_retire():
    log = manual()
    t0 = pc()
    retention_ticks(log, 5, 20_000)
    return (pc() - t0) / 100_000 * 1e9


@bench("F-152", "payloads")
def py_parked_reader():
    log = manual()
    log.append(0, 1.0)
    it = iter(log[0:1])   # parked reader, never advanced
    refs = retention_ticks(log, 5, 20_000)
    alive = sum(r() is not None for r in refs)
    it.close()
    return float(alive)


@bench("F-170", "B/record")
def py_retained_bytes():
    """Heap bytes per removed record that a parked reader keeps back: one shared mortal payload stored many times,
    so the reader blocks every removed record of it. glibc's mallinfo2: the retired nodes are libc allocations (32 B
    per record in v1.4.0, 48 in CP1, 32 again after F-170). SKIP without glibc 2.33."""
    import ctypes
    try:
        mallinfo2 = ctypes.CDLL(None).mallinfo2
    except (OSError, AttributeError):
        return None

    class Info(ctypes.Structure):
        _fields_ = [(f, ctypes.c_size_t) for f in ("arena", "ordblks", "smblks", "hblks", "hblkhd", "usmblks",
                                                     "fsmblks", "uordblks", "fordblks", "keepcost")]
    mallinfo2.restype = Info
    log, shared, t, n = manual(), P(), 1, 100_000
    log.append(0, shared)
    it = iter(log[0:1])   # parked, opened after the payload's first insert
    settle(log)
    used0, held0 = mallinfo2().uordblks, log.retired_queue_len
    for _ in range(4):
        log.bulk_append(ints(n, t), [shared] * n)
        t += n
        log.cutoff(t)
        settle(log)
    held = log.retired_queue_len - held0
    used = mallinfo2().uordblks - used0
    it.close()
    log.close()
    return used / held


@bench("F-095,F-194", "B/payload")
def py_payload_bytes():
    """Resident bytes per distinct payload: the RSS growth of a bulk_append of 1M distinct objects, no deletes, no
    maintenance: the payload table plus the engine's 16 B per record (review probe livetable_mem.py: 1.4.0 124 B at
    2M). SKIP without /proc/self/statm."""
    if not os.path.exists("/proc/self/statm"):
        return None

    def rss():
        with open("/proc/self/statm") as f:
            return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")

    n = 1_000_000
    objs, ts = [object() for _ in range(n)], ints(n)
    gc.collect()
    r0 = rss()
    log = manual(memtable_max_bytes=1 << 30)
    log.bulk_append(ts, objs)
    per = (rss() - r0) / n
    log.close()
    return per


@bench("F-105", "x list")
def py_gc_payloads():
    """A full collection with 1M dicts held by a log, as a multiple of the same dicts held by a list in creation order:
    created first, then bulk-loaded (review PERF-8: 11.7x on 3.14.6 in 1.4.0, which visited them in address-hash
    order). The median of 5 collections each."""
    def collect():
        gc.collect()
        times = []
        for _ in range(5):
            t0 = pc()
            gc.collect()
            times.append(pc() - t0)
        return statistics.median(times)

    n = 1_000_000
    objs = [{} for _ in range(n)]
    in_list = collect()
    log = manual()
    log.bulk_append(ints(n), objs)
    del objs
    in_log = collect()
    log.close()
    return in_log / in_list


@bench("F-171", "ms")
def py_limited_first_drain():
    """The first append after the worker removed 500k payloads, with drain_batch_limit=100: CP1 gated the whole backlog
    there (r11b_drain_limit_bg.py: 64 ms for 2M); it gates one 4096-payload chunk now."""
    log, n = Timelog(busy_policy="silent", drain_batch_limit=100), 500_000
    log.stop_maintenance()   # nothing retires or drains until the timed call
    log.bulk_append(ints(n), [P() for _ in range(n)])
    log.flush()
    log.delete_range(0, n)
    log.flush()
    log.compact()
    log.start_maintenance()   # the worker compacts and retires the n payloads; no drain runs
    end = time.monotonic() + 60
    while log.retired_queue_len < n and time.monotonic() < end:
        time.sleep(0.01)
    t0 = pc()
    log.append(n + 1, None)
    dt = pc() - t0
    log.close()
    return dt * 1e3


@bench("F-171", "ms")
def py_reader_exit_stall():
    """Free-threaded only: another thread's longest len(log) while a reader that blocks 1M removed payloads closes
    (r6_pin_exit_stall.py; CP1: the exit walked them under pin_lock, 4 ms against 0.05 in 1.4.0). With a GIL the
    closing thread holds it throughout, so the number would be the whole close."""
    if not gil_off():
        return None
    log, n = manual(), 1_000_000
    log.bulk_append(ints(n), [P() for _ in range(n)])
    reader = iter(log[0:1])   # opened after the inserts: blocks their release
    log.delete_range(0, n)
    log.flush()               # its drain blocks the n payloads on the reader
    stop, worst = threading.Event(), [0.0]

    def probe():
        while not stop.is_set():
            t0 = pc()
            len(log)
            worst[0] = max(worst[0], pc() - t0)
    th = threading.Thread(target=probe)
    th.start()
    time.sleep(0.2)
    worst[0] = 0.0
    reader.close()
    stop.set()
    th.join()
    log.close()
    return worst[0] * 1e3


@bench("F-108,F-171", "ms")
def py_drain_pause():
    log, n = manual(), 200_000
    log.bulk_append(ints(n), [P() for _ in range(n)])
    log.flush()
    it = iter(log[0:10])   # reader pin held across the delete and its compaction
    log.cutoff(n)
    settle(log)
    t0 = pc()
    it.close()   # the release of every retired payload happens here
    return (pc() - t0) * 1e3


@bench("F-102", "us/op")
def py_tomb_iter():
    log, q = loaded(200_000), 5_000
    for k in range(10_000):
        del log[20 * k + 7]
    t0 = pc()
    for k in range(0, 40 * q, 40):
        for _ in log[k:k + 10]:
            pass
    return (pc() - t0) / q * 1e6


@bench("F-164", "ns/op")
def py_ft_scale():
    """Point reads on one log, one reader per core this run may use (ab.py pins two): more readers than cores would
    time-slice instead of scaling (cp0-c-13)."""
    if not gil_off():
        return None
    threads = len(os.sched_getaffinity(0))
    log, counts, stop = loaded(), [0] * threads, threading.Event()

    def reader(i):
        k, n = i, 0
        while not stop.is_set():
            log.point(k % 100_000).close()
            k += 7
            n += 1
        counts[i] = n
    ths = [threading.Thread(target=reader, args=(i,)) for i in range(threads)]
    t0 = pc()
    for t in ths:
        t.start()
    time.sleep(0.5)
    stop.set()
    for t in ths:
        t.join()
    return (pc() - t0) / sum(counts) * 1e9


@bench("F-043,F-001,F-092", "ns/op")
def py_rw_append():
    """Append cost next to a thread polling point(); before F-043 each fresh snapshot copied the memtable under
    writer_mu, now it shares the in-order run and the pending deletes.
    Free-threaded only (bpstall.py point mode on 3.14t, as the perf plan runs it). With a GIL the number is
    the 5 ms switch interval plus scheduler wake-up latency, not F-043."""
    if not gil_off():
        return None
    log, stop, n = Timelog(busy_policy="silent"), threading.Event(), 100_000   # defaults: background maintenance

    def reader():
        while not stop.is_set():
            log.point(12_345).close()
    th = threading.Thread(target=reader)
    th.start()
    ap = log.append
    t0 = pc()
    for t in range(n):
        ap(t, 7)
    dt = pc() - t0
    stop.set()
    th.join()
    log.close()
    return dt / n * 1e9


@bench("F-122", "ms")
def py_import():
    """import timelog in a fresh interpreter, timed inside it (start-up excluded); the median of 11 children."""
    code = "import time; t0 = time.perf_counter(); import timelog; print(time.perf_counter() - t0)"
    return statistics.median(float(subprocess.run([sys.executable, "-c", code], capture_output=True, text=True,
                                                  check=True).stdout) for _ in range(11)) * 1e3


def main():
    if sys.argv[1:] == ["--list"]:
        for name, (tags, unit, _) in BENCH.items():
            print(name, tags, unit)
        return 0
    if len(sys.argv) != 2 or sys.argv[1] not in BENCH:
        print(__doc__, file=sys.stderr)
        return 1
    v = BENCH[sys.argv[1]][2]()
    print("SKIP" if v is None else "SKIP absent" if v == ABSENT else f"{v:.6g}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
