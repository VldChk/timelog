#!/usr/bin/env python3
"""The API micro-benchmark behind the tables of docs/performance.md (F-057), on the timelog on sys.path, else on this
checkout's python/, with its staged extension.

    python3 demo/bench_api.py [--n 200000] [--runs 10] [--warmups 3] [--cpu CORE]

Nanoseconds through the Python facade, in each row's unit, the loop's own cost included: the median and the MAD of --runs
runs, after --warmups runs it discards. It prints a Markdown table and its provenance line. Compare two runs only when their
provenance matches (docs/PERFORMANCE_METHODOLOGY.md, section 2), and judge a regression with benchmarks/ab.py.

Writes and deletes run on a fresh log of the default configuration, busy_policy="silent". With --cpu the main thread
stays on that core and the maintenance worker off it. Reads run on a manual log compacted into L1, their best case:
each L0 segment and memtable run that can hold a key adds a search. The point, equal and range rows create and drop an
iterator and read no record, as the rows of the v1.3 table did. A row whose log does not hold what it should stops the run.
"""
from __future__ import annotations

import argparse
import array
import datetime
import gc
import hashlib
import os
import platform
import random
import re
import statistics
import subprocess
import sys
import sysconfig
import time
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "python"))

import timelog  # noqa: E402
from timelog import Timelog  # noqa: E402

pc = time.perf_counter_ns


def key_orders(n: int) -> dict[str, list[int]]:
    """Read keys in both orders. Sequential keys walk the pages in order; random ones are the case a cache does not
    help."""
    count = n // 2
    rng = random.Random(2)
    return {"sequential": list(range(n // 4, n // 4 + count)), "random": [rng.randrange(n - 32) for _ in range(count)]}


def build_line(cpu) -> str:
    """Everything a comparison must match but the run's own size and repeats."""
    def git(*args: str) -> str:
        try:
            return subprocess.run(["git", "-C", str(Path(__file__).parent), *args], capture_output=True, text=True).stdout.strip()
        except OSError:  # no git on this machine
            return ""

    head = git("rev-parse", "--short", "HEAD")
    commit = head + ("+dirty" if head and git("status", "--porcelain", "--untracked-files=no") else "") or "unknown"
    try:
        cpuinfo = Path("/proc/cpuinfo").read_text().splitlines()
    except OSError:
        cpuinfo = []
    model = next((s.split(":", 1)[1].strip() for s in cpuinfo if s.startswith("model name")), platform.processor())
    command = " ".join(["python3", *sys.argv])
    so = Path(timelog._timelog.__file__).read_bytes()
    asserts = "on" if re.search(rb"__assert_fail|__assert_rtn|_wassert", so) else "off"  # no NDEBUG: a Debug build, slow
    date = datetime.datetime.now(datetime.timezone.utc).date().isoformat()
    return (f"harness commit {commit}, timelog {timelog.__version__} from {Path(timelog.__file__).parent}, "
            f"extension sha256 {hashlib.sha256(so).hexdigest()[:12]}, asserts {asserts}, "
            f"Python {platform.python_version()}{' free-threaded' if sysconfig.get_config_var('Py_GIL_DISABLED') else ''}, "
            f"{platform.system()} {platform.machine()}, CPU {(model or 'unknown').replace(',', ' ')}, "
            f"pinned core {'none' if cpu is None else cpu}, date {date}, command `{command}`")


def unit(label: str) -> str:
    if label.startswith(("`bulk_append", "`extend")):
        return "ns per record"
    return "ns per iterator, no record read" if label.startswith(("`point", "`equal", "`range")) else "ns per call"


def rows(a: argparse.Namespace) -> dict:
    """Row label -> one run, returning ns in the row's unit."""
    n, allowed = a.n, os.sched_getaffinity(0) if a.cpu is not None else None
    objs = [{"i": i} for i in range(n)]
    ts_list = list(range(n))
    ts_buf = array.array("q", ts_list)

    def fresh() -> Timelog:
        """A thread takes its creator's affinity, so the worker starts off the pinned core."""
        if a.cpu is None:
            return Timelog(busy_policy="silent")
        os.sched_setaffinity(0, (allowed - {a.cpu}) or allowed)
        try:
            return Timelog(busy_policy="silent")
        finally:
            os.sched_setaffinity(0, {a.cpu})

    def write(body, count: int = n, loaded: bool = False):
        def run() -> float:
            log = fresh()
            if loaded:
                log.bulk_append(ts_buf, objs)
                log.flush()
            t0 = pc()
            body(log)
            dt = pc() - t0
            if len(log) != (n - count if loaded else n):  # a load leaves n records, each delete row removes count of them
                sys.exit(f"a write row measured nothing: {len(log)} records")
            log.close()
            return dt / count
        return run

    def append_obj(log):
        ap = log.append
        for o in objs:
            ap(o)

    def append_ts_obj(log):
        ap = log.append
        for i in ts_list:
            ap(i, objs[i])

    def append_obj_ts(log):
        ap = log.append
        for i in ts_list:
            ap(objs[i], ts=i)

    def delete_range(count: int):
        def body(log):
            dr = log.delete_range
            for k in range(count):
                dr(2 * k + 1, 2 * k + 2)
        return write(body, count, loaded=True)

    def delete_before(log):
        db = log.delete_before
        for k in range(1, n // 10 + 1):
            db(k)

    table = {
        "`append(obj)`": write(append_obj),
        "`append(ts, obj)`": write(append_ts_obj),
        "`append(obj, ts=...)`": write(append_obj_ts),
        "`bulk_append(array('q'), list)`": write(lambda log: log.bulk_append(ts_buf, objs)),
        "`extend(zip(ts, objs))`": write(lambda log: log.extend(zip(ts_list, objs))),
    }
    for count in (n // 200, n // 20, n // 2):
        table[f"`delete_range(t1, t2)`, first {count:,}"] = delete_range(count)
    table["`delete_before(ts)`"] = write(delete_before, n // 10, loaded=True)

    log = Timelog(maintenance="disabled", busy_policy="flush")
    log.bulk_append(ts_buf, objs)
    log.flush()
    log.compact()
    while log.maint_step():
        pass
    if log.stats()["storage"]["segments_l0"] != 0:
        sys.exit("the read rows need a compacted log: L0 segments remain")
    k = n // 2
    if (len(log), list(log.point(k)), list(log.equal(k)), log.next_ts(k), len(list(log.range(k, k + 10)))) != (
            n, [(k, objs[k])], [(k, objs[k])], k + 1, 10):
        sys.exit("the read rows need a log that holds every record")

    def read(call, keys: list[int]):
        def run() -> float:
            t0 = pc()
            for k in keys:
                call(k)
            return (pc() - t0) / len(keys)
        return run

    def range_create(keys: list[int]):
        rng = log.range

        def run() -> float:  # no lambda: its call would count as the iterator's cost
            t0 = pc()
            for k in keys:
                rng(k, k + 10)
            return (pc() - t0) / len(keys)
        return run

    for order, keys in key_orders(n).items():
        table[f"`point(ts)`, {order} keys"] = read(log.point, keys)
        table[f"`equal(ts)`, {order} keys"] = read(log.equal, keys)
        table[f"`next_ts(ts)`, {order} keys"] = read(log.next_ts, keys)
        table[f"`range(t1, t2)`, {order} keys"] = range_create(keys)
    return table


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--n", type=int, default=200_000, help="records (at least 200)")
    ap.add_argument("--runs", type=int, default=10, help="measured runs per row")
    ap.add_argument("--warmups", type=int, default=3, help="discarded runs per row")
    ap.add_argument("--cpu", type=int, help="pin the main thread to this core (Linux)")
    a = ap.parse_args()
    if a.n < 200 or a.runs < 1 or a.warmups < 0:
        ap.error("--n needs at least 200, --runs at least 1")
    table = rows(a)  # before pinning: the load and the compaction are not measured
    if a.cpu is not None:
        os.sched_setaffinity(0, {a.cpu})
    print("| Operation | Unit | Median | MAD |\n|---|---|---:|---:|")
    for label, run in table.items():
        samples = []
        for i in range(a.warmups + a.runs):
            gc.collect()
            ns = run()
            if i >= a.warmups:
                samples.append(ns)
        mid = statistics.median(samples)
        print(f"| {label} | {unit(label)} | {mid:.1f} | {statistics.median(abs(s - mid) for s in samples):.1f} |", flush=True)
    print()
    print(f"Provenance: {build_line(a.cpu)}, N={a.n}, median of {a.runs} runs, {a.warmups} warm-ups.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
