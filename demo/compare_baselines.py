#!/usr/bin/env python3
"""timelog against the plain Python structures a user would otherwise write (docs/performance.md, F-151).

One (workload, structure) pair per process, each timed loop inside a function with no wrapper call in it, so neither
side pays for a method the other inlines. A cell counts what it stored or read and fails when the count is wrong: a
row that read nothing cannot publish a number.

    python demo/compare_baselines.py --smoke               2,000 records, one run per cell: does every cell work?
    python demo/compare_baselines.py --json results.json   1,000,000 records, three runs per cell, the minimum kept
    python demo/compare_baselines.py --check results.json  exit 1 if a cell is missing, failed or has no number

It imports the timelog found on sys.path: an installed package, or a staged build on PYTHONPATH.
"""

from __future__ import annotations

import argparse
import gc
import json
import os
import platform
import random
import subprocess
import sys
import time
from array import array
from bisect import bisect_left, bisect_right
from collections import deque
from operator import itemgetter
from pathlib import Path

# workload: (unit, structures). docs/performance.md has one table row per workload and one bullet per structure:
# demo/ci/check_docs_consistency.py reads this literal and holds the two together.
WORKLOADS = {
    "append": ("ns per record", ("lists", "array", "sortedkeylist", "timelog", "timelog-manual")),
    "bulk": ("ns per record", ("lists", "array", "sortedkeylist", "timelog", "timelog-manual")),
    "late": ("ns per record", ("lists", "array", "sortedkeylist", "timelog", "timelog-manual")),
    "random": ("ns per record", ("lists", "lists-sort-once", "sortedkeylist", "timelog", "timelog-manual")),
    "live": ("ns per record", ("lists", "timelog", "timelog-manual")),
    "tail": ("ns per round", ("lists", "array", "sortedkeylist", "timelog", "timelog-manual", "timelog-batch")),
    "point": ("ns per lookup", ("lists", "array", "sortedkeylist", "timelog", "timelog-manual")),
    "range": ("ns per range", ("lists", "array", "sortedkeylist", "timelog", "timelog-manual", "timelog-batch",
                               "timelog-views")),
    "scan": ("ns per row", ("lists", "array", "sortedkeylist", "timelog", "timelog-manual", "timelog-batch",
                            "timelog-views")),
    "retention": ("us per cut", ("lists", "lists-offset", "sortedkeylist", "timelog", "timelog-manual")),
    "sliding": ("ns per record", ("lists", "lists-offset", "deque", "timelog", "timelog-manual")),
    "memory": ("bytes per record", ("lists", "array", "sortedkeylist", "timelog", "timelog-manual")),
}
SCHEMA = 1
SMOKE_RECORDS = 2_000
COLUMNS = ("lists", "array", "sortedkeylist", "timelog", "timelog-manual")  # of the table; the rest go under Others
PAIRS = ("lists", "array", "lists-offset")  # two parallel sequences and bisect
STATM = Path("/proc/self/statm")
pc = time.perf_counter


def timestamps(n: int, order: str = "sorted") -> list[int]:
    ts = [i * 10 for i in range(n)]
    rng = random.Random(12345)
    if order == "random":
        rng.shuffle(ts)
    elif order == "late":  # 5 % of the records arrive up to 1,000 positions late; the rest keep their order
        due = [i + rng.randint(1, 1000) if rng.random() < 0.05 else i for i in range(n)]
        ts = [t for _, t in sorted(zip(due, ts))]
    return ts


def payloads(n: int, payload: str) -> list:
    return [None] * n if payload == "shared" else [i + 1000 for i in range(n)]


def new_pair(structure: str) -> tuple:
    return (array("q") if structure == "array" else []), []


def new_log(structure: str):
    from timelog import Timelog
    if structure == "timelog":  # the default but for "raise", which would stop the loop at the first backpressure
        return Timelog(busy_policy="silent")
    return Timelog(maintenance="disabled", busy_policy="flush")


def new_sorted():
    from sortedcontainers import SortedKeyList
    return SortedKeyList(key=itemgetter(0))


def settle(log) -> None:
    """Flush and compact until nothing is pending: the best state a log can read from."""
    log.flush()
    log.compact()
    if log.maintenance_mode == "disabled":
        while log.maint_step():
            pass
        return
    for _ in range(60_000):  # ten minutes: a compaction that never ends fails the cell
        s = log.stats()
        if s["storage"]["segments_l0"] == 0 and s["memtable"]["sealed_runs"] == 0:
            return
        time.sleep(0.01)
    raise RuntimeError("the background compaction did not settle")


def loaded(structure: str, n: int, payload: str):
    """n records in order, in the structure's best read state."""
    ts, objs = timestamps(n), payloads(n, payload)
    if structure in PAIRS:
        store = (array("q", ts) if structure == "array" else ts), objs
    elif structure == "deque":
        store = deque(zip(ts, objs))
    elif structure == "sortedkeylist":
        store = new_sorted()
        store.update(zip(ts, objs))
    else:
        store = new_log(structure)
        store.bulk_append(array("q", ts), objs)
        settle(store)
    gc.collect()
    return store


def done(seconds: float, per: int, answer: int, expected: int) -> dict:
    return {"seconds": seconds, "per": per, "answer": answer, "expected": expected, "extra": {}}


def ingest(structure: str, ts: list[int], objs: list) -> dict:
    n = len(ts)
    gc.collect()
    if structure in PAIRS:
        tsq, obq = new_pair(structure)
        ta, oa, ti, oi = tsq.append, obq.append, tsq.insert, obq.insert
        t0 = pc()
        for t, o in zip(ts, objs):
            if not tsq or t >= tsq[-1]:
                ta(t)
                oa(o)
            else:
                i = bisect_right(tsq, t)
                ti(i, t)
                oi(i, o)
        return done(pc() - t0, n, len(tsq), n)
    if structure == "lists-sort-once":
        rows: list = []
        ra = rows.append
        t0 = pc()
        for t, o in zip(ts, objs):
            ra((t, o))
        rows.sort(key=itemgetter(0))
        tsq, obq = [r[0] for r in rows], [r[1] for r in rows]
        return done(pc() - t0, n, len(tsq), n)
    if structure == "sortedkeylist":
        store = new_sorted()
        add = store.add
        t0 = pc()
        for t, o in zip(ts, objs):
            add((t, o))
        return done(pc() - t0, n, len(store), n)
    log = new_log(structure)
    ap = log.append
    t0 = pc()
    for t, o in zip(ts, objs):
        ap(t, o)
    result = done(pc() - t0, n, len(log), n)
    t1 = pc()
    settle(log)
    result["extra"]["settled_ns_per_record"] = round((pc() - t1) / n * 1e9, 2)  # what the loop left to maintenance
    return result


def w_append(structure: str, n: int, payload: str) -> dict:
    return ingest(structure, timestamps(n), payloads(n, payload))


def w_late(structure: str, n: int, payload: str) -> dict:
    return ingest(structure, timestamps(n, "late"), payloads(n, payload))


def w_random(structure: str, n: int, payload: str) -> dict:
    return ingest(structure, timestamps(n, "random"), payloads(n, payload))


def w_live(structure: str, n: int, payload: str) -> dict:
    """One record in random order, and every 100 records the objects of a random 1,000-tick range, in time order."""
    ts, objs = timestamps(n, "random"), payloads(n, payload)
    rng = random.Random(12345)
    starts = [rng.randrange(n - 200) * 10 for _ in range(n // 100 + 1)]
    rows = 0
    if structure == "lists":
        tsq, obq = [], []
        t0 = pc()
        for i, (t, o) in enumerate(zip(ts, objs)):
            k = bisect_right(tsq, t)
            tsq.insert(k, t)
            obq.insert(k, o)
            if i % 100 == 0:
                a = starts[i // 100]
                rows += len(obq[bisect_left(tsq, a):bisect_left(tsq, a + 1000)])
        stored = len(tsq)
    else:
        log = new_log(structure)
        ap = log.append
        t0 = pc()
        for i, (t, o) in enumerate(zip(ts, objs)):
            ap(t, o)
            if i % 100 == 0:
                a = starts[i // 100]
                rows += len([r[1] for r in log[a:a + 1000]])
        stored = len(log)
    return done(pc() - t0, n, stored if rows else 0, n)  # how many rows a read finds depends only on the seeds


def w_bulk(structure: str, n: int, payload: str) -> dict:
    ts, objs = timestamps(n), payloads(n, payload)
    gc.collect()
    if structure in PAIRS:
        tsq, obq = new_pair(structure)
        src = array("q", ts) if structure == "array" else ts
        t0 = pc()
        tsq.extend(src)
        obq.extend(objs)
        return done(pc() - t0, n, len(tsq), n)
    if structure == "sortedkeylist":
        store = new_sorted()
        t0 = pc()
        store.update(zip(ts, objs))
        return done(pc() - t0, n, len(store), n)
    log = new_log(structure)
    src = array("q", ts)
    t0 = pc()
    log.bulk_append(src, objs)
    result = done(pc() - t0, n, len(log), n)
    t1 = pc()
    settle(log)
    result["extra"]["settled_ns_per_record"] = round((pc() - t1) / n * 1e9, 2)
    return result


def w_tail(structure: str, n: int, payload: str) -> dict:
    """Append one record, then read the newest 100 by time."""
    store = loaded(structure, n, payload)
    rounds, base, rows = n // 10, n * 10, 0
    fresh = payloads(rounds, payload)
    if structure in PAIRS:
        tsq, obq = store
        ta, oa, bl = tsq.append, obq.append, bisect_left
        t0 = pc()
        for i, o in enumerate(fresh):
            t = base + i * 10
            ta(t)
            oa(o)
            rows += len(obq[bl(tsq, t - 990):bl(tsq, t + 1)])
    elif structure == "sortedkeylist":
        add, ir = store.add, store.irange_key
        t0 = pc()
        for i, o in enumerate(fresh):
            t = base + i * 10
            add((t, o))
            rows += len([r[1] for r in ir(t - 990, t + 1, inclusive=(True, False))])
    elif structure == "timelog-batch":
        ap, since = store.append, store.since
        t0 = pc()
        for i, o in enumerate(fresh):
            t = base + i * 10
            ap(t, o)
            it = since(t - 990)
            rows += len([r[1] for r in it.next_batch(128)])
            it.close()
    else:
        ap = store.append
        t0 = pc()
        for i, o in enumerate(fresh):
            t = base + i * 10
            ap(t, o)
            rows += len([r[1] for r in store[t - 990:t + 1]])
    return done(pc() - t0, rounds, rows, 100 * rounds)


def w_point(structure: str, n: int, payload: str) -> dict:
    store = loaded(structure, n, payload)
    rng = random.Random(12345)
    keys = [rng.randrange(n) * 10 for _ in range(n // 10)]
    hits = 0
    if structure in PAIRS:
        tsq, obq = store
        bl, br = bisect_left, bisect_right
        t0 = pc()
        for k in keys:
            hits += len(obq[bl(tsq, k):br(tsq, k)])
    elif structure == "sortedkeylist":
        ir = store.irange_key
        t0 = pc()
        for k in keys:
            hits += len([r[1] for r in ir(k, k)])
    else:
        t0 = pc()
        for k in keys:
            hits += len(store[k])
    return done(pc() - t0, len(keys), hits, len(keys))


def w_range(structure: str, n: int, payload: str) -> dict:
    """The objects of 100 rows at a random place."""
    store = loaded(structure, n, payload)
    rng = random.Random(12345)
    starts = [rng.randrange(n - 200) * 10 for _ in range(n // 50)]
    rows = 0
    if structure in PAIRS:
        tsq, obq = store
        bl = bisect_left
        t0 = pc()
        for a in starts:
            rows += len(obq[bl(tsq, a):bl(tsq, a + 1000)])
    elif structure == "sortedkeylist":
        ir = store.irange_key
        t0 = pc()
        for a in starts:
            rows += len([r[1] for r in ir(a, a + 1000, inclusive=(True, False))])
    elif structure == "timelog-batch":
        rg = store.range
        t0 = pc()
        for a in starts:
            it = rg(a, a + 1000)
            rows += len([r[1] for r in it.next_batch(128)])
            it.close()
    elif structure == "timelog-views":
        views = store.views
        t0 = pc()
        for a in starts:
            got: list = []
            for span in views(a, a + 1000):
                got.extend(span.objects().copy())
                span.close()
            rows += len(got)
    else:
        t0 = pc()
        for a in starts:
            rows += len([r[1] for r in store[a:a + 1000]])
    return done(pc() - t0, len(starts), rows, 100 * len(starts))


def w_scan(structure: str, n: int, payload: str) -> dict:
    """Visit every (timestamp, object) in a Python loop."""
    store = loaded(structure, n, payload)
    rows = 0
    if structure in PAIRS:
        tsq, obq = store
        t0 = pc()
        for _t, _o in zip(tsq, obq):
            rows += 1
    elif structure == "timelog-batch":
        it = store.all()
        nb = it.next_batch
        t0 = pc()
        while batch := nb(65536):
            for _t, _o in batch:
                rows += 1
    elif structure == "timelog-views":
        t0 = pc()
        for span in store.views():
            for _t, _o in zip(span.timestamps, span.objects()):
                rows += 1
            span.close()
    else:
        t0 = pc()
        for _t, _o in store:
            rows += 1
    return done(pc() - t0, n, rows, n)


def w_retention(structure: str, n: int, payload: str) -> dict:
    """100 cuts of 0.5 % of the records each, len() after each."""
    store = loaded(structure, n, payload)
    step, left = n // 200, 0
    if structure == "lists":
        tsq, obq = store
        t0 = pc()
        for k in range(1, 101):
            i = bisect_left(tsq, k * step * 10)
            del tsq[:i]
            del obq[:i]
            left = len(tsq)
    elif structure == "lists-offset":
        tsq, obq = store
        off = 0
        t0 = pc()
        for k in range(1, 101):
            off = bisect_left(tsq, k * step * 10, off)
            if off > len(tsq) // 2:
                del tsq[:off]
                del obq[:off]
                off = 0
            left = len(tsq) - off
    elif structure == "sortedkeylist":
        t0 = pc()
        for k in range(1, 101):
            del store[:store.bisect_key_left(k * step * 10)]
            left = len(store)
    else:
        t0 = pc()
        for k in range(1, 101):
            store.cutoff(k * step * 10)
            left = len(store)
    result = done(pc() - t0, 100, left, n - 100 * step)
    if structure not in PAIRS and structure != "sortedkeylist":  # cutoff() defers the work: here is the bill
        c0 = time.process_time()
        settle(store)
        result["extra"]["reclaim_cpu_us_per_cut"] = round((time.process_time() - c0) / 100 * 1e6, 2)
    return result


def w_sliding(structure: str, n: int, payload: str) -> dict:
    """Keep the newest n records: append 5n more in order, and every n // 200 appends cut all older ones and read len()."""
    store = loaded(structure, n, payload)
    cut, base, left = n // 200, n * 10, 0
    total = 1000 * cut
    fresh = payloads(total, payload)
    gc.collect()
    if structure in PAIRS:
        tsq, obq = store
        ta, oa = tsq.append, obq.append
        off = 0
        lazy = structure == "lists-offset"
        t0 = pc()
        for c in range(1000):
            lo = c * cut
            for i in range(lo, lo + cut):
                ta(base + i * 10)
                oa(fresh[i])
            off = bisect_left(tsq, base + (lo + cut - n) * 10, off)
            if not lazy or off > len(tsq) // 2:
                del tsq[:off]
                del obq[:off]
                off = 0
            left = len(tsq) - off
    elif structure == "deque":
        da, pop = store.append, store.popleft
        t0 = pc()
        for c in range(1000):
            lo = c * cut
            for i in range(lo, lo + cut):
                da((base + i * 10, fresh[i]))
            oldest = base + (lo + cut - n) * 10
            while store[0][0] < oldest:
                pop()
            left = len(store)
    else:
        ap = store.append
        manual = structure == "timelog-manual"
        t0 = pc()
        for c in range(1000):
            lo = c * cut
            for i in range(lo, lo + cut):
                ap(base + i * 10, fresh[i])
            store.cutoff(base + (lo + cut - n) * 10)
            left = len(store)
            if manual:  # no worker here: one maintenance step per cut
                store.maint_step()
    return done(pc() - t0, total, left, n)


def w_memory(structure: str, n: int, payload: str) -> dict:
    """Resident memory a store adds when it is the only owner of its timestamps and payloads."""
    shared = payload == "shared"
    pair = new_pair(structure) if structure in PAIRS else None
    store = None if pair else new_sorted() if structure == "sortedkeylist" else new_log(structure)
    gc.collect()
    r0 = resident_bytes()
    for i in range(n):
        t, o = i * 10 + 5_000_000_000, None if shared else i + 1000  # a timestamp of ordinary size: boxed in a list
        if pair:
            pair[0].append(t)
            pair[1].append(o)
        elif structure == "sortedkeylist":
            store.add((t, o))
        else:
            store.append(t, o)
    if pair:
        got = len(pair[0])
    else:
        got = len(store)
        if structure != "sortedkeylist":
            settle(store)
    gc.collect()
    return {"value": (resident_bytes() - r0) / n, "answer": got, "expected": n, "extra": {}}


def resident_bytes() -> int:
    return int(STATM.read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")


def measured(workload: str, structure: str, result: dict) -> dict:
    """What a cell prints: its number and extras. A wrong count is a failed cell, not a number."""
    if result["answer"] != result["expected"]:
        raise SystemExit(f"{workload}/{structure}: counted {result['answer']}, expected {result['expected']}")
    if "value" in result:
        value = result["value"]
    else:
        value = result["seconds"] / result["per"] * (1e9 if WORKLOADS[workload][0].startswith("ns") else 1e6)
    return {"value": round(value, 2), "extra": result["extra"]}


def run_here(workload: str, structure: str, records: int, payload: str) -> dict:
    """The one cell of this process."""
    if structure == "sortedkeylist":
        try:
            import sortedcontainers  # noqa: F401
        except ImportError:
            return {"skipped": "sortedcontainers is not installed"}
    if workload == "memory" and not STATM.exists():
        return {"skipped": "resident memory is read from /proc/self/statm, which this platform does not have"}
    if structure.startswith("timelog"):
        import timelog  # noqa: F401  (before any baseline is taken)
    return measured(workload, structure, globals()["w_" + workload](structure, records, payload))


def run_cell(workload: str, structure: str, records: int, payload: str) -> dict:
    """One run of a cell in its own process: its printed result, or {"failed": why}."""
    p = subprocess.run([sys.executable, __file__, "--cell", workload, structure, "--records", str(records),
                        "--payload", payload], capture_output=True, text=True)
    if p.returncode:
        return {"failed": p.stderr.strip()[-800:] or f"exit {p.returncode}"}
    return json.loads(p.stdout)


def version() -> str:
    import timelog
    return timelog.__version__


def provenance(records: int, repeat: int) -> str:
    sys.path.insert(0, str(Path(__file__).parent))
    from bench_api import build_line

    cpus = ",".join(map(str, sorted(os.sched_getaffinity(0)))) if hasattr(os, "sched_getaffinity") else None
    return f"{build_line(cpus)}, {records} records, the minimum of {repeat} runs."


def run_all(records: int, repeat: int, payload: str) -> dict:
    doc = {"schema": SCHEMA, "records": records, "repeat": repeat, "payload": payload, "python": sys.version,
           "platform": platform.platform(), "timelog": version(), "provenance": provenance(records, repeat), "cells": []}
    for workload, (unit, structures) in WORKLOADS.items():
        for structure in structures:
            cell = {"workload": workload, "structure": structure, "unit": unit, "status": "ok", "runs": []}
            for _ in range(repeat):
                r = run_cell(workload, structure, records, payload)
                if "value" not in r:
                    cell.update(status="skipped" if "skipped" in r else "failed", reason=r.get("skipped") or r["failed"])
                    break
                cell["runs"].append(r["value"])
                cell["extra"] = r["extra"]
            else:
                cell["value"] = min(cell["runs"])
            doc["cells"].append(cell)
    return doc


def check(doc: dict) -> list[str]:
    """What is wrong with a results file: a missing or failed cell, a cell with no number, a skip no platform explains."""
    problems = [] if doc.get("schema") == SCHEMA else [f"schema is {doc.get('schema')!r}, not {SCHEMA}"]
    problems += [f"no {key}" for key in ("records", "repeat", "payload", "python", "platform", "timelog", "provenance")
                 if not doc.get(key)]
    cells = {(c.get("workload"), c.get("structure")): c for c in doc.get("cells", [])}
    for workload, (unit, structures) in WORKLOADS.items():
        for structure in structures:
            name = f"{workload}/{structure}"
            c = cells.pop((workload, structure), None)
            if c is None:
                problems.append(f"{name}: missing")
            elif c.get("status") == "skipped":
                if not c.get("reason") or (structure != "sortedkeylist" and workload != "memory"):
                    problems.append(f"{name}: skipped: {c.get('reason')}")
            elif c.get("status") != "ok":
                problems.append(f"{name}: {c.get('status')}: {c.get('reason')}")
            elif c.get("unit") != unit or not c.get("runs") or c.get("value") != min(c["runs"]):
                problems.append(f"{name}: unit {c.get('unit')!r}, value {c.get('value')!r}, runs {c.get('runs')!r}")
            elif workload != "memory" and c["value"] <= 0:  # at smoke size a memory delta can be 0
                problems.append(f"{name}: value {c['value']}")
    return problems + [f"{w}/{s}: not a cell of this harness" for w, s in cells]


def table(doc: dict) -> str:
    """The results as the Markdown table of docs/performance.md."""
    lines = ["| Workload | Unit | " + " | ".join(COLUMNS) + " | Others |", "|---|---|" + "---:|" * len(COLUMNS) + "---|"]
    for workload, (unit, _) in WORKLOADS.items():
        cells = [c for c in doc["cells"] if c["workload"] == workload]
        shown = {c["structure"]: f"{c['value']:,.1f}" if "value" in c else c["status"] for c in cells}
        others = "; ".join(f"`{s}` {v}" for s, v in shown.items() if s not in COLUMNS)
        lines.append(f"| `{workload}` | {unit} | " + " | ".join(shown.get(s, "-") for s in COLUMNS) + f" | {others} |")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Compare timelog with plain Python structures (docs/performance.md).")
    ap.add_argument("--records", type=int, default=1_000_000)
    ap.add_argument("--repeat", type=int, default=3, help="runs per cell; the minimum is kept")
    ap.add_argument("--payload", choices=("distinct", "shared"), default="distinct",
                    help="one object per record, or one object for all records")
    ap.add_argument("--smoke", action="store_true", help=f"{SMOKE_RECORDS:,} records, one run per cell")
    ap.add_argument("--json", type=Path, help="write the results to this file")
    ap.add_argument("--check", type=Path, help="check a results file instead of measuring")
    ap.add_argument("--cell", nargs=2, metavar=("WORKLOAD", "STRUCTURE"), help="run one cell, print one JSON line")
    a = ap.parse_args(argv)
    if a.check:
        problems = check(json.loads(a.check.read_text(encoding="utf-8")))
        print("\n".join(problems) or f"{a.check}: no cell missing, failed or without a number")
        return 1 if problems else 0
    if a.smoke:
        a.records, a.repeat = SMOKE_RECORDS, 1
    if a.records < 1000:  # the workloads read 100 rows and cut n // 200
        ap.error("--records must be at least 1000")
    if a.cell:
        print(json.dumps(run_here(*a.cell, a.records, a.payload)))
        return 0
    doc = run_all(a.records, a.repeat, a.payload)
    if a.json:
        a.json.parent.mkdir(parents=True, exist_ok=True)
        a.json.write_text(json.dumps(doc, indent=1), encoding="utf-8")
    print(table(doc))
    print()
    print("Provenance:", doc["provenance"])
    failed = [c for c in doc["cells"] if c["status"] == "failed"]
    for c in failed:
        print(f"FAILED {c['workload']}/{c['structure']}: {c['reason']}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
