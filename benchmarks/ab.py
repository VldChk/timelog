#!/usr/bin/env python3
"""Interleaved A/B benchmark runner with a regression gate.

    python3 benchmarks/ab.py --a A --b B --out DIR [--reps 7] [--cores 6,7] [--only NAME,...] [--expect IDS|auto]

A and B are source trees (built here in Release), git refs of this repository such as checkpoint tags (DIR/a or DIR/b
is wiped, the ref exported to its src/ and built), or prebuilt dirs holding pkg/timelog, include/timelog/timelog.h and
libtimelog.a (what this script leaves in DIR/a and DIR/b). Every benchmark of micro.c and micro.py (same source for
both sides) runs N times, interleaved A, B, B, A, ... pinned to fixed cores with taskset. Per benchmark it reports the
median of each side, the ratio B/A and the spread (the larger interquartile range of the two sides, relative to its
median). A
benchmark is a REGRESSION when B/A > 1.10 + spread, unless benchmarks/accepted.txt lists it (a slowdown the owner
accepts, D29: benchmark, F-id, the checkpoint that removes it, owner sign-off) or --accept names it. --expect ("auto":
the F-xxx ids in the subjects of the commits A..B) only labels improvements the fixes are meant to make; it never excuses
a slowdown. Writes DIR/ab.json (with the commit of each side) and DIR/ab.md; exits 1 on a regression, 2 on a harness
error.
Numbers from a busy machine are indicative only: pin quiet cores and re-measure before quoting them.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
GATE = 0.10


def run(cmd: list, **kw) -> subprocess.CompletedProcess:
    return subprocess.run([str(c) for c in cmd], capture_output=True, text=True, **kw)


def source(arg: str, out: Path) -> tuple[Path, str]:
    """The tree for --a / --b and its commit ("" for a prebuilt dir): a source tree as given (its HEAD, "+dirty" with
    local changes), or a git ref exported to out/src after out is wiped. Exported files carry the commit's time, older
    than a kept out/build, which then rebuilds nothing and measures the previous ref under the new name (F-191)."""
    if Path(arg).is_dir():
        if not (Path(arg) / "CMakeLists.txt").is_file():
            return Path(arg).resolve(), ""
        head = run(["git", "-C", arg, "rev-parse", "HEAD"]).stdout.strip()
        dirty = run(["git", "-C", arg, "status", "--porcelain", "--untracked-files=no"]).stdout.strip()
        return Path(arg).resolve(), head + ("+dirty" if head and dirty else "")
    rev = run(["git", "-C", HERE.parent, "rev-parse", "--verify", "--quiet", arg + "^{commit}"]).stdout.strip()
    if not rev:
        sys.exit(f"{arg}: neither a directory nor a git ref of {HERE.parent}")
    shutil.rmtree(out, ignore_errors=True)
    src = out / "src"
    src.mkdir(parents=True)
    if run(["git", "-C", HERE.parent, "archive", "-o", out / "src.tar", rev]).returncode or \
            run(["tar", "-xf", out / "src.tar", "-C", src]).returncode:
        sys.exit(f"{arg}: git archive of {rev} failed")
    return src, rev


def accepted(extra: str) -> dict[str, str]:
    """benchmarks/accepted.txt, one '<benchmark> <F-id> <checkpoint that removes it> <owner sign-off>' per line (#
    comments), plus the --accept names."""
    acc = {x: "--accept" for x in extra.split(",") if x}
    f = HERE / "accepted.txt"
    for line in f.read_text().splitlines() if f.is_file() else []:
        w = line.split("#")[0].split()
        if w:
            acc[w[0]] = " ".join(w[1:])
    return acc


def prepare(path: Path, out: Path, py: str, jobs: str) -> Path:
    """Returns a dir with pkg/, include/, libtimelog.a and the compiled micro benchmark."""
    out.mkdir(parents=True, exist_ok=True)
    if (path / "CMakeLists.txt").is_file():
        bd = out / "build"
        cfg = ["cmake", "-S", path, "-B", bd, "-DCMAKE_BUILD_TYPE=Release", "-DTIMELOG_BUILD_PYTHON=ON",
               "-DTIMELOG_BUILD_PY_TESTS=OFF", "-DTIMELOG_BUILD_CORE_TESTS=OFF", "-DTIMELOG_BUILD_DEMOS=OFF",
               "-DTIMELOG_STAGE_PYTHON_MODULE=OFF", f"-DPython3_EXECUTABLE={py}"]
        for cmd in (cfg, ["cmake", "--build", bd, "-j", jobs, "--target", "timelog", "_timelog"]):
            r = run(cmd)
            if r.returncode:
                sys.exit(f"build of {path} failed:\n{r.stdout[-3000:]}{r.stderr[-3000:]}")
        pkg = out / "pkg" / "timelog"
        shutil.rmtree(out / "pkg", ignore_errors=True)
        pkg.mkdir(parents=True)
        for f in (path / "python" / "timelog").iterdir():
            if f.suffix in (".py", ".pyi") or f.name == "py.typed":
                shutil.copy2(f, pkg)
        shutil.copy2(next(bd.rglob("_timelog*.so")), pkg)
        shutil.copytree(path / "core" / "include", out / "include", dirs_exist_ok=True)
        shutil.copy2(bd / "libtimelog.a", out / "libtimelog.a")
        path = out
    for need in ("pkg/timelog/__init__.py", "include/timelog/timelog.h", "libtimelog.a"):
        if not (path / need).is_file():
            sys.exit(f"{path}: not a source tree and no prebuilt {need}")
    r = run(["cc", "-O2", "-std=c17", "-flto=auto", "-I", path / "include", HERE / "micro.c", path / "libtimelog.a",
             "-lpthread", "-lm", "-o", out / "micro"])
    if r.returncode:
        sys.exit(f"micro.c does not build against {path}:\n{r.stderr[-3000:]}")
    mod = run([py, "-c", "import timelog._timelog as m; print(m.__file__)"], cwd=out,
              env={**os.environ, "PYTHONPATH": str(path / "pkg")}).stdout.strip()
    if not mod.startswith(str(path / "pkg")):
        sys.exit(f"{path}: imported the wrong timelog ({mod})")
    return path


def auto_expect(ra: str, rb: str) -> list[str]:
    log = run(["git", "-C", HERE.parent, "log", "--format=%s", f"{ra}..{rb}"]) if ra and rb else None
    return sorted(set(re.findall(r"F-\d{3}", log.stdout))) if log and log.returncode == 0 else []


def spread(v: list[float]) -> float:
    m = statistics.median(v)
    if m == 0:
        return 0.0
    if len(v) < 4:
        return (max(v) - min(v)) / m
    q1, _, q3 = statistics.quantiles(v, n=4, method="inclusive")
    return (q3 - q1) / m


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--a", required=True, help="base: source tree, git ref (a checkpoint tag) or prebuilt dir")
    ap.add_argument("--b", required=True, help="candidate: source tree, git ref (a checkpoint tag) or prebuilt dir")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--reps", type=int, default=7)
    cpus = sorted(os.sched_getaffinity(0))  # stay inside the CPU budget this process was given
    ap.add_argument("--cores", default=",".join(map(str, cpus[-2:])), help="taskset core list for every run")
    ap.add_argument("--only", default="", help="comma list of benchmark names")
    ap.add_argument("--expect", default="", help="findings whose benchmarks may change (comma list, or auto)")
    ap.add_argument("--accept", default="", help="more accepted slowdowns besides benchmarks/accepted.txt (comma list)")
    ap.add_argument("--py", default=os.environ.get("TL_PY_313") or sys.executable, help="interpreter for micro.py")
    ap.add_argument("--jobs", default=str(max(2, len(cpus) // 4)))
    a = ap.parse_args()
    out = a.out.resolve()
    trees = {s: source(arg, out / s) for s, arg in (("a", a.a), ("b", a.b))}
    expect = auto_expect(trees["a"][1], trees["b"][1]) if a.expect == "auto" else [e for e in a.expect.split(",") if e]
    accept = accepted(a.accept)
    if a.expect == "auto" and not expect:
        print("--expect auto: no F-ids in the commits A..B (prebuilt dirs have no history); every change is gated",
              file=sys.stderr)
    sides = {s: prepare(p, out / s, a.py, a.jobs) for s, (p, _) in trees.items()}
    env = {s: {**os.environ, "PYTHONPATH": str(d / "pkg"), "PYTHONDONTWRITEBYTECODE": "1"} for s, d in sides.items()}
    cmds = {}
    for line in run([out / "a" / "micro", "--list"]).stdout.splitlines():
        name, tags, unit = line.split()
        cmds[name] = (tags, unit, lambda s, name=name: [out / s / "micro", name])
    for line in run([a.py, HERE / "micro.py", "--list"], env=env["a"], cwd=out).stdout.splitlines():
        name, tags, unit = line.split()
        cmds[name] = (tags, unit, lambda s, name=name: [a.py, HERE / "micro.py", name])
    only = [x for x in a.only.split(",") if x]
    names = [x for x in cmds if not only or x in only]
    vals: dict[str, dict[str, list[float]]] = {x: {"a": [], "b": []} for x in names}
    errors, skipped, t0 = [], set(), time.monotonic()
    for rep in range(a.reps):
        for name in names:
            if name in skipped:
                continue
            for s in ("a", "b") if rep % 2 == 0 else ("b", "a"):
                try:
                    r = run(["taskset", "-c", a.cores, *cmds[name][2](s)], env=env[s], cwd=out, timeout=900)
                except subprocess.TimeoutExpired:
                    r = subprocess.CompletedProcess([], 124, "", "timeout after 900 s")
                last = (r.stdout.strip().splitlines() or [""])[-1]
                if last == "SKIP":
                    skipped.add(name)
                    break
                try:
                    vals[name][s].append(float(last))
                except ValueError:
                    errors.append(f"{name} [{s}] rc={r.returncode}: {r.stderr.strip()[-300:]}")
                    skipped.add(name)
                    break
        print(f"round {rep + 1}/{a.reps} done ({round(time.monotonic() - t0)} s)", flush=True)
    rows = []
    for name in names:
        va, vb = vals[name]["a"], vals[name]["b"]
        if name in skipped or not va or not vb:
            continue
        ma, mb = statistics.median(va), statistics.median(vb)
        ratio = mb / ma if ma else (1.0 if mb == 0 else float("inf"))
        sp = max(spread(va), spread(vb))
        tags = cmds[name][0]
        if ratio > 1 + GATE + sp:
            verdict = "slower"
        elif ratio * (1 + GATE + sp) < 1:
            verdict = "faster"
        else:
            verdict = "same"
        if verdict == "faster" and any(t in expect for t in tags.split(",")):
            verdict = "expected (faster)"
        elif verdict == "slower":
            verdict = f"accepted (slower; {accept[name]})" if name in accept else "REGRESSION"
        rows.append({"name": name, "findings": tags, "unit": cmds[name][1], "a": va, "b": vb, "median_a": ma,
                     "median_b": mb, "ratio": round(ratio, 4), "spread": round(sp, 4), "verdict": verdict})
    bad = [r for r in rows if r["verdict"] == "REGRESSION"]
    line = (f"benchmarks: {len(rows)} compared, {len(bad)} regressions, "
            f"{sum('faster' in r['verdict'] for r in rows)} faster, {sum('accepted' in r['verdict'] for r in rows)} "
            f"accepted slower, {len(skipped) - len(errors)} skipped, {len(errors)} errors, {a.reps} reps, "
            f"{round(time.monotonic() - t0)} s")
    commits = {s: rev for s, (_, rev) in trees.items()}
    meta = {"a": str(a.a), "b": str(a.b), "commits": commits, "cores": a.cores, "py": a.py, "reps": a.reps,
            "expect": expect, "summary": line, "errors": errors}
    (out / "ab.json").write_text(json.dumps({**meta, "rows": rows}, indent=1))
    fmt = lambda x: f"{x:.4g}"  # noqa: E731
    md = [f"# A/B: {a.a} (A, {commits['a'] or 'prebuilt'}) vs {a.b} (B, {commits['b'] or 'prebuilt'})", "", line, "",
          (f"Cores {a.cores}; Python {a.py}; expected changes: {', '.join(expect) or 'nothing'}; "
           f"accepted slowdowns: {', '.join(f'{k} ({v})' for k, v in sorted(accept.items())) or 'none'}. "
           f"Gate: B/A > {1 + GATE:.2f} + spread."),
          "", "| Benchmark | Findings | Unit | A median | B median | B/A | Spread | Verdict |",
          "|---|---|---|---|---|---|---|---|"]
    md += [f"| {r['name']} | {r['findings']} | {r['unit']} | {fmt(r['median_a'])} | {fmt(r['median_b'])} | "
           f"{r['ratio']:.3f} | {r['spread']:.3f} | {r['verdict']} |" for r in rows]
    md += [f"\nError: {e}" for e in errors]
    (out / "ab.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))
    return 2 if errors else (1 if bad else 0)


if __name__ == "__main__":
    sys.exit(main())
