#!/usr/bin/env python3
"""Interleaved A/B benchmark runner with a regression gate.

    python3 benchmarks/ab.py --a A --b B --out DIR [--reps 7] [--cores 6,7] [--only NAME,...]
    python3 benchmarks/ab.py --judge DIR/ab.json     judge saved numbers again (no build, no run), e.g. after a sign-off

A and B are source trees (built here in Release), git refs of this repository such as checkpoint tags (DIR/a or DIR/b
is wiped, the ref exported to its src/ and built), or prebuilt dirs holding pkg/timelog, include/timelog/timelog.h and
libtimelog.a (what this script leaves in DIR/a and DIR/b). Every benchmark of micro.c and micro.py (same source for
both sides) runs N times, interleaved A, B, B, A, ... pinned to fixed cores with taskset. A run must exit 0 with its
number or a SKIP line last; anything else is an error, a crash after the number included. Per benchmark it reports the
median of each side, the ratio B/A and the spread (the larger interquartile range of the two sides, relative to its
median; unknown with one rep). The gate (PLAN 4a and CP11):
- spread >= 0.10: NOISY, not gated: re-measure the row (--only);
- B/A > 1 + 0.10 + spread is slower, where a row with zero spread (a count) gets no 0.10 of slack; a slower row is a
  REGRESSION unless the line of benchmarks/accepted.txt that applies to B (D29: the first of the benchmark's lines
  whose checkpoint tag cp-N is not yet in B's history, else its line with checkpoint "-", which never lapses) carries
  the owner's sign-off owner-YYYY-MM-DD and a ceiling of at least B/A - spread;
- a number on one side and SKIP on the other is an error, except "SKIP absent" on A: the benchmark of an API that A
  lacks (micro.c, micro.py), reported as new.
Writes DIR/ab.json (both resolved commits, every number) and DIR/ab.md; exits 2 on an error, else 1 on a regression,
else 3 on a noisy row, else 0. Numbers from a busy machine are noise: quiet cores only. The release's run (its tip against
v1.4.0), alone on the machine, both interpreters:
    python3 demo/ci/validate_matrix.py --root DIR --legs perf --perf-base v1.4.0..TIP --perf-reps 15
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
GATE = NOISY = 0.10  # slack for timings; PLAN CP11 gates only rows whose spread is below 0.10
SIGNED = re.compile(r"owner-\d{4}-\d\d-\d\d")  # the owner's sign-off (D29, cp0-v-3); any other word is pending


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


Line = tuple[str, str, float, str]  # F-id, checkpoint ("-": never lapses), ceiling B/A, sign-off


def accepted(path: Path = HERE / "accepted.txt") -> dict[str, list[Line]]:
    """benchmarks/accepted.txt (D29): '<benchmark> <F-id> <checkpoint that removes it, or -> <ceiling B/A> <sign-off>'
    per line, # comments; a benchmark's lines in checkpoint order. A second line for one benchmark and checkpoint would
    never apply: an error (cp0-v-4)."""
    acc: dict[str, list[Line]] = {}
    for line in path.read_text().splitlines():
        w = line.split("#")[0].split()
        if not w:
            continue
        if len(w) < 5 or not re.fullmatch(r"\d+(\.\d+)?", w[3]):
            sys.exit(f"{path}: {line!r}: want <benchmark> <F-id> <checkpoint or -> <ceiling B/A> <sign-off>")
        if w[2] in [x[1] for x in acc.get(w[0], [])]:
            sys.exit(f"{path}: {line!r}: a second line for {w[0]} at {w[2]}")
        acc.setdefault(w[0], []).append((w[1], w[2], float(w[3]), " ".join(w[4:])))
    return acc


def line_for(lines: list[Line], commit: str) -> Line | None:
    """The line that applies to B (D29): the first whose checkpoint is not yet in B's history, else the one with
    checkpoint "-", which never lapses; None when every line has lapsed."""
    return next((x for x in lines if x[1] != "-" and not passed(x[1], commit)),
                next((x for x in lines if x[1] == "-"), None))


def passed(checkpoint: str, commit: str) -> bool:
    """True when the checkpoint's tag (CP4: cp-4) is in the history of B's commit, or B's commit is unknown."""
    tag = "cp-" + checkpoint.lower().removeprefix("cp").lstrip("-")
    return not commit or run(["git", "-C", HERE.parent, "merge-base", "--is-ancestor", tag,
                              commit.removesuffix("+dirty")]).returncode == 0


def prepare(path: Path, out: Path, py: str, jobs: str) -> Path:
    """Returns a dir with pkg/, include/, libtimelog.a and the compiled micro benchmark. A source tree is built in a
    fresh out/build: a tree unpacked again at one path (or copied with cp -p) keeps file times older than a kept build's
    objects, which then rebuild nothing (F-191, cp0-v-1)."""
    out.mkdir(parents=True, exist_ok=True)
    if (path / "CMakeLists.txt").is_file():
        bd = out / "build"
        shutil.rmtree(bd, ignore_errors=True)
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


def outcome(r: subprocess.CompletedProcess) -> float | str:
    """The number or the SKIP line a run printed last; anything else, a nonzero exit included (a crash after the
    number), is an error, returned as 'rc=N: ...'."""
    last = (r.stdout.strip().splitlines() or [""])[-1]
    if r.returncode == 0 and last.startswith("SKIP"):
        return last
    try:
        if r.returncode == 0:
            return float(last)
    except ValueError:
        pass
    return f"rc={r.returncode}: {(r.stderr.strip() or last)[-300:]}"


def spread(v: list[float]) -> float:
    """Interquartile range (the range below four values) relative to the median; infinite for one value."""
    if len(v) < 2:
        return float("inf")
    m = statistics.median(v)
    if m == 0:
        return 0.0 if max(v) == min(v) else float("inf")
    if len(v) < 4:
        return (max(v) - min(v)) / m
    q1, _, q3 = statistics.quantiles(v, n=4, method="inclusive")
    return (q3 - q1) / m


def judge(r: dict, acc: dict, commit_b: str) -> str:
    """The verdict on one row ({name, a, b, skip_a, skip_b}) under the gate of the module docstring; adds the medians,
    the ratio and the spread to r."""
    sa, sb = r["skip_a"], r["skip_b"]
    if sa or sb:
        if sa and sb:
            return "skipped"
        if sa == "SKIP absent":
            return "new (absent in A)"
        return f"ERROR: SKIP on one side only ({'A' if sa else 'B'}: {sa or sb})"
    ma, mb = statistics.median(r["a"]), statistics.median(r["b"])
    ratio = mb / ma if ma else (1.0 if mb == 0 else float("inf"))
    sp = max(spread(r["a"]), spread(r["b"]))
    r.update(median_a=ma, median_b=mb, ratio=round(ratio, 4), spread=round(sp, 4))
    gate = 1 + (GATE if sp else 0.0) + sp  # a row without noise (a count) gets no slack: any change is real
    if sp >= NOISY:
        return "NOISY (not gated)"
    if ratio * gate < 1:
        return "faster"
    if ratio <= gate:
        return "same"
    if r["name"] not in acc:
        return "REGRESSION"
    line = line_for(acc[r["name"]], commit_b)
    if line is None:
        cps = ", ".join(x[1] for x in acc[r["name"]])
        return f"REGRESSION (accepted.txt: {cps} in B's history, or B's commit is unknown)"
    fid, cp, ceiling, sign = line
    if not SIGNED.fullmatch(sign):
        return f"REGRESSION (accepted.txt: the owner's sign-off for {fid} is pending: {sign!r})"
    if ratio > ceiling + sp:
        return f"REGRESSION (above the accepted ceiling {ceiling} for {fid})"
    return f"accepted (slower; {fid} {'for good' if cp == '-' else 'until ' + cp}, ceiling {ceiling}, signed {sign})"


def report(res: dict, out: Path) -> int:
    """Judge res['rows'] against accepted.txt and B's commit, write out/ab.json and out/ab.md, print the table and
    return the exit status."""
    acc, rows = accepted(), res["rows"]
    for r in rows:
        r["verdict"] = judge(r, acc, res["commits"]["b"])
    errors = res["errors"] + [f"{r['name']}: {r['verdict']}" for r in rows if r["verdict"].startswith("ERROR")]
    n = lambda word: sum(r["verdict"].startswith(word) for r in rows)  # noqa: E731
    gated = n("same") + n("faster") + n("accepted") + n("REGRESSION")
    res["summary"] = (f"benchmarks: {gated} gated, {n('REGRESSION')} regressions, {n('NOISY')} noisy (not gated), "
                      f"{n('faster')} faster, {n('accepted')} accepted slower, {n('skipped')} skipped, {n('new')} new, "
                      f"{len(errors)} errors, {res['reps']} reps, {res.get('seconds', 0)} s")
    (out / "ab.json").write_text(json.dumps(res, indent=1))
    fmt = lambda x: "-" if x is None else f"{x:.4g}"  # noqa: E731
    c = res["commits"]
    lines = ", ".join(f"{k} ({' '.join(map(str, x))})" for k, v in sorted(acc.items()) for x in v) or "none"
    md = [f"# A/B: {res['a']} (A, {c['a'] or 'prebuilt'}) vs {res['b']} (B, {c['b'] or 'prebuilt'})", "",
          res["summary"], "",
          (f"Cores {res['cores']}; Python {res['py']}; accepted slowdowns: {lines}. Gate: spread >= {NOISY} is not "
           f"gated; B/A > 1 + {GATE} + spread is slower ({GATE} only where the spread is not 0)."),
          "", "| Benchmark | Findings | Unit | A median | B median | B/A | Spread | Verdict |",
          "|---|---|---|---|---|---|---|---|"]
    md += [f"| {r['name']} | {r['findings']} | {r['unit']} | {fmt(r.get('median_a'))} | {fmt(r.get('median_b'))} | "
           f"{fmt(r.get('ratio'))} | {fmt(r.get('spread'))} | {r['verdict']} |" for r in rows]
    md += [f"\nError: {e}" for e in errors]
    (out / "ab.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))
    return 2 if errors else 1 if n("REGRESSION") else 3 if n("NOISY") else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--a", help="base: source tree, git ref (a checkpoint tag) or prebuilt dir")
    ap.add_argument("--b", help="candidate: source tree, git ref (a checkpoint tag) or prebuilt dir")
    ap.add_argument("--out", type=Path)
    ap.add_argument("--judge", type=Path, help="an ab.json to judge again with the current accepted.txt")
    ap.add_argument("--reps", type=int, default=7)
    cpus = sorted(os.sched_getaffinity(0))  # stay inside the CPU budget this process was given
    ap.add_argument("--cores", default=",".join(map(str, cpus[-2:])), help="taskset core list for every run")
    ap.add_argument("--only", default="", help="comma list of benchmark names")
    ap.add_argument("--py", default=os.environ.get("TL_PY_313") or sys.executable, help="interpreter for micro.py")
    ap.add_argument("--jobs", default=str(max(2, len(cpus) // 4)))
    a = ap.parse_args()
    if a.judge:
        return report(json.loads(a.judge.read_text()), a.judge.resolve().parent)
    if not (a.a and a.b and a.out):
        ap.error("--a, --b and --out are required, or --judge")
    out = a.out.resolve()
    trees = {s: source(arg, out / s) for s, arg in (("a", a.a), ("b", a.b))}
    sides = {s: prepare(p, out / s, a.py, a.jobs) for s, (p, _) in trees.items()}
    env = {s: {**os.environ, "PYTHONPATH": str(d / "pkg"), "PYTHONDONTWRITEBYTECODE": "1"} for s, d in sides.items()}
    cmds = {}
    for line in run([out / "a" / "micro", "--list"]).stdout.splitlines():
        name, tags, unit = line.split(None, 2)  # a unit may have spaces: py_gc_payloads' "x list"
        cmds[name] = (tags, unit, lambda s, name=name: [out / s / "micro", name])
    for line in run([a.py, HERE / "micro.py", "--list"], env=env["a"], cwd=out).stdout.splitlines():
        name, tags, unit = line.split(None, 2)  # a unit may have spaces: py_gc_payloads' "x list"
        cmds[name] = (tags, unit, lambda s, name=name: [a.py, HERE / "micro.py", name])
    only = [x for x in a.only.split(",") if x]
    rows = {x: {"name": x, "findings": cmds[x][0], "unit": cmds[x][1], "a": [], "b": [], "skip_a": "", "skip_b": ""}
            for x in cmds if not only or x in only}
    errors, done, t0 = [], set(), time.monotonic()
    for rep in range(a.reps):
        for name in list(rows):
            if name in done:
                continue
            for s in ("a", "b") if rep % 2 == 0 else ("b", "a"):  # both sides always: a one-sided SKIP is an error
                try:
                    r = run(["taskset", "-c", a.cores, *cmds[name][2](s)], env=env[s], cwd=out, timeout=900)
                except subprocess.TimeoutExpired:
                    r = subprocess.CompletedProcess([], 124, "", "timeout after 900 s")
                v = outcome(r)
                if isinstance(v, float):
                    rows[name][s].append(v)
                elif v.startswith("SKIP"):
                    rows[name]["skip_" + s] = v
                    done.add(name)
                else:
                    errors.append(f"{name} [{s}] {v}")
                    done.add(name)
                    del rows[name]
                    break
        print(f"round {rep + 1}/{a.reps} done ({round(time.monotonic() - t0)} s)", flush=True)
    res = {"a": str(a.a), "b": str(a.b), "commits": {s: rev for s, (_, rev) in trees.items()}, "cores": a.cores,
           "py": a.py, "reps": a.reps, "seconds": round(time.monotonic() - t0), "errors": errors,
           "rows": list(rows.values())}
    return report(res, out)


if __name__ == "__main__":
    sys.exit(main())
