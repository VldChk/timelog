#!/usr/bin/env python3
"""Revert each fix of a commit range and check that its regression tests fail without it.

    python3 demo/ci/revert_check.py A..B --root DIR [--map FILE] [--py PYTHON[,PYTHON]] [--jobs N]

Checks the commits of A..B whose subject starts with "fix(F-" (finding IDs from the subject) and the commits named
in --map (lines "<sha or unique prefix> F-xxx [F-yyy ...]", # starts a comment; a map entry wins over the subject).
For each one, in a detached scratch worktree at B: reverse-apply the commit's changes outside the test directories,
build what the tests need, and run, per finding ID, the tests whose names carry it: C tests registered as
RUN_TEST(f0xx_...) in core/tests (selected with TL_TEST_FILTER), pytest tests named test_f0xx... in python/tests
(pytest -k f0xx, on each --py interpreter; default TL_PY_314T, else TL_PY_313, else this Python).
Per commit: KILLED (the tests of every ID fail without the fix: good), SURVIVED (some ID's tests still pass: bad),
CONFLICT (the reverse apply failed), NOTEST (some ID has no test that ran; the detail names it).
Exit 1 on any SURVIVED or NOTEST. Run it on a tip whose matrix is green: the tests must pass WITH the fixes.
Writes DIR/revert_check.md and .json and one log per commit in DIR/logs; scratch worktrees are removed.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from validate_matrix import nopreload

SRC = Path(__file__).resolve().parents[2]
TEST_DIRS = ["core/tests", "bindings/cpython/tests", "python/tests", "demo/tests"]


def git(*args: str, cwd: Path = SRC, check: bool = True, stdin: str | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "-C", str(cwd), *args], input=stdin, capture_output=True, text=True, check=check)


def run(log: Path, cmd: list, cwd: Path, env: dict | None = None, timeout: int = 3600) -> tuple[int, str]:
    """Run cmd, append its output to log, return (rc, output); a timeout is rc 124."""
    with open(log, "a") as f:
        f.write(f"\n$ {' '.join(map(str, cmd))}\n")
        try:
            p = subprocess.run([str(c) for c in cmd], cwd=cwd, env={**os.environ, **(env or {})}, timeout=timeout,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
            rc, out = p.returncode, p.stdout
        except subprocess.TimeoutExpired as e:
            out = e.stdout.decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
            rc, out = 124, out + f"\nTIMEOUT after {timeout}s\n"
        f.write(out)
    return rc, out


def tests_for(tip: str, fid: str) -> tuple[list[str], list[str]]:
    """C and pytest test names at tip that carry finding fid ("021")."""
    tok = re.compile(rf"(^|_)f{fid}(?!\d)")
    c = git("grep", "-h", "-o", "-E", r"RUN_TEST\([a-z0-9_]+\)", tip, "--", "core/tests", check=False).stdout
    py = git("grep", "-h", "-o", "-E", r"def test_[A-Za-z0-9_]+", tip, "--", "python/tests", check=False).stdout
    cn = sorted({m[9:-1] for m in c.split() if tok.search(m[9:-1])})
    pn = sorted({m.split()[1] for m in py.splitlines() if tok.search(m.split()[1][5:])})
    return cn, pn


def build(log: Path, wt: Path, bd: Path, jobs: str, target: str, opts: list[str]) -> bool:
    cfg = ["cmake", "-S", wt, "-B", bd, "-DTIMELOG_BUILD_DEMOS=OFF", "-DTIMELOG_STAGE_PYTHON_MODULE=OFF", *opts]
    return run(log, cfg, wt)[0] == 0 and run(log, ["cmake", "--build", bd, "-j", jobs, "--target", target], wt)[0] == 0


def c_results(log: Path, wt: Path, bd: Path, names: list[str]) -> str:
    """'failed', 'passed' or 'not run' for one ID's C tests."""
    env = {"TL_TEST_FILTER": ",".join(names), "ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1",
           "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1",
           "LSAN_OPTIONS": f"suppressions={wt / '.lsan-suppressions'}"}
    rc, out = run(log, nopreload([bd / "test_timelog"]), wt, env, timeout=900)
    if rc and rc != 124:  # LSan ends the process before stdout is flushed: run again without it so the log shows why
        rc2, _ = run(log, nopreload([bd / "test_timelog"]), wt, {**env, "ASAN_OPTIONS": "detect_leaks=0"}, timeout=900)
        return "failed" if rc2 else "failed (a leak only)"
    if rc:
        return "failed"  # a hang
    m = re.search(r"Test Results: (\d+) passed, 0 failed", out)
    return "passed" if m and int(m.group(1)) == len(names) else "not run"


def py_results(log: Path, wt: Path, py: str, pkg: Path, names: list[str]) -> str:
    ft = subprocess.run([py, "-c", "import sysconfig; print(sysconfig.get_config_var('Py_GIL_DISABLED'))"],
                        capture_output=True, text=True).stdout.strip() == "1"
    env = {"PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1", **({"PYTHON_GIL": "0"} if ft else {})}
    rc, out = run(log, [py, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-k", " or ".join(names), "python/tests"],
                  wt, env, timeout=1800)
    last = ([ln for ln in out.splitlines() if ln.strip()] or [""])[-1]  # "1 failed, 2 passed in 3.2s"
    counts = {k: int(n) for n, k in re.findall(r"(\d+) (passed|failed|errors?)", last)}
    if rc not in (0, 5) or counts.get("failed") or counts.get("error") or counts.get("errors"):
        return "failed"
    return "passed" if counts.get("passed") else "not run"  # rc 5 / all skipped: nothing ran


def check_commit(a: argparse.Namespace, tip: str, sha: str, ids: list[str]) -> tuple[str, str]:
    """Status and detail; an ID without a test makes the commit NOTEST whatever happens to the others."""
    tests = {i: tests_for(tip, i) for i in ids}
    missing = [f"F-{i}" for i, (c, p) in tests.items() if not c and not p]
    if len(missing) == len(ids):
        return "NOTEST", f"no test carries {', '.join(missing)}"
    status, detail = revert_and_test(a, tip, sha, ids, tests)
    if missing:
        return "NOTEST", f"no test carries {', '.join(missing)}; the others: {status}: {detail}"
    return status, detail


def revert_and_test(a: argparse.Namespace, tip: str, sha: str, ids: list[str], tests: dict) -> tuple[str, str]:
    short = sha[:9]
    log = a.root / "logs" / f"{short}.log"
    log.write_text(f"revert {sha} at {tip}; IDs {' '.join('F-' + i for i in ids)}\n")
    wt, bdir = a.root / "wt" / short, a.root / "build" / short
    shutil.rmtree(bdir, ignore_errors=True)
    git("worktree", "remove", "--force", str(wt), check=False)
    wt.parent.mkdir(parents=True, exist_ok=True)
    git("worktree", "add", "--detach", str(wt), tip)
    try:
        patch = git("diff", f"{sha}^", sha, "--", ".", *[f":(exclude){d}" for d in TEST_DIRS]).stdout
        if patch:
            p = git("apply", "-R", "--3way", cwd=wt, check=False, stdin=patch)
            with open(log, "a") as f:
                f.write(f"\n$ git apply -R --3way\n{p.stdout}{p.stderr}")
            if p.returncode:
                return "CONFLICT", (p.stderr.strip().splitlines() or ["reverse apply failed"])[-1][:160]
        res: dict[str, list[str]] = {i: [] for i in ids}
        if any(c for c, _ in tests.values()):
            if not build(log, wt, bdir / "c", a.jobs, "test_timelog",
                         ["-DCMAKE_BUILD_TYPE=Debug", "-DTIMELOG_BUILD_PYTHON=OFF", "-DTIMELOG_BUILD_PY_TESTS=OFF"]):
                return "CONFLICT", "C build failed with the fix reverted (see log)"
            for i, (c, _) in tests.items():
                if c:
                    res[i].append(f"c {c_results(log, wt, bdir / 'c', c)}")
        if any(p for _, p in tests.values()):
            for k, py in enumerate(a.py):
                bd, pkg = bdir / f"py{k}", bdir / f"pkg{k}"
                opts = ["-DCMAKE_BUILD_TYPE=Release", f"-DPython3_EXECUTABLE={py}", "-DTIMELOG_BUILD_CORE_TESTS=OFF",
                        "-DTIMELOG_BUILD_PY_TESTS=OFF"]
                if not build(log, wt, bd, a.jobs, "_timelog", opts):
                    return "CONFLICT", "extension build failed with the fix reverted (see log)"
                (pkg / "timelog").mkdir(parents=True)
                for f in (wt / "python" / "timelog").iterdir():
                    if f.suffix in (".py", ".pyi") or f.name == "py.typed":
                        shutil.copy2(f, pkg / "timelog")
                shutil.copy2(sorted(bd.rglob("_timelog*.so"))[0], pkg / "timelog")
                for i, (_, p) in tests.items():
                    if p:
                        res[i].append(f"py{k} {py_results(log, wt, py, pkg, p)}")
        per = {i: "KILLED" if any(" failed" in r for r in rs) else
               "SURVIVED" if any(r.endswith("passed") for r in rs) else "NOTEST" for i, rs in res.items() if rs}
        status = "NOTEST" if "NOTEST" in per.values() else "SURVIVED" if "SURVIVED" in per.values() else "KILLED"
        return status, "; ".join(f"F-{i} {per[i]} ({', '.join(res[i])})" for i in per)
    finally:
        git("worktree", "remove", "--force", str(wt), check=False)
        shutil.rmtree(bdir, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("range", help="A..B; the scratch worktrees are made at B")
    ap.add_argument("--root", type=Path, required=True, help="output dir: worktrees, builds, logs, summary")
    ap.add_argument("--map", type=Path, help="lines '<sha or unique prefix> F-xxx [F-yyy ...]'")
    ap.add_argument("--py", default="", help="comma list of interpreters for the pytest tests")
    ap.add_argument("--jobs", default=str(max(2, (os.cpu_count() or 4) // 4)))
    a = ap.parse_args()
    a.root = a.root.resolve()
    (a.root / "logs").mkdir(parents=True, exist_ok=True)
    a.py = [p for p in a.py.split(",") if p] or [os.environ.get("TL_PY_314T") or os.environ.get("TL_PY_313")
                                                 or sys.executable]
    tip = git("rev-parse", "--verify", a.range.split("..")[-1] + "^{commit}").stdout.strip()
    mapped: dict[str, list[str]] = {}
    for line in (a.map.read_text().splitlines() if a.map else []):
        words = line.split("#")[0].split()
        if words:
            sha = git("rev-parse", "--verify", words[0] + "^{commit}").stdout.strip()
            mapped[sha] = [w[2:] for w in words[1:] if re.fullmatch(r"F-\d{3}", w)]
    results = []
    log = git("log", "--reverse", "--format=%H%x09%s", a.range).stdout.splitlines()
    for sha in mapped.keys() - {line.split("\t")[0] for line in log}:
        print(f"warning: mapped commit {sha[:9]} is not in {a.range}, not checked", file=sys.stderr)
    for line in log:
        sha, subject = line.split("\t", 1)
        if sha in mapped:
            ids = mapped[sha]
        elif subject.startswith("fix(F-"):
            ids = re.findall(r"F-(\d{3})", subject.split(":")[0])
        else:
            continue
        status, detail = check_commit(a, tip, sha, ids)
        results.append({"commit": sha[:9], "subject": subject, "ids": ["F-" + i for i in ids], "status": status,
                        "detail": detail})
        print(f"{sha[:9]} {status:8} {detail}", flush=True)
    git("worktree", "prune", check=False)
    (a.root / "revert_check.json").write_text(json.dumps({"range": a.range, "tip": tip, "commits": results}, indent=1))
    md = [f"# Revert check: {a.range} (tip {tip[:9]})", "", "| Commit | Subject | IDs | Status | Detail |",
          "|---|---|---|---|---|"]
    md += [f"| {r['commit']} | {r['subject'][:70]} | {' '.join(r['ids'])} | {r['status']} | {r['detail']} |"
           for r in results]
    (a.root / "revert_check.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))
    return 1 if any(r["status"] in ("SURVIVED", "NOTEST") for r in results) else 0


if __name__ == "__main__":
    sys.exit(main())
