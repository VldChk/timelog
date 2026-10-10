#!/usr/bin/env python3
"""Revert each fix of a commit range and check that its regression tests fail without it.

    python3 demo/ci/revert_check.py A..B --root DIR [--map FILE] [--ratchet MUTANTS_JSON] [--deferred FILE]
                                         [--py PYTHON[,PYTHON]] [--jobs N]

Checks the commits of A..B whose subject starts with "fix(F-" (finding IDs from the subject) and the commits named
in --map (lines "<sha or unique prefix> F-xxx [F-yyy ...]", # starts a comment; a map entry wins over the subject).
For each one, in a detached scratch worktree at B: reverse-apply the commit's product changes (not the test
directories, demo/ci/mutants.py, docs/ or *.md: a commit with nothing else is NOTEST), build what the tests need, and
run, per finding ID, the tests whose names carry it (f0xx):
  core C tests registered as RUN_TEST(...) in core/tests (selected with TL_TEST_FILTER; ASan+UBSan+LSan Debug);
  binding C tests declared TEST(...) in bindings/cpython/tests (their executables through ctest, read per test;
  ASan+UBSan Debug against the first --py);
  pytest tests def test_...() in python/tests and demo/tests (pytest -k on each --py; default TL_PY_314T, else
  TL_PY_313, else this Python; Release extension).
Per finding: KILLED (its tests fail without the fix: good), SURVIVED (they still pass: bad), CONFLICT (the reverse
apply or a build failed), NOTEST (no test carries the ID, or none of its tests ran), DEFERRED (listed in --deferred,
default demo/ci/revert_deferred.txt, lines "F-xxx <where it is verified>": not reverted, reported with that reason,
never fails the run). A CONFLICT or NOTEST is covered when the finding's ratchet rows (rows of --ratchet, the
mutants.json that demo/ci/mutants.py wrote for tip B, named F-xxx or F-xxx-..., expect killed) are all KILLED.
A commit shows its worst finding. Exit 1 on any SURVIVED, or any CONFLICT or NOTEST the ratchet does not cover; 2 on a
ratchet summary from another commit. Run it on a tip whose matrix is green: the tests must pass WITH the fixes.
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
# Not reverted: the tests, the ratchet table and the docs (every unit edits them; no test outcome depends on them)
KEEP = ["core/tests", "bindings/cpython/tests", "python/tests", "demo/tests", "demo/ci/mutants.py", "docs"]
RANK = ["DEFERRED", "KILLED", "CONFLICT", "NOTEST", "SURVIVED"]  # a commit shows its worst finding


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


def tests_for(tip: str, fid: str) -> dict[str, list]:
    """Tests at tip whose names carry finding fid ("021"): core C names, binding C (file stem, name) pairs, and pytest
    names in python/tests and in demo/tests."""
    tok = re.compile(rf"(^|_)f{fid}(?!\d)")

    def grep(pattern: str, path: str) -> list[tuple[str, str]]:  # (file, match); git grep prints tip:file:match
        out = git("grep", "-o", "-E", pattern, tip, "--", path, check=False).stdout
        return [tuple(line.split(":", 2)[1:]) for line in out.splitlines()]

    def names(pattern: str, path: str, cut: slice) -> list:
        return sorted({n for _, m in grep(pattern, path) if tok.search(n := m[cut])})

    bind = sorted({(Path(f).stem, m[5:-1]) for f, m in grep(r"^TEST\([a-z0-9_]+\)", "bindings/cpython/tests")
                   if tok.search(m[5:-1])})
    return {"c": names(r"RUN_TEST\([a-z0-9_]+\)", "core/tests", slice(9, -1)), "bind": bind,
            "py": names(r"def test_[A-Za-z0-9_]+", "python/tests", slice(4, None)),
            "demo": names(r"def test_[A-Za-z0-9_]+", "demo/tests", slice(4, None))}


def build(log: Path, wt: Path, bd: Path, jobs: str, targets: list[str], opts: list[str]) -> bool:
    cfg = ["cmake", "-S", wt, "-B", bd, "-DTIMELOG_BUILD_DEMOS=OFF", "-DTIMELOG_STAGE_PYTHON_MODULE=OFF", *opts]
    return run(log, cfg, wt)[0] == 0 and \
        run(log, ["cmake", "--build", bd, "-j", jobs, "--target", *targets], wt)[0] == 0


def c_results(log: Path, wt: Path, bd: Path, names: list[str]) -> str:
    """'failed', 'passed' or 'not run' for one ID's C tests."""
    env = {"TL_TEST_FILTER": ",".join(names), "ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1",
           "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1",
           "LSAN_OPTIONS": f"suppressions={wt / '.lsan-suppressions'}"}
    rc, out = run(log, nopreload([bd / "test_timelog"]), wt, env, timeout=900)
    if "no tests ran" in out:  # test_timelog exits 1 when the filter selects nothing (F-060)
        return "not run"
    if rc and rc != 124:  # LSan ends the process before stdout is flushed: run again without it so the log shows why
        rc2, _ = run(log, nopreload([bd / "test_timelog"]), wt, {**env, "ASAN_OPTIONS": "detect_leaks=0"}, timeout=900)
        return "failed" if rc2 else "failed (a leak only)"
    if rc:
        return "failed"  # a hang
    m = re.search(r"Test Results: (\d+) passed, 0 failed", out)
    return "passed" if m and int(m.group(1)) == len(names) else "not run"


def bind_results(log: Path, wt: Path, bd: Path, py: str, tests: list[tuple[str, str]]) -> dict[str, str]:
    """Run the binding test executables holding tests (file stem, name) through ctest; per name 'failed', 'passed' or
    'not run' from its '  name... PASS' line (a name printed without PASS or FAIL crashed inside the test)."""
    ft = subprocess.run([py, "-c", "import sysconfig; print(sysconfig.get_config_var('Py_GIL_DISABLED'))"],
                        capture_output=True, text=True).stdout.strip() == "1"
    ctests = sorted({stem.removeprefix("test_") + "_tests" for stem, _ in tests})
    env = {"ASAN_OPTIONS": "detect_leaks=0:halt_on_error=1", "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1",
           **({"PYTHON_GIL": "0"} if ft else {})}
    _, out = run(log, nopreload(["ctest", "--test-dir", bd, "-V", "--timeout", "900", "-R",
                                 f"^({'|'.join(ctests)})$"]), wt, env, timeout=1800)
    res = {}
    for _, name in tests:
        m = re.search(rf"\b{name}\.\.\. ?(PASS|FAIL)?", out)
        res[name] = "not run" if not m else "passed" if m.group(1) == "PASS" else "failed"
    return res


def py_results(log: Path, wt: Path, py: str, pkg: Path, names: list[str], tests: str) -> str:
    ft = subprocess.run([py, "-c", "import sysconfig; print(sysconfig.get_config_var('Py_GIL_DISABLED'))"],
                        capture_output=True, text=True).stdout.strip() == "1"
    env = {"PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1", **({"PYTHON_GIL": "0"} if ft else {})}
    rc, out = run(log, [py, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-k", " or ".join(names), tests],
                  wt, env, timeout=1800)
    last = ([ln for ln in out.splitlines() if ln.strip()] or [""])[-1]  # "1 failed, 2 passed in 3.2s"
    counts = {k: int(n) for n, k in re.findall(r"(\d+) (passed|failed|errors?)", last)}
    if rc not in (0, 5) or counts.get("failed") or counts.get("error") or counts.get("errors"):
        return "failed"
    return "passed" if counts.get("passed") else "not run"  # rc 5 / all skipped: nothing ran


def revert_and_test(a: argparse.Namespace, tip: str, sha: str, tests: dict) -> dict[str, tuple[str, str]]:
    """Per ID with tests: (KILLED | SURVIVED | NOTEST | CONFLICT, detail)."""
    short = sha[:9]
    log = a.root / "logs" / f"{short}.log"
    log.write_text(f"revert {sha} at {tip}; IDs {' '.join('F-' + i for i in tests)}\n")
    wt, bdir = a.root / "wt" / short, a.root / "build" / short
    shutil.rmtree(bdir, ignore_errors=True)
    git("worktree", "remove", "--force", str(wt), check=False)
    wt.parent.mkdir(parents=True, exist_ok=True)
    git("worktree", "add", "--detach", str(wt), tip)
    conflict = lambda why: {i: ("CONFLICT", why) for i in tests}  # noqa: E731
    try:
        patch = git("diff", f"{sha}^", sha, "--", ".", *[f":(exclude){d}" for d in KEEP],
                    ":(exclude,glob)**/*.md").stdout
        if not patch:
            return {i: ("NOTEST", "the commit changes no product code") for i in tests}
        p = git("apply", "-R", "--3way", cwd=wt, check=False, stdin=patch)
        with open(log, "a") as f:
            f.write(f"\n$ git apply -R --3way\n{p.stdout}{p.stderr}")
        if p.returncode:
            return conflict((p.stderr.strip().splitlines() or ["reverse apply failed"])[-1][:160])
        res: dict[str, list[str]] = {i: [] for i in tests}
        if any(t["c"] for t in tests.values()):
            if not build(log, wt, bdir / "c", a.jobs, ["test_timelog"],
                         ["-DCMAKE_BUILD_TYPE=Debug", "-DTIMELOG_BUILD_PYTHON=OFF", "-DTIMELOG_BUILD_PY_TESTS=OFF"]):
                return conflict("C build failed with the fix reverted (see log)")
            for i, t in tests.items():
                if t["c"]:
                    res[i].append(f"c {c_results(log, wt, bdir / 'c', t['c'])}")
        bind = sorted({x for t in tests.values() for x in t["bind"]})
        if bind:
            if not build(log, wt, bdir / "bind", a.jobs, sorted({stem for stem, _ in bind}),
                         ["-DCMAKE_BUILD_TYPE=Debug", f"-DPython3_EXECUTABLE={a.py[0]}",
                          "-DTIMELOG_BUILD_CORE_TESTS=OFF", "-DTIMELOG_BUILD_PY_TESTS=ON"]):
                return conflict("binding test build failed with the fix reverted (see log)")
            got = bind_results(log, wt, bdir / "bind", a.py[0], bind)
            for i, t in tests.items():
                if t["bind"]:
                    rs = [got[name] for _, name in t["bind"]]
                    res[i].append("bind " + ("failed" if "failed" in rs else "passed" if "passed" in rs else "not run"))
        if any(t["py"] or t["demo"] for t in tests.values()):
            for k, py in enumerate(a.py):
                bd = bdir / f"py{k}"
                opts = ["-DCMAKE_BUILD_TYPE=Release", f"-DPython3_EXECUTABLE={py}", "-DTIMELOG_BUILD_CORE_TESTS=OFF",
                        "-DTIMELOG_BUILD_PY_TESTS=OFF"]
                if not build(log, wt, bd, a.jobs, ["_timelog"], opts):
                    return conflict("extension build failed with the fix reverted (see log)")
                # stage into the worktree's own package: demo modules put <tree>/python first on sys.path
                shutil.copy2(sorted(bd.rglob("_timelog*.so"))[0], wt / "python" / "timelog")
                for i, t in tests.items():
                    for kind, where in (("py", "python/tests"), ("demo", "demo/tests")):
                        if t[kind]:
                            res[i].append(f"{kind}{k} {py_results(log, wt, py, wt / 'python', t[kind], where)}")
        return {i: ("KILLED" if any(" failed" in r for r in rs) else
                    "SURVIVED" if any(r.endswith(" passed") for r in rs) else "NOTEST", ", ".join(rs))
                for i, rs in res.items()}
    finally:
        git("worktree", "remove", "--force", str(wt), check=False)
        shutil.rmtree(bdir, ignore_errors=True)


def check_commit(a: argparse.Namespace, tip: str, sha: str, ids: list[str]) -> tuple[str, bool, str]:
    """(status, gate passed, detail): per ID DEFERRED, KILLED, SURVIVED, CONFLICT or NOTEST; ratchet-covered or not."""
    per = {i: ("DEFERRED", a.deferred[i]) for i in ids if i in a.deferred}
    tests = {i: tests_for(tip, i) for i in ids if i not in per}
    per |= {i: ("NOTEST", "no test carries it") for i, t in tests.items() if not any(t.values())}
    if any(i not in per for i in tests):
        per |= revert_and_test(a, tip, sha, {i: t for i, t in tests.items() if i not in per})
    ok, parts = True, []
    for i in ids:
        status, detail = per[i]
        if status in ("CONFLICT", "NOTEST"):
            rows = a.ratchet.get(i, [])
            covered = bool(rows) and all(r["result"] == "KILLED" for r in rows)
            ok &= covered
            detail += ("; ratchet: " + ", ".join(f"{r['name']} [{r['suite']}] {r['result']}" for r in rows)
                       if rows else "; no ratchet row") + ("" if covered else ": UNCOVERED")
        ok &= status != "SURVIVED"
        parts.append(f"F-{i} {status} ({detail})")
    return max((per[i][0] for i in ids), key=RANK.index), ok, "; ".join(parts)


def load_ratchet(path: Path | None, tip: str) -> dict[str, list[dict]] | None:
    """Finding ID -> its expect-killed rows from a mutants.py summary of tip ({} without --ratchet; None: wrong tip)."""
    if path is None:
        return {}
    data = json.loads(path.read_text())
    if data.get("head") != tip:
        print(f"--ratchet {path} is from {data.get('head') or 'an unknown commit'}, not the tip {tip}", file=sys.stderr)
        return None
    rows: dict[str, list[dict]] = {}
    for r in data["rows"]:
        m = re.match(r"F-(\d{3})(-|$)", r["name"])
        if m and r["expect"] == "killed":
            rows.setdefault(m.group(1), []).append(r)
    return rows


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("range", help="A..B; the scratch worktrees are made at B")
    ap.add_argument("--root", type=Path, required=True, help="output dir: worktrees, builds, logs, summary")
    ap.add_argument("--map", type=Path, help="lines '<sha or unique prefix> F-xxx [F-yyy ...]'")
    ap.add_argument("--ratchet", type=Path, help="mutants.json of demo/ci/mutants.py run on tip B")
    ap.add_argument("--deferred", type=Path, default=SRC / "demo" / "ci" / "revert_deferred.txt",
                    help="lines 'F-xxx <where it is verified>' (default: demo/ci/revert_deferred.txt)")
    ap.add_argument("--py", default="", help="comma list of interpreters for the pytest tests")
    ap.add_argument("--jobs", default=str(max(2, len(os.sched_getaffinity(0)) // 4)))
    a = ap.parse_args()
    a.root = a.root.resolve()
    (a.root / "logs").mkdir(parents=True, exist_ok=True)
    a.py = [p for p in a.py.split(",") if p] or [os.environ.get("TL_PY_314T") or os.environ.get("TL_PY_313")
                                                 or sys.executable]
    tip = git("rev-parse", "--verify", a.range.split("..")[-1] + "^{commit}").stdout.strip()
    a.ratchet = load_ratchet(a.ratchet, tip)
    if a.ratchet is None:
        return 2
    lines, a.deferred = a.deferred.read_text().splitlines() if a.deferred.is_file() else [], {}
    for line in lines:
        w = line.split("#")[0].split(maxsplit=1)
        if w and re.fullmatch(r"F-\d{3}", w[0]):
            a.deferred[w[0][2:]] = w[1] if len(w) > 1 else "deferred"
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
        status, ok, detail = check_commit(a, tip, sha, ids)
        results.append({"commit": sha[:9], "subject": subject, "ids": ["F-" + i for i in ids], "status": status,
                        "gate": "ok" if ok else "FAIL", "detail": detail})
        print(f"{sha[:9]} {status:8} {'ok  ' if ok else 'FAIL'} {detail}", flush=True)
    git("worktree", "prune", check=False)
    bad = [r for r in results if r["gate"] == "FAIL"]
    line = (f"revert_check: {len(results)} commits, {sum(r['status'] == 'KILLED' for r in results)} killed, "
            f"{sum(r['status'] in ('CONFLICT', 'NOTEST') and r['gate'] == 'ok' for r in results)} covered by the "
            f"ratchet, {sum(r['status'] == 'DEFERRED' for r in results)} deferred, {len(bad)} failing")
    (a.root / "revert_check.json").write_text(json.dumps({"range": a.range, "tip": tip, "summary": line,
                                                          "commits": results}, indent=1))
    md = [f"# Revert check: {a.range} (tip {tip[:9]})", "", line, "",
          "| Commit | Subject | IDs | Status | Gate | Detail |", "|---|---|---|---|---|---|"]
    md += [f"| {r['commit']} | {r['subject'][:70]} | {' '.join(r['ids'])} | {r['status']} | {r['gate']} | "
           f"{r['detail']} |" for r in results]
    (a.root / "revert_check.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
