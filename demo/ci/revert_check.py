#!/usr/bin/env python3
"""Revert each fix of a commit range and check that its regression tests fail without it.

    python3 demo/ci/revert_check.py A..B --root DIR [--map FILE] [--ratchet MUTANTS_JSON] [--deferred FILE]
                                         [--py PYTHON[,PYTHON]] [--jobs N]

Checks the non-merge commits of A..B whose subject starts with "fix(F-xxx)" or "fix(F-xxx, F-yyy, ...)" (the IDs)
and the commits named in --map (default demo/ci/revert_map.txt; lines "<sha or unique prefix> F-xxx [F-yyy ...]", or
"<sha> none" for a commit that changes no behaviour; # starts a comment; a map entry wins over the subject; any other
line exits 2). Any other commit that changes a shipped file (PRODUCT), even one with a malformed fix(F- subject, is
UNCHECKED and fails the run until the map names its findings or none.
For each checked commit, in a detached scratch worktree at B, per finding ID, the tests whose names carry it (f0xx)
run first WITH the fix, where they must pass (else UNSTABLE: a flaky or broken test proves nothing); then the commit's
product changes are reverse-applied (not the test directories, demo/ci/mutants.py, docs/ or *.md: a commit with
nothing else is NOTEST), what the tests need is rebuilt, and they run again. The tests:
  core C tests registered as RUN_TEST(...) or RUN_TEST_OR_EXIT(...) in core/tests (selected with TL_TEST_FILTER;
  ASan+UBSan+LSan Debug);
  binding C tests declared TEST(...) in bindings/cpython/tests (their executables through ctest, read per test;
  ASan+UBSan Debug against the first --py);
  pytest tests def test_...() in python/tests and demo/tests (pytest -k on each --py; default TL_PY_314T, else
  TL_PY_313, else this Python; Release extension).
Per finding: KILLED (its tests fail without the fix: good), SURVIVED (they still pass: bad), CONFLICT (the reverse
apply or a build failed), NOTEST (no test carries the ID, or none of its tests ran), UNSTABLE, DEFERRED (listed in
--deferred, default demo/ci/revert_deferred.txt, lines "F-xxx <guard>[,<guard>...] <why>": not reverted; it passes
only when each guard is a leg of the full tier, validate_matrix.FULL, or a ratchet row that is KILLED). A CONFLICT,
NOTEST or UNSTABLE is covered when the finding's ratchet rows (rows of --ratchet, the mutants.json that
demo/ci/mutants.py wrote for tip B without --only, named F-xxx or F-xxx-..., expect killed) are all KILLED, a threaded
row in 3 of 3 runs. A commit shows its worst finding. Exit 1 on any SURVIVED, UNCHECKED, unguarded DEFERRED, or
uncovered CONFLICT, NOTEST or UNSTABLE; 2 on a malformed --map line, or a ratchet summary from another commit or from
an --only run.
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
from validate_matrix import FULL, JOBS, cmake, heavy_slot, kill_live_on_signals, nopreload, probe, run

SRC = Path(__file__).resolve().parents[2]
# Not reverted: the tests, the ratchet table and the docs (every unit edits them; no test outcome depends on them)
KEEP = ["core/tests", "bindings/cpython/tests", "python/tests", "demo/tests", "demo/ci/mutants.py", "docs"]
# What ships (engine, binding, facade, build): a commit that changes it is checked, or the map says why not
PRODUCT = ["core/src", "core/include", "bindings/cpython/src", "bindings/cpython/include",
           "bindings/cpython/CMakeLists.txt", "python/timelog", "CMakeLists.txt", "pyproject.toml"]
RANK = ["DEFERRED", "KILLED", "CONFLICT", "NOTEST", "UNSTABLE", "SURVIVED"]  # a commit shows its worst finding


def git(*args: str, cwd: Path = SRC, check: bool = True, stdin: str | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "-C", str(cwd), *args], input=stdin, capture_output=True, text=True, check=check)


def tests_for(tip: str, fid: str) -> dict[str, list]:
    """Tests at tip whose names carry finding fid ("021"): core C names, binding C (file stem, name) pairs, and pytest
    names in python/tests and in demo/tests."""
    tok = re.compile(rf"(^|_)f{fid}(?!\d)")

    def grep(pattern: str, path: str) -> list[tuple[str, str]]:  # (file, match); git grep prints tip:file:match
        out = git("grep", "-o", "-E", pattern, tip, "--", path, check=False).stdout
        return [tuple(line.split(":", 2)[1:]) for line in out.splitlines()]

    def names(pattern: str, path: str, cut=lambda m: m[4:]) -> list:  # "def test_x" -> "test_x"
        return sorted({n for _, m in grep(pattern, path) if tok.search(n := cut(m))})

    bind = sorted({(Path(f).stem, m[5:-1]) for f, m in grep(r"^TEST\([a-z0-9_]+\)", "bindings/cpython/tests")
                   if tok.search(m[5:-1])})
    # RUN_TEST(name) and RUN_TEST_OR_EXIT(name), the threaded tests' form since F-116 (cp2b-c-1)
    return {"c": names(r"RUN_TEST(_OR_EXIT)?\([a-z0-9_]+\)", "core/tests", lambda m: m[m.index("(") + 1:-1]),
            "bind": bind, "py": names(r"def test_[A-Za-z0-9_]+", "python/tests"),
            "demo": names(r"def test_[A-Za-z0-9_]+", "demo/tests")}


def no_gil(log: Path, py: str) -> dict:
    """PYTHON_GIL=0 for a free-threaded interpreter, as the matrix runs it."""
    gil = probe(log, py, "import sysconfig; print('PROBE', sysconfig.get_config_var('Py_GIL_DISABLED'))")
    return {"PYTHON_GIL": "0"} if gil == "1" else {}


def c_results(log: Path, wt: Path, bd: Path, names: list[str]) -> str:
    """'failed', 'passed' or 'not run' for one ID's C tests."""
    env = {"TL_TEST_FILTER": ",".join(names), "ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1",
           "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1",
           "LSAN_OPTIONS": f"suppressions={wt / '.lsan-suppressions'}"}
    rc, out = run(nopreload([bd / "test_timelog"]), log, env, wt, timeout=900)
    if "no tests ran" in out:  # test_timelog exits 1 when the filter selects nothing (F-060)
        return "not run"
    if rc and rc != 124:  # LSan ends the process before stdout is flushed: run again without it so the log shows why
        rc2, _ = run(nopreload([bd / "test_timelog"]), log, {**env, "ASAN_OPTIONS": "detect_leaks=0"}, wt, timeout=900)
        return "failed" if rc2 else "failed (a leak only)"
    if rc:
        return "failed"  # a hang
    m = re.search(r"Test Results: (\d+) passed, 0 failed", out)
    return "passed" if m and int(m.group(1)) == len(names) else "not run"


def bind_results(log: Path, wt: Path, bd: Path, py: str, tests: list[tuple[str, str]]) -> dict[str, str]:
    """Run the binding test executables holding tests (file stem, name) through ctest; per name 'failed', 'passed' or
    'not run' from its '  name... PASS' line (a name printed without PASS or FAIL crashed inside the test)."""
    ctests = sorted({stem.removeprefix("test_") + "_tests" for stem, _ in tests})
    env = {"ASAN_OPTIONS": "detect_leaks=0:halt_on_error=1", "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1",
           **no_gil(log, py)}
    _, out = run(nopreload(["ctest", "--test-dir", bd, "-V", "--timeout", "900", "-R", f"^({'|'.join(ctests)})$"]),
                 log, env, wt, timeout=1800)
    return {name: bind_status(out, name) for _, name in tests}


def bind_status(out: str, name: str) -> str:
    """One binding test's result in ctest -V output: the first PASS or FAIL after '  name...', before the next test's
    '... '. A test may print a note first, '(index 512 -> 64 slots) PASS'; a failing one prints its message, FAIL,
    then the harness's stray PASS (F-229). A name followed by neither crashed inside the test."""
    m = re.search(rf"\b{re.escape(name)}\.\.\.((?:(?!\.\.\. ).)*?)(PASS|FAIL)", out, re.DOTALL)
    return "not run" if not m else "passed" if m.group(2) == "PASS" else "failed"


def py_results(log: Path, wt: Path, py: str, pkg: Path, names: list[str], tests: str) -> str:
    env = {"PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1", **no_gil(log, py)}
    rc, out = run([py, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-k", " or ".join(names), tests], log, env, wt,
                  timeout=1800)
    last = ([ln for ln in out.splitlines() if ln.strip()] or [""])[-1]  # "1 failed, 2 passed in 3.2s"
    counts = {k: int(n) for n, k in re.findall(r"(\d+) (passed|failed|errors?)", last)}
    if rc not in (0, 5) or counts.get("failed") or counts.get("error") or counts.get("errors"):
        return "failed"
    return "passed" if counts.get("passed") else "not run"  # rc 5 / all skipped: nothing ran


def run_tests(a: argparse.Namespace, log: Path, wt: Path, bdir: Path, tests: dict) -> dict[str, list[str]] | str:
    """Build what tests need in wt and run them: per ID results such as ['c passed', 'py0 failed']; a str when a build
    failed. The build dirs persist, so the run after the reverse apply rebuilds only what the revert changed."""
    res: dict[str, list[str]] = {i: [] for i in tests}
    if any(t["c"] for t in tests.values()):
        if not cmake(log, wt, bdir / "c", ["-DCMAKE_BUILD_TYPE=Debug", "-DTIMELOG_BUILD_PYTHON=OFF",
                                           "-DTIMELOG_BUILD_PY_TESTS=OFF"], ["test_timelog"], a.jobs):
            return "the C build failed (see log)"
        for i, t in tests.items():
            if t["c"]:
                res[i].append(f"c {c_results(log, wt, bdir / 'c', t['c'])}")
    bind = sorted({x for t in tests.values() for x in t["bind"]})
    if bind:
        if not cmake(log, wt, bdir / "bind", ["-DCMAKE_BUILD_TYPE=Debug", f"-DPython3_EXECUTABLE={a.py[0]}",
                                              "-DTIMELOG_BUILD_CORE_TESTS=OFF", "-DTIMELOG_BUILD_PY_TESTS=ON"],
                     sorted({stem for stem, _ in bind}), a.jobs):
            return "the binding test build failed (see log)"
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
            if not cmake(log, wt, bd, opts, ["_timelog"], a.jobs):
                return "the extension build failed (see log)"
            # stage into the worktree's own package: demo modules put <tree>/python first on sys.path
            shutil.copy2(sorted(bd.rglob("_timelog*.so"))[0], wt / "python" / "timelog")
            for i, t in tests.items():
                for kind, where in (("py", "python/tests"), ("demo", "demo/tests")):
                    if t[kind]:
                        res[i].append(f"{kind}{k} {py_results(log, wt, py, wt / 'python', t[kind], where)}")
    return res


def verdict(with_fix: list[str], reverted: list[str]) -> tuple[str, str]:
    """A finding's verdict from its test results with the fix and with the fix reverted."""
    if any(" failed" in r for r in with_fix):
        return "UNSTABLE", "its tests fail WITH the fix: " + ", ".join(with_fix)
    return ("KILLED" if any(" failed" in r for r in reverted) else
            "SURVIVED" if any(r.endswith(" passed") for r in reverted) else "NOTEST"), ", ".join(reverted)


def revert_and_test(a: argparse.Namespace, tip: str, sha: str, tests: dict) -> dict[str, tuple[str, str]]:
    """Per ID with tests: (KILLED | SURVIVED | NOTEST | CONFLICT | UNSTABLE, detail)."""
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
        with_fix = run_tests(a, log, wt, bdir, tests)  # first green with the fix: a flaky test proves nothing
        if isinstance(with_fix, str):
            return conflict(f"{with_fix} at the tip")
        p = git("apply", "-R", "--3way", cwd=wt, check=False, stdin=patch)
        with open(log, "a") as f:
            f.write(f"\n$ git apply -R --3way\n{p.stdout}{p.stderr}")
        if p.returncode:
            return conflict((p.stderr.strip().splitlines() or ["reverse apply failed"])[-1][:160])
        reverted = run_tests(a, log, wt, bdir, tests)
        if isinstance(reverted, str):
            return conflict(f"{reverted} with the fix reverted")
        return {i: verdict(with_fix[i], reverted[i]) for i in tests}
    finally:
        git("worktree", "remove", "--force", str(wt), check=False)
        shutil.rmtree(bdir, ignore_errors=True)


def proven(r: dict) -> bool:
    """A ratchet row stands for its finding: KILLED, or an accepted hang of its named test, or any accepted failure of a
    row with no killer (F-227), and a threaded row in every one of at least 3 runs."""
    k, _, n = r.get("runs", "0/0").partition("/")
    return (r["result"] == "KILLED" or (bool(r.get("accept")) and (r["result"] == "TIMEOUT" or not r.get("kills")))
            ) and (not r["threaded"] or int(k) == int(n) >= 3)


def finding_rows(rows: list[dict], fid: str) -> list[dict]:
    """The ratchet rows of finding fid: named F-xxx or F-xxx-..., expect killed."""
    return [r for r in rows if re.match(rf"F-{fid}(-|$)", r["name"]) and r["expect"] == "killed"]


def guard_problems(guards: list[str], rows: list[dict]) -> list[str]:
    """Why a deferral's guards do not stand in for its revert ([] when they all do): each must be a leg of the full
    tier or an expect-killed ratchet row that proves itself."""
    if not guards:
        return ["it names no check"]
    bad = []
    for g in guards:
        named = [r for r in rows if r["name"] == g and r["expect"] == "killed"]
        if g not in FULL and not named:
            bad.append(f"{g} is neither a full-tier leg nor an expect-killed row of the ratchet")
        elif not all(proven(r) for r in named):
            bad.append(f"{g} " + ", ".join(f"[{r['suite']}] {r['result']} {r.get('runs', '')}" for r in named))
    return bad


def check_commit(a: argparse.Namespace, tip: str, sha: str, ids: list[str]) -> tuple[str, bool, str]:
    """(status, gate passed, detail): per ID DEFERRED, KILLED, SURVIVED, CONFLICT, NOTEST or UNSTABLE; guarded,
    ratchet-covered or not."""
    per = {i: ("DEFERRED", f"{a.deferred[i][1]}; guards {','.join(a.deferred[i][0])}") for i in ids if i in a.deferred}
    tests = {i: tests_for(tip, i) for i in ids if i not in per}
    per |= {i: ("NOTEST", "no test carries it") for i, t in tests.items() if not any(t.values())}
    if any(i not in per for i in tests):
        per |= revert_and_test(a, tip, sha, {i: t for i, t in tests.items() if i not in per})
    ok, parts = True, []
    for i in ids:
        status, detail = per[i]
        if status == "DEFERRED":
            bad = guard_problems(a.deferred[i][0], a.ratchet)
            ok &= not bad
            detail += "" if not bad else ": UNGUARDED, " + "; ".join(bad)
        if status in ("CONFLICT", "NOTEST", "UNSTABLE"):
            rows = finding_rows(a.ratchet, i)
            covered = bool(rows) and all(proven(r) for r in rows)
            ok &= covered
            detail += ("; ratchet: " + ", ".join(f"{r['name']} [{r['suite']}] {r['result']} {r.get('runs', '')}"
                                                 for r in rows) if rows else "; no ratchet row") + \
                ("" if covered else ": UNCOVERED")
        ok &= status != "SURVIVED"
        parts.append(f"F-{i} {status} ({detail})")
    return max((per[i][0] for i in ids), key=RANK.index), ok, "; ".join(parts)


def load_ratchet(path: Path | None, tip: str) -> list[dict] | None:
    """The rows of a mutants.py summary of tip: [] without --ratchet; None (exit 2) when it is from another commit or
    from an --only run, whose rows are a selection: a finding's other rows never ran."""
    if path is None:
        return []
    data = json.loads(path.read_text())
    if data.get("head") != tip:
        print(f"--ratchet {path} is from {data.get('head') or 'an unknown commit'}, not the tip {tip}", file=sys.stderr)
        return None
    if data.get("only") != []:
        print(f"--ratchet {path} is from an --only run ({data.get('only', 'not recorded')}): give it the whole "
              f"ratchet's summary", file=sys.stderr)
        return None
    return data["rows"]


def map_ids(words: list[str]) -> list[str] | None:
    """The findings of a map line, the words after its sha: [] for exactly 'none', the IDs when every word is F-xxx;
    None for anything else (F-171,F-152, F-28, f-171, nothing), which stops the run: a typo is no 'none' (cp0-v-6)."""
    if words == ["none"]:
        return []
    return [w[2:] for w in words] if words and all(re.fullmatch(r"F-\d{3}", w) for w in words) else None


def finding_ids(sha: str, subject: str, mapped: dict[str, list[str]]) -> list[str] | None:
    """The findings a commit claims: its map entry ([] for none), else the IDs of a fix(F-xxx[, F-yyy ...]) subject;
    None if neither, a malformed ID list included (fix(F-28), fix(F-171,F-28)): UNCHECKED, never NONE (cp0-v-6)."""
    if sha in mapped:
        return mapped[sha]
    m = re.match(r"fix\((F-\d{3}(?:,\s*F-\d{3})*)\)", subject)
    return re.findall(r"\d{3}", m.group(1)) if m else None


def ships(paths: list[str]) -> bool:
    """A shipped file among paths (PRODUCT)."""
    return any(p == s or p.startswith(s + "/") for p in paths for s in PRODUCT)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("range", help="A..B; the scratch worktrees are made at B")
    ap.add_argument("--root", type=Path, required=True, help="output dir: worktrees, builds, logs, summary")
    ap.add_argument("--map", type=Path, default=SRC / "demo" / "ci" / "revert_map.txt",
                    help="lines '<sha or unique prefix> F-xxx [F-yyy ...]' or '<sha> none' (default: "
                         "demo/ci/revert_map.txt)")
    ap.add_argument("--ratchet", type=Path, help="mutants.json of demo/ci/mutants.py run on tip B")
    ap.add_argument("--deferred", type=Path, default=SRC / "demo" / "ci" / "revert_deferred.txt",
                    help="lines 'F-xxx <guard>[,<guard>...] <why>' (default: demo/ci/revert_deferred.txt)")
    ap.add_argument("--py", default="", help="comma list of interpreters for the pytest tests")
    ap.add_argument("--jobs", default=JOBS)
    a = ap.parse_args()
    kill_live_on_signals()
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
        w = line.split("#")[0].split(maxsplit=2)
        if w and re.fullmatch(r"F-\d{3}", w[0]):
            a.deferred[w[0][2:]] = (w[1].split(",") if len(w) > 1 else [], w[2] if len(w) > 2 else "")
    mapped: dict[str, list[str]] = {}
    for line in a.map.read_text().splitlines() if a.map.is_file() else []:
        words = line.split("#")[0].split()
        if words:
            ids = map_ids(words[1:])
            if ids is None:
                print(f"{a.map}: {line!r}: want '<sha> F-xxx [F-yyy ...]' or '<sha> none'", file=sys.stderr)
                return 2
            sha = git("rev-parse", "--verify", "--quiet", words[0] + "^{commit}", check=False).stdout.strip()
            if not sha:
                print(f"warning: map entry {words[0]} is no commit here", file=sys.stderr)
            elif git("merge-base", "--is-ancestor", sha, tip, check=False).returncode:
                print(f"warning: mapped commit {sha[:9]} is not in the history of {tip[:9]}", file=sys.stderr)
            mapped[sha] = ids
    slot = heavy_slot(a.root)  # noqa: F841 (held until exit: it builds and tests like a matrix leg)
    results = []
    for line in git("log", "--reverse", "--no-merges", "--format=%H%x09%s", a.range).stdout.splitlines():
        sha, subject = line.split("\t", 1)
        ids = finding_ids(sha, subject, mapped)
        if ids is None and not ships(git("diff", "--name-only", f"{sha}^", sha).stdout.split()):
            continue  # tests, docs, CI: nothing a revert could judge
        if ids is None:
            status, ok, detail = "UNCHECKED", False, ("it changes shipped files and names no finding: map it in "
                                                      "demo/ci/revert_map.txt (F-xxx, or none)")
        elif not ids:
            status, ok, detail = "NONE", True, "no behaviour change (map)"
        else:
            status, ok, detail = check_commit(a, tip, sha, ids)
        results.append({"commit": sha[:9], "subject": subject, "ids": ["F-" + i for i in ids or []],
                        "status": status, "gate": "ok" if ok else "FAIL", "detail": detail})
        print(f"{sha[:9]} {status:9} {'ok  ' if ok else 'FAIL'} {detail}", flush=True)
    git("worktree", "prune", check=False)
    bad = [r for r in results if r["gate"] == "FAIL"]
    n = lambda *s: sum(r["status"] in s for r in results)  # noqa: E731
    line = (f"revert_check: {len(results)} commits, {n('KILLED')} killed, "
            f"{sum(r['status'] in ('CONFLICT', 'NOTEST', 'UNSTABLE') and r['gate'] == 'ok' for r in results)} "
            f"covered by the ratchet, {n('DEFERRED')} deferred, {n('NONE')} without behaviour change, "
            f"{n('UNCHECKED')} unchecked, {len(bad)} failing")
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
