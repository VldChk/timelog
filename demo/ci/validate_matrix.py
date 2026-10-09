#!/usr/bin/env python3
"""Local validation matrix: build and run every timelog suite on every interpreter and sanitizer.

    python3 demo/ci/validate_matrix.py --root DIR [--tier quick|full|rigor] [--legs a,b] [--jobs N] [--parallel N]
                                       [--fuzz-seconds S]

Interpreters come from TL_PY_<KEY> (KEY: 312 313 314 314T DBG DBGFT, and TSANFT for a free-threaded CPython built
with --with-thread-sanitizer; TL_TSANFT_SUPP may list CPython-internal suppression files, os.pathsep-separated); each
needs pytest and pytest-timeout. The lab legs need TL_LAB_DIR (the owner's untracked lab/). A leg whose prerequisite
is missing is SKIP, never PASS. Writes DIR/summary.json and DIR/summary.md, one log per leg in DIR/logs; exits 1
if any leg failed.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import fcntl
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

SRC = Path(__file__).resolve().parents[2]
QUICK = ["c-asan", "py-313", "py-314t", "static"]
FULL = ["c-asan", "c-tsan", "c-rel", "py-312", "py-313", "py-314", "py-314t", "py-dbg", "py-dbgft", "py-asan",
        "ft-tsan", "ft-tsan-full", "lab-313", "lab-314t", "static", "typing", "mutation", "perf"]
FULL += ["oracle", "fuzz"]  # rigor = the full tier with long oracle and fuzz budgets
FT_KEYS = {"314t", "dbgft"}


class Skip(Exception):
    pass


class Fail(Exception):
    pass


def interp(key: str) -> str:
    p = os.environ.get("TL_PY_" + key.upper(), "")
    if not p or not Path(p).exists():
        raise Skip(f"TL_PY_{key.upper()} not set")
    return p


def nopreload(cmd: list) -> list:
    # ponytail: only this machine needs it (a preload library crashes sanitizer runtimes); harmless elsewhere.
    if Path("/etc/ld.so.preload").exists() and shutil.which("bwrap"):
        return ["bwrap", "--dev-bind", "/", "/", "--ro-bind", "/dev/null", "/etc/ld.so.preload", *cmd]
    return cmd


def inside(env: dict, cmd: list) -> list:
    """Set env only for the inner process: an LD_PRELOAD on bwrap or setarch itself crashes them."""
    return ["env", *[f"{k}={v}" for k, v in env.items()], *cmd]


def gcc_lib(name: str) -> str:
    return subprocess.run(["gcc", f"-print-file-name={name}"], capture_output=True, text=True).stdout.strip()


def private_home(home: Path, pkg: Path, trees: dict) -> Path:
    """A parent dir whose python/ is the package under test, for code that puts <parent>/python on sys.path."""
    shutil.rmtree(home, ignore_errors=True)
    home.mkdir(parents=True)
    for name, path in trees.items():
        if path.is_dir():
            shutil.copytree(path, home / name, ignore=shutil.ignore_patterns("__pycache__", "REPORT*.md"))
        else:
            shutil.copy2(path, home / name)
    (home / "python").symlink_to(pkg)
    return home


class Leg:
    def __init__(self, name: str, a: argparse.Namespace):
        self.name, self.a = name, a
        self.log = a.root / "logs" / f"{name}.log"
        self.notes: list[str] = []

    def sh(self, cmd: list, env: dict | None = None, timeout: int = 5400, cwd: Path | None = None) -> int:
        with open(self.log, "a") as f:
            f.write(f"\n$ {' '.join(map(str, cmd))}\n")
            f.flush()
            try:
                return subprocess.run([str(c) for c in cmd], cwd=cwd or SRC, env={**os.environ, **(env or {})},
                                      stdout=f, stderr=subprocess.STDOUT, timeout=timeout).returncode
            except subprocess.TimeoutExpired:
                f.write(f"\nTIMEOUT after {timeout}s\n")
                return 124

    def tail(self, pattern: str) -> str:
        lines = [ln for ln in self.log.read_text(errors="replace").splitlines() if re.search(pattern, ln)]
        return lines[-1].strip() if lines else ""

    def build(self, tag: str, btype: str, py: str | None = None, san: str = "address-undefined",
              core: bool = False, pytests: bool = False, python: bool = True, wrap=lambda c: c) -> Path:
        bd = self.a.root / "build" / tag
        on = lambda b: "ON" if b else "OFF"  # noqa: E731
        cfg = ["cmake", "-S", SRC, "-B", bd, f"-DCMAKE_BUILD_TYPE={btype}", f"-DTIMELOG_SANITIZER={san}",
               "-DTIMELOG_BUILD_DEMOS=OFF", "-DTIMELOG_STAGE_PYTHON_MODULE=OFF", f"-DTIMELOG_BUILD_CORE_TESTS={on(core)}",
               f"-DTIMELOG_BUILD_PY_TESTS={on(pytests)}", f"-DTIMELOG_BUILD_PYTHON={on(python)}"]
        if py:
            cfg.append(f"-DPython3_EXECUTABLE={py}")
        target = ["--target", "timelog_e2e_build"] if python else []
        if self.sh(wrap(cfg)) or self.sh(wrap(["cmake", "--build", bd, "-j", self.a.jobs, *target])):
            raise Fail(f"build {tag} failed")
        return bd

    def stage(self, key: str, bd: Path) -> Path:
        """Package dir = the facade sources of SRC plus the extension just built; returns the PYTHONPATH entry."""
        pkg = self.a.root / "pkg" / key
        shutil.rmtree(pkg, ignore_errors=True)
        dst = pkg / "timelog"
        dst.mkdir(parents=True)
        for f in (SRC / "python" / "timelog").iterdir():
            if f.suffix in (".py", ".pyi", ".typed") or f.name == "py.typed":
                shutil.copy2(f, dst)
        so = sorted(bd.rglob("_timelog*.so"))
        if not so:
            raise Fail("no extension module built")
        shutil.copy2(so[0], dst)
        return pkg

    def check_module(self, py: str, pkg: Path, env: dict, wrap=lambda c: c) -> None:
        out = subprocess.run(wrap([py, "-c", "import timelog._timelog as m; print(m.__file__)"]), cwd=SRC,
                             env={**os.environ, **env, "PYTHONPATH": str(pkg)}, capture_output=True, text=True)
        path = out.stdout.strip().splitlines()[-1] if out.stdout.strip() else out.stderr.strip()[-300:]
        if not path.startswith(str(pkg)):
            raise Fail(f"imported the wrong module: {path}")

    def pytest(self, py: str, pkg: Path, env: dict, args: list, cwd: Path | None = None) -> None:
        env = {**env, "PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1"}
        self.check_module(py, pkg, env)
        rc = self.sh([py, "-m", "pytest", "-q", "-p", "no:cacheprovider", "--timeout=900", *args], env=env, cwd=cwd)
        self.notes.append(self.tail(r"(passed|failed|error|no tests ran)"))
        if rc:
            raise Fail(f"pytest rc={rc}")


def leg_c_asan(L: Leg) -> None:
    bd = L.build("c-asan", "Debug", py=interp("313"), core=True, pytests=True)
    env = {"ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1", "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1",
           "LSAN_OPTIONS": f"suppressions={SRC / '.lsan-suppressions'}"}
    rc1 = L.sh(nopreload(["ctest", "--test-dir", bd, "-L", "core_group", "-j", "4", "--output-on-failure",
                          "--no-tests=error"]), env=env)
    L.notes.append("core: " + L.tail(r"tests passed|tests failed"))
    env["ASAN_OPTIONS"] = "detect_leaks=0:halt_on_error=1"
    rc2 = L.sh(nopreload(["ctest", "--test-dir", bd, "-R", r"^py_.*_tests$", "-E", "^py_module_tests$",
                          "--output-on-failure", "--no-tests=error"]), env=env)
    L.notes.append("binding: " + L.tail(r"tests passed|tests failed"))
    # ctest pins py_module_tests to <src>/python, which needs a staged module; run it on this build's package.
    pkg = L.stage("c-asan", bd)
    home = subprocess.run([interp("313"), "-c", "import sys; print(sys.base_prefix)"], capture_output=True,
                          text=True).stdout.strip()  # a venv's bin/ is not a CPython home for an embedded interpreter
    rc3 = L.sh(nopreload([bd / "bindings" / "cpython" / "test_py_module"]),
               env={**env, "PYTHONPATH": str(pkg), "PYTHONHOME": home})
    L.notes.append(f"py_module_tests on staged package rc={rc3}")
    if rc1 or rc2 or rc3:
        raise Fail(f"ctest core rc={rc1} binding rc={rc2} py_module rc={rc3}")


def leg_c_tsan(L: Leg) -> None:
    bd = L.build("c-tsan", "Debug", san="thread", core=True, python=False)
    env = {"TSAN_OPTIONS": f"halt_on_error=1:report_signal_unsafe=0:second_deadlock_stack=1:"
                           f"suppressions={SRC / '.tsan-suppressions'}"}
    rc = L.sh(nopreload(["setarch", "-R", "ctest", "--test-dir", bd, "-L", "core_group", "-j", "4",
                         "--output-on-failure", "--no-tests=error"]), env=env)
    L.notes.append(L.tail(r"tests passed|tests failed"))
    if rc:
        raise Fail(f"ctest rc={rc}")


def leg_c_rel(L: Leg) -> None:
    bd = L.build("c-rel", "Release", core=True, python=False)
    rc = L.sh(["ctest", "--test-dir", bd, "-L", "core_group", "-j", "4", "--output-on-failure", "--no-tests=error"])
    L.notes.append(L.tail(r"tests passed|tests failed"))
    if rc:
        raise Fail(f"ctest rc={rc}")


def leg_py(L: Leg, key: str) -> None:
    py = interp(key)
    pkg = L.stage(key, L.build(f"py-{key}", "Release", py=py))
    env = {"PYTHON_GIL": "0"} if key in FT_KEYS else {}
    marks = [] if L.a.tier != "quick" else ["-m", "not stress"]
    L.pytest(py, pkg, env, ["python/tests", *marks])
    if L.a.tier != "quick" and (SRC / "demo" / "tests").is_dir() and key == "313":
        # demo modules put <repo>/python first on sys.path
        home = private_home(L.a.root / "demohome", pkg, {"demo": SRC / "demo", "pyproject.toml": SRC / "pyproject.toml"})
        L.pytest(py, pkg, env, ["demo/tests"], cwd=home)


def leg_py_asan(L: Leg) -> None:
    py = interp("314")
    pkg = L.stage("asan", L.build("py-asan", "Debug", py=py))
    pre = {"LD_PRELOAD": f"{gcc_lib('libasan.so')}:{gcc_lib('libubsan.so')}"}
    env = {"PYTHONMALLOC": "malloc", "PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1",
           "ASAN_OPTIONS": "detect_leaks=0:halt_on_error=1", "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1"}
    L.check_module(py, pkg, env, wrap=lambda c: nopreload(inside(pre, c)))
    rc = L.sh(nopreload(inside(pre, [py, "-m", "pytest", "-q", "-p", "no:cacheprovider", "--timeout=1800",
                                     "python/tests", "-m", "not stress"])), env=env)
    L.notes.append(L.tail(r"(passed|failed|error)"))
    if rc:
        raise Fail(f"pytest under ASan rc={rc}")


def leg_ft_tsan(L: Leg) -> None:
    py = interp("314t")
    pkg = L.stage("tsan-ft", L.build("ft-tsan", "RelWithDebInfo", py=py, san="thread"))
    rep = L.a.root / "logs" / "tsan-ft"
    shutil.rmtree(rep, ignore_errors=True)
    rep.mkdir(parents=True)
    pre = {"LD_PRELOAD": gcc_lib("libtsan.so")}
    env = {"PYTHON_GIL": "0", "TIMELOG_SHORT_STRESS": "1", "PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1",
           "TSAN_OPTIONS": f"halt_on_error=0:second_deadlock_stack=1:report_signal_unsafe=0:"
                           f"suppressions={SRC / '.tsan-suppressions'}:log_path={rep}/report"}
    wrap = lambda c: nopreload(["setarch", "-R", *inside(pre, c)])  # noqa: E731
    L.check_module(py, pkg, env, wrap=wrap)
    rc = L.sh(wrap([py, "-m", "pytest", "-q", "-p", "no:cacheprovider", "--timeout=1800",
                    "python/tests/test_free_threading.py", "python/tests/test_freethreaded_stress.py"]), env=env)
    L.notes.append(L.tail(r"(passed|failed|error)"))
    n = sum(len(re.findall(r"(WARNING|ERROR): ThreadSanitizer", f.read_text(errors="replace")))
            for f in rep.glob("report*"))
    L.notes.append(f"tsan reports: {n} (in {rep})")
    if rc or n:
        raise Fail(f"pytest rc={rc}, {n} TSan reports")


def leg_ft_tsan_full(L: Leg) -> None:
    """The whole suite and the lab's concurrent domains on a TSan-built free-threaded CPython (TL_PY_TSANFT):
    unlike ft-tsan, TSan sees the interpreter's own locks, GC and refcounting."""
    py = interp("tsanft")
    wrap = lambda c: nopreload(["setarch", "-R", *c])  # noqa: E731  (cmake runs this interpreter too)
    pkg = L.stage("tsanft", L.build("ft-tsan-full", "RelWithDebInfo", py=py, san="thread", wrap=wrap))
    rep = L.a.root / "logs" / "tsan-ft-full"
    shutil.rmtree(rep, ignore_errors=True)
    rep.mkdir(parents=True)
    supp = rep / "suppressions.txt"  # TSan takes one file: the repo's rules plus CPython-internal lists
    extra = [Path(p) for p in os.environ.get("TL_TSANFT_SUPP", "").split(os.pathsep) if p]
    supp.write_text("".join(f.read_text() + "\n" for f in [SRC / ".tsan-suppressions", *extra] if f.is_file()))
    env = {"PYTHON_GIL": "0", "TIMELOG_SHORT_STRESS": "1", "PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1",
           "TSAN_OPTIONS": f"halt_on_error=0:second_deadlock_stack=1:report_signal_unsafe=0:suppressions={supp}:"
                           f"log_path={rep}/report"}
    L.check_module(py, pkg, env, wrap=wrap)
    rc = L.sh(wrap([py, "-m", "pytest", "-q", "-p", "no:cacheprovider", "--timeout=1800", "python/tests",
                    "-m", "not stress"]), env=env, timeout=7200)
    L.notes.append(L.tail(r"(passed|failed|error)"))
    lab = Path(os.environ.get("TL_LAB_DIR", ""))
    if (lab / "run_lab.py").is_file():
        home = private_home(L.a.root / "labhome-tsanft", pkg, {"lab": lab})
        # ponytail: two domains, --quick: the whole lab under an instrumented interpreter takes over 30 minutes
        doms = [a for d in ["concurrency", "lifecycle_concurrent"] for a in ("--domain", d)]
        rc = L.sh(wrap([py, home / "lab" / "run_lab.py", "--quick", *doms, "--report", rep / "lab.md"]),
                  env={**env, "TIMELOG_LAB_SCALE": "1"}, timeout=1800) or rc
        L.notes.append("lab: " + L.tail(r"TOTAL"))
    n = sum(len(re.findall(r"(WARNING|ERROR): ThreadSanitizer", f.read_text(errors="replace")))
            for f in rep.glob("report*"))
    L.notes.append(f"tsan reports: {n} (in {rep})")
    if rc or n:
        raise Fail(f"rc={rc}, {n} TSan reports")


def leg_lab(L: Leg, key: str) -> None:
    lab = Path(os.environ.get("TL_LAB_DIR", ""))
    if not (lab / "run_lab.py").is_file():
        raise Skip("TL_LAB_DIR not set")
    py = interp(key)
    pkg = L.stage(key, L.build(f"py-{key}", "Release", py=py))
    home = private_home(L.a.root / f"labhome-{key}", pkg, {"lab": lab})  # the lab puts <parent>/python first
    env = {"PYTHON_GIL": "0"} if key in FT_KEYS else {}
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    rc = L.sh([py, home / "lab" / "run_lab.py", "--report", L.a.root / "logs" / f"lab-{key}.md"], env=env,
              timeout=7200)
    L.notes.append(L.tail(r"[0-9]+ */ *[0-9]+|passed|FAIL"))
    if rc:
        raise Fail(f"lab rc={rc}")


def leg_static(L: Leg) -> None:
    py = interp("313")
    bad = []
    for name, cmd in [("layer_a", [py, "demo/ci/check_layer_a_static.py"]),
                      ("docs_consistency", [py, "demo/ci/check_docs_consistency.py"]),
                      ("ruff", [py, "-m", "ruff", "check", "python/timelog"])]:
        if L.sh(cmd):
            bad.append(name)
    tu = L.a.root / "header_tu.c"
    tu.write_text('#include "timelog/timelog.h"\nint main(void) { return 0; }\n')
    for std in ["c89", "c99", "c11", "c17", "c2x"]:
        if L.sh(["gcc", f"-std={std}", "-pedantic", "-Wall", "-Wextra", "-Werror", "-fsyntax-only",
                 "-I", SRC / "core" / "include", tu]):
            bad.append(f"header-{std}")
    L.notes.append("failed: " + (", ".join(bad) if bad else "none"))
    if bad:
        raise Fail(", ".join(bad))


def leg_typing(L: Leg) -> None:
    py = interp("313")
    pkg = L.stage("313", L.build("py-313", "Release", py=py))
    bad = [n for n, cmd in [("mypy", [py, "-m", "mypy", "--strict", pkg / "timelog"]),
                            ("pyright", [py, "-m", "pyright", pkg / "timelog"])] if L.sh(cmd)]
    L.notes.append("failed: " + (", ".join(bad) if bad else "none"))
    if bad:
        raise Fail(", ".join(bad))


def leg_mutation(L: Leg) -> None:
    """demo/ci/mutants.py: every planted defect is killed, or survives exactly as its row documents."""
    out = L.a.root / "mutation"
    rc = L.sh([sys.executable, SRC / "demo" / "ci" / "mutants.py", "--work", out, "--jobs", L.a.jobs], timeout=3600)
    L.notes.append(L.tail(r"^mutants:"))
    if rc:
        raise Fail(f"mutants.py rc={rc}, see {out / 'mutants.md'}")


def leg_perf(L: Leg) -> None:
    """benchmarks/ab.py against --perf-base. Run it alone (--legs perf): parallel legs make the numbers noisy."""
    if not L.a.perf_base:
        raise Skip("no --perf-base")
    out = L.a.root / "perf"
    rc = L.sh([sys.executable, SRC / "benchmarks" / "ab.py", "--a", L.a.perf_base.resolve(), "--b", SRC,
               "--out", out, "--py", interp("313"), "--expect", "auto", "--jobs", L.a.jobs], timeout=7200)
    L.notes.append(L.tail(r"^benchmarks:"))
    if rc:
        raise Fail(f"ab.py rc={rc}, see {out / 'ab.md'}")


def harness_runs(L: Leg, runs: dict, env: dict) -> list[str]:
    """Run {name: (cmd, timeout)} --jobs at a time, one log each in logs/<leg>/<name>.log; returns the failures."""
    (L.a.root / "logs" / L.name).mkdir(parents=True, exist_ok=True)

    def one(item: tuple) -> str:
        name, (cmd, timeout) = item
        sub = Leg(f"{L.name}/{name}", L.a)
        sub.log.write_text("")
        rc = sub.sh(cmd, env=env, timeout=timeout)
        return f"{name} rc={rc}: {sub.tail(r'MISMATCH|FUZZ FAILURE|ERROR:|runtime error|TIMEOUT')}" if rc else ""

    with cf.ThreadPoolExecutor(int(L.a.jobs)) as ex:
        bad = [r for r in ex.map(one, runs.items()) if r]
    with open(L.log, "a") as f:
        f.write(f"\n{len(runs) - len(bad)} of {len(runs)} runs clean; logs in {L.a.root / 'logs' / L.name}\n")
        f.writelines(b + "\n" for b in bad)
    return bad


def leg_oracle(L: Leg) -> None:
    """core/tests/oracle under ASan+UBSan: diff_model over random logs, every fuzz_ops configuration (x10 in rigor)."""
    bd = L.build("oracle", "Debug", python=False)
    if L.sh(["cmake", "--build", bd, "-j", L.a.jobs, "--target", "oracle_diff_model", "oracle_fuzz_ops"]):
        raise Fail("build of the oracle targets failed")
    x = 10 if L.a.tier == "rigor" else 1
    env = {"ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1:abort_on_error=1",
           "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1:abort_on_error=1",
           "LSAN_OPTIONS": f"suppressions={SRC / '.lsan-suppressions'}"}
    runs = {f"diff_model-{s}": (nopreload([bd / "oracle_diff_model", s, 250 * x]), 3600 * x)
            for s in range(1, 2000 * x, 250 * x)}
    for c in range(14):  # 5 and 10 run the background worker, where injected faults are off
        runs[f"fuzz_ops-c{c}"] = (nopreload([bd / "oracle_fuzz_ops", c, 1, 20000 * x]), 1800 * x)
        if c not in (5, 10):  # faults in 30 % of the calls: at 10 % a half-applied delete (F-022) went unseen
            runs[f"fuzz_ops-c{c}-fault"] = (nopreload([bd / "oracle_fuzz_ops", c, 2, 10000 * x, 30]), 1800 * x)
    bad = harness_runs(L, runs, env)
    L.notes.append(f"{len(runs) - len(bad)}/{len(runs)} runs clean: diff_model {2000 * x} logs, fuzz_ops 14 "
                   f"configurations x {20000 * x} ops + 12 with faults")
    if bad:
        L.notes.append(bad[0])
        raise Fail(f"{len(bad)} oracle runs failed")


def leg_fuzz(L: Leg) -> None:
    """libFuzzer on core/tests/oracle/lf_ops.c (background worker): ASan+UBSan, then TSan; corpus under the root."""
    cc = shutil.which("clang-18") or shutil.which("clang")
    if not cc:
        raise Skip("clang not found")
    secs = L.a.fuzz_seconds or (1800 if L.a.tier == "rigor" else 120)
    corpus = L.a.root / "fuzz" / "corpus"
    corpus.mkdir(parents=True, exist_ok=True)
    bad = []
    for flavour, san, env, wrap in [
            ("asan", "address-undefined", {"ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1",
                                           "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1"}, nopreload),
            ("tsan", "thread", {"TSAN_OPTIONS": f"halt_on_error=1:second_deadlock_stack=1:report_signal_unsafe=0:"
                                                f"suppressions={SRC / '.tsan-suppressions'}"},
             lambda c: nopreload(["setarch", "-R", *c]))]:
        bd = L.build(f"fuzz-{flavour}", "Debug", san=san, python=False,
                     wrap=lambda c: inside({"CC": cc, "CFLAGS": "-fsanitize=fuzzer-no-link"}, c))
        if L.sh(["cmake", "--build", bd, "-j", L.a.jobs, "--target", "oracle_lf_ops"]):
            raise Fail(f"build of oracle_lf_ops ({flavour}) failed")
        art = L.a.root / "fuzz" / f"artifacts-{flavour}"
        shutil.rmtree(art, ignore_errors=True)
        art.mkdir(parents=True)
        # long inputs from the start: 60 s reach more coverage than the default slow length ramp
        rc = L.sh(wrap([bd / "oracle_lf_ops", f"-max_total_time={secs}", "-max_len=2048", "-len_control=0",
                        "-timeout=120", "-rss_limit_mb=4000", "-seed=1", f"-artifact_prefix={art}/",
                        "-print_final_stats=1", corpus]),
                  env=env, timeout=secs + 900)
        found = sorted(f for f in art.iterdir() if not f.name.startswith("slow-unit-"))  # slow = machine load
        L.notes.append(f"{flavour} {secs}s: {L.tail(r'stat::number_of_executed_units').split(':')[-1].strip()} "
                       f"execs, artifacts {len(found)}")
        if rc or found:
            bad.append(f"{flavour} rc={rc} {L.tail(r'LF-FAIL|ERROR:|runtime error')} {found[0] if found else ''}")
    L.notes.append(f"corpus {len(list(corpus.iterdir()))} inputs in {corpus}")
    if bad:
        raise Fail("; ".join(bad))


LEGS = {"c-asan": leg_c_asan, "c-tsan": leg_c_tsan, "c-rel": leg_c_rel, "py-asan": leg_py_asan,
        "ft-tsan": leg_ft_tsan, "ft-tsan-full": leg_ft_tsan_full, "static": leg_static, "typing": leg_typing,
        "mutation": leg_mutation, "perf": leg_perf,
        "oracle": leg_oracle, "fuzz": leg_fuzz,
        **{f"py-{k}": (lambda L, k=k: leg_py(L, k)) for k in ["312", "313", "314", "314t", "dbg", "dbgft"]},
        **{f"lab-{k}": (lambda L, k=k: leg_lab(L, k)) for k in ["313", "314t"]}}


def run_leg(name: str, a: argparse.Namespace) -> dict:
    L = Leg(name, a)
    L.log.write_text(f"leg {name} on {SRC} at {time.strftime('%Y-%m-%d %H:%M:%S')}\n")
    t = time.monotonic()
    try:
        LEGS[name](L)
        status, why = "PASS", ""
    except Skip as e:
        status, why = "SKIP", str(e)
    except Fail as e:
        status, why = "FAIL", str(e)
    except Exception as e:  # a bug in this script must not read as a pass
        status, why = "FAIL", f"driver error: {type(e).__name__}: {e}"
    return {"leg": name, "status": status, "why": why, "notes": [n for n in L.notes if n],
            "seconds": round(time.monotonic() - t), "log": str(L.log)}


def heavy_slot():
    """Hold one of TL_HEAVY_SLOTS machine-wide slots (lock files in TL_HEAVY_LOCK_DIR) until exit, so parallel agents
    queue for heavy runs instead of oversubscribing the CPU budget. No-op when the directory is unset or a parent
    already holds a slot (the full tier's mutation leg runs mutants.py)."""
    d = os.environ.get("TL_HEAVY_LOCK_DIR")
    if not d or os.environ.get("TL_HEAVY_SLOT_HELD"):
        return None
    Path(d).mkdir(parents=True, exist_ok=True)
    n, said = int(os.environ.get("TL_HEAVY_SLOTS", "2")), False
    while True:
        for i in range(n):
            f = open(Path(d) / f"slot{i}", "w")
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                os.environ["TL_HEAVY_SLOT_HELD"] = "1"
                return f
            except BlockingIOError:
                f.close()
        if not said:
            print(f"waiting for one of {n} heavy-run slots in {d}", file=sys.stderr, flush=True)
            said = True
        time.sleep(15)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", type=Path, required=True, help="output dir: builds, packages, logs, summary")
    ap.add_argument("--tier", choices=["quick", "full", "rigor"], default="quick")
    ap.add_argument("--fuzz-seconds", type=int, help="libFuzzer time per flavour (default 120, rigor 1800)")
    ap.add_argument("--legs", default="", help="comma list; default: the tier's legs")
    ap.add_argument("--jobs", default=str(max(2, len(os.sched_getaffinity(0)) // 4)))
    ap.add_argument("--parallel", type=int, default=3, help="legs run at once")
    ap.add_argument("--perf-base", type=Path, help="perf leg: A/B this checkout against this tree (else SKIP)")
    a = ap.parse_args()
    a.root = a.root.resolve()
    (a.root / "logs").mkdir(parents=True, exist_ok=True)
    names = [n for n in a.legs.split(",") if n] or (QUICK if a.tier == "quick" else FULL)
    unknown = [n for n in names if n not in LEGS]
    if unknown:
        ap.error(f"unknown legs: {unknown}; known: {sorted(LEGS)}")
    # Legs that share a build dir must not build it concurrently: py-313 / lab-313 / typing, py-314t / lab-314t.
    groups: dict[str, list[str]] = {}
    for n in names:
        key = {"lab-313": "py-313", "typing": "py-313", "lab-314t": "py-314t"}.get(n, n)
        groups.setdefault(key, []).append(n)
    slot = heavy_slot() if a.tier != "quick" else None  # noqa: F841 (held until exit)
    started = time.strftime("%Y-%m-%d %H:%M:%S")
    with cf.ThreadPoolExecutor(a.parallel) as ex:
        futs = [ex.submit(lambda g: [run_leg(n, a) for n in g], g) for g in groups.values()]
        results = sorted((r for f in futs for r in f.result()), key=lambda r: names.index(r["leg"]))
    head = subprocess.run(["git", "-C", SRC, "rev-parse", "--short", "HEAD"], capture_output=True, text=True)
    dirty = subprocess.run(["git", "-C", SRC, "status", "--porcelain", "--untracked-files=no"], capture_output=True,
                           text=True).stdout.strip()
    summary = {"src": str(SRC), "head": head.stdout.strip() + ("+dirty" if dirty else ""), "tier": a.tier,
               "started": started, "finished": time.strftime("%Y-%m-%d %H:%M:%S"), "legs": results}
    (a.root / "summary.json").write_text(json.dumps(summary, indent=1))
    md = [f"# Validation matrix: {summary['head']} ({a.tier})", "", f"{started} to {summary['finished']}, {SRC}", "",
          "| Leg | Status | Seconds | Detail |", "|---|---|---|---|"]
    md += [f"| {r['leg']} | {r['status']} | {r['seconds']} | {'; '.join([r['why'], *r['notes']]).strip('; ')} |"
           for r in results]
    (a.root / "summary.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))
    return 1 if any(r["status"] == "FAIL" for r in results) else 0


if __name__ == "__main__":
    sys.exit(main())
