#!/usr/bin/env python3
"""Local validation matrix: build and run timelog's suites and checks in legs, a tier's set or those --legs names.

    python3 demo/ci/validate_matrix.py --root DIR [--tier quick|full|rigor] [--legs a,b] [--jobs N] [--parallel N]
                                       [--fuzz-seconds S] [--perf-base TREE_OR_REF|A..B] [--perf-reps N]

Interpreters come from TL_PY_<KEY> (KEY: 312 313 314 314T DBG DBGFT, TSANFT for a free-threaded CPython built
with --with-thread-sanitizer, and 315 for the rigor tier's durability campaign); each needs pytest and pytest-timeout.
The lab legs run the tracked files of <tree>/lab. A leg whose interpreter, lab/ or clang (fuzz) is missing is SKIP,
never PASS, and so is perf without --perf-base once its gate tests (benchmarks/test_ab.py) pass; the summary lists
every SKIP with its reason. The durability leg fails instead when an interpreter it names is missing, and any other
missing prerequisite fails its leg as a failed command does: the pkg leg's pip needs network access to PyPI, and a
typing tool that gives no usable report fails the typing leg. No TSan run takes a suppressions file: the Python TSan
legs count reports with tsan_findings, as CI's TSan jobs do (validate_matrix.py tsan-gate LOG REPORT_DIR
[--gil-build]). The pkg leg checks the sdist's top level as packaging-pr does (validate_matrix.py sdist-check SDIST).
Writes DIR/summary.json and DIR/summary.md, one log per leg in DIR/logs; exits 1 if any leg failed, 3 if a tier
skipped a leg (perf without --perf-base excepted): a skip is not green.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import contextlib
import email.parser
import fcntl
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import tomllib
import zipfile
from collections import Counter
from pathlib import Path

SRC = Path(__file__).resolve().parents[2]
JOBS = str(max(2, len(os.sched_getaffinity(0)) // 4))  # build jobs: a quarter of the CPUs this run may use
QUICK = ["c-asan", "py-313", "py-314t", "static", "durability"]
FULL = ["c-asan", "c-bind-314t", "c-tsan", "c-rel", "py-312", "py-313", "py-314", "py-314t", "py-dbg", "py-dbgft",
        "py-asan", "ft-tsan", "ft-tsan-full", "lab-313", "lab-314t", "static", "typing", "pkg", "mutation", "perf"]
FULL += ["oracle", "fuzz"]  # rigor = the full tier with long oracle and fuzz budgets
FULL += ["py-314t-hooks", "py-313-hooks", "durability"]
FULL += ["c-bind-312"]  # F-259: the only leg that links a static libpython
FT_KEYS = {"314t", "dbgft", "tsanft"}   # the free-threaded interpreters: each runs with PYTHON_GIL=0
# Scenarios the lab legs must run: the whole lab, and ft-tsan-full's two concurrent domains. A commit that adds or
# deletes a scenario changes these numbers; a domain that stops importing or registering fails the leg (F-183).
LAB_ALL = 126
LAB_CONCURRENT = {"concurrency": 6, "lifecycle_concurrent": 8}
NO_LAB = "no tracked lab/ in the tree: it stays private, and the maintainer filters it out of what is pushed"
# An sdist's top level (F-081): what builds and tests the package, as pyproject.toml's sdist.exclude keeps it, and the
# backend's PKG-INFO
SDIST_TOP = ["CMakeLists.txt", "LICENSE", "PKG-INFO", "README.md", "bindings", "core", "pyproject.toml", "python"]
# ponytail: how a file below the top level may end, or be a fuzz seed. A private .py file passes, an accepted limit.
SDIST_BELOW = (".c", ".h", ".py", ".pyi", ".cmake", "/CMakeLists.txt", "/py.typed", "/.gitkeep",
               "/stubtest-allowlist.txt")
TSAN_REPORT_LINE = re.compile(r"(WARNING|ERROR|SUMMARY): ThreadSanitizer|ThreadSanitizer: reported \d+ warnings")
TL_FRAME = re.compile(r"\(_timelog[\w.-]*\+0x")  # a stack frame in timelog's extension
TL_TRAVERSE = re.compile(r" +#\d+ \w+_traverse .*" + TL_FRAME.pattern)  # a frame in a timelog *_traverse function
# The stack of each racing access of a report ("Previous atomic write of size 8 at ... by thread T1:" and its frames)
ACCESS_STACK = re.compile(r"^  (?:previous )?(?:atomic )?(?:read|write) of size .*\n((?: +#\d+ .*\n?)+)", re.M | re.I)
# CPython's own known races (race: any frame, race_top: frame #0), as its list for ft-tsan-full's interpreter has them
CPYTHON_RACES = re.findall(r"^(race|race_top):(\S+)", (Path(__file__).parent / "cpython_tsan_races.txt").read_text(),
                           re.M)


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
        return ["bwrap", "--dev-bind", "/", "/", "--ro-bind", "/dev/null", "/etc/ld.so.preload", "--die-with-parent",
                *cmd]
    return cmd


LIVE: set[int] = set()  # process groups of the commands running now


def run(cmd: list, log: Path, env: dict | None = None, cwd: Path | None = None, timeout: int = 5400) -> tuple[int, str]:
    """Run cmd in a session of its own with its output appended to log; returns (rc, that output). When it ends or times
    out (rc 124), whatever is left of its process group is killed: bwrap, ctest, pytest and sh leave children behind."""
    with open(log, "a") as f:
        f.write(f"\n$ {' '.join(map(str, cmd))}\n")
        f.flush()
        start = f.tell()
        p = subprocess.Popen([str(c) for c in cmd], cwd=cwd or SRC, env={**os.environ, **(env or {})}, stdout=f,
                             stderr=subprocess.STDOUT, start_new_session=True)
        LIVE.add(p.pid)
        try:
            rc = p.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(p.pid, signal.SIGTERM)  # a nested driver (the ratchet) kills its own sessions on SIGTERM
            with contextlib.suppress(subprocess.TimeoutExpired):
                p.wait(timeout=10)
            f.write(f"\nTIMEOUT after {timeout}s\n")
            rc = 124
        finally:
            LIVE.discard(p.pid)
            with contextlib.suppress(ProcessLookupError):
                os.killpg(p.pid, signal.SIGKILL)
            p.wait()
    return rc, log.read_bytes()[start:].decode(errors="replace")


def kill_live_on_signals() -> None:
    """SIGTERM, SIGINT or SIGHUP kill every command this process started, then exit: they run in sessions of their own,
    where neither the terminal nor a parent's timeout reaches them."""
    def kill(signum, frame):
        for g in list(LIVE):
            with contextlib.suppress(ProcessLookupError):
                os.killpg(g, signal.SIGKILL)
        os._exit(128 + signum)
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(s, kill)


def probe(log: Path, py: str, code: str, env: dict | None = None, cwd: Path | None = None, wrap=lambda c: c) -> str:
    """What `code` prints after 'PROBE ' under py, '' if nothing; 300 s at most, so a hung interpreter cannot hold a
    leg (and its heavy slot) forever."""
    m = re.search(r"^PROBE (.*)$", run(wrap([py, "-c", code]), log, env=env, cwd=cwd, timeout=300)[1], re.M)
    return m.group(1).strip() if m else ""


MODULE_PROBE = "import timelog._timelog as m; print('PROBE', m.__file__)"
# --capture=sys: what C code writes to fd 2 (an assert, a sanitizer report) reaches the log even when the process dies
PYTEST = ["-m", "pytest", "-q", "-p", "no:cacheprovider", "--capture=sys"]


def cmake(log: Path, src: Path, bd: Path, opts: list, targets: list, jobs: str, wrap=lambda c: c) -> bool:
    """Configure src into bd (no demos, nothing staged into the tree) and build targets (all if empty)."""
    cfg = ["cmake", "-S", src, "-B", bd, "-DTIMELOG_BUILD_DEMOS=OFF", "-DTIMELOG_STAGE_PYTHON_MODULE=OFF", *opts]
    build = ["cmake", "--build", bd, "-j", jobs, *(["--target", *targets] if targets else [])]
    return run(wrap(cfg), log)[0] == 0 and run(wrap(build), log)[0] == 0


def inside(env: dict, cmd: list) -> list:
    """Set env only for the inner process: an LD_PRELOAD on bwrap or setarch itself crashes them."""
    return ["env", *[f"{k}={v}" for k, v in env.items()], *cmd]


def gcc_lib(name: str) -> str:
    return subprocess.run(["gcc", f"-print-file-name={name}"], capture_output=True, text=True).stdout.strip()


def tracked(paths: list[str]) -> list[str]:
    """SRC's tracked files under paths (relative), as they are in the working tree."""
    out = subprocess.run(["git", "-C", SRC, "ls-files", "-z", "--", *paths], capture_output=True, text=True).stdout
    return [f for f in out.split("\0") if f and (SRC / f).is_file()]


def lab_count(total: str, want: int) -> str:
    """'' when the lab's TOTAL line shows exactly want scenarios, none skipped, else why the leg fails: a scenario that
    skips (hypothesis or numpy missing from the venv) counts toward (of N) but checks nothing (cp0-v-9)."""
    m = re.search(r"(\d+) skipped \(of (\d+)\)", total)
    if not m or int(m.group(2)) != want:
        return f"the lab ran {m.group(2) if m else 'no'} scenarios, not {want}"
    return f"the lab skipped {m.group(1)} of its {want} scenarios" if m.group(1) != "0" else ""


def cpython_known(stack: str) -> bool:
    """CPython's own list names the race of this access stack: a race: entry is in the name of a frame above its first
    _timelog frame (any frame, if it has none), a race_top: entry in frame #0's; a substring, as TSan matches them."""
    names = [ln.split()[1] for ln in stack.splitlines()]
    lead = names[:next((i for i, ln in enumerate(stack.splitlines()) if TL_FRAME.search(ln)), len(names))]
    # ponytail: function names only; TSan also matches a file or module name, which no entry of CPython's list is
    return any(entry in f for kind, entry in CPYTHON_RACES for f in (lead if kind == "race" else lead[:1]))


def collector_traverse(stack: str) -> bool:
    """The collector raced in a timelog tp_traverse slot: the stack's first frame outside libtsan is a _timelog
    *_traverse function, and the frame that called it is not timelog's (the interpreter made the call)."""
    frames = [f for f in stack.splitlines() if "(libtsan" not in f]
    return len(frames) > 1 and bool(TL_TRAVERSE.match(frames[0])) and not TL_FRAME.search(frames[1])


def tsan_findings(texts: list[str], stock: bool) -> tuple[list[str], str]:
    """The TSan findings in texts (leg logs, log_path reports) that fail a gate, and a tally line. Counted: any other
    ThreadSanitizer line than a report's header, summary or final count (a FATAL, a CHECK failure, ignores left
    enabled: with exitcode=0 such a death exits 0 mid-run), every ERROR, and every WARNING that involves timelog:
    timelog made one of the accesses, allocated the memory or created the thread or mutex (a stack whose first frame
    outside the TSan runtime is in _timelog), or an access raced inside a C-API call that timelog made (a _timelog frame
    deeper in a racing stack: PyDict_Next on a dict another thread writes, cp2b-a-9). The second kind is left out only
    when it is a data race and CPython's own list names the CPython frames above timelog's (cpython_known: its
    PyObject_Realloc race #132070 under PyDict_GetItemStringRef). TSan itself applies a race: entry to a
    heap-use-after-free too; this counter does not, so a use after free under those frames counts (Codex 111.7). The
    first kind is never left out: a name-based rule would hide a race between timelog and the CPython function it
    names (cp0-a-9, F-084). A WARNING with no _timelog frame is the interpreter's own.
    On a stock free-threaded interpreter (stock: ft-tsan and CI's free-threaded job), whose allocator and stop-the-world
    are atomics in uninstrumented libpython, two kinds of data race are not counted either. One whose previous access is
    by a finished thread: that is how memory a joined thread's object used looks when a new object reuses it (F-175's
    reports, and the same in iterator code, cp0-c-6). And one where the collector raced in a timelog tp_traverse slot
    (collector_traverse on a racing stack): a release build of CPython 3.14 (free-threaded) calls tp_traverse only with
    the world stopped (both pauses of gc_collect_internal, gc.get_referents, gc.get_referrers; read in 3.14.3, where a
    Py_DEBUG build also calls it from PyObject_GC_Track without a stop, so the rule holds for release builds only, as
    ft-tsan's and CI's 3.14t are; cp2b-v-1), which orders it against every write a thread makes with its thread state
    attached (F-067's reports: PyPageSpanIter_traverse under gc_propagate_alive against PyPageSpanIter_Create in a
    reader). Blind spot: a slot's read against a write timelog
    makes with no thread state attached (between Py_BEGIN_ALLOW_THREADS and Py_END_ALLOW_THREADS, which the
    stop-the-world does not wait for) is a real race that the stock rule drops. A helper the slot calls is not covered:
    tl_py_handle_ctx_traverse, PyTimelog_traverse's lock-free walk of the live table, runs against writers that need
    not be attached, so a race there counts. ft-tsan-full's instrumented interpreter counts both kinds: it sees the
    allocator and the stop-the-world. CI's GIL-build job counts both too: TSan sees the GIL's mutex."""
    counted, died, foreign, known, joined, traversed = [], [], 0, 0, 0, 0
    for text in texts:
        died += [ln for ln in text.splitlines() if "ThreadSanitizer" in ln and not TSAN_REPORT_LINE.search(ln)]
        parts = re.split(r"(WARNING|ERROR): ThreadSanitizer", text)
        for kind, body in zip(parts[1::2], parts[2::2]):
            stacks = [s.splitlines() for s in re.findall(r"(?:^ +#\d+ .*\n?)+", body, re.M)]
            ours = any(TL_FRAME.search(next((f for f in s if "(libtsan" not in f), "")) for s in stacks)
            racing = ACCESS_STACK.findall(body)
            called = any(TL_FRAME.search(s) for s in racing)
            prev = re.search(r"Previous (?:atomic )?(?:read|write) of size \d+ at \S+ by thread (T\d+)", body)
            if kind == "WARNING" and not ours and not called:
                foreign += 1
            elif kind == "WARNING" and not ours and body.startswith(": data race") and any(map(cpython_known, racing)):
                known += 1
            elif (kind == "WARNING" and stock and body.startswith(": data race") and prev
                  and re.search(rf"Thread {prev.group(1)} .*\(tid=\d+, finished\)", body)):
                joined += 1
            elif (kind == "WARNING" and stock and body.startswith(": data race")
                  and any(map(collector_traverse, racing))):
                traversed += 1
            else:
                counted.append(f"{kind}: ThreadSanitizer{body}")
    return counted + died, (f"tsan: {len(counted)} reports and {len(died)} other TSan lines counted, {foreign} the "
                            f"interpreter's own, {known} on CPython's list"
                            + (f", {joined} after a finished thread, {traversed} in the collector's traversal"
                               if stock else ""))


def tsan_count(L: Leg, rep: Path, stock: bool) -> int:
    """tsan_findings in the leg log and rep/report*: the count that fails the leg; the tally goes to the notes."""
    found, tally = tsan_findings([f.read_text(errors="replace") for f in [L.log, *sorted(rep.glob("report*"))]],
                                 stock)
    L.notes.append(f"{tally} (in {rep})")
    return len(found)


def tsan_gate(log: Path, rep: Path, stock: bool = True) -> int:
    """CI's TSan gate (sanitizers.yml): tsan_findings in log and rep/report*, as the ft-tsan leg counts them; the
    GIL-build job passes --gil-build (stock=False): TSan sees the GIL's mutex, which orders every object access there,
    so it needs neither stock exemption (cp2b-a-12). Prints what it counts and the tally; 1 if anything counts or rep is
    no directory (the reports went where the gate does not look, cp2b-a-6)."""
    if not rep.is_dir():
        print(f"tsan: no report directory {rep}")
        return 1
    found, tally = tsan_findings([f.read_text(errors="replace") for f in [log, *sorted(rep.glob("report*"))]],
                                 stock)
    print("\n\n".join([*found, f"{tally} (in {log} and {rep})"]))
    return 1 if found else 0


def private_home(home: Path, pkg: Path, paths: list[str]) -> Path:
    """A parent dir holding SRC's tracked files under paths, and python/ -> the package under test, for code that puts
    <parent>/python on sys.path. Untracked files stay out: a leg runs only what a commit can hold."""
    shutil.rmtree(home, ignore_errors=True)
    home.mkdir(parents=True)
    for rel in tracked(paths):
        (home / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(SRC / rel, home / rel)
    (home / "python").symlink_to(pkg)
    return home


class Leg:
    def __init__(self, name: str, a: argparse.Namespace):
        self.name, self.a = name, a
        self.log = a.root / "logs" / f"{name}.log"
        self.notes: list[str] = []

    def sh(self, cmd: list, env: dict | None = None, timeout: int = 5400, cwd: Path | None = None) -> int:
        return run(cmd, self.log, env, cwd, timeout)[0]

    def tail(self, pattern: str) -> str:
        lines = [ln for ln in self.log.read_text(errors="replace").splitlines() if re.search(pattern, ln)]
        return lines[-1].strip() if lines else ""

    def build(self, tag: str, btype: str, py: str | None = None, san: str = "address-undefined",
              core: bool = False, pytests: bool = False, python: bool = True, wrap=lambda c: c) -> Path:
        bd = self.a.root / "build" / tag
        on = lambda b: "ON" if b else "OFF"  # noqa: E731
        opts = [f"-DCMAKE_BUILD_TYPE={btype}", f"-DTIMELOG_SANITIZER={san}", f"-DTIMELOG_BUILD_CORE_TESTS={on(core)}",
                f"-DTIMELOG_BUILD_PY_TESTS={on(pytests)}", f"-DTIMELOG_BUILD_PYTHON={on(python)}",
                *([f"-DPython3_EXECUTABLE={py}"] if py else [])]
        if not cmake(self.log, SRC, bd, opts, ["timelog_e2e_build"] if python else [], self.a.jobs, wrap):
            raise Fail(f"build {tag} failed")
        return bd

    def stage(self, key: str, bd: Path) -> Path:
        """Package dir = the facade sources of SRC plus the extension just built; returns the PYTHONPATH entry. Fails
        the leg if SRC/python/timelog holds a built extension (a dev build stages one there, gitignored): code that
        puts SRC/python on sys.path would test it instead of the leg's build (F-225)."""
        if stray := sorted((SRC / "python" / "timelog").glob("_timelog*.so")):
            raise Fail(f"{stray[0]} is not the leg's build: delete it")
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
        path = probe(self.log, py, MODULE_PROBE, {**env, "PYTHONPATH": str(pkg)}, wrap=wrap)
        if not path.startswith(f"{pkg}/"):
            raise Fail(f"imported the wrong module: {path or 'none (the probe failed, see the log)'}")

    def pytest(self, py: str, pkg: Path, env: dict, args: list, cwd: Path | None = None) -> None:
        env = {**env, "PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1"}
        self.check_module(py, pkg, env)
        rc = self.sh([py, *PYTEST, "--timeout=900", *args], env=env, cwd=cwd)
        self.notes.append(self.tail(r"(passed|failed|error|no tests ran)"))
        if rc:
            raise Fail(f"pytest rc={rc}")


def c_tests(L: Leg, key: str, core: bool) -> None:
    """Debug ASan+UBSan build against TL_PY_<key>: the core ctests (if core), the binding C tests, py_module_tests."""
    py = interp(key)
    bd = L.build(L.name, "Debug", py=py, core=core, pytests=True)
    env = {"ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1", "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1",
           "LSAN_OPTIONS": f"suppressions={SRC / '.lsan-suppressions'}", **({"PYTHON_GIL": "0"} if key in FT_KEYS else {})}
    rc1 = 0
    if core:
        rc1 = L.sh(nopreload(["ctest", "--test-dir", bd, "-L", "core_group", "-j", L.a.jobs,
                              "--output-on-failure", "--no-tests=error"]), env=env)
        L.notes.append("core: " + L.tail(r"tests passed|tests failed"))
    env["ASAN_OPTIONS"] = "detect_leaks=0:halt_on_error=1"
    rc2 = L.sh(nopreload(["ctest", "--test-dir", bd, "-R", r"^py_.*_tests$", "-E", "^py_module_tests$",
                          "--output-on-failure", "--no-tests=error"]), env=env)
    L.notes.append("binding: " + L.tail(r"tests passed|tests failed"))
    # ctest pins py_module_tests to <src>/python, which needs a staged module; run it on this build's package.
    pkg = L.stage(L.name, bd)
    home = probe(L.log, py, "import sys; print('PROBE', sys.base_prefix)")  # a venv's bin/ is not a CPython home
    rc3 = L.sh(nopreload([bd / "bindings" / "cpython" / "test_py_module"]),
               env={**env, "PYTHONPATH": str(pkg), "PYTHONHOME": home})
    L.notes.append(f"py_module_tests on staged package rc={rc3}")
    if rc1 or rc2 or rc3:
        raise Fail(f"ctest core rc={rc1} binding rc={rc2} py_module rc={rc3}")


def leg_c_asan(L: Leg) -> None:
    c_tests(L, "313", core=True)


def leg_c_bind_314t(L: Leg) -> None:
    """The binding C tests on free-threaded 3.14t (F-071's local part); the core tests do not depend on Python."""
    c_tests(L, "314t", core=False)


def leg_c_bind_312(L: Leg) -> None:
    """The binding C tests on TL_PY_312, a static libpython: its test programs need libdl, libm and exported
    symbols (F-259), which the shared interpreters of the other binding legs never show."""
    c_tests(L, "312", core=False)


def leg_c_tsan(L: Leg) -> None:
    """The core groups under TSan as CI's thread-sanitizer-core job runs them: RelWithDebInfo (-O2, the shipped code
    shape), no suppressions, any report fails its group (F-059)."""
    bd = L.build("c-tsan", "RelWithDebInfo", san="thread", core=True, python=False)
    rc = L.sh(nopreload(["setarch", "-R", "ctest", "--test-dir", bd, "-L", "core_group", "-j", L.a.jobs,
                         "--output-on-failure", "--no-tests=error"]),
              env={"TSAN_OPTIONS": "halt_on_error=1:second_deadlock_stack=1"})
    L.notes.append(L.tail(r"tests passed|tests failed"))
    if rc:
        raise Fail(f"ctest rc={rc}")


def leg_c_rel(L: Leg) -> None:
    bd = L.build("c-rel", "Release", core=True, python=False)
    rc = L.sh(["ctest", "--test-dir", bd, "-L", "core_group", "-j", L.a.jobs, "--output-on-failure",
               "--no-tests=error"])
    L.notes.append(L.tail(r"tests passed|tests failed"))
    if rc:
        raise Fail(f"ctest rc={rc}")


def leg_py(L: Leg, key: str) -> None:
    py = interp(key)
    # The debug interpreters run a Debug engine without sanitizers (F-189): the lock-order tracker, the TL_ASSERTs and
    # the binding's assert()s run where the threads are (py-dbgft is the free-threaded suite on 3.14t-debug).
    debug = key in ("dbg", "dbgft")
    pkg = L.stage(key, L.build(f"py-{key}", "Debug" if debug else "Release", py=py, san="none" if debug else
                               "address-undefined"))
    env = {"PYTHON_GIL": "0"} if key in FT_KEYS else {}
    if L.a.tier != "quick":  # the full and rigor tiers run the stress tests, the compat stress harness included
        env["TIMELOG_STRESS_TESTS"] = "1"
    marks = [] if L.a.tier != "quick" else ["-m", "not stress"]
    L.pytest(py, pkg, env, ["python/tests", *marks])
    if L.a.tier != "quick" and (SRC / "demo" / "tests").is_dir() and key == "313":
        # demo modules put <repo>/python first on sys.path; the CI gate tests read .github/workflows, the
        # README's badges and docs/ (the required checks of CI_TESTS.md); the private tools' tests run where lab/ is
        home = private_home(L.a.root / "demohome", pkg,
                            ["demo", "lab", "pyproject.toml", ".github", "README.md", "docs"])
        L.pytest(py, pkg, env, ["demo/tests", *tracked(["lab/ci/test_process_tools.py"])], cwd=home)


def leg_py_314t_hooks(L: Leg) -> None:
    """3.14t with the test seams compiled in (-DTL_PY_MODULE_TEST_HOOKS; wheels never define it): the seam tests run
    here, and TL_REQUIRE_TEST_HOOKS=1 makes them fail, not skip, if the build lacks the seams."""
    py = interp("314t")
    seams = lambda c: inside({"CFLAGS": "-DTL_PY_MODULE_TEST_HOOKS"}, c)  # noqa: E731  (seeds CMAKE_C_FLAGS)
    pkg = L.stage("314t-hooks", L.build("py-314t-hooks", "Release", py=py, wrap=seams))
    L.pytest(py, pkg, {"PYTHON_GIL": "0", "TL_REQUIRE_TEST_HOOKS": "1", "TIMELOG_STRESS_TESTS": "1"},
             ["python/tests", "-m", "freethreading or stress"])
    L.pytest(py, pkg, {"PYTHON_GIL": "0"}, ["python/tests/test_durability.py"])  # F-261's slice, with faults here


def leg_py_313_hooks(L: Leg) -> None:
    """3.13, a GIL build, with the test seams: the seam tests of the long calls and the backpressure wait, whose GIL
    halves froze the whole interpreter (F-002, F-003; CP4-A-2). The free-threaded-only cases skip; a few seconds."""
    py = interp("313")
    seams = lambda c: inside({"CFLAGS": "-DTL_PY_MODULE_TEST_HOOKS"}, c)  # noqa: E731  (seeds CMAKE_C_FLAGS)
    pkg = L.stage("313-hooks", L.build("py-313-hooks", "Release", py=py, wrap=seams))
    L.pytest(py, pkg, {"TL_REQUIRE_TEST_HOOKS": "1"},
             ["python/tests/test_concurrency_stalls.py", "python/tests/test_ft_deadlocks.py",
              "python/tests/test_free_threading.py::test_f211_a_close_or_a_reopen_while_a_batch_write_registers_its_payloads",
              "python/tests/test_durability.py"])  # F-211's race test, a seam test too; F-261's slice, with faults here


def leg_py_asan(L: Leg) -> None:
    """The selection of sanitizers.yml's facade step, python/tests with -m "not timing" and no TIMELOG_STRESS_TESTS: a
    stress-marked test that does not gate itself runs there under ASan (CP6C-B-1: the RSS tests did, and failed), so
    it runs here too. The `timing` tests, which compare the cost of one operation at two sizes, stay out of both, as
    the marker's text in pyproject.toml says (F-313). Python 3.14 and PYTHONMALLOC=malloc (CI: 3.13 and pymalloc) are
    this leg's own: ASan sees the interpreter's objects too."""
    py = interp("314")
    pkg = L.stage("asan", L.build("py-asan", "Debug", py=py))
    pre = {"LD_PRELOAD": f"{gcc_lib('libasan.so')}:{gcc_lib('libubsan.so')}"}
    env = {"PYTHONMALLOC": "malloc", "PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1",
           "ASAN_OPTIONS": "detect_leaks=0:halt_on_error=1",
           "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1"}
    L.check_module(py, pkg, env, wrap=lambda c: nopreload(inside(pre, c)))
    rc = L.sh(nopreload(inside(pre, [py, *PYTEST, "--timeout=1800",
                                     "python/tests", "-m", "not timing"])), env={**env, "TIMELOG_STRESS_TESTS": ""})
    L.notes.append(L.tail(r"(passed|failed|error)"))
    if rc:
        raise Fail(f"pytest under ASan rc={rc}")


def leg_ft_tsan(L: Leg) -> None:
    """The free-threaded tests on a stock 3.14t with libtsan preloaded, as CI runs them. The only local leg where
    CPython's critical sections are not instrumented, so it is the one that sees a revert of what is left of F-168's
    annotations (ft-tsan-full cannot)."""
    py = interp("314t")
    pkg = L.stage("tsan-ft", L.build("ft-tsan", "RelWithDebInfo", py=py, san="thread"))
    rep = L.a.root / "logs" / "tsan-ft"
    shutil.rmtree(rep, ignore_errors=True)
    rep.mkdir(parents=True)
    pre = {"LD_PRELOAD": gcc_lib("libtsan.so")}
    # ignore_noninstrumented_modules: libpython's memset/memcpy on its own fresh allocations are not timelog's (F-175).
    # exitcode=0: rc is pytest's own; tsan_count reads the reports and any TSan death from the files and the log.
    # Full stress depth, as in CI (F-083).
    env = {"PYTHON_GIL": "0", "PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1",
           "TSAN_OPTIONS": f"halt_on_error=0:exitcode=0:second_deadlock_stack=1:report_signal_unsafe=0:"
                           f"ignore_noninstrumented_modules=1:log_path={rep}/report"}
    wrap = lambda c: nopreload(["setarch", "-R", *inside(pre, c)])  # noqa: E731
    L.check_module(py, pkg, env, wrap=wrap)
    rc = L.sh(wrap([py, *PYTEST, "--timeout=1800", "-m", "not timing",
                    "python/tests/test_free_threading.py", "python/tests/test_freethreaded_stress.py"]), env=env)
    L.notes.append(L.tail(r"(passed|failed|error)"))
    n = tsan_count(L, rep, stock=True)
    if rc or n:
        raise Fail(f"pytest rc={rc}, {n} TSan findings")


def ft_tsan_lab(L: Leg, py: str, pkg: Path, env: dict, rep: Path, wrap) -> tuple[int, str]:
    """ft-tsan-full's lab half: (rc, why the scenario count is short). A checkout without the private lab has no such
    half: the note says so, and the rest of the leg still judges."""
    if not tracked(["lab/run_lab.py"]):
        L.notes.append(f"lab: {NO_LAB}")
        return 0, ""
    home = private_home(L.a.root / "labhome-tsanft", pkg, ["lab"])
    # ponytail: the two concurrent domains only: the whole lab under an instrumented interpreter takes over 30 minutes
    doms = [a for d in LAB_CONCURRENT for a in ("--domain", d)]
    rc = L.sh(wrap([py, home / "lab" / "run_lab.py", *doms, "--report", rep / "lab.md"]),
              env={**env, "TIMELOG_LAB_SCALE": "1"}, timeout=1800)
    L.notes.append("lab: " + L.tail(r"TOTAL:"))
    return rc, lab_count(L.tail(r"TOTAL:"), sum(LAB_CONCURRENT.values()))


def leg_ft_tsan_full(L: Leg) -> None:
    """The whole suite and the lab's concurrent domains on a TSan-built free-threaded CPython (TL_PY_TSANFT):
    unlike ft-tsan, TSan sees the interpreter's own locks, GC and refcounting."""
    py = interp("tsanft")
    wrap = lambda c: nopreload(["setarch", "-R", *c])  # noqa: E731  (cmake runs this interpreter too)
    pkg = L.stage("tsanft", L.build("ft-tsan-full", "RelWithDebInfo", py=py, san="thread", wrap=wrap))
    rep = L.a.root / "logs" / "tsan-ft-full"
    shutil.rmtree(rep, ignore_errors=True)
    rep.mkdir(parents=True)
    # exitcode=0: rc is pytest's / the lab's own; tsan_count reads the reports and any TSan death. No suppressions:
    # tsan_count leaves out the interpreter's own reports, and CPython's known races under a timelog call by
    # CPython's own list (cpython_tsan_races.txt, this interpreter's tag).
    env = {"PYTHON_GIL": "0", "TIMELOG_SHORT_STRESS": "1", "PYTHONPATH": str(pkg), "PYTHONDONTWRITEBYTECODE": "1",
           "TSAN_OPTIONS": f"halt_on_error=0:exitcode=0:second_deadlock_stack=1:report_signal_unsafe=0:"
                           f"log_path={rep}/report"}
    L.check_module(py, pkg, env, wrap=wrap)
    rc = L.sh(wrap([py, *PYTEST, "--timeout=1800", "python/tests",
                    "-m", "not stress and not timing"]), env=env, timeout=7200)
    L.notes.append(L.tail(r"(passed|failed|error)"))
    lab_rc, short = ft_tsan_lab(L, py, pkg, env, rep, wrap)
    rc = lab_rc or rc
    n = tsan_count(L, rep, stock=False)
    if rc or n or short:
        raise Fail(f"rc={rc}, {n} TSan findings" + (f"; {short}" if short else ""))


def leg_lab(L: Leg, key: str) -> None:
    if not tracked(["lab/run_lab.py"]):
        raise Skip(NO_LAB)
    py = interp(key)
    pkg = L.stage(key, L.build(f"py-{key}", "Release", py=py))
    home = private_home(L.a.root / f"labhome-{key}", pkg, ["lab"])  # the lab puts <parent>/python first
    env = {"PYTHON_GIL": "0"} if key in FT_KEYS else {}
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    rc = L.sh([py, home / "lab" / "run_lab.py", "--report", L.a.root / "logs" / f"lab-{key}.md"], env=env,
              timeout=7200)
    L.notes.append(L.tail(r"TOTAL:|FATAL:"))
    short = lab_count(L.tail(r"TOTAL:"), LAB_ALL)
    if rc or short:
        raise Fail(f"lab rc={rc}" + (f"; {short}" if short else ""))


def src_hits(tree: Path, pattern: str) -> list[str]:
    """file:line of each line of core/src that matches pattern: for what no runtime test can see come back."""
    return [f"{p.relative_to(tree)}:{n}" for p in sorted((tree / "core" / "src").rglob("*.[ch]"))
            for n, line in enumerate(p.read_text(errors="replace").splitlines(), 1) if re.search(pattern, line)]


def f038_hits(tree: Path) -> list[str]:
    """F-038: is_open could only be read after free and was deleted (61d0fcd)."""
    return src_hits(tree, r"\bis_open\b")


def qsort_hits(tree: Path) -> list[str]:
    """F-166, F-047: core/src sorts with its own O(n log n) sorts. The C library's qsort has a worst case that depends
    on the platform, and glibc's allocates outside the configured allocator; a revert would change no result."""
    return src_hits(tree, r"\bqsort\s*\(")


def leg_static(L: Leg) -> None:
    py = interp("313")
    bad = []
    for name, cmd in [("layer_a", [py, "demo/ci/check_layer_a_static.py"]),
                      ("docs_consistency", [py, "demo/ci/check_docs_consistency.py"])]:
        if L.sh(cmd):
            bad.append(name)
    if hits := f038_hits(SRC):
        bad.append(f"is_open is back (F-038): {', '.join(hits[:3])}")
    if hits := qsort_hits(SRC):
        bad.append(f"core/src calls qsort (F-166, F-047): {', '.join(hits[:3])}")
    tu = L.a.root / "header_tu.c"
    tu.write_text('#include "timelog/timelog.h"\nint main(void) { return 0; }\n')
    for std in ["c89", "c99", "c11", "c17", "c2x"]:
        if L.sh(["gcc", f"-std={std}", "-pedantic", "-Wall", "-Wextra", "-Werror", "-fsyntax-only",
                 "-I", SRC / "core" / "include", tu]):
            bad.append(f"header-{std}")
    L.notes.append("failed: " + (", ".join(bad) if bad else "none"))
    if bad:
        raise Fail(", ".join(bad))


TYPING = {"ruff": ["check", "--no-cache", "--output-format=json"], "mypy": ["--strict", "-O", "json"],
          "pyright": ["--outputjson"]}


def typing_errors(tool: str, out: str, cwd: Path, rc: int) -> list[str]:
    """One 'tool file rule message' line per error in a tool's JSON output: no line numbers, so an edit elsewhere in
    the file does not change it; the message's first line only. ValueError if the output holds no JSON, the tool exited
    with other than 0 or 1 (errors found; 2 and up is a crash or a usage error, below 0 a signal), or pyright analysed
    no file: once a tool's baseline is empty, each would read as no error (cp0-v-7)."""
    if rc not in (0, 1):
        raise ValueError(f"exit status {rc}")
    if tool == "mypy":
        ds = [json.loads(ln) for ln in out.splitlines() if ln.startswith("{")]
        items = [(d["file"], d["code"], d["message"]) for d in ds if d["severity"] == "error"]
    elif tool == "ruff":
        items = [(d["filename"], d["code"], d["message"]) for d in json.loads(out[out.index("["):out.rindex("]") + 1])]
    else:
        report = json.loads(out[out.index("{"):out.rindex("}") + 1])
        if not report["summary"]["filesAnalyzed"]:
            raise ValueError("pyright analysed no file")
        ds = report["generalDiagnostics"]
        items = [(d["file"], d.get("rule", "-"), d["message"]) for d in ds if d["severity"] == "error"]
    return sorted(f"{tool} {os.path.relpath(cwd / f, cwd)} {rule} {msg.splitlines()[0]}" for f, rule, msg in items)


def typing_gate(baseline: str, got: list[str], versions: dict[str, str]) -> list[str]:
    """What differs from the baseline: a tool version, an error it does not list, a listed error that is gone."""
    pinned = {w[1]: w[2] for w in (ln.split() for ln in baseline.splitlines() if ln.startswith("version "))}
    want = Counter(ln.strip() for ln in baseline.splitlines()
                   if ln.strip() and not ln.startswith(("#", "version ")))
    have = Counter(got)
    return ([f"{t} {v} installed, the baseline is for {pinned.get(t)}"
             for t, v in versions.items() if pinned.get(t) != v]
            + [f"new: {e}" for e in sorted((have - want).elements())]
            + [f"gone: {e}" for e in sorted((want - have).elements())])


def leg_typing(L: Leg) -> None:
    """ruff, mypy --strict and pyright on the staged package (run from its directory, so pyright resolves the stub of
    timelog._timelog), compared error by error (tool, file, rule, message) with demo/ci/typing_baseline.txt, and each
    tool's version with the one the baseline was written with. Writes the current list to logs/typing_baseline.txt:
    copy it over the tracked file in the commit that changes the errors on purpose (F-119, F-120, F-132 empty it)."""
    py = interp("313")
    pkg = L.stage("313", L.build("py-313", "Release", py=py))
    got, versions = [], {}
    for tool, cwd in (("ruff", SRC / "python"), ("mypy", pkg), ("pyright", pkg)):
        m = re.search(rf"^{tool} (\S+)", run([py, "-m", tool, "--version"], L.log, timeout=300)[1], re.M)
        versions[tool] = m.group(1) if m else "unknown"
        pin = ["--pythonpath", py] if tool == "pyright" else []  # else pyright analyses for the first python on PATH
        rc, out = run([py, "-m", tool, *TYPING[tool], *pin, cwd / "timelog"], L.log, cwd=cwd, timeout=1800)
        try:
            got += typing_errors(tool, out, cwd, rc)
        except (ValueError, KeyError) as e:
            raise Fail(f"{tool} gave no usable report ({type(e).__name__}: {e})") from None
    baseline = (SRC / "demo" / "ci" / "typing_baseline.txt").read_text()
    current = L.a.root / "logs" / "typing_baseline.txt"
    current.write_text("".join(ln + "\n" for ln in baseline.splitlines() if ln.startswith("#"))
                       + "".join(f"version {t} {v}\n" for t, v in versions.items()) + "".join(e + "\n" for e in got))
    L.notes.append(", ".join(f"{t} {v}: {sum(e.startswith(t + ' ') for e in got)}" for t, v in versions.items()))
    bad = typing_gate(baseline, got, versions)
    if bad:
        L.notes += bad[:12]
        raise Fail(f"{len(bad)} differences from demo/ci/typing_baseline.txt (current list: {current})")


def mutation_skips(summary: dict) -> str:
    """'' when every ratchet row ran, else which suites' rows were skipped (their interpreter is not set)."""
    by = Counter(r["suite"] for r in summary["rows"] if r["result"] == "SKIP")
    return f"rows skipped: {', '.join(f'{s} {n}' for s, n in sorted(by.items()))}" if by else ""


def leg_mutation(L: Leg) -> None:
    """lab/ci/mutants.py, the maintainer's private ratchet: every planted defect is killed, or survives exactly as its
    row documents; skipped rows make the leg a listed SKIP, never a PASS. Without the lab it is a SKIP that says why."""
    if not tracked(["lab/ci/mutants.py"]):
        raise Skip(NO_LAB)
    out = L.a.root / "mutation"
    # ponytail: a fixed cap. 446 rows took 6,905 s at --jobs 2 on 4 Nov; on 18 Nov the rigor tier had run 557 rows,
    # short of the table, when the old 4 h cap stopped it: the durability rows run hundreds of programs each. So 24 h;
    # mutants.py cuts off each row on its own. Split the leg by suite if a run comes near this cap.
    rc = L.sh([sys.executable, SRC / "lab" / "ci" / "mutants.py", "--work", out, "--jobs", L.a.jobs,
               "--parallel", L.a.parallel], timeout=24 * 3600)
    L.notes.append(L.tail(r"^mutants:"))
    if rc:
        raise Fail(f"mutants.py rc={rc}, see {out / 'mutants.md'}")
    skipped = mutation_skips(json.loads((out / "mutants.json").read_text()))
    if skipped:
        raise Skip(skipped)


def leg_perf(L: Leg) -> None:
    """benchmarks/test_ab.py (the gate's own tests, no timing), then benchmarks/ab.py on 3.13 and on 3.14t: this
    checkout against --perf-base (a tree or a git ref such as a checkpoint tag), or one ref against another with
    --perf-base A..B (the release's run: --perf-base v1.4.0..TIP --perf-reps 15). Run it alone (--legs perf) on quiet
    cores: parallel legs make the numbers noisy (PLAN 4a: one isolated run, in CP11)."""
    rc = L.sh([sys.executable, SRC / "benchmarks" / "test_ab.py"])
    L.notes.append("gate tests: " + L.tail(r"^Ran \d+ tests?"))
    if rc:
        raise Fail(f"benchmarks/test_ab.py rc={rc}")
    if not L.a.perf_base:
        raise Skip("no --perf-base")
    base, cand = L.a.perf_base, str(SRC)
    if not Path(base).exists() and ".." in base:
        base, cand = base.split("..", 1)
    base = str(Path(base).resolve()) if Path(base).exists() else base
    bad = []
    for key, py in [(k, interp(k)) for k in ("313", "314t")]:
        out = L.a.root / f"perf-{key}"
        rc = L.sh([sys.executable, SRC / "benchmarks" / "ab.py", "--a", base, "--b", cand, "--out", out, "--py", py,
                   "--jobs", L.a.jobs, "--reps", L.a.perf_reps], timeout=7200)
        L.notes.append(f"{key}: {L.tail(r'^benchmarks:')}")
        if rc:
            bad.append(f"{key}: ab.py rc={rc}, see {out / 'ab.md'}")
    if bad:
        raise Fail("; ".join(bad))


def sdist_problem(sdist: Path) -> str:
    """'' when the sdist's top level is SDIST_TOP and each file below it passes SDIST_BELOW, else what is wrong (F-081).
    It reads no git, so a tree without git raises no question; a tracked private file is caught all the same."""
    with tarfile.open(sdist) as t:
        members = [m for m in t.getmembers() if "/" in m.name]
    top = {m.name.split("/")[1] for m in members}
    below = sorted(m.name for m in members if m.isfile() and m.name.count("/") > 1
                   and not m.name.endswith(SDIST_BELOW) and "/lf_seeds/" not in m.name)
    extra, missing = sorted(top - set(SDIST_TOP)), sorted(set(SDIST_TOP) - top)
    return f"{sdist.name}: top level adds {extra}, lacks {missing}, below it {below}" if extra or missing or below else ""


def sdist_configure_problem(L: Leg, sdist: Path, into: Path, *opts: str) -> str:
    """'' when plain cmake configures the unpacked sdist, as 1.4.0's did (cp9b-b-3)."""
    with tarfile.open(sdist) as t:
        t.extractall(into, filter="data")
    rc = L.sh(["cmake", "-S", next(into.iterdir()), "-B", into / "build", *opts])
    return f"{sdist.name}: cmake -S on the unpacked sdist failed, rc={rc}" if rc else ""


def leg_pkg(L: Leg) -> None:
    """The release path: python -m build (sdist, then the wheel from it) in a 3.14t venv holding [build-system]'s
    requirements; the sdist's contents (sdist_problem), plain cmake on it (sdist_configure_problem) and METADATA against
    pyproject.toml; the sdist installed in a
    fresh 3.13 venv and the wheel in a fresh 3.14t venv, each with the [test] extra; then pytest -m "not stress" against
    each install, run from a copy of the tests outside the source tree so nothing can shadow the installed package.
    The metadata tests (test_f018, test_f088) run only against such an install."""
    proj = tomllib.loads((SRC / "pyproject.toml").read_text())
    pys = {k: interp(k) for k in ("313", "314t")}
    w = L.a.root / "pkgleg"
    shutil.rmtree(w, ignore_errors=True)

    def venv(name: str, base: str, *reqs: str) -> Path:
        if L.sh([base, "-m", "venv", w / name]) or L.sh([w / name / "bin" / "python", "-m", "pip", "install", "-q",
                                                          "--disable-pip-version-check", *reqs]):
            raise Fail(f"venv {name}: pip install {' '.join(reqs)} failed")
        return w / name / "bin" / "python"

    bpy = venv("build", pys["314t"], "build", *proj["build-system"]["requires"])
    if L.sh([bpy, "-m", "build", "--no-isolation", "--outdir", w / "dist", SRC]):
        raise Fail("python -m build failed")
    sdist, wheel = next((w / "dist").glob("*.tar.gz")), next((w / "dist").glob("*.whl"))
    if bad := (sdist_problem(sdist) or
               sdist_configure_problem(L, sdist, w / "unpacked", f"-DPython3_EXECUTABLE={pys['313']}")):
        raise Fail(bad)
    with tarfile.open(sdist) as t:
        pkg_info = t.extractfile(next(m for m in t.getmembers() if re.fullmatch(r"[^/]+/PKG-INFO", m.name))).read()
    with zipfile.ZipFile(wheel) as z:
        metadata = z.read(next(n for n in z.namelist() if n.endswith(".dist-info/METADATA")))
    want = {"Name": proj["project"]["name"], "Version": proj["project"]["version"],
            "Requires-Python": proj["project"]["requires-python"]}
    for art, raw in ((sdist.name, pkg_info), (wheel.name, metadata)):
        got = email.parser.BytesParser().parsebytes(raw)
        wrong = [f"{k} {got[k]!r} (pyproject: {v!r})" for k, v in want.items() if got[k] != v]
        if wrong:
            raise Fail(f"{art}: {', '.join(wrong)}")
    L.notes.append(f"built {sdist.name}, {wheel.name}; METADATA {', '.join(f'{k} {v}' for k, v in want.items())}")
    tests = w / "run"
    shutil.copytree(SRC / "python" / "tests", tests / "python" / "tests",
                    ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copy2(SRC / "pyproject.toml", tests)  # pytest's markers; tests that read the version find it two levels up
    shutil.copy2(SRC / "README.md", tests)  # test_f053 runs its examples against this install; the sdist ships the file
    (tests / "demo" / "ci").mkdir(parents=True)  # test_durability.py's harness (F-261, D5): the slice on each install
    shutil.copy2(SRC / "demo" / "ci" / "durability.py", tests / "demo" / "ci")
    for key, art in (("313", sdist), ("314t", wheel)):
        vpy = venv(f"test-{key}", pys[key], f"{proj['project']['name']}[test] @ {art.as_uri()}")
        env = {"PYTHONDONTWRITEBYTECODE": "1", **({"PYTHON_GIL": "0"} if key in FT_KEYS else {})}
        mod = probe(L.log, vpy, MODULE_PROBE, env, cwd=tests)
        if not mod.startswith(f"{w / f'test-{key}'}/"):
            raise Fail(f"{key}: imported {mod or 'nothing'}, not the installed {art.name}")
        rc = L.sh([vpy, *PYTEST, "--timeout=900", "-m", "not stress",
                   "python/tests"], env=env, cwd=tests)
        L.notes.append(f"{key} from {art.name}: {L.tail(r'(passed|failed|error)')}")
        if rc:
            raise Fail(f"pytest against the {key} install rc={rc}")
        if L.a.tier == "rigor":  # review.md 7.4's sdist row (F-261): 1,000 harness programs on each install
            n = max(1, round(1000 * L.a.dur_scale))
            rc, out = run([vpy, "demo/ci/durability.py", "--first", 1, "--count", n, "--jobs", L.a.jobs, "--modes",
                           "threads" if key in FT_KEYS else "", "--floors"], L.log, env=env, cwd=tests,
                          timeout=86400)
            L.notes.append(f"{key} durability: {(re.findall(r'^durability: .*$', out, re.M) or [f'rc={rc}'])[-1]}")
            if rc:
                raise Fail(f"durability against the {key} install rc={rc}")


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


# Compile-time values the oracle and fuzz builds take so that a log reaches the paths behind them (F-102, F-049)
ORACLE_CFLAGS = "-DTL_COMPACT_TOMBSTONE_TRIGGER=64 -DTL_POINT_EAGER_MAX=8"
# The enumerator's small build (F-261): pages of 1 or 2 records, out-of-order chunks of 2, 2 runs to a seal, 2 L0
# tombstone intervals to a compaction, 2 eager point matches in a result that starts at 1, so every transition happens
# within 8 operations (a point result grows at 2 matches and streams at 3: dur-b-3)
ENUM_CFLAGS = ("-DTL_MIN_PAGE_ROWS=1 -DTL_OOO_CHUNK_MIN_RECORDS=2 -DTL_DEFAULT_OOO_RUN_LIMIT=2 "
               "-DTL_COMPACT_TOMBSTONE_TRIGGER=2 -DTL_POINT_EAGER_MAX=2 -DTL_POINT_INIT_CAP=1")
# enum_ops from a deep state, depth 4 after its prefix, in every tier and the ratchet (dur-b-1, dur-b-5): on E3 an L1
# segment of 0 and 1 in a window of 64, whose last record a newer delete starts at (DC-P1's witness is 10 operations
# long); on E2 an L1 window of two full pages, of which a merge keeps the first (DB-4's is 7)
ENUM_DEEP = [(3, "bm,F,M,a1,F,M"), (2, "a0,a1,F,M")]


def leg_oracle(L: Leg) -> None:
    """core/tests/oracle under ASan+UBSan: diff_model over random logs, every fuzz_ops configuration with and without
    injected faults, cfg 4 (adaptive sizing, drawn from the seed) over seeds 1-9; x10 in rigor, where every seed is
    offset by a base taken from the tip's commit, so each commit runs other logs (the notes print the base). Built with
    TL_COMPACT_TOMBSTONE_TRIGGER=64 (F-102): the library's 4,096 tombstone intervals are out of a log's reach; and
    TL_POINT_EAGER_MAX=8 (F-049): point lookups of more matches stream through the range iterator.
    F-261's no-data-loss layers L2 and L3 join it, a slice in the full tier and the durability review's counts (its
    7.4) in rigor. L3: fuzz_ops with reader threads checked against the model at their snapshot's op_seq, with the
    every-op check and held iterators (l3), on every configuration, cfg 15 (the flush storm) and 16 (every option
    drawn), also with faults; readers under TSan too; diff_model with its every-op check. L2: enum_ops, every sequence
    up to a depth on E0-E4 in the small build (ENUM_CFLAGS) under ASan, its fault sweep, E5 on the oracle build, and
    the ENUM_DEEP runs; in rigor also depth 8 on E1 and E2 and 7 on E0, E3 and E4 in a Release small build, split in
    shards."""
    rigor = L.a.tier == "rigor"
    trigger = lambda c: inside({"CFLAGS": ORACLE_CFLAGS}, c)  # noqa: E731  (seeds CMAKE_C_FLAGS)
    small = lambda c: inside({"CFLAGS": ENUM_CFLAGS}, c)  # noqa: E731
    builds = {"oracle": (L.build("oracle", "Debug", python=False, wrap=trigger),
                         ["oracle_diff_model", "oracle_fuzz_ops", "oracle_enum_ops"]),
              "enum": (L.build("oracle-enum", "Debug", python=False, wrap=small), ["oracle_enum_ops"]),
              "tsan": (L.build("oracle-tsan", "RelWithDebInfo", san="thread", python=False, wrap=trigger), ["oracle_fuzz_ops"])}
    if rigor:
        builds["rel"] = (L.build("oracle-enum-rel", "Release", san="none", python=False, wrap=small), ["oracle_enum_ops"])
    for name, (bd, targets) in builds.items():
        if L.sh(["cmake", "--build", bd, "-j", L.a.jobs, "--target", *targets]):
            raise Fail(f"build of the oracle targets ({name}) failed")
    bd, tsan = builds["oracle"][0], builds["tsan"][0]
    x = 10 if rigor else 1
    head = subprocess.run(["git", "-C", SRC, "rev-parse", "HEAD"], capture_output=True, text=True).stdout
    base = int(head[:7], 16) * 9 if x > 1 else 0  # a multiple of 9 keeps cfg 4's nine target x quantum pairs
    env = {"ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1:abort_on_error=1",
           "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1:abort_on_error=1",
           "LSAN_OPTIONS": f"suppressions={SRC / '.lsan-suppressions'}",
           "TSAN_OPTIONS": "halt_on_error=1:second_deadlock_stack=1"}
    runs = {f"diff_model-{s}": (nopreload([bd / "oracle_diff_model", base + s, 250 * x]), 3600 * x)
            for s in range(1, 2000 * x, 250 * x)}
    for c in range(15):
        for s in range(1, 10 if c == 4 else 2):
            runs[f"fuzz_ops-c{c}" + (f"-s{s}" if s > 1 else "")] = (
                nopreload([bd / "oracle_fuzz_ops", c, base + s, 20000 * x]), 1800 * x)
        # faults in 30 % of the calls: at 10 % a half-applied delete (F-022) went unseen
        runs[f"fuzz_ops-c{c}-fault"] = (nopreload([bd / "oracle_fuzz_ops", c, base + 2, 10000 * x, 30]), 1800 * x)
    # L3: (configurations, seeds, ops, faults, readers, l3, build), seeds from base + 100
    fuzz = [(range(15, 17), 1, 20000, 0, 2, 1, bd), (range(15, 17), 1, 10000, 0, 2, 0, tsan)]
    if rigor:
        fuzz = [(range(16), 40, 20000, 0, 2, 1, bd), (range(16, 17), 300, 20000, 0, 2, 1, bd),
                (range(17), 20, 10000, 30, 2, 1, bd), ((5, 10, 14, 15, 16), 40, 10000, 0, 2, 0, tsan)]
    for cfgs, seeds, ops, fault, readers, l3, b in fuzz:
        for c in cfgs:
            for s in range(base + 100, base + 100 + seeds):
                cmd = [b / "oracle_fuzz_ops", c, s, ops, fault, readers, l3]
                runs[f"l3-c{c}-s{s}-f{fault}-l{l3}{'-tsan' if b == tsan else ''}"] = (
                    nopreload(["setarch", "-R", *cmd] if b == tsan else cmd), 3600)
    for s in range(1, (2000 if rigor else 20) + 1, 250 if rigor else 20):
        runs[f"diff_model-every-{s}"] = (nopreload([bd / "oracle_diff_model", base + 100000 + s, 250 if rigor else 20, 1]),
                                         3600 * x)
    # L2: (build, configuration, depth, fault depth, shards); every shard is one run
    enum = [("enum", c, 5, 0, 1) for c in range(5)] + [("enum", 1, 4, 4, 1), ("enum", 2, 4, 4, 1), ("oracle", 5, 4, 0, 1)]
    if rigor:
        enum = ([("rel", c, 8 if c in (1, 2) else 7, 0, 28 if c in (1, 2) else 4) for c in range(5)]
                + [("rel", c, 6, 6, 4) for c in range(5)] + [("enum", c, 6, 0, 4) for c in range(5)]
                + [("enum", 2, 7, 0, 14), ("enum", 1, 5, 5, 1), ("enum", 2, 5, 5, 1), ("oracle", 5, 6, 0, 4)])
    enum += [("enum", c, 4, 0, 1, p) for c, p in ENUM_DEEP]
    for b, c, k, fd, n, *pre in enum:
        for i in range(n):
            runs[f"enum-{b}-E{c}-k{k}-f{fd}-{i}of{n}" + "".join(f"-{p}" for p in pre)] = (
                nopreload([builds[b][0] / "oracle_enum_ops", c, k, fd, i, n, *pre]), 4 * 3600)
    bad = harness_runs(L, runs, env)
    L.notes.append(f"{len(runs) - len(bad)}/{len(runs)} runs clean: diff_model {2000 * x} logs, fuzz_ops 15 "
                   f"configurations x {20000 * x} ops (cfg 4 over 9 seeds) + 15 with faults; seed base {base}")
    L.notes.append(f"F-261: {sum(len(c) * n for c, n, *_ in fuzz)} fuzz_ops runs with readers or l3, "
                   f"{sum(e[4] for e in enum)} enum_ops runs; " + enum_total(L))
    if bad:
        L.notes.append(bad[0])
        raise Fail(f"{len(bad)} oracle runs failed")


def enum_total(L: Leg) -> str:
    """The sequences, fault runs and mismatches enum_ops' runs printed, summed from their logs."""
    tot = Counter()
    for f in (L.a.root / "logs" / L.name).glob("enum-*.log"):
        for k, v in re.findall(r" (sequences|fault_runs|mismatches)=(\d+)", f.read_text(errors="replace")):
            tot[k] += int(v)
    return f"enum_ops: {tot['sequences']} sequences, {tot['fault_runs']} fault runs, {tot['mismatches']} mismatches"


def fuzz_new_execs(out: str) -> int:
    """The executions of a libFuzzer run after its corpus replay, read from its output (F-236)."""
    inited = re.search(r"^#(\d+)\s+INITED", out, re.M)
    total = re.search(r"^stat::number_of_executed_units:\s*(\d+)", out, re.M)
    return int(total[1]) - int(inited[1]) if inited and total else 0


def leg_fuzz(L: Leg) -> None:
    """libFuzzer on core/tests/oracle/lf_ops.c (background worker): ASan+UBSan, then TSan. One corpus for every root,
    <root>/../fuzz-corpus, grows from run to run; the inputs that found defects (core/tests/oracle/lf_seeds) are
    replayed first. The budget counts executions after the replay, 8 per budget second: libFuzzer's -max_total_time
    starts with the process, so a replay longer than it fuzzed nothing (F-236), and a slow machine now takes longer, not
    less. A run that replayed and ran no new input fails."""
    cc = shutil.which("clang-18") or shutil.which("clang")
    if not cc:
        raise Skip("clang not found")
    secs = L.a.fuzz_seconds or (1800 if L.a.tier == "rigor" else 120)
    # ponytail: the corpus only grows and each flavour replays it whole; when the ASan replay passes 10 minutes, merge
    # it again (lf_ops -merge=1 NEW OLD)
    corpus, seeds = L.a.root.parent / "fuzz-corpus", SRC / "core" / "tests" / "oracle" / "lf_seeds"
    corpus.mkdir(parents=True, exist_ok=True)
    bad = []
    for flavour, san, env, wrap in [
            ("asan", "address-undefined", {"ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1",
                                           "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1"}, nopreload),
            ("tsan", "thread", {"TSAN_OPTIONS": "halt_on_error=1:second_deadlock_stack=1:report_signal_unsafe=0"},
             lambda c: nopreload(["setarch", "-R", *c]))]:
        bd = L.build(f"fuzz-{flavour}", "Debug", san=san, python=False,
                     wrap=lambda c: inside({"CC": cc, "CFLAGS": "-fsanitize=fuzzer-no-link "
                                                        + ORACLE_CFLAGS}, c))  # as the oracle leg
        if L.sh(["cmake", "--build", bd, "-j", L.a.jobs, "--target", "oracle_lf_ops"]):
            raise Fail(f"build of oracle_lf_ops ({flavour}) failed")
        art = L.a.root / "fuzz" / f"artifacts-{flavour}"
        shutil.rmtree(art, ignore_errors=True)
        art.mkdir(parents=True)
        # -runs counts the replay too: every file, the empty input and one more
        replay = len(list(corpus.iterdir())) + len(list(seeds.iterdir())) + 2
        # long inputs from the start: 60 s reach more coverage than the default slow length ramp
        rc, out = run(wrap([bd / "oracle_lf_ops", f"-runs={replay + 8 * secs}", "-max_len=2048", "-len_control=0",
                            "-timeout=120", "-rss_limit_mb=4000", "-seed=1", f"-artifact_prefix={art}/",
                            "-print_final_stats=1", corpus, seeds]),  # new inputs go to the first directory
                      L.log, env, timeout=secs * 3 + 900)
        found = sorted(f for f in art.iterdir() if not f.name.startswith("slow-unit-"))  # slow = machine load
        new = fuzz_new_execs(out)
        L.notes.append(f"{flavour}: {L.tail(r'stat::number_of_executed_units').split(':')[-1].strip()} execs, {new} "
                       f"after the replay, artifacts {len(found)}")
        if rc or found:
            bad.append(f"{flavour} rc={rc} {L.tail(r'LF-FAIL|ERROR:|runtime error')} {found[0] if found else ''}")
        elif new < 1:
            bad.append(f"{flavour}: replayed its corpus and ran no new input")
    L.notes.append(f"corpus {len(list(corpus.iterdir()))} inputs in {corpus}, {L.tail(r'INFO: seed corpus:')}")
    if bad:
        raise Fail("; ".join(bad))


# F-261: demo/ci/durability.py. (interpreter, build, modes, programs): the slice of the quick and full tiers, and the
# rigor tier's campaign, review.md 7.4's L1 rows (a third of the programs draw the every-op check themselves).
DUR_SLICE = [("313", "rel", "", 40), ("314t", "rel", "threads", 40), ("313", "hooks", "faults,interrupts", 40)]
DUR_CAMPAIGN = [("313", "rel", "", 10000), ("312", "rel", "", 2000), ("314", "rel", "", 2000), ("315", "rel", "", 2000),
                ("314t", "rel", "threads", 8000), ("313", "rel", "threads", 1500), ("314", "asan", "", 4000),
                ("dbg", "dbg", "", 1500), ("dbgft", "dbg", "threads", 1500), ("tsanft", "tsan", "threads", 300),
                ("313", "hooks", "faults,interrupts", 1500), ("314t", "hooks", "faults,interrupts,threads", 1500),
                ("314", "rel", "subinterp", 1500), ("314t", "rel", "subinterp", 1500),
                ("315", "rel", "subinterp", 1000), ("313", "rel", "soak", 1), ("314t", "rel", "soak", 1),
                ("314", "asan", "soak", 1), ("313", "rel", "rlimit", 200)]


def leg_durability(L: Leg) -> None:
    """F-261's harness: its slice on 3.13, on 3.14t with threads and on a 3.13 hook build with faults and interrupts
    (quick, full); rigor runs DUR_CAMPAIGN, seeds from a base taken from the tip's commit, every reach counter at its
    floor (--floors). Each run's counts go to the notes. A missing interpreter fails the leg."""
    rigor, builds, bad = L.a.tier == "rigor", {}, []
    head = subprocess.run(["git", "-C", SRC, "rev-parse", "HEAD"], capture_output=True, text=True).stdout
    base = int(head[:7], 16) % 100_000 * 1000 if rigor else 1
    for key, flavour, modes, n in DUR_CAMPAIGN if rigor else DUR_SLICE:
        try:
            py = interp(key)
        except Skip as e:   # the campaign is whole: a missing interpreter fails the leg, after the other rows ran
            bad.append(f"{e}: the durability campaign needs every interpreter it names")
            continue
        if (key, flavour) not in builds:
            env = {"PYTHON_GIL": "0"} if key in FT_KEYS else {}
            wrap = lambda c: c  # noqa: E731
            if flavour == "asan":
                env.update(PYTHONMALLOC="malloc", ASAN_OPTIONS="detect_leaks=0:halt_on_error=1",
                           UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1")
                pre = {"LD_PRELOAD": f"{gcc_lib('libasan.so')}:{gcc_lib('libubsan.so')}"}
                wrap = lambda c, pre=pre: nopreload(inside(pre, c))  # noqa: E731
            elif flavour == "tsan":
                shutil.rmtree(L.a.root / "logs" / "tsan-dur", ignore_errors=True)
                (L.a.root / "logs" / "tsan-dur").mkdir(parents=True)
                env["TSAN_OPTIONS"] = (f"halt_on_error=0:exitcode=0:second_deadlock_stack=1:report_signal_unsafe=0:"
                                       f"log_path={L.a.root / 'logs' / 'tsan-dur'}/report")
                wrap = lambda c: nopreload(["setarch", "-R", *c])  # noqa: E731
            # F-437: the build never runs under the ASan preload, whose leak check fails gcc's own exit
            seams = {"hooks": lambda c: inside({"CFLAGS": "-DTL_PY_MODULE_TEST_HOOKS"}, c),
                     "asan": lambda c: c}.get(flavour, wrap)
            bd = L.build(f"dur-{key}-{flavour}", {"rel": "Release", "hooks": "Release", "asan": "Debug",
                                                 "dbg": "Debug", "tsan": "RelWithDebInfo"}[flavour], py=py,
                         san={"asan": "address-undefined", "tsan": "thread"}.get(flavour, "none"), wrap=seams)
            pkg = L.stage(f"dur-{key}-{flavour}", bd)
            env["PYTHONPATH"] = str(pkg)
            L.check_module(py, pkg, env, wrap=wrap)
            builds[key, flavour] = env, wrap
        env, wrap = builds[key, flavour]
        n = max(1, round(n * L.a.dur_scale)) if rigor else n
        # F-439: a TSan free-threaded child reaches about 6 GB, so a tsan row runs at most 4 at once
        jobs = min(int(L.a.jobs), 4) if flavour == "tsan" else L.a.jobs
        rc, out = run(wrap([py, SRC / "demo" / "ci" / "durability.py", "--first", base, "--count", n, "--modes", modes,
                            "--jobs", jobs, *["--floors"] * rigor]), L.log, env=env, timeout=86400)
        summary = re.findall(r"^durability: .*$", out, re.M)
        L.notes.append(f"{key} {flavour} {modes or 'plain'}: {summary[-1] if summary else f'no summary, rc={rc}'}")
        if rc:
            bad.append(f"{key} {flavour} {modes or 'plain'} rc={rc}: "
                       + "; ".join(re.findall(r"^FAILED .*$", out, re.M)[:2]))
    if (L.a.root / "logs" / "tsan-dur").is_dir() and tsan_count(L, L.a.root / "logs" / "tsan-dur", stock=False):
        bad.append("TSan findings")
    if bad:
        raise Fail("; ".join(bad))


LEGS = {"c-asan": leg_c_asan, "c-bind-314t": leg_c_bind_314t, "c-tsan": leg_c_tsan, "c-rel": leg_c_rel,
        "py-asan": leg_py_asan, "ft-tsan": leg_ft_tsan, "ft-tsan-full": leg_ft_tsan_full, "static": leg_static,
        "typing": leg_typing, "pkg": leg_pkg, "mutation": leg_mutation, "perf": leg_perf,
        "oracle": leg_oracle, "fuzz": leg_fuzz, "py-314t-hooks": leg_py_314t_hooks,
        "py-313-hooks": leg_py_313_hooks, "c-bind-312": leg_c_bind_312, "durability": leg_durability,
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


def exit_code(results: list[dict], tier: str, perf_base: str | None) -> int:
    """1 if a leg failed; 3 if a tier skipped a leg other than perf without --perf-base; else 0."""
    if any(r["status"] == "FAIL" for r in results):
        return 1
    skipped = [r["leg"] for r in results if r["status"] == "SKIP" and not (r["leg"] == "perf" and not perf_base)]
    return 3 if skipped else 0


def heavy_slot(root: Path):
    """Hold one of TL_HEAVY_SLOTS machine-wide slots (lock files in TL_HEAVY_LOCK_DIR) until exit, so parallel agents
    queue for heavy runs instead of oversubscribing the CPU budget. The slot file names its holder (pid, root, start)
    and a waiting run prints the holders whenever they change. No-op when the directory is unset or a parent already
    holds a slot (the full tier's mutation leg runs the ratchet)."""
    d = os.environ.get("TL_HEAVY_LOCK_DIR")
    if not d or os.environ.get("TL_HEAVY_SLOT_HELD"):
        return None
    Path(d).mkdir(parents=True, exist_ok=True)
    n, said = int(os.environ.get("TL_HEAVY_SLOTS", "2")), ""
    while True:
        for i in range(n):
            f = open(Path(d) / f"slot{i}", "a+")  # never "w": that would wipe the holder's line
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                f.close()
                continue
            f.truncate(0)
            f.write(f"pid {os.getpid()}, root {root}, since {time.strftime('%Y-%m-%d %H:%M:%S')}\n")
            f.flush()
            os.environ["TL_HEAVY_SLOT_HELD"] = "1"
            return f
        held = "; ".join(f"slot{i}: {(Path(d) / f'slot{i}').read_text().strip() or '?'}" for i in range(n))
        if held != said:
            print(f"waiting for one of {n} heavy-run slots in {d} ({held})", file=sys.stderr, flush=True)
            said = held
        time.sleep(15)


def main() -> int:
    if sys.argv[1:2] == ["tsan-gate"]:  # CI's TSan jobs
        if len(sys.argv) not in (4, 5) or sys.argv[4:] not in ([], ["--gil-build"]):  # a typo keeps no exemption
            raise SystemExit("usage: validate_matrix.py tsan-gate LOG REPORT_DIR [--gil-build]")
        return tsan_gate(Path(sys.argv[2]), Path(sys.argv[3]), stock=sys.argv[4:] == [])
    if sys.argv[1:2] == ["sdist-check"]:  # packaging-pr's cp313 leg (F-081)
        if len(sys.argv) != 3:
            raise SystemExit("usage: validate_matrix.py sdist-check SDIST")
        bad = sdist_problem(Path(sys.argv[2]))
        print(f"::error::{bad}" if bad else f"sdist top level: {' '.join(SDIST_TOP)}; below it, only source files")
        return 1 if bad else 0
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", type=Path, required=True, help="output dir: builds, packages, logs, summary")
    ap.add_argument("--tier", choices=["quick", "full", "rigor"], default="quick")
    ap.add_argument("--fuzz-seconds", type=int,
                    help="libFuzzer budget per flavour, 8 new executions a second (default 120, rigor 1800)")
    ap.add_argument("--legs", default="", help="comma list; default: the tier's legs")
    ap.add_argument("--jobs", default=JOBS)
    ap.add_argument("--parallel", type=int, default=3, help="legs run at once")
    ap.add_argument("--perf-base", help="perf leg: A/B this checkout against this tree or git ref, or ref A against "
                                         "ref B with A..B (else SKIP)")
    ap.add_argument("--perf-reps", default="7", help="perf leg: interleaved repetitions per benchmark")
    ap.add_argument("--dur-scale", type=float, default=1.0,
                    help="rigor: a share of the durability campaign (the durability leg, pkg's sdist row)")
    a = ap.parse_args()
    kill_live_on_signals()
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
    slot = heavy_slot(a.root) if a.tier != "quick" else None  # noqa: F841 (held until exit)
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
    skips = [f"- {r['leg']}: {r['why']}" for r in results if r["status"] == "SKIP"]
    md += ["", "Skipped legs (a checkpoint record lists each with its reason):", *skips] if skips else []
    (a.root / "summary.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))
    return exit_code(results, a.tier, a.perf_base)


if __name__ == "__main__":
    sys.exit(main())
