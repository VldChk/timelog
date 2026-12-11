# PR Test CI

`.github/workflows/tests-pr.yml` runs on every pull request and every push to `main`, as do `packaging-pr.yml`
and `docs-check.yml`; their concurrency groups are per ref, so a run on `main` never cancels a pull request's.
Both release workflows call tests-pr and `sanitizers.yml` (`workflow_call`) and publish only when both pass. A
called run takes its caller's workflow name, event and ref, and their groups name all three. So a release run and a
run that tests-pr or sanitizers starts on its own trigger never cancel each other, even on the same ref. The jobs of
tests-pr (the items are those of the list below):

| Job | Runner | CPython | Runs |
|---|---|---|---|
| `test` | ubuntu, windows, macos | 3.12, 3.13, 3.14, 3.15 | items 1 to 6; the Linux 3.14 leg also item 7 |
| `test` | ubuntu | 3.14t | items 1 to 6 with no `PYTHON_GIL` set: the free-threaded build as users run it |
| `test` | ubuntu-24.04-arm | 3.13, 3.14t | items 1 to 6 on native arm64, where hardware can reorder what an x86 host never does |
| `typing` | ubuntu | 3.13 | item 8 |
| `core-debug-windows` | windows | none | item 1 in an MSVC Debug build: the `TL_DEBUG` assertions, the lock-order tracker, the mutex owner field |
| `py-debug` | ubuntu-24.04 | 3.14 debug (deadsnakes `python3.14-dbg`) | item 5 on a `Py_DEBUG` interpreter, whose assertions check every deallocation, with a Debug engine and no sanitizer; the numpy tests skip (no numpy wheel for the debug ABI) |

## What It Runs

1. Pure C core tests split by group via labeled CTest entries (`ctest -L core_group`), one `core_group_<name>` test per `TL_TEST_GROUPS` group; `core_group_stress` runs the short stress mode (4 tests, about 10 s).
2. C consumer smoke (`core/tests/consumer/smoke.py`, Linux CPython 3.13 leg): C programs built against the installed and the embedded library. The Linux 3.13 legs, x64 and arm64, also run the seeded oracle in the build of the ratchet's oracle suite: `oracle_diff_model 1 40` and `oracle_fuzz_ops` with `1 1 4000`, `9 1 4000` and `0 2 4000 30`, 13 s with a cold build on one loaded CPU (a load-dependent figure, CP9a), then the every-op checks of F-261: `oracle_diff_model 41 10 1` and `oracle_fuzz_ops 9 3 4000 0 0 1`. Configurations 10, 14, 15 and 16 and the runs with reader threads stay out: they run the worker or readers, so timing steers them.
3. Production-source Layer A static regression check.
4. C-level CPython binding tests via `ctest -R ^py_.*_tests$`.
5. Python facade tests in `python/tests` via `pytest`.
6. Demo/methodology/correctness tests in `demo/tests` via `unittest`.
7. Layer A subinterpreter tests on CPython 3.14 via `demo/ci/run_compat_baseline.py --legs subinterpreters`.
8. Typing (job `typing`, Linux CPython 3.13, at the tool versions of `demo/ci/typing_baseline.txt`): ruff, mypy `--strict` and pyright on `python/timelog`; the typing clients in `python/tests/typing` (`pytest python/tests/test_facade.py -k f120`: `client_ok.py` passes, each line of `client_bad.py` fails); stubtest against `python/tests/typing/stubtest-allowlist.txt`, which holds no entry since the stub takes every call form of `append()` (F-363), then without it and with `--ignore-positional-only`.

## Compatibility Baseline

The repository also includes compatibility workflows at
`.github/workflows/compatibility-baseline-pr.yml` and
`.github/workflows/compatibility-baseline-main.yml`.

Purpose:
1. Mirror Layer A subinterpreter behavior on additional compatibility hosts, including Windows CPython 3.14.
2. Gate Layer B free-threaded behavior on a genuine CPython 3.14t host with `Py_GIL_DISABLED=1`.
3. Preserve permanent baseline coverage so future regressions fail against existing tests instead of adding new tests late.

Current policy:
1. Missing host capability is reported as `SKIP`, but a leg that collects no passing or expected-failing tests is a failure.
2. Layer A subinterpreter tests are required to pass on hosts with `concurrent.interpreters`.
3. Layer B free-threaded import and stress tests are required to pass on the `freethreading-3.14t-ubuntu` compatibility leg. Every leg runs the stress tests at full depth; none sets `TIMELOG_SHORT_STRESS`.
4. `XPASS`, `FAIL`, `ERROR`, and all-skip capability legs fail the compatibility job.
5. A leg whose process exits non-zero fails, whatever its test counts say (a crash at interpreter teardown included); the summary's Exit column shows the status.
6. A leg still running after 20 minutes is stopped: every thread's stack goes to the job log, and the leg fails.

Compatibility markers:
1. `subinterpreters`
2. `freethreading`
3. `stress`

## Synthetic Data Contracts

1. `demo/timelog_demo.py` defaults to `demo/generated_5pct.csv` and auto-generates missing `generated_*.csv` files with `demo/hft_synthetic.py`.
2. `demo/timelog_benchmark.py --generate-data` guarantees both the primary generated dataset and its A6 comparison pair (`generated_5pct.csv` <-> `generated_20pct.csv`).
3. Large committed CSV fixtures are not required for CI benchmark/correctness flows.

## Correctness Source Contracts

1. `demo/correctness_checker.py --source-mode csv` is strict and fails when no valid `--csv` files are provided.
2. `--source-mode mixed` never silently degrades to single-source synthetic behavior:
   - With CSV paths: `mixed_csv_syn`.
   - Without CSV paths: `mixed_syn_syn` (primary + alternate synthetic OOO streams).
3. Correctness E2E (Main): every push to main touching engine/build inputs, and on demand. Its `nightly` profile
   includes:
   - synthetic 5% OOO leg
   - synthetic 20% OOO leg
   - mixed synthetic leg (5% primary + 20% alternate)

4. The gate fails on `CONFIRMED_ENGINE_BUG`, `CHECKER_BUG` and `UNCONFIRMED_TRANSIENT`. Boundary probes run every 100
   operations and side probes every 200, and CI passes a per-run seed (`--seed ${{ github.run_id }}`).

## Core Group List

The grouped core run uses these 14 groups, registered as `core_group_<name>`
CTest entries in the root `CMakeLists.txt` and defined by the `k_test_suites[]`
table in `core/tests/test_main.c` (the binary rejects unknown group names, so
list drift fails loudly). `test_timelog` also exits 1 when a `TL_TEST_GROUPS`
or `TL_TEST_FILTER` selection runs no test (`core_f060_empty_selection` checks
it), so a skipped group cannot pass with 0 tests:

1. `internal_sync`
2. `internal_data`
3. `storage`
4. `delta`
5. `compaction`
6. `pagespan`
7. `adaptive`
8. `functional`
9. `api_semantics`
10. `snapshot_lifetime`
11. `invariants`
12. `alloc_sweep`
13. `concurrency`
14. `stress`

## Required Branch Protection Checks

This section specifies the two repository rulesets that protect `main`. They are settings, not files: the owner
keeps them in step with it, and `gh api repos/VldChk/timelog/rules/branches/main` shows what is set.

1. Ruleset A targets the default branch and requires a pull request with 1 approval, Copilot code review and signed
   commits. Its one bypass actor, the Repository admin role, has the mode "pull requests only": the admin can merge
   an own pull request without an approval but cannot push to `main`.
2. Ruleset B targets the default branch and requires the status checks below; it also blocks force pushes and
   restricts deletions. It has no bypass actor, so the checks bind the admin too.

Neither ruleset targets other branches, which must take pushes. Release commits reach `main` through a pull request
too (`docs/pypi-release.md`).

Only a job that runs on every pull request is required. A path-filtered workflow, such as Correctness E2E (PR) or
Benchmark Methodology (PR), reports nothing on a pull request outside its paths, and a required check that never
reports blocks the merge. Coverage runs on every pull request but is not required, since its upload depends on
Codecov. GitHub disabled three workflows for inactivity in September 2026 (F-064): CodeQL, Correctness E2E (Main)
and Benchmark Methodology (Main). A disabled workflow runs on no event, a push to `main` included: enable each with
`gh workflow enable codeql.yml`, `gh workflow enable correctness-e2e-main.yml` and
`gh workflow enable benchmark-methodology-main.yml`, and enable a workflow before its checks are required. GitHub
disables only a workflow that has a schedule, and no workflow has one since F-064.

Set these checks as required in ruleset B, each after its first green run. A ruleset names a check by the part after
the slash, with GitHub Actions as its source:

1. `Tests (PR) / test (ubuntu-latest, 3.12)`
2. `Tests (PR) / test (ubuntu-latest, 3.13)`
3. `Tests (PR) / test (windows-latest, 3.12)`
4. `Tests (PR) / test (windows-latest, 3.13)`
5. `Tests (PR) / test (ubuntu-latest, 3.14)` (it also runs the subinterpreter leg)
6. `Packaging (PR) / packaging-pr (cp313)`
7. `Packaging (PR) / packaging-pr (cp314t)`
8. `Packaging (PR) / packaging-pr (cp314t-aarch64)`
9. `Compatibility Baseline (PR) / compatibility-baseline (subinterpreters-3.14-ubuntu)`
10. `Compatibility Baseline (PR) / compatibility-baseline (subinterpreters-3.14-windows)`
11. `Compatibility Baseline (PR) / compatibility-baseline (freethreading-3.14t-ubuntu)`
12. `Docs Check (PR) / docs-check`
13. `Dependency Review / dependency-review`
14. `Sanitizers / thread-sanitizer-core (ubuntu-latest)`
15. `Sanitizers / thread-sanitizer-subinterpreters (ubuntu-latest, 3.14)`
16. `Sanitizers / thread-sanitizer-freethreaded (ubuntu-latest, 3.14t)`
17. `Tests (PR) / test (ubuntu-latest, 3.14t)`
18. `Tests (PR) / test (windows-latest, 3.14)`
19. `Tests (PR) / test (macos-latest, 3.12)`
20. `Tests (PR) / test (macos-latest, 3.13)`
21. `Tests (PR) / test (macos-latest, 3.14)`
22. `Tests (PR) / typing (ubuntu-latest, 3.13)`
23. `Tests (PR) / core Debug (windows-latest)`
24. `Tests (PR) / py-debug (ubuntu-24.04, 3.14-dbg)`
25. `Sanitizers / sanitizers`, the ASan and UBSan job
26. `CodeQL / Analyze (c-cpp)`
27. `CodeQL / Analyze (python)`
28. `Tests (PR) / test (ubuntu-24.04-arm, 3.13)`
29. `Tests (PR) / test (ubuntu-24.04-arm, 3.14t)`
30. `Tests (PR) / test (ubuntu-latest, 3.15)`
31. `Tests (PR) / test (windows-latest, 3.15)`
32. `Tests (PR) / test (macos-latest, 3.15)`

The three ThreadSanitizer jobs fail the Sanitizers workflow on any report that
involves timelog code (`demo/ci/validate_matrix.py tsan-gate`); they gate a
merge once they are set as required checks here. The free-threaded job runs a
stock 3.14t, whose allocator and stop-the-world TSan cannot see, so its gate
leaves out a race whose previous access is by a finished thread and a race
inside the collector's traversal of a timelog object. The traversal rule holds
for a release build of CPython 3.14, which calls `tp_traverse` only with the
world stopped (a `Py_DEBUG` build also calls it from `PyObject_GC_Track`
without a stop); CI's 3.14t and the local `ft-tsan` interpreter are release
builds. Either rule can drop a
real race (one against a thread that has since finished, or a `tp_traverse`
against a write made with no thread state attached), which CI then does not
see; the local `ft-tsan-full` leg (a TSan-built interpreter) counts both kinds.

GitHub builds the test seams (`-DTL_PY_MODULE_TEST_HOOKS`) in one leg, the
compatibility workflows' `freethreading-3.14t-ubuntu`, which runs
`test_ft_deadlocks.py` and `test_concurrency_stalls.py` after its baseline with
`TL_REQUIRE_TEST_HOOKS=1`, so a seam test that finds no seam fails. No wheel
defines it. The local matrix (`demo/ci/validate_matrix.py --tier full`) runs the
seam tests in two legs: `py-314t-hooks` (3.14t) and `py-313-hooks` (3.13, a GIL build:
`test_concurrency_stalls.py`, `test_ft_deadlocks.py` and F-211's race test of
`test_free_threading.py`; their free-threaded-only
cases skip; the GIL halves of F-002 and F-003).

## Packaging and Release Workflows

1. Packaging validation on pull requests and pushes to `main`: `.github/workflows/packaging-pr.yml`
2. Dependency policy gate: `.github/workflows/dependency-review.yml`
3. Manual TestPyPI release: `.github/workflows/release-testpypi.yml`
4. Tag-triggered PyPI release: `.github/workflows/release-pypi.yml`; a tag publishes only from `main`, after tests-pr,
   sanitizers and both builds pass on it

See `docs/pypi-release.md` for publish runbooks and OIDC setup.

## Workflow Rules

Every workflow keeps these rules. The WorkflowTests of `demo/tests/test_ci_harnesses.py` check each one on the parsed
YAML (PyYAML, in `requirements-test.txt`), and docs-check runs a pinned actionlint against GitHub's own schema:

1. Every `uses:` names a full commit SHA and its version, `# vX.Y.Z`, one version per action. Dependabot
   (`.github/dependabot.yml`) proposes their updates once a week in one grouped pull request, and the Python
   tooling's in another.
2. The tools that build the published files come from `.github/release-requirements.txt` (`pip install -c`). Every
   isolated build of a published file takes scikit-build-core, pathspec, cmake and ninja from
   `.github/build-requirements.txt` (`PIP_CONSTRAINT`). The backend has its own file because on macOS and Windows
   cibuildwheel installs `build` with its own pins under the same `PIP_CONSTRAINT`, and two pins of one package cannot
   both hold. Each `Sdist install + tests` step builds with the latest backend, and those files are never published.
3. The token reads only: `permissions: contents: read` at the top of every workflow. A job that needs more asks for
   it itself: CodeQL's analysis `security-events: write`, Coverage and the two publish jobs `id-token: write`.
   tests-pr and sanitizers, which the release workflows call, get no more than their caller's `contents: read`.
4. Every job has `timeout-minutes`: 30, but Benchmark Methodology (Main) 90 and the release wheel builds 60. A
   pytest test still running after 120 s ends the whole run with every thread's stacks (`timeout` and
   `timeout_method` in `pyproject.toml`, through pytest-timeout). A test with its own `@pytest.mark.timeout` keeps
   that bound instead: `python/tests/test_durability.py` has 3,600 s, so in CI its job's limit ends it first. A hang
   that holds its thread state attached ends only at the job limit. A binding `ctest` entry fails after 300 s.
5. No workflow has a `schedule:`. GitHub disables a workflow with a schedule after 60 days without activity, and a
   disabled workflow runs on no trigger.
6. A path filter names every input of its workflow: `CMakeLists.txt`, `pyproject.toml`, its own file, the
   requirement files it installs and the scripts it runs.
7. A Linux wheel builds and runs its suite on a runner of its own arch: x86_64 on `ubuntu-latest`, aarch64 on
   `ubuntu-24.04-arm`. No workflow uses `setup-qemu-action`: under QEMU on an x86 runner, packaging-pr's aarch64
   leg reached its 30-minute limit inside 1.5.0's suite and was cancelled (F-368).

## Local Dry-Run Commands

```bash
python -m pip install -r requirements-test.txt
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DTIMELOG_BUILD_PYTHON=ON -DTIMELOG_BUILD_PY_TESTS=ON
cmake --build build --target timelog_e2e_build -j 2
python demo/ci/check_layer_a_static.py
ctest --test-dir build -C Release -L core_group -j 4 --output-on-failure
ctest --test-dir build -C Release --output-on-failure -R '^py_.*_tests$'
cmake -E env PYTHONPATH="$PWD/python" python -m pytest python/tests -q
python -m unittest discover -s demo/tests -p "test_*.py" -v
```

## Local Compatibility Baseline Commands

Regular Python 3.14+ host:

```bash
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DTIMELOG_BUILD_PYTHON=ON -DTIMELOG_BUILD_PY_TESTS=ON
cmake --build build --target timelog_e2e_build -j 2
ctest --test-dir build -C Release --output-on-failure -R '^py_module_tests$'
cmake -E env PYTHONPATH="$PWD/python" python -m pytest python/tests/test_subinterpreters.py -q -rA
cmake -E env PYTHONPATH="$PWD/python" TIMELOG_STRESS_TESTS=1 TIMELOG_SHORT_STRESS=1 python -m pytest python/tests/test_compat_stress.py -q -rA
cmake -E env PYTHONPATH="$PWD/python" TIMELOG_STRESS_TESTS=1 TIMELOG_SHORT_STRESS=1 python demo/ci/run_compat_baseline.py --legs subinterpreters,stress --summary-json demo/benchmark_runs/compat.local.json --summary-md demo/benchmark_runs/compat.local.md
```

Free-threaded `t` build host:

```bash
cmake -E env PYTHONPATH="$PWD/python" PYTHON_GIL=0 python -m pytest python/tests/test_free_threading.py -q -rA
cmake -E env PYTHONPATH="$PWD/python" PYTHON_GIL=0 python demo/ci/run_compat_baseline.py --legs freethreading --summary-json demo/benchmark_runs/compat-ft.local.json --summary-md demo/benchmark_runs/compat-ft.local.md
```

## Local Packaging Dry-Run Commands

The tools at CI's versions, and the build backend at its pins, as packaging-pr and the release workflows take them:

```bash
python -m pip install -c .github/release-requirements.txt build twine
PIP_CONSTRAINT=.github/build-requirements.txt python -m build
python -m twine check dist/*

python -m venv .venv-wheel-smoke
source .venv-wheel-smoke/bin/activate
python -m pip install --upgrade pip
python -m pip install "$(ls dist/timelog_lib-*.whl)[test]"
python -m pytest python/tests -q
```
