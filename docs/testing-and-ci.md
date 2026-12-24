# Testing and CI

## Test Layers

1. Core C tests (`timelog_tests`) including grouped runs.
2. C-level CPython binding tests (CTest `py_*_tests`).
3. Python facade tests (`python/tests`).
4. Demo/methodology/correctness tests (`demo/tests`).
5. Compatibility legs for subinterpreters and free-threaded CPython.

## CI Workflows

- PR cross-platform test workflow: `.github/workflows/tests-pr.yml`, with its
  `typing` job (ruff, mypy `--strict`, pyright and stubtest on the package)
- PR packaging workflow: `.github/workflows/packaging-pr.yml`
- Sanitizer workflow (ASan and UBSan, and the three ThreadSanitizer jobs):
  `.github/workflows/sanitizers.yml`
- Compatibility baseline workflows:
  `.github/workflows/compatibility-baseline-pr.yml` and
  `.github/workflows/compatibility-baseline-main.yml`
- Correctness E2E workflows: `.github/workflows/correctness-e2e-*.yml`
- Methodology benchmark workflows: `.github/workflows/benchmark-methodology-*.yml`
- Coverage workflow: `.github/workflows/coverage.yml`. Its `coverage` job measures
  the Python facade. Its `native` job measures `core/src` and
  `bindings/cpython/src` with gcov and gcovr over the core groups, the binding
  tests and pytest, and fails under its ratchet, `--fail-under-line`: 92 %, line
  coverage when the ratchet was set, 93.41 % with the runner's gcc-13, less about 1.4 points. Raise
  the number as tests are added.
- Docs consistency workflow: `.github/workflows/docs-check.yml`
- Security analysis: `.github/workflows/codeql.yml` and `.github/workflows/dependency-review.yml`
- TestPyPI release workflow: `.github/workflows/release-testpypi.yml`
- PyPI release workflow: `.github/workflows/release-pypi.yml`

No workflow runs Claude Code (`claude.yml` and `claude-code-review.yml` are
gone); `demo/tests/test_ci_harnesses.py` fails if one runs it again.

Detailed test commands and branch-protection checks are in `docs/CI_TESTS.md`.
Packaging and publishing runbook is in `docs/pypi-release.md`.

A thread exception or an unraisable exception in a test fails that test. In a child that the `run_isolated` fixture
starts, a thread exception fails the test, but an unraisable exception does not. The durability harness's programs,
which `python/tests/test_durability.py` runs in a child process, judge their own: there a `__del__` may let out the
harness's deliberate `ValueError`, a `KeyboardInterrupt`, `SystemExit`, its `Signal` or a `MemoryError`, in any
mode.

Current release support gates:

- regular CPython 3.12, 3.13, 3.14 and 3.15 on Linux, Windows and macOS, and 3.14t on
  Linux, in `tests-pr.yml`, on pull requests and pushes to `main`;
- the facade suite on a `Py_DEBUG` CPython 3.14 (`tests-pr.yml`'s `py-debug`
  job) and the core groups in an MSVC Debug build (`core-debug-windows`);
- the package's types in `tests-pr.yml`'s `typing` job (CPython 3.13);
- CPython 3.14 subinterpreter compatibility;
- CPython 3.14t free-threaded compatibility with `PYTHON_GIL=0`, with the
  binding's test seams built in and their tests run;
- ThreadSanitizer: the C core groups, the subinterpreter tests and the
  free-threaded tests, each failing on a report that involves timelog code;
- packaging smoke for regular and free-threaded wheel families, and the
  hardening of every Linux wheel (full RELRO, stack protector, FORTIFY).

## Local Validation Matrix

`demo/ci/validate_matrix.py` builds and runs selected combinations of suite, interpreter
and sanitizer, grouped in legs. A release's "validation matrix green" means a tier of it
on the private tip, before `lab/` is filtered out: only there do the lab legs and the
mutation leg run. On a pushed commit the full tier gives SKIP for those three legs, and
for perf without `--perf-base` once its gate tests pass, and exits 3 when no leg fails, by design. For
1.5.0 the rigor tier ran every leg but mutation, which moves to 2.0, and perf, in whose
place `benchmarks/ab.py` compared the release with 1.4.0. The release note says that the
tier ran on a private commit whose tree differs from the tag's only in `lab/`, in a time
limit on the `nm` call of `test_f040_the_extension_carries_no_test_seams` (F-490), and in
the lines that say so.

```bash
python3 demo/ci/validate_matrix.py --root DIR --tier quick            # c-asan, py-313, py-314t, static, durability
python3 demo/ci/validate_matrix.py --root DIR --tier full             # every leg
python3 demo/ci/validate_matrix.py --root DIR --legs c-tsan,py-313    # the legs you name
```

Interpreters come from the `TL_PY_<KEY>` variables (`312`, `313`, `314`, `314T`, `DBG`,
`DBGFT`, `TSANFT`; the rigor tier's durability campaign also needs `315`). A leg is SKIP, with its reason in the
summary, when a prerequisite the driver checks is missing: an interpreter (its variable unset or naming no file),
`lab/` (the lab legs and `mutation`), `clang` (`fuzz`), or `--perf-base` (perf, which runs its gate tests,
`benchmarks/test_ab.py`, first and fails when they fail). The run then exits 3 if no leg failed and 1 if one did: a
skip is not green. Two exceptions: perf without `--perf-base` is SKIP and leaves the exit code as it is, and the
`durability` leg fails when an interpreter it names is missing. Any other missing prerequisite fails its leg, as a
failed command does: the `pkg` leg's pip install with no network access to PyPI, or a typing tool that gives no
usable report.

The `lab-313` and `lab-314t` legs and half of `ft-tsan-full` run `lab/`, a private
differential and property suite that only the maintainer's checkout holds. No CI
workflow runs it. In a checkout without it the two lab legs and the `mutation` leg SKIP,
and `ft-tsan-full` says so in its notes. The maintainer keeps the process tools private in
`lab/` too: the mutation ratchet that the `mutation` leg runs, the revert gate with its
maps, and the push tools, so a pushed tree holds none of them. The push tools read the raw
history a push sends, with git's replace refs off: the stripper filters `lab/` out of every
commit and refuses a shallow clone, and the push hook refuses a push that reaches `lab/` or
whose history it cannot read.

The matrix never stages the extension. A `_timelog*.so` that a dev build staged in
`python/timelog/` fails its legs, and it replaces a hooks build in the seam tests'
children, whose tests then fail "trigger not reached": delete it.

## Durability Harness

`demo/ci/durability.py` runs seeded programs that use one log as applications do: streams, late rows, bulk loads,
retention cuts, upserts, reopen and close, held readers, payloads whose `__del__` calls back, refused inputs. After each
phase one read of the whole log, through a read form drawn each time, must give exactly the rows its ledger booked, each
once with its payload: the very object, or for the harness's `P` and `H` payloads one with the same key. The harness's
sweep of the other read surfaces runs after each phase in about a third of the programs, drawn, and after about half the
phases in the others. A payload freed while a row or an open reader holds it fails the program, and so does a refcount
off balance.

```bash
python3 demo/ci/durability.py --seed 17 --modes interrupts            # one program, its phases printed
python3 demo/ci/durability.py --first 1 --count 2000 --jobs 4         # counts only; a failure's replay and chunk lines
```

Modes add adversity: `threads` (reader threads; writer threads on 3.14t), `faults` and `interrupts` (on a build with
`-DTL_PY_MODULE_TEST_HOOKS`, `Timelog._test_alloc_faults` fails a seeded share of allocations and iterator steps),
`subinterp` (3.14+), `soak`, `rlimit`, `nomem`. Each program of the errors family also writes and deletes at the stack's
end, at each of the last 61 depths `json.dumps` reaches: on the main thread before 3.14, in a 512 KiB thread from 3.14.
A failure prints its program's replay line and its chunk's: a program can draw otherwise after the ones before it in its
child. The replay line runs the program in the main interpreter, with numpy when it is installed, so only the chunk's
line runs a `subinterp` program in a subinterpreter. `python/tests/test_durability.py` runs 40 programs in every py leg,
with `--floors`: a mode whose seam never fires fails it. Such a slice skips only the floors an unmutated slice missed on
its build (`SLICE_SKIP`), and a floor applies only where its draw can happen: the timer's Ctrl-C needs
`signal.setitimer`, which Windows lacks. The matrix's `durability` leg runs 40 on 3.13, on 3.14t with threads and on a
3.13 hook build with faults and interrupts; the rigor tier runs its campaign, `DUR_CAMPAIGN`. The ratchet's `durability`
suites plant losses it must find. They run with `--floors` too: a plant that only keeps a seam from firing fails no
program and dies by its floor.

The harness refuses a free-threaded build before 3.14: there an error that must change comes as `TimelogError`, which
the docs allow and its oracle reads as a loss.

Mode `nomem` needs CPython 3.13 or later with `_testcapi`. Once the input of a write or a delete has raised,
CPython's own allocations fail: one, two or three in a row, or all to the call's end, from each allocation the call
makes after the raise. Whatever comes then, the rows are read back, a note is the call's own count or missing, an
error other code holds stays as it was, and the process lives. 3.12 never returns from an except clause past its 256th
code unit while every allocation fails. Its programs make many calls each, so no slice runs it: the ratchet does, in
its suite `durability-nomem` on the 3.13 hook build.

## Demo/Verifier Runtime Behavior

1. `demo/timelog_demo.py` bootstrap:
   - Uses `demo/generated_5pct.csv` by default.
   - Auto-generates missing `generated_*.csv` inputs via `demo/hft_synthetic.py`.
2. Correctness checker source modes:
   - `synthetic`: single synthetic stream.
   - `csv`: strict CSV-only mode; requires valid `--csv` inputs.
   - `mixed`: explicit dual-source mode (`mixed_csv_syn` or `mixed_syn_syn`).
3. Correctness summaries include `source_contract` and `source_counters` for CI triage.
