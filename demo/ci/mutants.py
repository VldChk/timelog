#!/usr/bin/env python3
"""Mutation ratchet: plant one known defect per row and check that the test suites kill it.

    python3 demo/ci/mutants.py --work DIR [--src TREE] [--only NAME,...] [--suites S,...] [--skip-unanchored]
                               [--jobs N] [--repeat N] [--parallel N]

Every row names a suite and an expectation: "killed", or "survives:F-xxx" for a survivor that the review ledger
documents. The run passes only when every row meets its expectation, so the table is a ratchet: the
change that adds a killer test flips its row to "killed" in the same commit, and a test that stops killing fails.
Each suite runs whole, in a private copy of the tracked files of TREE (default: this checkout), rebuilt incrementally
per row:
  core    Debug test_timelog, no sanitizer
  core-san  Debug ASan + UBSan, halt on the first report, run as ctest -L core_group with leak detection on and no
          LSAN_OPTIONS of its own, as on a developer's tree: undefined behaviour, leaks, and the environment the
          CTest entries set (stress switches, LSan suppressions)
  core-tsan  RelWithDebInfo TSan, ctest -L core_group under setarch -R with no suppressions, as CI's
          thread-sanitizer-core job and the c-tsan leg run it: any report fails its group (threaded)
  oracle  Debug core/tests/oracle targets, no sanitizer, TL_COMPACT_TOMBSTONE_TRIGGER=64 and TL_POINT_EAGER_MAX=8 as in
          the oracle leg (F-102, F-049):
          diff_model seeds 1-40, then fuzz_ops cfg 1 (out-of-order runs), 9 (delete-heavy), 10 (background worker), 0
          with faults in 30 % of the calls, and 14 (a held worker: tl_wait_backpressure must time out); seeded, so one
          run is a verdict (about 10 s for a survivor). Then its L3 runs (F-261): diff_model with the every-op check,
          fuzz_ops cfg 9 with it and the held iterators (seeded), reader threads on cfg 1, cfg 15 (the flush storm)
          and cfg 16 (every option drawn, seed 8: long drains): those run the worker or readers (threaded)
  enum    Debug enum_ops, no sanitizer, ENUM_CFLAGS (F-261): every sequence up to a depth on each configuration, faults
          swept on two; deterministic, so one run is a verdict
  lf      Debug lf_ops built with Clang (-fsanitize=fuzzer-no-link, ORACLE_CFLAGS), no sanitizer: each input of
          core/tests/oracle/lf_seeds replayed once (F-261); the worker runs, so its rows are threaded
  py      Release extension on TL_PY_313: binding ctests, pytest python/tests, then pytest demo/tests (but
          test_correctness_ci.py, which suite e2e runs)
  py-san  Debug ASan + UBSan test_py_handle on TL_PY_313, run as ctest py_handle_tests as the c-asan leg runs it: the
          lock-free walker's handshakes, which only a sanitizer sees break (threaded)
  py-ft   Release extension on TL_PY_314T, pytest with PYTHON_GIL=0      py-dbg  the same on TL_PY_DBG (Py_DEBUG)
  py-ft-hooks  py-ft built with -DTL_PY_MODULE_TEST_HOOKS (the test seams): only the seam tests,
          python/tests/test_ft_deadlocks.py and test_concurrency_stalls.py, and F-211's race test of
          test_free_threading.py (F211_RACE), with TL_REQUIRE_TEST_HOOKS=1
  py-hooks  the same seam tests on a GIL build (TL_PY_313 with the seams): the GIL halves of F-002 and F-003
  py-tsanft  RelWithDebInfo TSan extension on TL_PY_TSANFT (free-threaded CPython built with TSan, as in the
          ft-tsan-full leg): only the races that need TSan to show (tests named in Suite.test); a report that the
          ft-tsan-full leg counts (validate_matrix.tsan_findings) fails
  ci      no build, the copy is a git tree: demo/tests/test_ci_harnesses.py (the CI gate scripts) on TL_PY_313
  e2e     Release extension on TL_PY_313: demo/tests/test_correctness_ci.py (the Correctness E2E driver and checker)
  consumer  Release library without Python: core/tests/consumer/smoke.py, as tests-pr runs it (the installed archive
          linked with clang -fno-lto, then Debug and no-build-type parents that embed timelog)
  durability  Release extension with the test seams on TL_PY_313: demo/ci/durability.py's programs 1-300 with faults
          and interrupts, up to the first that fails, then its reach floors (--floors) (F-261); a row dies by the check
          or the floor it names: the words of the failure line (_DUR_KILLS), not its seed
  durability-ft  the same on TL_PY_314T with PYTHON_GIL=0: programs 1-150 with reader and writer threads (threaded)
  durability-nomem  durability's build: programs 1-150 in the harness's mode nomem, where CPython's own allocations
          fail in windows once a write's input has raised (harness-q, DUR-Q-3); it needs CPython 3.13+ and _testcapi
A suite whose interpreter is not set is SKIP. A row whose mutant only breaks the build (build_kills) names the compiler
message it expects, and a failed build that prints it is the kill; any other mutant that does not build is a harness
error. Each row names its killer (F-227): "kills", a regex searched in the names failures() reads from a run (pytest -rfE ids,
C test names, binding C test names, ctest entries, an oracle run's name, else a crash's assertion or the last line),
from the KILLS table, else from only(...), else the test names in why=, else the tests that carry the row's finding ID.
A run gets a status: KILLED when a named test fails; KILLED-OTHER when only others fail, timed out or not (pytest -x and
the oracle stop at the first failure, so such a run is repeated without stopping before it says so); TIMEOUT when a named
test fails by the words TimeoutExpired, hung or outlived its own, the C watchdog or ctest's or pytest-timeout's limit, or
the driver cut the run off (a child's own faulthandler dump reads KILLED: the test says deadlock or crash); SURVIVED when
nothing fails. KILLED-OTHER and TIMEOUT fail the run unless the row accepts them ("accept", the ACCEPT table): a row with
a killer only its hang, a row with none (a control) any failure. A row's status is the worst of its runs. pytest runs with --capture=sys, so a crash's message
reaches the log.
Kills must hold up: a kill of a row expected to survive counts only if a second run kills too (one flaky test anywhere
in a suite killed such rows), and a failed pristine run is retried once before the suite is an ERROR. Threaded rows
(suites py-ft and py-dbg, and rows marked threaded=True because their killer depends on thread timing) that expect
"killed" run three times and count as killed only when all three kill (PLAN 4: threaded 3 of 3; revert_check.py takes no
less as coverage). --repeat N runs every selected row N times, killed only when all N kill. Hangs end through
pytest-timeout (120 s per test); a whole test command is cut off only at 3x its suite's pristine run (at least 600 s),
which counts as a TIMEOUT.
Exit 0: every row as expected (KILLED, or an accepted KILLED-OTHER or TIMEOUT); 1: a row differs; 2: harness error (a pristine suite fails twice, an anchor does not
occur exactly once, a mutant does not build). Writes DIR/mutants.json (with the commit of TREE and the --only rows, for
revert_check.py --ratchet), DIR/mutants.md and one log per row in DIR/logs (fresh each run). --suites keeps the rows of
those suites only, a partial run as --only is.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

from validate_matrix import (ENUM_CFLAGS, ENUM_DEEP, JOBS, ORACLE_CFLAGS, heavy_slot, kill_live_on_signals,  # same dir
                             nopreload, run, tsan_findings)

SRC = Path(__file__).resolve().parents[2]
SUITES = {"core": (None, {}), "oracle": (None, {}), "py": ("313", {}), "py-ft": ("314T", {"PYTHON_GIL": "0"}),
          "py-dbg": ("DBG", {}), "ci": ("313", {}), "e2e": ("313", {}),
          "core-san": (None, {"ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1", "LSAN_OPTIONS": "",
                              "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1"})}
SUITES["py-ft-hooks"] = ("314T", {"PYTHON_GIL": "0", "TL_REQUIRE_TEST_HOOKS": "1"})
SUITES["py-hooks"] = ("313", {"TL_REQUIRE_TEST_HOOKS": "1"})
SUITES["py-tsanft"] = ("TSANFT", {"PYTHON_GIL": "0"})
SUITES["consumer"] = (None, {})
SUITES["py-san"] = ("313", {"ASAN_OPTIONS": "detect_leaks=0:halt_on_error=1",
                            "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1"})
SUITES["core-tsan"] = (None, {"TSAN_OPTIONS": "halt_on_error=1:second_deadlock_stack=1"})
SUITES["enum"] = SUITES["lf"] = (None, {})
SUITES["durability"] = ("313", {})                         # F-261: demo/ci/durability.py on a hook build
SUITES["durability-ft"] = ("314T", {"PYTHON_GIL": "0"})
SUITES["durability-nomem"] = SUITES["durability"]          # harness-q, DUR-Q-3: the windows of failing allocations
DURABILITY = {"durability": ("faults,interrupts", 300), "durability-ft": ("threads", 150),   # modes, programs
              "durability-nomem": ("nomem", 150)}
# DUR-FT-NO-FAULTS: no third suite on TL_PY_314T. Mode nomem there, 150 programs, makes about 510 sweeps and 12,200
# windows, as long a run per surviving row as durability-nomem, and kills no plant that suite misses: the five that die
# in it die on 3.13, and the two free-threaded list crashes, F-295-own and F-295-copy, pass 150 programs each
# (harness-q). F-295-own's needs its TimelogError build to fail with no allocation failing, then the list's object to
# be allocated and its items not, which one window cannot draw; F-295-copy's, the list free list empty at the copy, as
# a collection leaves it, and no program drew that. py-ft's rows kill both. Faults and interrupts on 3.14t: no
# free-threaded plant here dies by them; the per-commit slice runs them there.
THREADED = {"py-ft", "py-dbg", "py-tsanft", "core-tsan", "py-san", "durability-ft"}
ORACLE_RUNS = [["oracle_diff_model", 1, 40], ["oracle_fuzz_ops", 1, 1, 4000], ["oracle_fuzz_ops", 9, 1, 4000],
               ["oracle_fuzz_ops", 10, 1, 3000], ["oracle_fuzz_ops", 0, 2, 4000, 30]]
# enum_ops <cfg> <depth> [fault depth [shard nshards [prefix]]]: E0-E4 to depth 5, faults on E1 and E2 to depth 4, and
# depth 4 from three deep states: one L0 segment due for compaction ("a0,F": a flush between X's halves, the rebase of
# PL-19, whose shortest witness "a0 F a1 X F X" is 6 operations long), one L1 segment ("a0,F,M": page sharing, the
# kept segment of PL-09, which needs 7) and on E3 a window of 64 a dense estimate cuts ("bm,F,M": the picker's switch);
# then the matrix's ENUM_DEEP runs. The matrix's oracle leg runs the volume. lf_ops over every file of
# core/tests/oracle/lf_seeds.
ENUM_RUNS = [["oracle_enum_ops", c, 5] for c in (1, 2, 0, 3, 4)] + [["oracle_enum_ops", c, 4, 4] for c in (1, 2)]
ENUM_RUNS += [["oracle_enum_ops", c, 4, 0, 0, 1, p]
              for c, p in ((1, "a0,F"), (1, "a0,F,M"), (2, "a0,F,M"), (3, "bm,F,M"), *ENUM_DEEP)]
LF_RUNS = [["oracle_lf_ops", "lf_seeds"]]
PRISTINE_TIMEOUT = 3600  # a pristine suite run; a row's test command gets 3x the pristine run, at least 600 s
ROWS: list[dict] = []
TIMED_OUT = " (timeout)"  # the end of a failure's name, when it ended by a timeout
STOPS = {"py", "py-ft", "py-dbg", "py-ft-hooks", "py-hooks", "py-tsanft", "e2e", "oracle", "enum", "lf", *DURABILITY}  # first failure
# the one seam test outside the two seam files: both hook suites run it too (harness-q B5)
F211_RACE = "python/tests/test_free_threading.py::test_f211_a_close_or_a_reopen_while_a_batch_write_registers_its_payloads"
# An oracle row dies in a seeded run. Configurations 10 and 14 run the worker, so timing can fail them: only rows that
# name them may die there.
ORACLE_SEEDED = r"oracle_diff_model|oracle_fuzz_ops:(?!10:|14:|15:|16:)\d+:\d+:\d+(:\d+(:0(:\d+)?)?)?(?![:\d])"  # no readers
SUITE_KILLS = {"oracle": ORACLE_SEEDED, "enum": "oracle_enum_ops", "lf": "oracle_lf_ops"}  # a row's default killer
# F-227: the rows whose killer no name in the row gives, or whose why= names a test that does not kill them. First
# generated from the kills of the full ratchet at e20a535 and read row by row. A row in no table takes named_tests().
KILLS = {
    "core": {
        "adaptive-candidate-identity": "f118_adaptive_grid_freeze", "adaptive-never-commits": "f118_adaptive_grid_freeze",
        "no-grid-freeze": "f118_adaptive_grid_freeze",
        "bg-never-compacts": "f118_background_worker_liveness", "bg-never-flushes": "f118_background_worker_liveness",
        "pending-never-cleared": "cint_failed_publish_keeps_inputs_and_request", "no-open-log": "api_custom_logger",
        "M01": "blq_", "M02": "f045_record_on_a_window_start_selects_its_window",
        "M03": "blq_record_lower_differential", "M04a": "f089_l1_reads_with_pending_deletes_match_a_model",
        "M04b": "f068_count_ooo_runs_with_tombstones", "M04c": "f021_count_sealed_memrun_per_run_watermark",
        "M05x": "f046_head_flush_drops_into_sink", "M06": "func_count_matches_iter_scan",
        "M07": "storage_page_builder_single_page", "M08a": "pagespan_single_page_partial_range",
        "M08b": "f044_publish_rebases_over_a_flush", "M08c": "storage_manifest_l1_find_first_overlap_sparse",
        "M10a": "f118_compaction_drops_only_after_publish", "M10d": "f118_compaction_drops_only_after_publish",
        "M11": "ds_heap_tie_break_by_component", "M15a": "f089_l1_fast_paths_match_iteration",
        "M15b": "f068_count_ooo_runs_with_tombstones", "M18": "ds_intervals_contains_basic",
        "memview-skips-sealed": "f163_validate_detects_corrupt_sealed",
        "flush-seal-uncounted": "f050_flush_counts_seal", "bp-wait-skipped": "f136_write_waits_for_the_worker",
        "bp-wait-keeps-writer_mu": "f136_write_waits_for_the_worker",
        "F-178": "cint_needed_at_threshold", "F-166-tiebreak": "ds_recvec_sort_with_seqs_tie_breaker",
        "F-043-grow": "f043_shared_splice_matches_cell_model"},
    "core-san": {"F-060-env": "core_group_stress", "F-159-frame-pointers": "core_group_snapshot_lifetime",
                 "F-055": "core_group_snapshot_lifetime"},
    "oracle": {"bp-wait-never-times-out": "oracle_fuzz_ops:14:"},
    "py": {"F-152-handoff": "f152|test_converted_methods_race_free_and_correct",   # the early release crashes that race test, and the process, in both passes
           "adaptive-candidate-identity": "test_stats_window_shows_the_widened_default",
           "adaptive-never-commits": "test_stats_window_shows_the_widened_default",
           "no-grid-freeze": "test_f118_adaptive_window_follows_density_then_freezes",
           "bg-never-compacts": "TestMaintenanceTriggers", "bg-never-flushes": "f028_failing_flush_reaches_python",
           "F-152": "f171_cursor_restarts_on_rising_stamps", "F-152-never-blocks": "drain_blocked_by_pins",
           "kw-window-origin": "f137_every_kwarg_reaches_the_engine", "kw-ooo-budget": "f137_every_kwarg_reaches_the_engine",
           "F-130": "extension_import_smoke", "F-136-raising-row-rolled-back": "ebusy_raise_triggers_exception"},
    "py-dbg": {"F-093": "PyObject_CallFinalizerFromDealloc"},
    "py-ft": {"gil-used": "test_import_does_not_enable_gil"},
    "py-hooks": {"F-002-reattach": "test_f002_a_writer_waits_for_a_long_call_detached",
                 # the stall test sees F-003's in-engine wait in about 2 runs of 3 on 3.13; the write's Ctrl-C test
                 # sees that wait run the drain's __del__ inside the call in 18 of 18 (cp12-fix-binding)
                 "F-003": r"test_f003_a_backpressure_wait_stalls_no_other_thread|"
                          r"test_f002_a_ctrl_c_in_a_writes_wait_raises_from_the_write\[wait\]"},
    "py-tsanft": {"F-177": "ThreadSanitizer: reported"},
    "ci": {"F-001-guard": "test_f145_live_tree_is_clean"},
    "consumer": {  # the script stops at its first failed check: its message names the check
        "F-040": "carries the test seams", "F-156-embed-build-type": "embed-var", "F-156-embed-sanitizer": "fortify4",
        "F-156-fat-lto-clang": "embed-clang", "F-156-fat-lto": "clang -fno-lto",
        "F-156-fat-lto-darwin": "arm64-apple-darwin",
        "F-156-install-config": "a sanitized Debug build installs.*--config Release",
        "F-156-install": "installs no libtimelog.a", "F-156-install-sanitized": "a sanitized Debug build installs",
        "F-156-parent-variable": "embed-var", "F-156-soname": "soname",
        "F-160-mingw": "MinGW", "F-202-genex": "--coverage", "F-202-last": "_FORTIFY_SOURCE=1",
        "F-202-link": "--coverage", "F-202": "toolchain default", "F-202-parent": "a clang parent",
        "F-202-ssp": "fstack-protector-all", "F-204": "fat LTO objects", "F-337-probe": "thread-local"},
}
# F-261 (PRD-41): a durability row names the check that must fail, as the consumer rows do: words of the harness's
# failure line, "durability:<seed>:<family>:<phase> - <why>", which failures() keeps whole; a crash by its signal;
# a floor by its counter. Not the seed: it moves with every draw the harness adds. So another program's check, a
# crash, a stall (durability:batch), a setup line or another floor leaves a row KILLED-OTHER. The check: the rows.
# First read from each row's first kill in the ratchet's logs of 15 Nov to 2 Dec, row by row.
_DUR_KILLS = {
    "durability": {
        "the log differs from its ledger": "iter-drops-every-second delete-wipes-all F-136-raising-row-rolled-back "
                                           "F-017-note-miscounts F-087-sweep-batch-enomem-busy M05e "
                                           "F-087-sweep-held-kept F-087-stop-loses-sealed F-087-stop-drops-next M09b "
                                           "M17 F-087-ts-min-delete M08b F-103-stay F-045-tombs-oracle "
                                           "F-103-tomb-first enomem-wipes-data F-087-ts-min-until F-087-ts-min-range "
                                           "M06 M06b M06c F-089-oracle PL-03 PL-10 PL-11 PL-13 PL-14 PL-16 PL-17 "
                                           "PL-31 PL-35 PL-40 DC-P1 F-263 F-265 F-265-step F-265-step-repr "
                                           "l1-batchcap l4-sysexit v-nb-bool",
        "raised TimelogError: another write's TimelogBusyError": "F-091 F-136-extend-busy-rolled-back",
        r"len\(\) of a held iterator": "F-046-oracle F-043-grow-oracle PL-34 v-repr-step",
        "len and bool of the log": "M05x stats-countzero",
        r"crash - the process died \(rc -(?:6|11)\)": "F-043-seal-oracle F-245-drain-guard PL-04 PL-20 "
                                                      "note-large-keep",
        "a read beside the worker's flush": "M09a S2 PL-01 PL-30",
        r"log\[.*\] differs from the ledger's": "M18 M01 F-049-oracle",
        r"len\(log\) is \d+, the ledger holds": "F-102-slice-oracle S1 F-089-count-oracle F-102-active-oracle",
        "under faults returned wrong rows|the log differs from its ledger": "S8",
        "maintenance did not fold the log": "S7b F-045-seek F-087-ts-min-compact F-103-iter-oracle PL-18",
        r"ValueError: invalid argument \(at line": "F-045-records-oracle",
        "AttributeError: 'P' object has no attribute 'k'": "M10d",
        r"prev_ts\(-?\d+\) is": "M02 M03 M07 M08c",
        r"in log`, point\(-?\d+\) or equal\(-?\d+\) differs": "M08a dA-2",
        "raised ValueError: invalid argument": "F-087-ts-min-batch",
        "differ from the live rows": "F-228-oracle PL-36",
        "above its baseline": "F-006 PL-22 PL-25",
        "was freed while": "F-170-carry PL-15 PL-21 PL-24 PL-26 F-271 n4-ki-force",
        "ValueError: not enough values to unpack": "PL-23",
        "raised MemoryError: out of memory": "PL-27 PL-28",
        r"to_numpy\(.*\) differs from the ledger's": "PL-32 v-np-dtype",
        "to_dict over the point": "PL-33",
        r"(?:read|views|to_numpy|min_ts and max_ts) of \[.*under faults differs": "PL-37 j2-countzero l3-navnone "
                                                                                  "spanopen-empty",
        r"in a wait left \d+ of \d+ rows stored": "dA-6 dA-7b j3-busynote",
        "raised BaseExceptionGroup: tasks failed": "dd4 F-266-ctrl-c F-276-base-group",
        "the log reads closed, the harness left it open": "dd7",
        r"append\(obj\) returned and stored its payload": "dd9",
        "an error other code holds changed": "F-264 F-270 F-270-q4 W2-edge-held-cause q4-held-context q8-selfcopy",
        r"a KeyboardInterrupt left \d+ of \d+ rows stored": "F-266 F-275-fallback",
        r"a Ctrl-C near row \d+ stopped extend\(\)": "F-267",
        "the caller's own note is gone": "F-266-whole",
        "raised from None: want a": "F-269 F-270-fallback",
        "another call's outcome came as": "F-270-common m12-delete-cause",
        "could not take this call's notes": "F-270-copy F-274 F-275",
        "raised ValueError: another type": "F-270-q1",
        "Cached raised from Cached": "F-273 F-273-p4",
        "a stop other code holds changed": "F-274-p2 q8-keptbare",
        "raised Hidden: tasks failed": "F-276 F-276-depth F-276-facade",
        r"carries \d+ extend\(\) notes": "F-281 F-281-last-note F-281-group-depth",
        r"raised \w+ with an extend\(\) note": "F-282 F-283 F-283-step F-283-start e1-held-note",
        "a Ctrl-C half applied delete": "F-282-slice",
        "raised ExceptionGroup: tasks failed": "F-281-leaf-notes F-285-refusal",
        r"MemoryError:  \(at line": "F-288",
        "which cannot take a note, came as": "F-288-renote",
        r"len\(\) of point\(-?\d+\) or equal\(-?\d+\) differs": "j1-pointlen",
        r"a span of \d+ rows shows": "j5-spants span-endts v-span-export",
        r"an invalid write of \d+ row\(s\) was accepted": "l2-strided n1-byteorder n3-zip-strict",
        r"len\(\) of \[-?\d+, -?\d+\) differs": "l5-untilzero since-min",
        "raised BufferError": "ro-refused",
        r"to_dict\(None, None\) differs": "export-onechunk",
        r"reopen\(\) or configure\(\) of an open log returned": "n2-reopen-open",
        "raised the time-unit warning as an error": "n5-unit-after",
        "a call on a closed log returned": "n6-closed-return",
        "reversed, is not empty": "v-rv-slice",
        r"\[-?\d+, -?\d+\) differs from the ledger's": "v-nb-zero",
        r"extend\(\) skipped \d+ row and extend_skipped counted": "v-skip-uncounted",
        r"floors - .*\bki_wait \d+ <": "c28-nosig c28-nowait",
        r"floors - .*\bki_flush \d+ <": "q5-noflush",
        r"a write of \d+ row\(s\) raised TimelogError: another write's TimelogBusyError": "q2-kb-converted "
                                                                                       "q2-flush-converted",
        r"delete \[-?\d+, -?\d+\) raised TimelogError: another write's TimelogBusyError": "v2d-delete-converted",
        r"wait_ki's handler raised \w+ in a write that then returned": "v2k-ki-dropped",
        r"wait_ki's handler raised \w+ in a delete that then returned": "v2e-delete-dropped",
        r"a MemoryError with another extend\(\)'s note came as|raised MemoryError with an extend\(\) note": "q1-mem-asis",
        r"the log differs from its ledger|raised MemoryError with an extend\(\) note": "q1-mem-keeps",
        "a call at the stack's end imported": "imp-edge q10-import-warm",
        # DUR-Q-8: a write's unexpected outcome, or the kind's then, whichever the draw meets first
        r"raised TimelogError: another write's TimelogBusyError, or an exception group|a plain group came as":
            "q8-group-foreign",
        r"raised ExceptionGroup: a level \(1 sub-exception\)|a group too deep or large to search came as": "q8-deep",
        r"raised ExceptionGroup: tasks failed \(1001 sub-exceptions\)|a group too deep or large to search came as":
            "q8-wide",
        "the holder's notes": "q8-surrogate",
        "a stop that refuses the note came as": "q8-crx",
    },
    "durability-ft": {
        "are off their baseline": "F-092",
        "an error other code holds changed": "W2-edge-held-cause q4-held-context",
        r"crash - the process died \(rc -(?:6|11)\)": "PL-21",
        "a concurrent read saw|a read beside the worker's flush": "PL-38",
        "a concurrent read saw": "PL-39",
        "raised CopyStops: upstream down": "F-270-ft e2-input-asis",
        r"raised \w+ with an extend\(\) note": "F-287 F-287-raised",
        r"above its baseline|was freed while|crash - the process died \(rc -(?:6|11)\)": "j4-livelock",
    },
    # harness-q, DUR-Q-3: a sweep's first failing window names the check; which one comes first moves with the draw
    "durability-nomem": {
        r"with an extend\(\) note: another call's|under failing allocations left \d+ of \d+ rows stored, note \d+":
            "q4-append-fail-nochange q3-noted-nomem",
        "an error other code holds changed: notes|CPython's shared MemoryError changed|the log differs from its ledger":
            "F-287-shared-notes",
        "CPython's shared MemoryError changed": "F-287-shared-cause q3-shared-fresh",
        "raised CopyStops: upstream down": "v3a-notes-uncopied",
    },
}
KILLS.update({_s: {_n: _w for _w, _ns in _t.items() for _n in _ns.split()} for _s, _t in _DUR_KILLS.items()})
_CONTROL = "a control of the harness: any failing test shows that it sees a broken engine"
ACCEPT = {("core", "iter-drops-every-second"): _CONTROL, ("core", "delete-wipes-all"): _CONTROL,
          ("core", "flush-fails"): _CONTROL, ("core", "append-fails"): _CONTROL,
          ("core", "compact-always-einternal"): _CONTROL, ("py", "iter-drops-every-second"): _CONTROL,
          ("py", "delete-wipes-all"): _CONTROL,
          ("py-ft-hooks", "F-167"): "the defect is the hang: the teardown hook waits for a lock a frozen daemon keeps",
          ("py-ft-hooks", "F-002-reattach"): "the defect is the hang: the teardown close() waits for a token a frozen "
                                             "daemon keeps"}


def unquote(s: str) -> str:
    """A compiler quotes a name by version and locale: GCC 13 writes "x", GCC 15 \u2018x\u2019 in a UTF-8 locale and 'x'
    in C. build_kills compares the message with every quote mark removed."""
    return s.translate(str.maketrans("", "", "'\"\u2018\u2019"))


def named_tests(name: str, edits: tuple, why: str) -> str:
    """The killer of a row without a KILLS entry: only(...)'s tests, else the test names in why=, else the tests that
    carry its finding ID (the name revert_check.py finds them by)."""
    for _, _, new in edits:
        if m := re.search(r'g_test_filter = "([^"]+)"', new):
            return m.group(1).replace(",", "|")
    m = re.match(r"F-(\d{3})", name)
    return "|".join(re.findall(r"\b(?:test_\w+|core_f\d{3}\w*|f\d{3}\w*)\b(?!\.(?:py|c|h)\b)", why)) or (f"f{m.group(1)}" if m else "")


def mut(name: str, suite: str, expect: str, *edits: tuple, why: str = "", threaded: bool = False,
        build_kills: str = "", kills: str = "", accept: str = "") -> None:
    """One row: edits = (file, anchor, replacement), each anchor exactly once in the pristine tree; build_kills: the
    compiler message of a mutant whose failed build is its kill; kills: the regex of the tests that kill it, when
    named_tests() cannot read them; accept: why it may die by another test or a timeout."""
    ROWS.append({"name": name, "suite": suite, "expect": expect, "edits": edits, "why": why,
                 "threaded": threaded or suite in THREADED, "build_kills": build_kills,
                 "kills": kills or KILLS.get(suite, {}).get(name) or SUITE_KILLS.get(suite) or
                          ("" if suite in DURABILITY else named_tests(name, edits, why)),   # _DUR_KILLS names it
                 "accept": accept or ACCEPT.get((suite, name), "")})


def only(*tests: str) -> tuple:
    """A row's edit: the core suite's test_timelog runs these tests alone (stress tests in short mode), so they and no
    other test must kill the row (cp2b-a-7, cp2b-c-2: f039 killed row F-116 first, with its oracle checks deleted)."""
    return ("core/tests/test_main.c", '    g_test_filter = getenv("TL_TEST_FILTER");\n',
            f'    g_test_filter = "{",".join(tests)}";  /* MUTANT: these tests alone */\n'
            '    setenv("TIMELOG_STRESS_TESTS", "1", 1);\n    setenv("TIMELOG_SHORT_STRESS", "1", 1);\n')


A, TL, CMP = "core/src/query/tl_count.h", "core/src/tl_timelog.c", "core/src/maint/tl_compaction.c"
PYT, PYH = "bindings/cpython/src/py_timelog.c", "bindings/cpython/src/py_handle.c"
# Core survivors that the oracle suite kills (every survives: row of the core run through it, 10 Oct at 518b77a): their
# rows live in the oracle suite. bg-never-compacts and M10d also die in fuzz_ops cfg 10, but core/U2's tests kill them
# deterministically, so their rows stay in the core suite. The other core survivors survived the oracle suite too (12 at
# 518b77a): adaptive-no-density changed window sizes, not records (retired in CP6d with the EWMA's last use); S4a and
# S4b sat in the residual builder, deleted as unreachable (F-041); S6 needs an explicit compaction to fail
# with ENOMEM; the oracle trusts tl_validate (validate-noop) and cannot see backpressure waits (bp-wait-*). Each now has a
# core killer (core/U5, core/U10, validators, unit killers); S1 and enomem-wipes-data also have core rows since then.
ORACLE = {"enomem-wipes-data", "M05e", "M06b", "M10b", "M10c", "M12", "M17"}  # + S1, M06c

# ---- R/verify-codex-ci/mut.py (C suite) and pymut.py (the same text against the Python suite) ----------------------
CODEX = {
    "adaptive-candidate-identity": [(CMP, "            if (pst == TL_OK && w > 0) {\n", "            w = 0; /* MUTATION */\n            if (pst == TL_OK && w > 0) {\n")],
    "adaptive-never-commits": [(CMP, "        tl->effective_window_size = candidate_window;\n        tl->window_basis = basis;\n", "        /* MUTATION: window never committed */\n        tl->window_basis = basis;\n")],
    "bg-never-compacts": [(TL, "        if ((work & (TL_WORK_COMPACT_EXPLICIT | TL_WORK_COMPACT_HEURISTIC)) &&\n", "        if (0 && (work & (TL_WORK_COMPACT_EXPLICIT | TL_WORK_COMPACT_HEURISTIC)) && /* MUTATION */\n")],
    "bg-never-flushes": [(TL, "        if (work & TL_WORK_FLUSH) {\n            tl_status_t st = TL_EOF;\n", "        if (0 && (work & TL_WORK_FLUSH)) { /* MUTATION */\n            tl_status_t st = TL_EOF;\n")],
    "iter-drops-every-second": [(TL, "    tl_status_t st = tl_filter_iter_next(&it->filter, out);\n    if (st == TL_EOF) {\n        it->done = true;\n    }\n    return st;\n", "    tl_status_t st = tl_filter_iter_next(&it->filter, out);\n    if (st == TL_OK) { /* MUTATION */\n        tl_record_t skipped;\n        if (tl_filter_iter_next(&it->filter, &skipped) != TL_OK) { it->done = true; }\n    }\n    if (st == TL_EOF) {\n        it->done = true;\n    }\n    return st;\n")],
    "delete-wipes-all": [(TL, "    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, t1, t2, seq);\n", "    (void)t1; (void)t2; tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, TL_TS_MIN, TL_TS_MAX, seq); /* MUTATION */\n"),
                         (TL, "    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, TL_TS_MIN, cutoff, seq);\n", "    (void)cutoff; tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, TL_TS_MIN, TL_TS_MAX, seq); /* MUTATION */\n")],
    "flush-fails": [(TL, "tl_status_t tl_flush(tl_timelog_t* tl) {\n", "tl_status_t tl_flush(tl_timelog_t* tl) {\n    if (tl != NULL) return TL_EINTERNAL; /* MUTATION */\n")],
    "append-fails": [(TL, "tl_status_t tl_append(tl_timelog_t* tl, tl_ts_t ts, tl_handle_t handle) {\n", "tl_status_t tl_append(tl_timelog_t* tl, tl_ts_t ts, tl_handle_t handle) {\n    if (tl != NULL) return TL_EINTERNAL; /* MUTATION */\n")],
    "compact-always-einternal": [(CMP, "tl_status_t tl_compact_one(tl_timelog_t* tl, bool* capped) {\n    TL_ASSERT(tl != NULL);\n", "tl_status_t tl_compact_one(tl_timelog_t* tl, bool* capped) {\n    TL_ASSERT(tl != NULL);\n    if (tl != NULL) return TL_EINTERNAL; /* MUTATION */\n")],
    "no-grid-freeze": [(CMP, "        if (freeze) {\n            tl->window_grid_frozen = true;\n", "        if (freeze) {\n            /* MUTATION: grid never frozen */\n")],
    "pending-never-cleared": [(TL, "        if (was_explicit && !keep) {\n", "        if (0 && was_explicit && !keep) { /* MUTATION */\n")],
    "enomem-wipes-data": [(TL, "        tl_status_t st = tl_compact_one(tl, &capped);\n\n        /* An explicit request stays armed", "        tl_status_t st = tl_compact_one(tl, &capped);\n        if (st == TL_ENOMEM) { (void)tl_delete_range(tl, TL_TS_MIN, TL_TS_MAX); } /* MUTATION */\n\n        /* An explicit request stays armed")],
    "no-open-log": [(TL, "    TL_LOG_INFO(\"timelog opened: time_unit=%d, page_bytes=%zu, memtable_bytes=%zu\",", "    if (0) TL_LOG_INFO(\"timelog opened: time_unit=%d, page_bytes=%zu, memtable_bytes=%zu\",")],
}
# Left out as equivalent on the stack: eoverflow-keeps-pending (= S3; compaction cannot return TL_EOVERFLOW after stack
# patch 03) and no-periodic-wake (the worker re-evaluates its work on every wake). The obs-* entries only instrument.
# The two adaptive-window rows are killed by F-032's test since core/U5 (CP2a). The two bg-never-* rows (re-anchored
# by core/U2) are killed by its background-worker tests; bg-never-flushes also by f003_wait_backpressure_relieved; both
# by f118_background_worker_liveness. no-grid-freeze: f118_adaptive_grid_freeze (unit killer).
# adaptive-never-commits, compact-always-einternal, no-grid-freeze and enomem-wipes-data re-anchored by cp5-fix-a
# (tl_compact_one publishes once, without its attempt loop). CP6d re-anchored the three adaptive rows to the picker's
# result and the estimate's commit block, and retired adaptive-no-density: the EWMA sets no window since.
for n, exp in [("adaptive-candidate-identity", "killed"), ("adaptive-never-commits", "killed"),
               ("bg-never-compacts", "killed"),
               ("bg-never-flushes", "killed"), ("iter-drops-every-second", "killed"),
               ("delete-wipes-all", "killed"), ("flush-fails", "killed"), ("append-fails", "killed"),
               ("compact-always-einternal", "killed"), ("no-grid-freeze", "killed"),
               ("pending-never-cleared", "killed"), ("enomem-wipes-data", "killed"), ("no-open-log", "killed")]:
    mut(n, "oracle" if n in ORACLE else "core", exp, *CODEX[n], why="verify-codex-ci")
mut("enomem-wipes-data", "core", "killed", *CODEX["enomem-wipes-data"],
    why="F-069: a failed compaction wipes the data; killed by f069_compaction_enomem_sweep")
# The Python suite: the adaptive rows and no-grid-freeze die to test_f118_adaptive_window_follows_density_then_freezes,
# bg-never-flushes to test_f118_for_streaming_worker_flushes_on_its_own (test_api_simplification.py). enomem-wipes-data
# has no Python row since CP9a (F-118): the core and oracle suites inject the fault and kill it, so a third suite adds
# nothing. It is not equivalent here: RLIMIT_AS in a child reaches it, 20 of 20 runs.
for n, exp in [("adaptive-candidate-identity", "killed"), ("adaptive-never-commits", "killed"),
               ("bg-never-compacts", "killed"),
               ("bg-never-flushes", "killed"), ("iter-drops-every-second", "killed"),
               ("delete-wipes-all", "killed"), ("no-grid-freeze", "killed")]:
    mut(n, "py", exp, *CODEX[n], why="verify-codex-ci pymut", threaded=n == "bg-never-compacts")
# F-032 (core/U5, CP2a): the one-quantum floor of the quantum snap. CP6d moved both rows to the integer snap and the
# picker's one-tick floor, and retired F-032-flush: the flush's density feed sets no window since.
mut("F-032-snap", "core", "killed", ("core/src/maint/tl_adaptive.c", "    return (snapped > 0) ? snapped : q;",
                                     "    return (snapped > 0) ? snapped : w;"),
    why="a window below half a quantum stays below one quantum (f032_snap_small_candidate_is_one_quantum)")
mut("F-032-snap-q0", "core", "killed", ("core/src/maint/tl_adaptive.c", "(wd < 1.0) ? 1 :", "(wd < 1.0) ? 0 :"),
    only("f032_a_fill_time_under_one_tick_gives_one_tick"),
    why="a median fill time above 0 but under one tick gives no window, read as no estimate: 60,000 records at each of "
        "3 ticks keep the open-time hour, not one tick (f032_a_fill_time_under_one_tick_gives_one_tick)")
# F-235 (cp6d-fix-a, coordinator default B): a zero median fill time is no estimate.
mut("zero-fill", "core", "killed",
    ("core/src/maint/tl_adaptive.c", "        if (d[(s - 1) / 2] > 0) {", "        if (1) {   /* MUTANT: a zero median gives one tick */"),
    only("f235_one_timestamp_loads_keep_the_open_window", "f235_every_timestamp_equal_keeps_the_open_window"),
    why="a zero median fill time gives a one-tick window: loads at one timestamp then give one L1 segment per later "
        "record, 1,003 and 10,003 (f235_one_timestamp_loads_keep_the_open_window), and 100 equal timestamps take one "
        "tick, not the open window (f235_every_timestamp_equal_keeps_the_open_window)")
# core/U3 (CP2a): validate_config; killed by the f113 / f114 / f153 tests in test_api_semantics.c.
mut("F-113", "core", "killed", (TL, "    if ((a->malloc_fn != NULL || a->calloc_fn != NULL ||\n         a->realloc_fn != NULL || a->free_fn != NULL) &&\n        (a->malloc_fn == NULL || a->realloc_fn == NULL || a->free_fn == NULL)) {",
                                "    if (a->malloc_fn != NULL && a->realloc_fn == NULL) {   /* MUTANT: v1.4.0's rule */"),
    why="a partial custom allocator is accepted, and libc serves every allocation")
mut("F-114", "core", "killed", (TL, "    if (!(cfg->delete_debt_threshold >= 0.0 && cfg->delete_debt_threshold <= 1.0)) {",
                                "    if (cfg->delete_debt_threshold < 0.0 || cfg->delete_debt_threshold > 1.0) {   /* MUTANT */"),
    why="a NaN delete_debt_threshold passes and switches the delete-debt trigger off")
mut("F-153-memtable", "core", "killed",
    (TL, "        (cfg->memtable_max_bytes > 0 && cfg->memtable_max_bytes < min_bytes) ||", "        /* MUTANT */"),
    why="a 1-byte memtable is accepted: one seal per append")
mut("F-153-ooo", "core", "killed",
    (TL, "        (cfg->ooo_budget_bytes > 0 && cfg->ooo_budget_bytes < min_bytes) ||", "        /* MUTANT */"),
    why="a 1-byte OOO budget is accepted: one seal per out-of-order append")
mut("F-153-sealed", "core", "killed",
    (TL, "        cfg->sealed_max_runs > TL_MAX_SEALED_RUNS) {", "        0) {   /* MUTANT */"),
    why="sealed_max_runs is unbounded: 2^33 runs reserve 64 GiB at open")

# ---- R/verify-algo/mut.py (S*: tests named for a contract; M*: planted for the fuzz harness), C suite --------------
# Left out: S3 (= eoverflow-keeps-pending), S7 and M19 (withdrawn by their author as equivalent; stack patch 03 also
# moved their anchor), M19b (= S7b), M21 (= S4a), M05 / M05b / M05c (equivalent on the stack per the docs_tests plan).
_S1 = (A, "    const tl_ooorunset_t* runset = tl_memview_ooo_runs(mv);\n    if (runset != NULL) {", "    const tl_ooorunset_t* runset = tl_memview_ooo_runs(mv);\n    if (runset != NULL && 0) {")
mut("S1", "oracle", "killed", _S1, why="count ignores the active out-of-order runs")
mut("S1", "core", "killed", _S1, why="F-068: count ignores the active out-of-order runs; killed by f068_count_ooo_runs_with_tombstones")
mut("S2", "core", "killed", (A, "    size_t run_count = tl_memrun_ooo_run_count(mr);\n    for (size_t i = 0; i < run_count; i++) {\n        const tl_ooorun_t* run = tl_memrun_ooo_run_at(mr, i);\n        total += tl__visible_sorted_wm(", "    size_t run_count = 0;\n    for (size_t i = 0; i < run_count; i++) {\n        const tl_ooorun_t* run = tl_memrun_ooo_run_at(mr, i);\n        total += tl__visible_sorted_wm("),
    why="count ignores out-of-order runs of sealed memruns (re-anchored after stack 01); f021 and f068 tests")
mut("S6", "core", "killed", (TL, "        bool keep = (st == TL_OK && capped) || st == TL_ENOMEM || st == TL_EBUSY;", "        bool keep = (st == TL_OK && capped) || st == TL_EBUSY;"),
    why="an explicit compaction request is dropped on TL_ENOMEM (re-anchored by core/U2); f069_compaction_enomem_sweep")
# Re-anchored by F-045 (CP5): selection finds each input record's L1 segment by window containment.
_FIND_WINDOW = ("core/src/storage/tl_manifest.c",
                "    return (ts < seg->window_end) ? lo - 1 : m->n_l1;")
mut("S7b", "core", "killed", (*_FIND_WINDOW, "    return (ts >= seg->min_ts && ts <= seg->max_ts) ? lo - 1 : m->n_l1;   /* MUTANT */"),
    why="an input record's L1 segment found by its records' range, not its window (guide pitfall 6); "
        "f118_compact_l1_selection_by_window")
_S8 = (CMP, "        if (tl->manifest == ctx->base_manifest) {\n            break;\n        }",
       "        if (tl->manifest == ctx->base_manifest || 1) {\n            break;\n        }")
mut("S8", "core", "killed", _S8,
    why="compaction publishes on a stale manifest, dropping the newer L0 segment a flush added (re-anchored by F-044's "
        "rebase, then by cp5-fix-a's publish loop); f044_publish_rebases_over_a_flush")
# M* rows were planted for the fuzz harness; the review never ran them against the C suite (M10a and M10d re-anchored
# by cp5-fix-a: tl_compact_one publishes once). Those marked
# survives:F-118 survive it on the integration branch (new members of the F-118 class, found 2026-10-09); those in
# ORACLE are killed by the oracle suite.
ALGO_M = [
    ("M01", "core/src/internal/tl_search.h", "            base += (size_t)(data[base + half].ts < target) * (length - half);", "            base += (size_t)(data[base + half].ts <= target) * (length - half);", "branchless lower_bound acts as upper_bound", "killed"),
    ("M02", "core/src/storage/tl_page.c", "        if (cat->pages[mid].max_ts < ts) {\n            lo = mid + 1;", "        if (cat->pages[mid].max_ts <= ts) {\n            lo = mid + 1;", "page-fence search skips a page whose max_ts == t1", "killed"),
    ("M03", "core/src/internal/tl_search.h", "        if (data[mid].ts < target) {\n            lo = mid + 1;", "        if (data[mid].ts <= target) {\n            lo = mid + 1;", "branchy lower_bound (arrays > 2^18) off by one", "killed"),
    ("M04a", "core/src/query/tl_plan.c", "        src->watermark = tl_segment_applied_seq(seg);\n\n        tl_segment_iter_init(&src->iter.segment, seg, t1, t2, t2_unbounded);", "        src->watermark = (seg->level == TL_SEG_L1) ? (tl_seq_t)UINT64_MAX : tl_segment_applied_seq(seg);\n\n        tl_segment_iter_init(&src->iter.segment, seg, t1, t2, t2_unbounded);", "iteration treats L1 as immune to tombstones (re-anchored by F-089: the L1 source)", "killed"),
    ("M04b", "core/src/query/tl_iter_build.c", "                                 (uint32_t)(1 + i),\n                                 run->applied_seq);", "                                 (uint32_t)(1 + i),\n                                 (run_seqs == NULL && run_watermark != 0) ? run_watermark : run->applied_seq);", "iteration uses the memrun watermark for its OOO runs", "killed"),
    ("M04c", "core/src/query/tl_point.c", "        if (run == NULL || run->len == 0) {\n            continue;\n        }\n        st = collect_from_sorted(result, run->records, NULL, run->len, ts,\n                                 run->applied_seq, tomb_seq);", "        if (run == NULL || run->len == 0) {\n            continue;\n        }\n        st = collect_from_sorted(result, run->records, NULL, run->len, ts,\n                                 tl_memrun_applied_seq(mr), tomb_seq);", "point lookup uses the memrun watermark for its OOO runs", "killed"),
    ("M05e", "core/src/delta/tl_memrun.c", "    mr->applied_seq = applied_seq;", "    mr->applied_seq = applied_seq + 1;", "sealed memrun stamped applied_seq + 1", "killed"),
    ("M05x", "core/src/delta/tl_memtable.c", "    if (n_drop > 0) {\n        tl_intervals_cursor_t cur;", "    if (n_drop > 0 && required) {   /* MUTANT */\n        tl_intervals_cursor_t cur;", "opportunistic OOO head flush ignores covering tombstones (the gate removed without a sink; re-anchored by F-046)", "killed"),
    ("M06", "core/src/query/tl_merge_iter.c", "        const tl_heap_entry_t* min = tl_heap_peek(&it->heap);\n        if (min->ts >= target) {\n            break;\n        }", "        const tl_heap_entry_t* min = tl_heap_peek(&it->heap);\n        if (min->ts > target) {\n            break;\n        }", "k-way merge seek pops entries equal to the target", "killed"),
    ("M06b", "core/src/query/tl_submerge.c", "        const tl_heap_entry_t* entry = tl_heap_peek(&sm->heap);\n        if (entry->ts >= target) {\n            break;\n        }", "        const tl_heap_entry_t* entry = tl_heap_peek(&sm->heap);\n        if (entry->ts > target) {\n            break;\n        }", "delta merge seek pops entries equal to the target", "killed"),
    ("M07", "core/src/storage/tl_page.c", "    page->max_ts = records[count - 1].ts;", "    page->max_ts = records[count > 1 ? count - 2 : 0].ts;", "page max_ts fence from the second-to-last row", "killed"),
    ("M08a", "core/src/query/tl_segment_range.h", "    size_t last = t2_unbounded ? tl_page_catalog_count(cat)\n                               : tl_page_catalog_find_start_ge(cat, t2);", "    size_t last = t2_unbounded ? tl_page_catalog_count(cat)\n                               : tl_page_catalog_find_first_ge(cat, t2);", "range end page located with the max_ts fence", "killed"),
    ("M08b", CMP, "            tl_grid_window(&ctx->grid, min_entry.ts,\n                           &current_window_start, &current_window_end, &current_end_unbounded);\n        }", "            tl_grid_window(&ctx->grid, min_entry.ts,\n                           &current_window_start, &current_window_end, &current_end_unbounded);\n            continue; /* MUTANT */\n        }", "compaction drops the first record of each window", "killed"),  # re-anchored by CP6d: the grid
    ("M08c", "core/src/storage/tl_manifest.c", "        if (m->l1[mid]->max_ts < t1) {", "        if (m->l1[mid]->max_ts <= t1) {", "L1 search skips a segment whose max_ts == t1", "killed"),
    ("M09a", "core/src/delta/tl_memtable.c", "    /* Bump the visible epoch so memview caches recognise the queue shrank. */\n    mt->epoch++;", "    /* MUTANT: epoch not bumped */", "memrun pop does not invalidate the cached memview: a capture a flush overtook is cached and counts the memrun twice (f161_capture_overtaken_by_a_pop_or_delete_is_not_cached: 87,420 records for 43,729; first in run order: delta_memtable_pop_updates_epoch)", "killed"),
    ("M09b", "core/src/delta/tl_memtable.c", "    if (st == TL_OK && t1 < t2) {\n        mt->epoch++;", "    if (st == TL_OK && t1 < t2) {", "tombstone insert does not invalidate the cached memview: a capture a delete overtook is cached and the deleted records come back (f161_capture_overtaken_by_a_pop_or_delete_is_not_cached: 43,729 records for 43,629)", "killed"),
    ("M10a", CMP, "                ctx.on_drop_handle(ctx.on_drop_ctx,\n                                   ctx.dropped_records[i].ts,\n                                   ctx.dropped_records[i].handle);\n            }", "                ctx.on_drop_handle(ctx.on_drop_ctx,\n                                   ctx.dropped_records[i].ts,\n                                   ctx.dropped_records[i].handle);\n                ctx.on_drop_handle(ctx.on_drop_ctx,\n                                   ctx.dropped_records[i].ts,\n                                   ctx.dropped_records[i].handle);\n            }", "drop callback fired twice per compaction drop", "killed"),
    ("M10b", TL, "    if (st == TL_OK) {\n        tl__emit_drop_callbacks(tl, dropped, dropped_len);\n    } else if (dropped != NULL) {", "    if (st == TL_OK) {\n        if (dropped != NULL) tl__free(&tl->alloc, dropped);\n    } else if (dropped != NULL) {", "drop callback never fired by a flush", "killed"),
    ("M10c", TL, "    if (need_signal) {\n        tl__maint_request_flush(tl);\n    }\n    tl__emit_drop_callbacks(tl, dropped, dropped_len);", "    if (need_signal) {\n        tl__maint_request_flush(tl);\n    }\n    if (dropped != NULL) tl__free(&tl->alloc, dropped);", "drop callback never fired by a sealing write", "killed"),
    ("M10d", CMP, "    st = tl_compact_publish(&ctx);\n    if (st == TL_OK) {", "    if (ctx.on_drop_handle != NULL) { /* MUTANT */\n        for (size_t i = 0; i < ctx.dropped_len; i++) {\n            ctx.on_drop_handle(ctx.on_drop_ctx, ctx.dropped_records[i].ts, ctx.dropped_records[i].handle);\n        }\n        ctx.dropped_len = 0;\n    }\n    st = tl_compact_publish(&ctx);\n    if (st == TL_OK) {", "drop callbacks fired before the compaction publish", "killed"),
    ("M11", "core/src/internal/tl_heap.c", "    return a->tie_break_key < b->tie_break_key;", "    return a->tie_break_key > b->tie_break_key;", "equal timestamps merged in reverse source order", "killed"),
    ("M12", TL, "        tl_scan_decision_t decision = fn(ctx, &rec);", "        tl_record_t bad = rec; bad.handle ^= 1;\n        tl_scan_decision_t decision = fn(ctx, &bad);", "tl_scan_range passes a corrupted handle", "killed"),
    ("M15a", A, "    tl_seq_t watermark = tl_segment_applied_seq(seg);\n    TL_TEST_TOMB_VISITS(over.len);\n    for (size_t i = 0; i < over.len; i++) {\n        const tl_interval_t* f = &over.data[i];\n        if (f->max_seq <= watermark) {", "    tl_seq_t watermark = (seg->level == TL_SEG_L1) ? (tl_seq_t)UINT64_MAX : tl_segment_applied_seq(seg);\n    TL_TEST_TOMB_VISITS(over.len);\n    for (size_t i = 0; i < over.len; i++) {\n        const tl_interval_t* f = &over.data[i];\n        if (f->max_seq <= watermark) {", "count never deducts tombstones from L1 (re-anchored by F-102: the segment's slice of the deletes)", "killed"),
    ("M17", TL, "    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, TL_TS_MIN, cutoff, seq);", "    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, TL_TS_MIN, (cutoff < TL_TS_MAX) ? cutoff + 1 : cutoff, seq);", "delete_before(cutoff) also deletes ts == cutoff", "killed"),
    ("M18", "core/src/internal/tl_intervals.c", "    const tl_interval_t* cand = &data[lo - 1];\n    if (cand->end_unbounded || ts < cand->end) {\n        return cand->max_seq;\n    }", "    const tl_interval_t* cand = &data[lo - 1];\n    if (cand->end_unbounded || ts <= cand->end) {\n        return cand->max_seq;\n    }", "point tombstone probe treats the end as covered", "killed"),
]
for n, f, old, new, why, exp in ALGO_M:
    mut(n, "oracle" if n in ORACLE else "core", exp, (f, old, new), why=why)
mut("M06c", "oracle", "killed", ("core/src/query/tl_merge_iter.c", "        tl_heap_clear(&it->heap);\n        return st;\n    }\n\n    if (tl_heap_is_empty(&it->heap)) {\n        it->done = true;\n    }\n\n    return TL_OK;\n}", "        tl_heap_clear(&it->heap);\n        return st;\n    }\n\n    {   /* MUTANT */\n        const tl_heap_entry_t* nx = tl_heap_peek(&it->heap);\n        if (nx != NULL && nx->ts == out->ts && nx->handle == out->handle && nx->iter != (void*)src) {\n            tl_iter_source_t* s2 = (tl_iter_source_t*)nx->iter;\n            uint32_t tie2 = nx->tie_break_key;\n            tl_record_t r2; tl_seq_t w2 = 0;\n            if (source_next(s2, &r2, &w2) == TL_OK) {\n                tl_heap_entry_t e2 = { .ts = r2.ts, .tie_break_key = tie2, .handle = r2.handle, .watermark = w2, .iter = s2 };\n                tl_heap_replace_top(&it->heap, &e2);\n            } else {\n                tl_heap_entry_t discard; (void)tl_heap_pop(&it->heap, &discard);\n            }\n        }\n    }\n\n    if (tl_heap_is_empty(&it->heap)) {\n        it->done = true;\n    }\n\n    return TL_OK;\n}"),
    why="k-way merge drops identical (ts, handle) pairs from two sources")
mut("M15b", "core", "killed", (A, "tl_memrun_run_len(mr),\n                                           tl_memrun_applied_seq(mr),", "tl_memrun_run_len(mr),\n                                           (tl_seq_t)UINT64_MAX,"),
    (A, "tl_ooorun_len(run),\n                                       tl_ooorun_applied_seq(run),", "tl_ooorun_len(run),\n                                       (tl_seq_t)UINT64_MAX,"),
    why="count deducts no tombstone from sealed memruns (re-anchored after stack 01)")

# ---- One row per stack fix: re-introduce the defect it fixed (fix/review-2026-10, patches 01-13A) ----------------
# Left out: F-025 (the offset loop of patch 03; with patch 03's window kernel the id never reaches INT64_MAX, so the old
# loop is equivalent), patch 06 and 12 and fb42b70 (no behaviour), F-168 (TSan annotation: guarded by the ft-tsan leg,
# whose stock interpreter does not instrument PyMutex; revert_check lists it as deferred).
mut("F-021", "core", "killed", (A, "tl_ooorun_len(run),\n                                       tl_ooorun_applied_seq(run),", "tl_ooorun_len(run),\n                                       tl_memrun_applied_seq(mr),"),
    why="stack 01: count uses the memrun watermark for its OOO runs")
# Re-anchored by F-048 (CP5): its splice replaced stack 02's 2 * len + 1 reserve.
IV = "core/src/internal/tl_intervals.c"
mut("F-022", "core", "killed", (IV, "    if (st == TL_OK) {\n        st = (rc != NULL) ? intervals_reserve_shared(",   # re-anchored by cp6a-fix-a
                                "    if (st == TL_OK) {\n        memcpy(&iv->data[lo], pieces.data, TL_MIN(n, k) * sizeof(tl_interval_t));   /* MUTANT */\n"
                                "        st = (rc != NULL) ? intervals_reserve_shared("),
    why="the splice writes its pieces before the reserve, so a failed growth leaves a half-applied delete "
        "(f022_splice_enomem_changes_nothing)")
mut("F-023", "core", "killed", ("core/src/storage/tl_window.c", "    *out_id = (r >= origin) ? q : q - 1;\n    return TL_OK;", "    int64_t diff_;\n    if (tl_sub_overflow_i64(ts, window_origin, &diff_)) {\n        return TL_EOVERFLOW;   /* MUTANT */\n    }\n    *out_id = (r >= origin) ? q : q - 1;\n    return TL_OK;"),
    why="stack 03: window id refuses ts - origin overflow; killed by stack 03's tests")
mut("F-024", "core", "killed", ("core/src/storage/tl_window.c", "    int64_t start = (ps == TL__WPOS_VAL) ? s : TL_TS_MIN;", "    if (ps == TL__WPOS_BELOW) {   /* MUTANT */\n        *out_start = TL_TS_MIN;\n        *out_end = TL_TS_MIN;\n        *end_unbounded = false;\n        return;\n    }\n    int64_t start = s;"),
    only("f024_compact_record_in_lowest_window"),
    why="stack 03: the window holding TL_TS_MIN is empty: every compaction of a record there fails, TL_EINVAL "
        "(f024_compact_record_in_lowest_window, with an explicit hour since cp6d-c-2)")
# F-027 retired by cp8-fix-a (D5, cp8-c-12): its mutant, a find_window without the unbounded term, is now the code. No
# stored record reaches TL_TS_MAX, so an unbounded window's end, TL_TS_MAX, holds every stored ts.
mut("F-110", "core", "killed",  # re-anchored by CP6d: the span saturates in tl_grid_span, no selection error is left
    ("core/src/storage/tl_window.c", "            (uint64_t)d >= UINT64_MAX - n) {\n            return UINT64_MAX;",
     "            (uint64_t)d >= UINT64_MAX - n) {\n            return 0;   /* MUTANT */"),
    why="stack 03: a window span past 2^64 windows no longer saturates (F-110's own test sees no failure: the cap "
        "then lets more inputs in); killed by the grid unit test's saturation case (f104_the_grid_maps_and_splits)")
mut("F-089-covers", "core", "killed", (A, "(eff_lo <= src_start) && (eff_hi > src_end);", "(eff_lo <= src_start) && (eff_hi >= src_end);"),
    why="stack 04: covered-segment fast path takes a range ending at max_ts")
mut("F-089-l1stop", "core", "killed", ("core/src/query/tl_snapshot.c", "        if (hi < n && m->l1[hi]->min_ts < t2) {",
                                         "        if (0 && hi < n && m->l1[hi]->min_ts < t2) {   /* MUTANT */"),
    why="stack 04: a bounded L1 count leaves out the segment that straddles t2 (re-expressed by F-089 in the count's "
        "index range)")
# Re-expressed by bind/U11 (F-171 b, c): the gate sorts each chunk newest stamp first and its pin cursor only steps back.
mut("F-171-restart", "py", "killed",
    (PYH, "            if (sorted < k) {", "            if (0 && sorted < k) {   /* MUTANT: the chunk is not sorted */"),
    why="F-171 (a, c): claimed stamps rise (racing pushers, a closing reader's nodes gated again); unsorted, a node is "
        "checked against pins older than it (cp1-v-2); killed by f171_cursor_restarts_on_rising_stamps")
mut("F-171-walk", "py", "killed",
    (PYH, "                while (p != NULL && p->stamp > slots[i].stamp) {",
     "                p = ctx->pin_tail;   /* MUTANT: each node searches from the youngest pin again */\n"
     "                while (p != NULL && p->stamp > slots[i].stamp) {"),
    why="F-171 (a): the old O(nodes x pins) walk; killed by the gate-cost ratio test")
PYTL = "bindings/cpython/include/timelogpy/py_timelog.h"
mut("F-001", "py-ft-hooks", "killed",
    (PYTL, "        Py_BEGIN_ALLOW_THREADS \\\n        PyThread_acquire_lock((lock), 1); \\\n",
     "        PyThread_acquire_lock((lock), 1); /* MUTANT: waits attached */ \\\n"),
    (PYTL, "        PyThread_release_lock((lock)); \\\n        Py_END_ALLOW_THREADS \\\n", "        PyThread_release_lock((lock)); \\\n"),
    why="stack 05/13A: free-threaded waits for core_lock and the op token are attached (TL_PY_WAIT_FREE, re-anchored "
        "by bind/U8); killed by the wait-seam test and the F-002 writer test", threaded=True)
mut("F-001-traverse", "py-ft-hooks", "killed",
    (PYT, "#ifndef Py_GIL_DISABLED\n/*\n * Non-blocking variant for tp_traverse", "#if 1   /* MUTANT */\n/*\n * Non-blocking variant for tp_traverse"),
    (PYT, "#ifdef Py_GIL_DISABLED\n    /* No core_lock here (F-001)", "#if 0   /* MUTANT: try-lock traverse */\n    /* No core_lock here (F-001)"),
    why="stack 13A: free-threaded tp_traverse try-locks core_lock and skips the payloads while a detached waiter holds "
        "it (the wait-seam test since bind/U8)", threaded=True)
mut("F-001-guard", "ci", "killed", (PYT, "        return -1;\n    }\n    TL_PY_LOCK(self);\n    if (self->closed || self->tl == NULL) {", "        return -1;\n    }\n    PyThread_acquire_lock(self->core_lock, 1);   /* MUTANT */\n    if (self->closed || self->tl == NULL) {"),
    why="a core_lock acquisition that bypasses TL_PY_LOCK (an attached wait) passes the Layer A gate")
_RAISE_POLICY = "            atomic_load_explicit(&self->busy_policy, memory_order_relaxed) == TL_PY_BUSY_RAISE) {"
mut("F-091", "py", "killed",
    (PYT, "        if (st == TL_EBUSY && deferred_busy != NULL && !PyErr_Occurred() &&\n" + _RAISE_POLICY,
     "        if (0 && st == TL_EBUSY && deferred_busy != NULL && !PyErr_Occurred() &&   /* MUTANT */\n" + _RAISE_POLICY),
    why="stack 07: extend() raises EBUSY mid-stream and drops the rest")
_NOTE = "(void)tl_py_live_note_n(hctx, &{}, 1, tl_py_pin_epoch_now(hctx), 1);"   # one payload per hold, as 1.4.0
mut("F-092", "py-ft", "killed",
    (PYT, "        tl_status_t st = tl_py_live_note_n(hctx, objs, n, tl_py_pin_epoch_now(hctx), grow);", "        tl_status_t st = TL_OK; (void)grow;   /* MUTANT: registered after the engine call */"),
    (PYT, "    st = tl_append(self->tl, ts, h);\n    st = tl_py_unlock_after_write(self, st);\n", "    st = tl_append(self->tl, ts, h);\n    st = tl_py_unlock_after_write(self, st);\n    if (st == TL_OK || st == TL_EBUSY) {\n        " + _NOTE.format("obj") + "\n    }\n"),
    (PYT, "        /* The payloads were registered before the engine call\n         * (tl_py_prenote_and_lock); nothing to note here. */", "        for (size_t i = 0; i < n; i++) {\n            " + _NOTE.format("objs[i]") + "\n        }"),
    (PYT, "        st = tl_append_batch(self->tl, records, (size_t)bn, flags);\n        *stored = 1;\n        st = tl_py_unlock_after_write(self, st);\n\n        if (st == TL_OK || st == TL_EBUSY) {\n", "        st = tl_append_batch(self->tl, records, (size_t)bn, flags);\n        *stored = 1;\n        st = tl_py_unlock_after_write(self, st);\n\n        if (st == TL_OK || st == TL_EBUSY) {\n            for (Py_ssize_t i = 0; i < bn; i++) {\n                " + _NOTE.format("items[i]") + "\n            }\n"),
    why="stack 08: payloads registered after core_lock is released (re-anchored by bind/U8: the registration moved "
        "into the insert's hold, the unlock into tl_py_unlock_after_write)",
    accept="the mutant makes test_durability.py's slice outrun the suite's limit, and the slice sorts before the killer "
           "in test_free_threading.py, so the run ends in a timeout; durability-ft's F-092 row kills the same edits "
           "(VF-DUR-R-5)")
mut("F-152", "py", "killed",
    (PYH, "                slots[i].ins = tl_py_live_first_epoch_locked(ctx, slots[i].node->obj);",
     "                slots[i].ins = 0;   /* MUTANT */ (void)tl_py_live_first_epoch_locked;"),
    (PYH, "                while (p != NULL && p->stamp > slots[i].stamp) {\n                    p = p->prev;\n                    steps++;\n"
          "                }",
     "                /* MUTANT: any live pin blocks every release */"),   # re-anchored after F-212's step count
    why="stack 09: a payload is released only when no pin is live")
# The safety half of the F-152 gate (cp1-c-2): an unsafe gate releases a payload that an open reader can still yield.
# Killer: test_f152_gate_never_releases_what_an_open_reader_can_yield (no threads: one subprocess).
for _s in ("py", "py-ft"):
    mut("F-152-never-blocks", _s, "killed", (PYH, "                if (p != NULL && p->stamp > slots[i].ins) {",
                                              "                if (0 && p != NULL && p->stamp > slots[i].ins) {   /* MUTANT */"),
        why="the gate never blocks: every retired payload is released at once")
    mut("F-152-handoff", _s, "killed", (PYH, "    tl_py_retired_push(ctx, pin->blocked, pin->blocked_tail);",
                                         "    if (pin->blocked != NULL) {   /* MUTANT: straight to the ready list, past the older readers */\n"
                                         "        pin->blocked_tail->next = atomic_load_explicit(&ctx->ready_head, memory_order_relaxed);\n"
                                         "        if (ctx->ready_tail == NULL) { ctx->ready_tail = pin->blocked_tail; }\n"
                                         "        atomic_store_explicit(&ctx->ready_head, pin->blocked, memory_order_relaxed);\n"
                                         "    }"),
        why="a closing reader's blocked payloads go straight to the ready list, past the next older reader")
mut("F-094", "py", "killed", (PYH, "    atomic_store_explicit(&ctx->pending, todo, memory_order_relaxed);",
                              "    if (todo != NULL) {   /* MUTANT: the claimed rest goes back on the stack: a walk of the whole backlog */\n"
                              "        tl_py_drop_node_t* t_ = todo;\n        while (t_->next != NULL) { t_ = t_->next; }\n"
                              "        tl_py_retired_push(ctx, todo, t_);\n    }\n"
                              "    atomic_store_explicit(&ctx->pending, NULL, memory_order_relaxed);"),
    why="stack 09: a limited drain walks the whole retired backlog on every write (re-expressed by bind/U11: the backlog "
        "is the claimed, not yet gated rest)")
mut("F-006", "py", "killed", (PYT, "    if (defer_engine_close) {\n        handle_ctx = NULL;      /* not ours to release below */\n    } else {\n        atomic_store_explicit(&self->handle_ctx, NULL, memory_order_release);\n    }", "    atomic_store_explicit(&self->handle_ctx, NULL, memory_order_release);   /* MUTANT */"),
    why="stack 10: a finalizer close with live readers drops handle_ctx")
mut("F-093", "py-dbg", "killed", (PYT, "    if (!PyObject_GC_IsTracked((PyObject*)self)) {\n        PyObject_GC_Track((PyObject*)self);\n    }\n    if (PyObject_CallFinalizerFromDealloc((PyObject*)self) < 0) {\n        return;\n    }\n    PyObject_GC_UnTrack((PyObject*)self);", "    PyObject_GC_UnTrack((PyObject*)self);   /* MUTANT */\n    if (PyObject_CallFinalizerFromDealloc((PyObject*)self) < 0) {\n        return;\n    }"),
    why="stack 11: dealloc untracks before the finalizer")
mut("F-030", "core", "killed", (TL, "    if (tl->owner_pid != tl_process_id()) {\n        return;\n    }\n", "    /* MUTANT: no fork-child check in tl_close */\n"),
    why="tl_close in a fork child stops, destroys and frees the parent's state")
# F-026 (core/U5, CP2a): the defect is undefined behaviour and changes no value, so its row runs in core-san.
mut("F-026", "core-san", "killed", ("core/src/maint/tl_adaptive.c", "    if (w % q >= q / 2 + q % 2 && snapped <= TL_TS_MAX - q) {",
                                    "    if (w % q >= (q + 1) / 2 && snapped <= TL_TS_MAX - q) {"),
    why="half-up threshold overflows at window_quantum = INT64_MAX")
# F-169's mutant only adds a build warning; since F-080 the binding builds with -Werror, so the failed build is its
# kill (build_kills).
mut("F-169", "py", "killed", ("bindings/cpython/include/timelogpy/py_compat.h", "#if PY_VERSION_HEX >= 0x030D0000\n#define TL_PY_OBJ_LOCK(obj)", "#if defined(__SANITIZE_THREAD__)   /* MUTANT: d074506's second TSan block */\n#include <sanitizer/tsan_interface.h>\n#define TL_PY_TSAN_ACQUIRE(m) __tsan_acquire(m)\n#define TL_PY_TSAN_RELEASE(m) __tsan_release(m)\n#else\n#define TL_PY_TSAN_ACQUIRE(m) ((void)0)\n#define TL_PY_TSAN_RELEASE(m) ((void)0)\n#endif\n#if PY_VERSION_HEX >= 0x030D0000\n#define TL_PY_OBJ_LOCK(obj)"),
    build_kills='"TL_PY_TSAN_ACQUIRE" redefined',
    why="the F-168 TSan macros defined a second time: 'macro redefined' in every binding build")

# ---- CI gate scripts (suite ci) -------------------------------------------------------------------------------------
LA = "demo/ci/check_layer_a_static.py"
mut("F-145-rules", "ci", "killed", (LA, '"process-global Python object",\n        re.compile(GLOBAL',
                                    '"process-global Python object",\n        re.compile(r"(?!)" + GLOBAL'),
    why="the Layer A gate passes a new process-global static PyObject*")
mut("F-145-lines", "ci", "killed", (LA, 'lambda m: re.sub(r"[^\\n]", " ", m.group())', 'lambda m: ""'),
    why="comment stripping deletes newlines, so line numbers are too small")
mut("F-145-tracked", "ci", "killed", (LA, '"ls-files", "-z"]', '"ls-files", "-z", "--cached", "--others"]'),
    why="the Layer A gate scans untracked and ignored files")
mut("F-145-gate", "ci", "killed", ("bindings/cpython/src/module.c", "static struct PyModuleDef timelog_module = {",
                                   "static PyObject* g_cache = NULL;\nstatic struct PyModuleDef timelog_module = {"),
    why="a new process-global PyObject* cache in the binding: v1.4.0's gate passes it")
mut("F-100", "ci", "killed", ("bindings/cpython/include/timelogpy/py_timelog.h",
                              " *     - pin_lock on the handle context's open readers (the interval gate)\n", ""),
    why="the binding's list of its synchronization layers leaves out pin_lock again, as v1.4.0's LLD did")
RC = "demo/ci/run_compat_baseline.py"
mut("F-058-status", "ci", "killed", (RC, '    if summary["exit_code"] != 0:\n        return "fail"\n', ""),
    why="a compat leg is classified without its process's exit status")
_EXIT = '    summary["exit_code"] = exit_code\n'
mut("F-058-overwrite", "ci", "killed", (RC, _EXIT + "    return summary\n", "    return summary\n"),
    (RC, "    summary = dict(SUMMARY_SCHEMA)\n\n", "    summary = dict(SUMMARY_SCHEMA)\n" + _EXIT + "\n"),
    why="the child's pytest status overwrites the process exit status (v1.4.0)")
mut("F-058-watchdog", "ci", "killed", (RC, "faulthandler.dump_traceback_later(%d, exit=True, file=os.dup(2))",
                                       "LEG_TIMEOUT = %d  # MUTANT: no watchdog"),
    why="a hung compat leg runs forever")
mut("F-058-stacks", "ci", "killed", (RC, ", exit=True, file=os.dup(2))", ", exit=True)"),
    why="the watchdog's stack dump goes to pytest's capture of fd 2 and is lost")
mut("F-146-stdout", "ci", "killed", (RC, '    print(completed.stdout, end="", flush=True)', "    pass"),
    why="the compat runner drops pytest's output (v1.4.0)")
mut("F-146-stderr", "ci", "killed", (RC, "        stdout=subprocess.PIPE,\n",
                                     "        stdout=subprocess.PIPE,\n        stderr=subprocess.PIPE,\n"),
    why="the compat runner captures and drops the leg's stderr (v1.4.0)")
# The matrix machinery itself (CP0 fix-up); killed by MatrixMachineryTests in demo/tests/test_ci_harnesses.py.
VM = "demo/ci/validate_matrix.py"
mut("F-182-counts", "ci", "killed",
    (VM, "    have = Counter(got)\n", "    have = want if len(got) <= sum(want.values()) else Counter(got)   # MUTANT\n"),
    why="the typing gate compares counts again: a fixed error pays for a new one (cp0-a-2)")
mut("F-183-lab-count", "ci", "killed", (VM, "int(m.group(2)) != want:", "int(m.group(2)) < 0:"),
    why="a lab leg passes with scenarios missing (cp0-a-5: 106 of 112)")
mut("F-183-lab-import", "ci", "killed", ("lab/run_lab.py", "            failed.append(path.stem)\n", "            pass\n"),
    why="a lab domain that fails to import is a warning again")
mut("F-185-finished-any", "ci", "killed",
    (VM, r'and re.search(rf"Thread {prev.group(1)} .*\(tid=\d+, finished\)", body)):', 'and "finished)" in body):'),
    why="ft-tsan drops a live race when any thread of the report has finished")
mut("F-185-frames", "ci", "killed", (VM, r"\(_timelog[\w.-]*\+0x", r"\(_timelog_X[\w.-]*\+0x"),
    why="the _timelog frame pattern stops matching: ft-tsan files every report as the interpreter's own (cp0-b-6)")
mut("F-185-deaths", "ci", "killed",
    (VM, '        died += [ln for ln in text.splitlines() if "ThreadSanitizer" in ln and not TSAN_REPORT_LINE.search(ln)]\n',
     "        died += []\n"),
    why="a TSan FATAL or CHECK failure mid-run passes (exitcode=0, no report file: cp0-a-14)")
# tsan-gates (CP2b): the workflows run on GitHub only; WorkflowTests checks what they run.
SAN = ".github/workflows/sanitizers.yml"
mut("F-059-advisory", "ci", "killed", (SAN, "    name: thread-sanitizer-core (ubuntu-latest)\n    runs-on: ubuntu-latest\n",
                                       "    name: thread-sanitizer-core (ubuntu-latest)\n    runs-on: ubuntu-latest\n"
                                       "    continue-on-error: true\n"),
    why="the core TSan job is advisory again: a race in the C core passes CI (v1.4.0: both TSan jobs advisory)")
# The counter is the only filter of every TSan run (no suppressions file) and CI's gate: the f084 tests.
mut("F-084-mixed", "ci", "killed", (VM, "            ours = any(", '            ours = "(libpython" not in body and any('),
    why="a report with a CPython frame counts as the interpreter's own, as race:memory_item hid pagespan_close against "
        "memory_item (cp0-a-9)")
mut("F-084-deeper", "ci", "killed", (VM, 'next((f for f in s if "(libtsan" not in f), "")', '"".join(s)'),
    why="a _timelog frame anywhere in a stack counts: ft-tsan-full fails on CPython's own race under a timelog call")
mut("F-084-gate", "ci", "killed", (VM, "    return 1 if found else 0\n", "    return 0\n"),
    why="CI's TSan gate prints the counted reports and passes")
mut("F-084-suppressions", "ci", "killed",
    (VM, 'env={"TSAN_OPTIONS": "halt_on_error=1:second_deadlock_stack=1"})',
     'env={"TSAN_OPTIONS": f"halt_on_error=1:second_deadlock_stack=1:suppressions={SRC / \'.tsan-suppressions\'}"})'),
    why="a TSan run takes a name-based suppressions file again (c-tsan)")
mut("F-084-upload", "ci", "killed",
    (SAN, "            ${{ runner.temp }}/tsan-freethreaded.log\n            ${{ runner.temp }}/tsan/\n",
     "            ${{ runner.temp }}/tsan-freethreaded.log\n"),
    why="the free-threaded TSan job keeps its report files to itself (v1.4.0: a 0-byte log was all it uploaded)")
mut("F-083", "ci", "killed", (SAN, "          # The stress tests run at full depth (F-083).",
                              '          TIMELOG_SHORT_STRESS: "1"\n          # The stress tests run at full depth (F-083).'),
    why="the free-threaded TSan job runs the stress tests at their short counts again")
_STRESS_ENV = '            "TIMELOG_STRESS_TESTS=${{ matrix.stress-tests }}" \\\n'  # the compat run step
mut("F-083-compat", "ci", "killed",
    (".github/workflows/compatibility-baseline-pr.yml", _STRESS_ENV, _STRESS_ENV + '            "TIMELOG_SHORT_STRESS=1" \\\n'),
    why="the compat legs run the stress tests at their short counts again (the subinterpreter stress leg did, cp2b-b-1)")
mut("F-186-skip-exit", "ci", "killed", (VM, '    return 3 if skipped else 0\n', "    return 0\n"),
    why="a tier whose legs SKIP exits 0, like a green one (cp0-c-8; the quick tier did until cp11-e-6)")
mut("F-186-mutation-skips", "ci", "killed",
    (VM, '    by = Counter(r["suite"] for r in summary["rows"] if r["result"] == "SKIP")\n', "    by = Counter()\n"),
    why="the mutation leg passes with ratchet rows skipped (cp0-a-10)")
MU = "demo/ci/mutants.py"
mut("F-187-any-kill", "ci", "killed",
    (MU, '"KILLED") if all(kills) else "SURVIVED"\n', '"KILLED") if any(kills) else "SURVIVED"\n'),
    why="one kill in any run counts: a threaded killer decays to 1 in 3 unseen (cp0-c-3)")
mut("F-187-no-retry", "ci", "killed",
    (MU, '                        runs.append(self.attempt(log, "."))  # a surprising kill must reproduce\n',
     "                        pass\n"),
    why="one flaky test anywhere kills a row expected to survive (cp0-c-4)")
RC = "demo/ci/revert_check.py"
mut("F-181-deferral", "ci", "killed", (RC, "        if g not in FULL and not named:\n", "        if False:\n"),
    why="a deferral passes whatever check it names (F-038's grep ran in no leg)")
mut("F-181-threaded", "ci", "killed",
    (RC, ' and (not r["threaded"] or int(k) == int(n) >= 3)\n', "\n"),
    why="a threaded ratchet row killed once covers its finding (PLAN 4: 3 of 3)")
mut("F-181-only", "ci", "killed", (RC, '    if data.get("only") != []:\n', "    if False:\n"),
    why="the summary of an --only run covers findings whose other rows never ran")
mut("F-181-unchecked", "ci", "killed",
    (RC, '    return any(p == s or p.startswith(s + "/") for p in paths for s in PRODUCT)\n', "    return False\n"),
    why="a product commit neither named fix(F-...) nor mapped is skipped silently (11 in e5797e6..fdfe463)")
# The fresh CP0 verifier's gates (cp0-fix-c)
mut("F-181-map-none", "ci", "killed",
    (RC, r'return [w[2:] for w in words] if words and all(re.fullmatch(r"F-\d{3}", w) for w in words) else None',
     r'return [w[2:] for w in words if re.fullmatch(r"F-\d{3}", w)]   # MUTANT'),
    why="a map word that is not F-xxx is dropped: 'F-171,F-152' reads as none, the F-171 fix as NONE (cp0-v-6)")
mut("F-181-subject-none", "ci", "killed",
    (RC, r'return re.findall(r"\d{3}", m.group(1)) if m else None',
     r'return re.findall(r"F-(\d{3})", subject.split(":")[0]) if subject.startswith("fix(F-") else None   # MUTANT'),
    why="a fix(F-28) subject claims no finding and reads as no behaviour change (cp0-v-6)")
mut("F-182-exit-status", "ci", "killed", (VM, "    if rc not in (0, 1):\n", "    if False:   # MUTANT\n"),
    why="the typing gate ignores a tool's exit status: a crashed mypy reads as no error once its baseline is empty "
        "(cp0-v-7)")
mut("F-182-no-files", "ci", "killed",
    (VM, '        if not report["summary"]["filesAnalyzed"]:\n', "        if False:   # MUTANT\n"),
    why="a pyright run that analysed no file reads as no error (cp0-v-7)")
mut("F-183-lab-skipped", "ci", "killed", (VM, 'if m.group(1) != "0" else ""', 'if False else ""'),
    why="a lab leg passes with skipped scenarios: (of 112) counts them (cp0-v-9)")
AB = "benchmarks/ab.py"
mut("F-191-srctree", "ci", "killed", (AB, "        shutil.rmtree(bd, ignore_errors=True)\n", ""),
    why="a source tree reuses the side's kept build dir: a tree with old file times rebuilds nothing (cp0-v-1)")
mut("F-184-duplicate", "ci", "killed",
    (AB, '        if w[0] in acc:\n', "        if False:   # MUTANT\n"),
    why="a second accepted.txt line for one benchmark replaces the first, unseen (cp0-v-4)")
mut("F-184-sign-off", "ci", "killed", (AB, "    if not SIGNED.fullmatch(sign):\n", '    if sign == "pending":   # MUTANT\n'),
    why="any sign-off word but pending signs a line, even TODO (cp0-v-3)")
mut("F-173-ceiling", "ci", "killed",
    ("benchmarks/accepted.txt", "py_append F-173 1.10 owner-2026-10-26", "py_append F-173 1.40 owner-2026-10-26"),
    why="py_append passes at a 1.40 bar, where the owner signed 1.10 against v1.4.0 (D29, CP4-C-8)")

# ---- Correctness E2E driver and checker (suite e2e) -----------------------------------------------------------------
CC, CK = "demo/correctness_ci.py", "demo/correctness_checker.py"
mut("F-138-driver", "e2e", "killed",
    (CC, '    passed = proc.returncode == 0 and summary is not None and summary.get("result") == "pass"\n'
         '    result = "pass" if passed else "fail"\n',
     '    result = "fail" if proc.returncode != 0 else "pass"\n'
     '    if summary is not None and summary.get("result") in {"pass", "fail"}:\n'
     '        result = str(summary["result"])\n'),
    why="the summary's verdict overrides the checker's exit status (v1.4.0)")
mut("F-138-close", "e2e", "killed", (CK, '                if name == "flush" and isinstance(exc, TimelogBusyError):\n',
                                     "                if True:  # MUTANT: shutdown failures swallowed\n"),
    why="flush() and close() failures at shutdown are swallowed (v1.4.0)")
mut("F-138-order", "e2e", "killed",
    (CK, "        finally:\n            self._close_engine()\n\n", "        finally:\n            pass\n\n"),
    (CK, "        self._close_writers()\n        self._finalize_artifacts(",
     "        self._close_engine()  # MUTANT: after the outcome\n        self._close_writers()\n"
     "        self._finalize_artifacts("),
    why="the engine is closed after the outcome is computed, so a close() failure cannot fail the run")
mut("F-139", "e2e", "killed",  # the gate's fail set is the checker's default since cp2b-fix-a (the driver passes none)
    (CK, 'DEFAULT_FAIL_STATUSES = ",".join((ISSUE_STATUS_CONFIRMED, ISSUE_STATUS_CHECKER, ISSUE_STATUS_TRANSIENT))',
     'DEFAULT_FAIL_STATUSES = ",".join((ISSUE_STATUS_CONFIRMED, ISSUE_STATUS_CHECKER))'),
    why="a wrong result that heals on a rerun passes the E2E gate (v1.4.0)")
mut("F-139-depth", "e2e", "killed",
    (CK, "if self.op_index % 100 == 0:\n                    self._boundary_probe()",
     "if self.op_index % 500 == 0:\n                    self._boundary_probe()"),
    (CK, "if self.op_index % 200 == 0:  # by operations", "if now - started >= 600:  # by operations"),
    why="v1.4.0's probe cadence: boundary every 500 operations, side probes after 600 s that no CI leg reaches")

# ---- Methodology benchmark harness, demo/timelog_benchmark.py (suite py: demo/tests/test_benchmark_*.py) ------------
BR, BS, BM = "demo/benchmark_runner.py", "demo/benchmark_scenarios.py", "demo/benchmark_models.py"
mut("F-076-verify", "py", "killed",
    (BR, "        if spec.verify_fn is not None:\n            checks.append(spec.verify_fn(ctx, state))\n", ""),
    why="no check of the log after a run: B4 passes on an engine that drops every second row (v1.4.0)")
mut("F-076-every-run", "py", "killed",
    (BR, "        if spec.complexity_assert_fn is not None:\n",
     "        if spec.complexity_assert_fn is not None and i == measured_runs - 1:   # MUTANT\n"),
    (BR, '        if complexity_eval.gate == "fail":\n',
     '        if complexity_eval.gate == "fail" and i == measured_runs - 1:   # MUTANT\n'),
    why="complexity judged on the last measured run only (v1.4.0)")
mut("F-076-j1", "py", "killed",
    ("demo/timelog_demo.py", '"correct": result_count == expected_count,', '"correct": result_count == result_count,'),
    why="J1 compares its row count with itself: half of every window reads as O(M) (v1.4.0)")
mut("F-076-d4", "py", "killed",
    (BS, ' and result.get("records_out") == result.get("expected_out")', ""),
    why="D4 checks only that no row of the deleted range came back: a delete that wipes the log passes (v1.4.0)")
mut("F-077-boundary", "py", "killed",
    (BS, 'elif code in ("D1", "D2", "D3"):', 'elif code in ("D3",):   # MUTANT'),
    (BS, 'elif code in ("E1", "E2"):', "elif False:   # MUTANT"),
    why="D1, D2, E1 and E2 time their CSV load with the operation, through the demo functions (v1.4.0)")
mut("F-077-tail", "py", "killed", (BM, "    tail = len(rates) >= TAIL_MIN_SAMPLES\n", "    tail = True   # MUTANT\n"),
    why="p95, p99 and a confidence interval from 3 samples (v1.4.0)")
mut("F-077-f4", "py", "killed",
    (BS, "                del arr\n    return {", "                del arr\n            break   # MUTANT\n    return {"),
    why="F4 reads the first span only (v1.4.0)")
mut("F-077-a2b", "py", "killed", (BS, '"engine_only" if code == "A2B" else', '"e2e" if code == "A2B" else'),
    why="A2B, whose CSV load runs in setup, is labelled end-to-end (v1.4.0)")
mut("F-078", "py", "killed",
    (BR, '        "complexity": {"pass": 0, "fail": 0, "na": 0},\n',
     '        "complexity": {"pass": 0, "fail": 0, "na": 0},\n        "throughput": {"na": 1},   # MUTANT\n'),
    why="a throughput gate that never had a baseline to compare with, read na on every row (v1.4.0)")
mut("F-079", "py", "killed",
    (BR, '        "gates": asdict(gate_status),\n',
     '        "gates": asdict(gate_status),\n        "apples_contract": {"profile": "pr"},   # MUTANT\n'),
    why="a scenario carries the apples-to-apples baseline contract again, the matching that omitted essential "
        "conditions (v1.4.0); test_f078_no_throughput_gate_and_the_exit_codes_hold kills it")

# ---- CP2b ci/binding-strict-warnings-and-version ------------------------------------------------------------------
mut("F-080", "py", "killed", ("bindings/cpython/CMakeLists.txt", "if(MSVC)\n    add_compile_options(/WX-)\nendif()", "if(MSVC)\n    add_compile_options(/WX-)\nelse()\n    add_compile_options(-Wno-error)   # MUTANT\nendif()"),
    why="binding warnings are non-fatal again (directory-wide -Wno-error)")
mut("F-130", "py", "killed", ("bindings/cpython/src/module.c", "    if (PyModule_AddStringConstant(module, \"__version__\", TIMELOG_VERSION) < 0) {\n        return -1;\n    }\n", ""),
    why="the extension carries no __version__")

# ---- facade/version-constant (CP3): __version__ is the extension's (F-014), no version lookup at import (F-122) ------
mut("F-014", "py", "killed", ("python/timelog/__init__.py",
                              "from timelog._api import (\n",
                              ("try:   # MUTANT: 1.4.0's lookup of the pyproject.toml two levels above the package\n"
                               "    import pathlib, tomllib\n"
                               "    __version__ = tomllib.loads((pathlib.Path(__file__).resolve().parents[2] / "
                               "\"pyproject.toml\").read_text(encoding=\"utf-8\"))[\"project\"][\"version\"]\n"
                               "except OSError:\n"
                               "    pass\n"
                               "from timelog._api import (\n")),
    why="__version__ comes from the pyproject.toml above a --target install: the app's version, or a failed import")
mut("F-122", "py", "killed", ("python/timelog/__init__.py", "from itertools import islice as _islice\n",
                              ("from itertools import islice as _islice\n"
                               "import importlib.metadata, tomllib   # MUTANT: the stdlib of 1.4.0's version lookup\n")),
    why="import timelog loads importlib.metadata and tomllib again, most of 1.4.0's import time")

# ---- Further rows of the F-118 (B) plan; their killer tests come with F-135, F-136, F-137, F-143, F-070 -----------
mut("memview-skips-sealed", "core", "killed",
    ("core/src/delta/tl_memview.c", "        if (mr == NULL || !tl_memrun_validate(mr)) {", "        if (mr == NULL) {   /* MUTANT */"),
    why="F-163: tl_memview_validate checks only that each sealed memrun pointer is non-NULL")
mut("flush-seal-uncounted", "core", "killed", (TL, "                tl_atomic_inc_u64(&tl->seals_total);\n", ""),
    why="F-050 item 7: tl_flush does not count the seal it does itself")
_VALIDATE = "    /* Validate from the leaves up, in every build: each component checks its\n     * own invariants, then we verify cross-component bounds at the top. */"
mut("validate-noop", "core", "killed", (TL, _VALIDATE, "    if (snap != NULL) {\n        return TL_OK;   /* MUTANT */\n    }"),
    why="tl_validate is a no-op (re-anchored after F-135); killed by the f135 and f163 tests in test_invariants.c")
# F-135: the Release no-op and the SystemError, killed in a Release build by test_py_timelog.c's f135 test.
mut("F-135", "py", "killed", (TL, _VALIDATE, "#ifndef TL_DEBUG\n    return TL_OK;   /* MUTANT: v1.4.0's release no-op */\n#endif"),
    why="tl_validate returns TL_OK outside Debug builds")
mut("F-135-error-type", "py", "killed",
    (PYT, "    if (st == TL_EINTERNAL) {\n        /* TimelogError, as documented;", "    if (0 && st == TL_EINTERNAL) {   /* MUTANT */\n        /* TimelogError, as documented;"),
    why="validate() raises SystemError, not TimelogError, on an invariant violation")
# The two bp-wait rows: f136_write_waits_for_the_worker (test_concurrency.c), deterministic although threaded: the
# worker is parked by a gated allocator until the write has counted its wait.
mut("bp-wait-skipped", "core", "killed", (TL, "        tl->config.sealed_wait_ms == 0) {\n        return TL_EBUSY;\n    }\n\n    /* Background mode: release writer_mu", "        tl->config.sealed_wait_ms == 0 || 1) {   /* MUTANT */\n        return TL_EBUSY;\n    }\n\n    /* Background mode: release writer_mu"),
    only("f136_write_waits_for_the_worker"), threaded=True,
    why="background backpressure never waits for the worker (re-anchored after F-031 and F-003)")
mut("bp-wait-keeps-writer_mu", "core", "killed",
    (TL, "    tl_atomic_inc_u64(&tl->backpressure_waits);\n    TL_UNLOCK_WRITER(tl);\n", "    tl_atomic_inc_u64(&tl->backpressure_waits);   /* MUTANT */\n"),
    (TL, "    TL_LOCK_WRITER(tl);\n\n    if (!have_space) {", "    if (!have_space) {"),
    only("f136_write_waits_for_the_worker"), threaded=True,
    why="backpressure wait holds writer_mu (COORD-21): the worker's publish blocks until the write times out")
_BP_WRITE = "    if (tl_atomic_load_relaxed_u32(&tl->maint_running) == 0 ||\n        tl->config.sealed_wait_ms == 0) {"
mut("F-031", "core", "killed", (TL, _BP_WRITE, "    if (tl->config.maintenance_mode == TL_MAINT_DISABLED ||   /* MUTANT */\n        tl->config.sealed_wait_ms == 0) {"),
    why="a write waits sealed_wait_ms for a stopped worker (re-anchored after F-003)")
# F-003 (core/U10): tl_wait_backpressure's contract, killed by the f003_* tests in test_concurrency.c.
_BP_WAIT = "    if (tl_atomic_load_relaxed_u32(&tl->maint_running) == 0 ||\n        !tl_memtable_should_seal(&tl->memtable)) {"
_BP_COUNT = "        tl_atomic_inc_u64(&tl->backpressure_waits);   /* counted when a wait starts */"
mut("F-003-zero-wait-count", "core", "killed", (TL, _BP_WRITE, "    if (tl_atomic_load_relaxed_u32(&tl->maint_running) == 0) {   /* MUTANT */"),
    why="a write with sealed_wait_ms = 0 counts a wait, so the binding's wait counts each event twice")
mut("F-003-stopped-worker", "core", "killed", (TL, _BP_WAIT, "    if (0) {   /* MUTANT */"),   # re-anchored after F-209
    why="tl_wait_backpressure waits for a stopped worker")
mut("F-003-wait-uncounted", "core", "killed", (TL, _BP_COUNT, "        /* MUTANT: no count */"),   # re-anchored after F-209
    only("f003_wait_backpressure_relieved"),   # f136_seal_fails_after_tl_wait_backpressure would stop the suite first
    why="tl_wait_backpressure counts no wait")
mut("F-003-no-wait", "core", "killed", (TL, "                                                   timeout_ms,\n", "                                                   0,   /* MUTANT */\n"),
    only("f003_wait_backpressure_relieved"),
    why="tl_wait_backpressure returns without waiting for the worker")
mut("F-003-relief-seal", "core", "killed",   # re-anchored after cp4-fix-b's insert_busy (F-209)
    (TL, "    TL_LOCK_WRITER(tl);\n    return tl__finish_write(tl, tl->insert_busy ? TL_EBUSY : TL_OK);", "    return TL_OK;   /* MUTANT */"),
    only("f003_wait_backpressure_relieved"),
    why="a relieved tl_wait_backpressure leaves the pending seal to the next write")
mut("preset-bulk-no-memtable", "py", "killed", ("python/timelog/__init__.py", "            \"memtable_max_bytes\": 16 * 1024 * 1024,  # 16 MiB\n", ""),
    why="for_bulk_ingest loses its 16 MiB memtable; killed by test_f137_presets_pass_their_kwargs")
# The kwarg rows: f137_every_kwarg_reaches_the_engine (binding ctest py_timelog_tests) reads the engine's config.
for n, old, new in [("kw-max-delta-segments", "&cfg.max_delta_segments) < 0 ||", "&(size_t){0}) < 0 ||"),
                    ("kw-window-size", "\"window_size\", &cfg.window_size) < 0) {", "\"window_size\", &(tl_ts_t){0}) < 0) {"),
                    ("kw-max-inputs-into-windows", "\"compaction['max_inputs']\",\n                        &cfg.max_compaction_inputs)", "\"compaction['max_inputs']\",\n                        &cfg.max_compaction_windows)")]:
    mut(n, "py", "killed", (PYT, old, new), why="kwarg not applied (verify-drift); killed by f137_every_kwarg_reaches_the_engine")
mut("kw-window-origin", "py", "killed", (PYT, "        cfg.window_origin = (tl_ts_t)window_origin.v;", "        (void)window_origin;"),
    why="kwarg not applied (verify-drift); killed by test_f011's grid check since bind/U3")
mut("kw-ooo-budget", "py", "killed", (PYT, "&cfg.ooo_budget_bytes) < 0 ||", "&(size_t){0}) < 0 ||"),
    why="kwarg not applied (verify-drift); killed by test_f153_degenerate_sizes_rejected")
_DECREF = (PYH, "        Py_DECREF(node->obj);\n        free(node);\n        count++;", "        TL_PY_MUTEX_LOCK(&ctx->pin_lock);   /* MUTANT */\n        Py_DECREF(node->obj);\n        TL_PY_MUTEX_UNLOCK(&ctx->pin_lock);\n        free(node);\n        count++;")
_DECREF_WHY = ("payload released under pin_lock: a re-entrant __del__ deadlocks in test_f143_reentrant_del_under_flush_"
               "compact and test_f143_payload_del_reenters_the_log_during_release (every build since CP3)")
mut("decref-under-lock", "py", "killed", _DECREF, why=_DECREF_WHY)
mut("decref-under-lock", "py-ft", "killed", _DECREF, why=_DECREF_WHY)
mut("gil-used", "py-ft", "killed", ("bindings/cpython/src/module.c", "    {Py_mod_gil, Py_MOD_GIL_NOT_USED},", "    {Py_mod_gil, Py_MOD_GIL_USED},"),
    why="module declares that it needs the GIL; killed by test_f070_import_keeps_the_gil_off_without_python_gil and, "
        "since CP3, every run_isolated child (no PYTHON_GIL, RuntimeWarning as an error)")
mut("F-154", "core", "killed", (TL, "        TL_LOG_ERROR(\"could not start the maintenance thread \"", "        if (0) TL_LOG_ERROR(\"could not start the maintenance thread \""),
    why="a failed maintenance-thread start is not logged")

# ---- core/U2 (CP2a): maintenance errors (F-028), compaction cap (F-155), stop latency (F-042) ----------------------
mut("F-028-step", "core", "killed",
    (TL, "        if (st != TL_EOF) {\n            return st;  /* TL_OK, or the failure", "        if (st == TL_OK || st == TL_ENOMEM) {   /* MUTANT */\n            return st;  /* TL_OK, or the failure"),
    why="tl_maint_step reports a failed flush as TL_EOF (no work) while the memrun stays queued")
mut("F-028-spin", "core", "killed",
    (TL, "                tl_sleep_ms(tl__maint_backoff(tl, \"Flush\", st, &flush_backoff));", "                (void)flush_backoff;   /* MUTANT: no backoff, no count, no log */"),
    why="the worker retries a failing flush at once, forever, without a log line")
mut("F-028-streak", "core", "killed",
    (TL, "                flush_backoff = TL_MAINT_BACKOFF_INIT_MS;\n", "                flush_backoff = compact_backoff = TL_MAINT_BACKOFF_INIT_MS;   /* MUTANT */\n"),
    why="a successful flush restarts a failing compaction's streak: one WARN per failed compaction")
mut("F-155", "core", "killed", (CMP, "    ctx->capped = (ctx->input_l0_len < (size_t)n_l0);", "    ctx->capped = false;   /* MUTANT */"),
    why="one capped compaction step consumes an explicit compact() request")
mut("F-042", "core", "killed",
    (TL, "            while (tl_atomic_load_relaxed_u32(&tl->maint_running) != 0 &&\n                   (st = tl__flush_one(tl)) == TL_OK) {", "            while ((st = tl__flush_one(tl)) == TL_OK) {   /* MUTANT */"),
    why="a stopping worker flushes every sealed memrun before it exits")

# ---- core/U4 (CP2a): stats bounds are the stored records' bounds (F-039) -------------------------------------------
_F039 = (TL, "    out->min_ts = TL_TS_MAX;\n    out->max_ts = TL_TS_MIN;\n",
         "    out->min_ts = snap->has_data ? snap->min_ts : TL_TS_MAX;   /* MUTANT: v1.4.0's pruning bounds */\n"
         "    out->max_ts = snap->has_data ? snap->max_ts : TL_TS_MIN;\n")
mut("F-039", "core", "killed", _F039, why="stats min_ts/max_ts span tombstones (f039_stats_bounds_are_record_bounds)")
mut("F-039-oracle", "oracle", "killed", _F039,
    why="the same, killed by diff_model: stats bounds must lie within the records stored")

# ---- CP0 fix-up b (F-188): what the oracle's new reach kills: faults armed around reads (fuzz_ops), adaptive sizing
# with a quantum (diff_model), a held worker (fuzz_ops cfg 14, added to the runs here). F-026 dies only under UBSan: the
# matrix oracle leg kills it (diff_model seed 10, quantum TL_TS_MAX); its row stays in core-san. no-grid-freeze dies
# in this suite now; its core and py rows still survive (F-118).
ORACLE_RUNS += [["oracle_fuzz_ops", 14, 1, 3000]]  # held worker: tl_wait_backpressure must time out
_ITER = ("    st = tl_kmerge_iter_init(&it->kmerge, &it->plan, alloc);\n    if (st != TL_OK) {\n"
         "        tl_plan_destroy(&it->plan);\n        tl__free(alloc, it);\n        return ")
mut("iter-enomem-ok", "oracle", "killed", (TL, _ITER + "st;", _ITER + "TL_OK;   /* MUTANT */"),
    why="a range iterator whose k-way merge cannot allocate returns TL_OK and no iterator (CP0-B-4)")
mut("bp-wait-never-times-out", "oracle", "killed",
    (TL, "timeout_ms,\n                                                   &tl->maint_running);",
     "UINT32_MAX,   /* MUTANT */\n                                                   &tl->maint_running);"),  # re-anchored after cp2a-a-4
    why="tl_wait_backpressure ignores its timeout and waits until the worker makes room (CP0-B-3)")
# CP6d retired no-grid-freeze-oracle: a grid that never freezes keeps switching correctly, so the oracle sees no wrong
# answer (the core and py rows keep its mutant); and moved snap-no-floor to core: a window of 0 reads as no estimate.
mut("snap-no-floor", "core", "killed", ("core/src/maint/tl_adaptive.c", "    return (snapped > 0) ? snapped : q;",
                                        "    return snapped;   /* MUTANT */"),
    why="the quantum snap returns 0 for a window below half a quantum (f032_snap_small_candidate_is_one_quantum)")

# ---- cp2a-fix (CP2a fix-up): F-196 to F-198, cp2a-a-4, and lens c's test gaps (cp2a-c-1 to cp2a-c-7) --------------
mut("F-042-compact", "core", "killed",
    (TL, "        if ((work & (TL_WORK_COMPACT_EXPLICIT | TL_WORK_COMPACT_HEURISTIC)) &&\n            tl_atomic_load_relaxed_u32(&tl->maint_running) != 0) {",
     "        if (work & (TL_WORK_COMPACT_EXPLICIT | TL_WORK_COMPACT_HEURISTIC)) {   /* MUTANT */"),
    why="cp2a-c-1: a stopping worker still runs a due compaction (f042_stop_skips_due_compaction)")
_COMPACT_FAILED = "                compact_at = tl_monotonic_ms() +\n                             tl__maint_backoff(tl, \"Compaction\", st, &compact_backoff);"
mut("F-198", "core", "killed",
    (TL, _COMPACT_FAILED, "                tl_sleep_ms(tl__maint_backoff(tl, \"Compaction\", st, &compact_backoff));   /* MUTANT */"),
    why="a failed compaction sleeps the worker again (4a0be50): one flush per failure (f198)")
mut("F-198-drain", "core", "killed",
    (TL, "                if (tl_monotonic_ms() >= compact_at && tl_compact_needed(tl)) {", "                if (tl_compact_needed(tl)) {   /* MUTANT */"),
    why="the drain loop stops for a compaction that backs off (f198)")
mut("F-198-wake", "core", "killed",
    (TL, "        if (!(work & TL_WORK_COMPACT_EXPLICIT)) {\n            if (tl_monotonic_ms() >= compact_at && tl_compact_needed(tl)) {",
     "        if (!(work & TL_WORK_COMPACT_EXPLICIT)) {\n            if (tl_compact_needed(tl)) {   /* MUTANT */"),
    why="every wake-up retries a compaction that backs off (f198)")
mut("F-198-wait", "core", "killed",
    (TL, "               !compact_due) {", "               !tl->compact_pending) {   /* MUTANT */"),
    why="an explicit request that backs off counts as work: the worker spins (f028_failing_compaction_backs_off, CPU)")
mut("F-028-compact", "core", "killed",
    (TL, _COMPACT_FAILED, "                (void)tl__maint_backoff(tl, \"Compaction\", st, &compact_backoff);   /* MUTANT */"),
    why="cp2a-c-2: a failed compaction does not back off (f028_failing_compaction_backs_off, f198)")
mut("F-196-compact", "core", "killed",
    (TL, "        } else if (work & TL_WORK_COMPACT_EXPLICIT) {\n            /* A stop skipped the step: the request waits for a restarted\n             * worker (F-196). */\n            TL_LOCK_MAINT(tl);\n            tl->compact_pending = true;\n            TL_UNLOCK_MAINT(tl);\n        }",
     "        }   /* MUTANT */"),
    why="a stop drops an explicit compact() the worker already sampled (f196_stop_keeps_sampled_compaction)")
mut("F-196-flush", "core", "killed",
    (TL, "    TL_LOCK_MEMTABLE(tl);\n    if (tl_memtable_has_sealed(&tl->memtable)) {\n        tl->flush_pending = true;\n    }\n    TL_UNLOCK_MEMTABLE(tl);\n", "    /* MUTANT */\n"),
    why="a restarted worker leaves the runs a stop left to its timed wake-up (f196_restart_flushes_runs_left)")
mut("F-196-fw1", "core", "killed",
    (TL, "            tl__maint_request_flush(tl);\n            return st;\n", "            return st;   /* MUTANT */\n"),
    why="FW-1: a tl_flush that fails after its own seal asks the worker for nothing, so with sealed_max_runs 1 the "
        "next sealing write's wait times out (f196_failed_flush_asks_the_worker)")
mut("F-003-stop-wakes", "core", "killed",
    (TL, "    TL_LOCK_MEMTABLE(tl);\n    tl_cond_signal(&tl->memtable_cond);\n    TL_UNLOCK_MEMTABLE(tl);\n", "    /* MUTANT */\n"),
    why="cp2a-a-4: a stop leaves a backpressure wait to its timeout (f003_stop_ends_backpressure_wait)")
mut("F-003-stop-exit", "core", "killed",
    ("core/src/delta/tl_memtable.c", "    while (mt->sealed_len >= mt->sealed_max_runs &&\n           (running == NULL || tl_atomic_load_relaxed_u32(running) != 0)) {",
     "    (void)running;   /* MUTANT */\n    while (mt->sealed_len >= mt->sealed_max_runs) {"),
    why="cp2a-a-4: a woken backpressure wait ignores the stop (f003_stop_ends_backpressure_wait)")
MS = "core/src/storage/tl_manifest.c"
# F-197 and F-197-debug retired by F-350: no validator reads the L0 generation, so neither check is left to mutate;
# f197_validate_accepts_generation_wrap stays as the test of the wrap, and row F-350-validate puts a check back.
MR = "core/src/delta/tl_memrun.c"
for n, old in [("F-163-ooo-order", "            if (!is_records_sorted_ts_handle(run->records, run->len)) {"),
               ("F-163-ooo-gen", "            if (have_gen && run->gen < last_gen) {"),
               ("F-163-ooo-bounds", "        if (min_ts != mr->ooo_min_ts || max_ts != mr->ooo_max_ts) {"),
               ("F-163-min", "    if (mr->min_ts != expected_min) {")]:
    mut(n, "core", "killed", (MR, old, old.replace("if (", "if (0 && (").replace(") {", ")) {   /* MUTANT */")),
        why="cp2a-c-5: tl_memrun_validate skips one check (f163_validate_detects_corrupt_sealed_ooo_runs)")
for n, old in [("F-039-head", "    n = tl_memview_ooo_head_len(mv);\n    if (n > 0) {"),
               ("F-039-runs", "        if (tl_ooorun_len(run) > 0) {"),
               ("F-039-sealed", "        if (tl__memrun_record_bounds(tl_memview_sealed_get(mv, i), &lo, &hi)) {"),
               ("F-039-l1", "    if (n_l1 > 0) {\n        stats_widen(out, tl_manifest_l1_get(manifest, 0)->record_min_ts,")]:  # F-089
    mut(n, "core", "killed", (TL, old, old.replace("if (", "if (0 && ") + "   /* MUTANT */"),
        why="cp2a-c-4: stats bounds skip one record source (f039_stats_bounds_cover_every_source)")
mut("F-030-stop", "core", "killed",
    (TL, "    if (tl->owner_pid != tl_process_id()) {\n        return TL_OK;  /* fork() child: no worker to join, no lock to trust */\n    }\n", "    /* MUTANT */\n"),
    why="cp2a-c-3: tl_maint_stop in a fork child takes the inherited maint_mu (f030)")
# F-030, a fork while a log opens: the check before the initializer flag, and again after the options' own code ran.
_F030_O = "test_f030_a_fork_inside_an_open_refuses_in_the_child"
mut("F-030-open-late", "py", "killed",
    (PYT, "    if (TL_PY_FORKED(self)) {   /* an option's own code forked: the child refuses here too (F-030) */",
     "    if (0 && TL_PY_FORKED(self)) {   /* MUTANT */"),
    why=f"an option's __index__ forks inside reopen() or Timelog(): the child's call returns, and its log refuses "
        f"every call ({_F030_O})")
mut("F-030-open-flag", "py", "killed",
    (PYT, "    /* Before the flag below: a parent's thread inside __init__ or reopen() at the fork left it set. */\n"
          "    if (TL_PY_FORKED(self)) {",
     "    /* MUTANT: the fork check after the flag */\n    if (0 && TL_PY_FORKED(self)) {"),
    (PYT, "    /* Re-init not allowed. */\n",
     "    if (TL_PY_FORKED(self)) {\n        TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, TL_PY_FORK_MSG);\n"
     "        return -1;\n    }\n    /* Re-init not allowed. */\n"),
    why=f"the fork check back where the unit put it, after the initializer flag: with a parent's thread inside "
        f"reopen() at the fork, the child's reopen() says 'Timelog initialization already in progress' ({_F030_O})")
# F-030, the binding's fork guard: one row per guarded helper. A fork child must refuse a log its parent opened before
# it takes any lock of it; the idle case of the test kills each row on a build without the seams.
_F030_T = "test_f030_a_fork_child_refuses_an_inherited_log_and_opens_its_own"
for _n, _guard, _what in (
        ("F-030-read", "a read in a fork child: before core_lock (F-030)", "a read runs: len() returns the rows"),
        ("F-030-write", "a write or close() in a fork child: before core_lock and the op token (F-030)",
         "a write runs: append() stores the row"),
        ("F-030-owned", "none, as for a closed log (F-030)",
         "the getters read the inherited context: retired_queue_len is 10, not 0"),
        ("F-030-reopen", "no reopen() of a log a fork child inherited (F-030)",
         "reopen() raises TypeError 'Timelog already initialized'"),
        ("F-030-dealloc", "a fork child frees nothing of an inherited log: left to its exit (F-030)",
         "dropping the log frees its handle context: its payload dies"),
        ("F-030-clear", "a fork child: an inherited log's cycle stays, as its memory does (F-030)",
         "a collection clears the log's handle context: the payload in the cycle dies"),
        ("F-030-maint", "a fork child: the fork rule, not maint_step()'s mode rule (F-030)",
         "maint_step() says it requires maintenance='disabled'"),
        ("F-030-start", "a fork child: the fork rule, not start_maintenance()'s mode rule (F-030)",
         "start_maintenance() says it requires maintenance='background'"),
        ("F-030-enter", "a fork child: closed, with a worker or without (F-030)",
         "__enter__ of a log without a worker returns the log")):
    mut(_n, "py", "killed",
        (PYT, f"    if (TL_PY_FORKED(self)) {{   /* {_guard} */", f"    if (0 && TL_PY_FORKED(self)) {{   /* MUTANT */"),
        why=f"the guard is gone in a fork child: {_what} ({_F030_T})")
mut("F-030-closed", "py", "killed",
    (PYT, "        atomic_load_explicit(&self->tl, memory_order_acquire) == NULL ||\n        TL_PY_FORKED(self));",
     "        atomic_load_explicit(&self->tl, memory_order_acquire) == NULL);   /* MUTANT */"),
    why=f"an inherited log reads open in a fork child: reopen() raises 'Timelog must be closed to reopen' ({_F030_T})")
mut("F-030-close", "py-ft-hooks", "killed",
    (PYT, "    if (TL_PY_FORKED(self)) {   /* a fork child: no lock, nothing freed",
     "    if (0 && TL_PY_FORKED(self)) {   /* MUTANT: a fork child: no lock, nothing freed"),
    why="close() of a log the parent closed takes core_lock in a fork child, held by a detached waiter at the fork: "
        "the child hangs (test_f030_close_in_a_fork_child_takes_no_lock_of_a_log_the_parent_closed)",
    accept="the defect is the hang: the child waits for core_lock, held by a thread it does not have, until the test's "
           "deadline kills it")
mut("F-355", "py", "killed",
    ("bindings/cpython/src/module.c", "    (void)timelog_clear((PyObject*)module);\n",
     "    (void)module;   /* MUTANT: m_free frees nothing */\n"),
    why="an exec that failed after the error classes were made leaves them alive once the module is gone "
        "(f355_a_failed_exec_frees_its_error_classes_with_the_module)")
mut("F-339", "py", "killed",
    ("python/timelog/__init__.py", '            raise type(e)(f"Timelog() min_ts: {e}") from None\n',
     "            raise   # MUTANT: no option named\n"),
    why="a bad min_ts raises without naming the option (test_f339_min_ts_errors_name_the_option)")
mut("F-113-no-realloc", "core", "killed",
    (TL, "        (a->malloc_fn == NULL || a->realloc_fn == NULL || a->free_fn == NULL)) {",
     "        (a->malloc_fn == NULL || a->free_fn == NULL)) {   /* MUTANT */"),
    why="cp2a-c-7: {malloc, free} without realloc is accepted (f113)")
mut("F-113-calloc-only", "core", "killed",
    (TL, "    if ((a->malloc_fn != NULL || a->calloc_fn != NULL ||", "    if ((a->malloc_fn != NULL ||   /* MUTANT */"),
    why="cp2a-c-7: calloc_fn alone is accepted and libc serves every allocation (f113)")
mut("F-028-py-counter", "py", "killed",
    (PYT, "            \"maintenance_failures\", (unsigned long long)stats.maint_failures,",
     "            \"maintenance_failures\", (unsigned long long)stats.compaction_publish_ebusy,   /* MUTANT */"),
    why="cp2a-c-6: stats()['operational']['maintenance_failures'] reads another counter (f028_failing_flush_reaches_python)")
mut("F-028-py-raise", "py", "killed",
    (PYT, "    if (st == TL_EOF) {\n        Py_RETURN_FALSE;\n    }\n    return TL_PY_RAISE_STATUS(self, st);",
     "    if (st != TL_OK) {   /* MUTANT: 1.4.0's False */\n        Py_RETURN_FALSE;\n    }\n    return TL_PY_RAISE_STATUS(self, st);"),
    why="cp2a-c-6: maint_step() returns False for a failed step (f028_failing_flush_reaches_python)")

# ---- CP2b core test harness (F-055, F-060, F-116, F-178) ------------------------------------------------------------
CM = "CMakeLists.txt"
mut("F-055", "core-san", "killed",  # cp2b-fix-b: test_timelog carries the suppressions (the CTest entries set none)
    ("core/tests/test_main.c", '    return "leak:test_lifetime_iter_outlive_snapshot_debug_assert\\n";\n',
     '    return "";  /* MUTANT */\n'),
    why="test_timelog loses its LSan suppression: a bare ctest or a direct run on a Debug tree reports the by-design "
        "leak (cp2b-b-7)")
mut("F-060", "core-san", "killed",
    ("core/tests/test_main.c", "    if (g_test_ctx.passed + g_test_ctx.failed == 0) {", "    if (0) {   /* MUTANT */"),
    why="a selection that runs no test passes; killed by the core_f060_empty_selection entry")
mut("F-060-env", "core-san", "killed", (CM, "_tl_env TIMELOG_STRESS_TESTS=1 TIMELOG_SHORT_STRESS=1)", "_tl_env TIMELOG_SHORT_STRESS=1)"),
    why="core_group_stress without TIMELOG_STRESS_TESTS runs no test (v1.4.0 passed it with 0)")
# F-059 (tsan-gates, CP2b): an ordering bug x86 hides from every other suite; the C suite under TSan (CI's
# thread-sanitizer-core job, the c-tsan leg) reports the free of a memview another thread still reads.
mut("F-059", "core-tsan", "killed", ("core/src/internal/tl_refcount.h", "(refcnt_ptr), 1, TL_MO_ACQ_REL)",
                                     "(refcnt_ptr), 1, TL_MO_RELAXED)"), only("conc_snapshot_stability_during_flush"),
    why="a relaxed refcount release: the last releaser frees memory another releaser's writes have not reached")
mut("F-178", "core", "killed",
    ("core/tests/test_compaction_internal.c", "    cfg.maintenance_mode = TL_MAINT_DISABLED;\n    cfg.max_delta_segments = 2;",
     "    cfg.max_delta_segments = 2;"),
    why="cint_needed_at_threshold back on the default worker, which can compact before its check (flaky under load)")

# ---- CP2b root build flags (F-149, F-159, F-156, F-085, F-160) -----------------------------------------------------
mut("F-149", "core-san", "killed", (CM, '"-fsanitize=address,undefined -fno-sanitize-recover=undefined"',
                                    '"-fsanitize=address,undefined"'),
    why="UBSan recovers: only UBSAN_OPTIONS makes a report fail (v1.4.0); killed by the core_f149_ub_canary entry")
# F-159's -Og has no permanent test (a codegen grep is compiler-specific). This row guards the frame pointers -Og
# needs: without them ASan's malloc stacks stop in tl_alloc.c and the LSan suppressions miss.
mut("F-159-frame-pointers", "core-san", "killed", (CM, '"-Og -g3 -fno-omit-frame-pointer -DTL_DEBUG=1"', '"-Og -g3 -DTL_DEBUG=1"'),
    why="Debug at -Og without frame pointers: core_group_snapshot_lifetime reports its by-design leaks")
# F-156: the C library outside the wheel build; the consumer suite runs the tests-pr step's script. (These rows sit
# above F-085 so that reverting the D20 commit, which owns the F-160 row, touches no line next to them.)
mut("F-156-install", "consumer", "killed", (CM, "    ARCHIVE DESTINATION lib COMPONENT core\n", "    ARCHIVE DESTINATION lib\n"),
    why="cmake --install --component core leaves libtimelog.a out (v1.4.0)")
mut("F-156-fat-lto", "consumer", "killed",
    (CM, "        target_compile_options(timelog PRIVATE $<$<CONFIG:Release>:-ffat-lto-objects>)\n", ""),
    why="the archive holds LTO bytecode only: clang -fno-lto cannot link it (v1.4.0)")
mut("F-156-embed-sanitizer", "consumer", "killed",  # re-anchored by cp2b-fix-b (the MinGW default, F-160)
    (CM, "set(_timelog_default_sanitizer none)\nif(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)\n",
     "set(_timelog_default_sanitizer none)\nif(NOT MINGW)   # MUTANT: embedded builds too\n"
     "    set(_timelog_default_sanitizer address-undefined)\nendif()\n"
     "if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)\n"),
    why="an embedded timelog defaults to ASan+UBSan, which breaks a Debug parent's link (v1.4.0)")
mut("F-156-embed-build-type", "consumer", "killed",
    (CM, '    if(NOT CMAKE_BUILD_TYPE)\n        set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)\n'
     "    endif()\nendif()",
     'endif()\nif(NOT CMAKE_BUILD_TYPE)   # MUTANT\n    set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)\n'
     "endif()"),
    why="an embedded timelog writes Release into a parent's cache that has no build type (v1.4.0)")
# F-085: only full RELRO shows in a local build (Ubuntu's GCC adds the stack protector and FORTIFY by itself); the
# packaging-pr step checks all three on the manylinux wheel.
mut("F-085", "py", "killed", (CM, '        string(APPEND CMAKE_MODULE_LINKER_FLAGS_RELEASE " -Wl,-z,relro,-z,now")\n', ""),
    why="the extension links with partial RELRO again (v1.4.0); killed by py_f085_full_relro_tests")
# F-160's tl_locks.h half (MinGW) has no local test (D20: a Windows CI run); this row guards the i686 half.
mut("F-160", "core-san", "killed", ("core/src/internal/tl_defs.h", '"timelog requires 8-byte alignment of int64_t (32-bit x86 is not supported)"',
                                    '"tl_record_t must be 8-byte aligned for efficient access"'),
    why="a 32-bit x86 build stops with v1.4.0's performance-note wording; killed by core_f160_i686_unsupported")

# ---- cp2b-fix-b (CP2b fix-up, part b): the build, the C tests, the consumer smoke -----------------------------------
# The expected-failure entries need their message (F-060, F-149; cp2b-a-14, cp2b-c-7). The trigger is the reviewers'
# host: a library preloaded ahead of GCC's shared ASan runtime, which then exits 1 before main. WILL_FAIL passed that.
_PRELOAD = ";LD_PRELOAD=libm.so.6"  # MUTANT
mut("F-060-startup", "core-san", "killed", (CM, 'ENVIRONMENT "TL_TEST_FILTER=f060_no_such_test"',
                                            f'ENVIRONMENT "TL_TEST_FILTER=f060_no_such_test{_PRELOAD}"'),
    why="test_timelog dies at startup under core_f060_empty_selection; the entry must not pass (WILL_FAIL did)")
mut("F-149-startup", "core-san", "killed", (CM, 'ENVIRONMENT "UBSAN_OPTIONS=halt_on_error=0"',
                                            f'ENVIRONMENT "UBSAN_OPTIONS=halt_on_error=0{_PRELOAD}"'),
    why="ub_canary dies at startup, before its overflow; core_f149_ub_canary must not pass (WILL_FAIL did)")


# F-116: the stress and concurrency tests see what their names say.
mut("F-116", "core", "killed", next((f, old, new) for n, f, old, new, *_ in ALGO_M if n == "M17"),
    only("f116_oracle_readers_during_maintenance"), threaded=True,
    why="M17 (delete_before also deletes ts == cutoff): the oracle test's model must see it")
mut("F-116-high-volume", "core", "killed", *CODEX["iter-drops-every-second"],
    only("stress_high_volume_append_query"),
    why="the read path drops every second record: the high-volume test counted only records_estimate (cp2b-c-3)")
mut("F-116-long-running", "core", "killed", *CODEX["iter-drops-every-second"],
    only("stress_long_running_maintenance"),
    why="the read path drops every second record: the long-running test's scans counted nothing (cp2b-c-3)")
mut("F-116-trigger", "core", "killed", *CODEX["bg-never-compacts"], only("f116_oracle_readers_during_maintenance"),
    why="no compaction: the oracle test's readers must not pass without reading through one (cp2b-c-4)")
# The build flags and the embedder contract: core/tests/consumer/smoke.py, check named in each row.
mut("F-202", "consumer", "killed", (CM, "    if(NOT TIMELOG_FORTIFY_PRESET)\n", "    if(TRUE)   # MUTANT\n"),
    why="Release builds force _FORTIFY_SOURCE=2 below Ubuntu GCC's 3 or a packager's 3 (cp2b-a-2); check fortify")
mut("F-204", "consumer", "killed", (CM, "if(NOT MSVC AND NOT SKBUILD AND NOT TIMELOG_BUILD_SHARED)\n",
                                    "if(NOT MSVC AND NOT TIMELOG_BUILD_SHARED)   # MUTANT\n"),
    why="wheel builds compile fat LTO objects they never ship (+58 % compile work, cp2b-c-6); check skbuild")
mut("F-156-fat-lto-clang", "consumer", "killed",
    (CM, "    if(TIMELOG_FAT_LTO)\n", '    if(TIMELOG_FAT_LTO AND CMAKE_C_COMPILER_ID STREQUAL "GNU")   # MUTANT\n'),
    why="fat LTO objects for GCC only: a Clang-built archive is bitcode only (cp2b-a-4, cp2b-b-3); check clang_embed")
mut("F-156-fat-lto-darwin", "consumer", "killed",   # CI26-MACOS-FATLTO
    (CM, '        set(CMAKE_REQUIRED_FLAGS "${CMAKE_C_FLAGS_RELEASE}")\n        set(CMAKE_TRY_COMPILE_TARGET_TYPE '
         'STATIC_LIBRARY)\n        check_c_compiler_flag(-ffat-lto-objects',
     "        set(CMAKE_TRY_COMPILE_TARGET_TYPE STATIC_LIBRARY)   # MUTANT: the flag probed alone\n"
     "        check_c_compiler_flag(-ffat-lto-objects"),
    why="the fat LTO probe compiles -ffat-lto-objects without -flto: Apple clang takes it alone and refuses the pair "
        "in every Release compile for arm64 (CI26-MACOS-FATLTO); check darwin")
mut("F-156-install-sanitized", "consumer", "killed", (CM, "if(_timelog_sanitizer_build_types)\n", "if(FALSE)   # MUTANT\n"),
    why="a sanitized Debug build installs its archive for plain consumers (cp2b-a-10); check sanitized_install")
# Since F-313 the root declares 3.21, which sets CMP0126 NEW by itself: deleting the line would change nothing, so the
# row sets the policy OLD.
mut("F-156-parent-variable", "consumer", "killed",
    (CM, "    cmake_policy(SET CMP0126 NEW)\n", "    cmake_policy(SET CMP0126 OLD)\n"),
    why="CMP0126 OLD: a parent's normal TIMELOG_SANITIZER is dropped on the first configure (cp2b-a-3); check "
        "parent_variable")
# F-156-shared-guard retired by cp8-fix-a (cp8-b-10): since F-040 the core tests link timelog_hooks, not libtimelog, so
# a SHARED build with them builds and passes, and the guard is gone.
mut("F-156-soname", "consumer", "killed",
    (CM, "        SOVERSION ${PROJECT_VERSION_MAJOR}.${PROJECT_VERSION_MINOR}\n", ""),
    why="the shared library's soname is unversioned again (cp2a-a-5, cp2b-b-10); check shared")
# F-160, MinGW (D20: no MinGW build here; the check is a clang MinGW-target configure).
mut("F-160-mingw", "consumer", "killed", (CM, "    if(NOT MINGW)\n", "    if(TRUE)   # MUTANT\n"),
    why="a MinGW Debug build defaults to ASan+UBSan, which MinGW's GCC cannot link (cp2b-b-6); check mingw")

# ---- cp2b-fix-c (CP2b fix-up, round 2: the fresh verifier's cp2b-v-2 to cp2b-v-5) ----------------------------------
# A parent's FORTIFY level, a packager's stack protector (F-202, cp2b-v-4): consumer check fortify.
mut("F-202-parent", "consumer", "killed",
    (CM, "        set(CMAKE_REQUIRED_DEFINITIONS ${defs} ${opts})\n",
     '        set(CMAKE_REQUIRED_DEFINITIONS "")   # MUTANT\n'),
    why="the probe reads the flags only: a clang parent's add_compile_definitions(_FORTIFY_SOURCE=3) ends at 2")
mut("F-202-ssp", "consumer", "killed", (CM, "    if(NOT TIMELOG_SSP_PRESET)\n", "    if(TRUE)   # MUTANT\n"),
    why="-fstack-protector-strong is always added: a packager's -fstack-protector-all becomes -strong")
mut("F-202-last", "consumer", "killed",
    (CM, ("        add_compile_options($<$<CONFIG:Release>:-U_FORTIFY_SOURCE>"
          " $<$<CONFIG:Release>:-D_FORTIFY_SOURCE=2>)\n"),
     '        string(APPEND CMAKE_C_FLAGS_RELEASE " -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=2")   # MUTANT\n'),
    why="the fallback comes before a parent's options: its -D_FORTIFY_SOURCE=1 wins on GCC and breaks clang (-Werror)")
mut("F-202-genex", "consumer", "killed",
    (CM, r'        list(FILTER CMAKE_REQUIRED_DEFINITIONS EXCLUDE REGEX "\\$<|^SHELL:")' + "\n", ""),
    why="a parent's generator expression reaches try_compile raw: the probe fails and GCC's 3 is lowered to 2")
mut("F-202-link", "consumer", "killed",   # the line before the fortify probe: the fat LTO probe has one like it
    (CM, '        set(CMAKE_TRY_COMPILE_TARGET_TYPE STATIC_LIBRARY)\n        check_c_source_compiles("#if !defined(_FORTIFY',
     '        check_c_source_compiles("#if !defined(_FORTIFY'),
    why="the probe links: a parent's --coverage breaks its link and GCC's 3 is lowered to 2")
mut("F-156-install-config", "consumer", "killed", (CM, "    if(_tl_multi_config)\n", "    if(TRUE)   # MUTANT\n"),
    why="cmake --install --config Release installs a sanitized Debug tree's archive (cp2b-v-3); check "
        "sanitized_install")
# ---- core/U7 (CP8): API and build hygiene (F-040, F-115, F-117) -------------------------------------------------------
mut("F-040", "consumer", "killed",
    (CM, "target_compile_definitions(timelog_hooks PRIVATE TL_TEST_HOOKS)\n",
     "target_compile_definitions(timelog_hooks PRIVATE TL_TEST_HOOKS)\n"
     "target_compile_definitions(timelog PRIVATE TL_TEST_HOOKS)   # MUTANT: 1.4.0's seams in every build\n"),
    why="the shipped library carries the test seams again, failpoints and counters in every build and wheel, as in "
        "1.4.0; check install")
mut("F-115", "core", "killed",
    ("core/src/maint/tl_adaptive.c", "static tl_ts_t tl__adaptive_bound(", "tl_ts_t tl__adaptive_bound("),
    build_kills="no previous prototype for tl__adaptive_bound",
    why="a helper without a prototype gets external linkage, as 1.4.0's five tl__adaptive_* did: the core target's "
        "-Wmissing-prototypes gate fails the build")
mut("F-117-format", "core", "killed", (TL, "page_bytes=%zu, memtable", "page_bytes=%d, memtable"),
    build_kills="format %d expects argument of type int",
    why="a log call's format no longer matches its argument: without tl__log's printf attribute it built and printed "
        "garbage, as 1.4.0's unchecked calls could")
# The stress scans compare handles too (F-116, cp2b-v-5): each read record carries its neighbour's handle.
_ITER_NEXT = "    tl_status_t st = tl_filter_iter_next(&it->filter, out);\n"
_NEIGHBOUR = (TL, _ITER_NEXT,
              _ITER_NEXT + "    if (st == TL_OK) { out->handle += 1; }  /* MUTANT: a neighbour's payload */\n")
mut("F-116-handle-high-volume", "core", "killed", _NEIGHBOUR, only("stress_high_volume_append_query"),
    why="the high-volume test's scan compared timestamps only (cp2b-v-5)")
mut("F-116-handle-long-running", "core", "killed", _NEIGHBOUR, only("stress_long_running_maintenance"),
    why="the long-running test's scans compared timestamps only (cp2b-v-5)")
# The Layer A rules (F-145, cp2b-v-2): test_f145_flags_column_0_typedef_and_thread_local_globals.
mut("F-145-col0", "ci", "killed", (LA, r'GLOBAL = r"^(?:\s*static\s+|(?:extern\s+)?)', r'GLOBAL = r"^(?:\s*static\s+)'),
    why="a column-0 global without static passes: tl_py_module_state_t *g = NULL;, int g = 0;")
mut("F-145-lock", "ci", "killed", (LA, r"|PyThread_type_lock\s+)", ")"),
    why="a static PyThread_type_lock, a pointer behind a typedef, passes the Layer A gate")
mut("F-145-tls", "ci", "killed",
    (LA, "(?:volatile|_Thread_local|thread_local|__thread|TL_THREAD_LOCAL)", "(?:volatile)"),
    why="a thread-local PyObject* passes: one OS thread shares it across the interpreters it runs")
mut("F-145-atomic", "ci", "killed", (LA, 'GLOBAL += r"(?:_Atomic\\s*\\(\\s*)?"', 'GLOBAL += r""'),
    why="bl-build-3: static _Atomic(PyObject *) g; passes, the binding's spelling of an atomic "
        "(test_f145_flags_column_0_typedef_and_thread_local_globals)")

# ---- bind/U3 (CP3): constructor and lifecycle ------------------------------------------------------------------------
PYC = "bindings/cpython/include/timelogpy/py_compat.h"
# F-162 is a 3.12-only defect and no suite has a 3.12 with _testcapi, so the row plants 3.12's error swallowing in the
# 3.13+ branch that the py suite compiles.
mut("F-162", "py", "killed", (PYC, "    return PyDict_GetItemStringRef(dict, key, out);",
                              "    int r = PyDict_GetItemStringRef(dict, key, out);   /* MUTANT: 3.12's PyDict_GetItemString */\n"
                              "    if (r < 0) { PyErr_Clear(); r = 0; }\n    return r;"),
    why="a config-dict lookup that fails reads as 'key absent': the passed value is dropped under MemoryError")
mut("F-011", "py", "killed", (PYT, "    p->set = PyArg_Parse(o, \"L\", &p->v);\n    return p->set || tl_py_opt_failed(p->name);",
                              "    int ok = PyArg_Parse(o, \"L\", &p->v);\n"
                              "    p->set = ok && p->v != LLONG_MIN;   /* MUTANT: the minimum int means 'omitted' */\n"
                              "    return ok || tl_py_opt_failed(p->name);"),
    why="window_origin=-2**63 (and every int64 option at its minimum) is taken for 'not passed'")
mut("F-004", "py-ft-hooks", "killed", (PYT, "    while (rc == 0 && PyDict_Next(copy, &pos, &key, &value)) {",
                                 "    while (rc == 0 && PyDict_Next(dict, &pos, &key, &value)) {   /* MUTANT: the caller's dict */"),
    why="config-dict keys validated by walking the caller's dict while another thread mutates it; py-ft-hooks: "
        "the forced seam test kills it every time, the py-ft race only most of the time (F-200)", threaded=True)
_PINS = "        (_Atomic(uint64_t)*)&ctx->pins,\n        memory_order_"
mut("F-177", "py-tsanft", "killed", (PYH, _PINS + "acquire);", _PINS + "relaxed);   /* MUTANT */"),
    why="close() reads the pin count relaxed: the engine free races the last reader's snapshot release (TSan only)")
mut("F-005", "py", "killed", (PYT, "    if (!atomic_compare_exchange_strong(&self->initializing, &idle, 1)) {",
                              "    if (0 && !atomic_compare_exchange_strong(&self->initializing, &idle, 1)) {  /* MUTANT */"),
    why="a second __init__ / reopen() (re-entrant from __index__) builds its own engine over the first one's")
mut("F-174", "py-ft-hooks", "killed", (PYT, "        TL_PY_LOCK(self);\n        if (atomic_load_explicit(&self->tl, memory_order_acquire) == NULL) {\n",
                                       "        if (atomic_load_explicit(&self->tl, memory_order_acquire) == NULL) {   /* MUTANT: no lock */\n"),
    (PYT, "        TL_PY_UNLOCK(self);\n        tl_py_handle_ctx_decref(left);", "        tl_py_handle_ctx_decref(left);"),
    why="close() on a finalizer-closed log detaches its kept handle_ctx without core_lock; the incref seam test kills it",
    threaded=True)
mut("F-154", "py", "killed", (PYT, "    return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE,\n        \"could not start the background",
                              "    return TL_PY_RAISE_STATUS_FMT(self, TL_EINTERNAL,   /* MUTANT: SystemError */\n"
                              "        \"could not start the background"),
    why="a maintenance thread the OS refuses surfaces as SystemError instead of TimelogError")

# ---- facade/ts-argument-policy (CP3): one timestamp policy (F-015), the ts= keyword (F-123) -------------------------
mut("F-015", "py", "killed", (PYT, "    if (tl_py_coerce_ts(args[0], out1) < 0) {",
                              "    if ((*out1 = PyLong_AsLongLong(args[0])) == -1 && PyErr_Occurred()) {   /* MUTANT */"),
    why="the query and delete methods parse their timestamp with 1.4.0's PyLong_AsLongLong: True reads as 1")
mut("F-123", "py", "killed", (PYT, "        if (ts_kw != NULL && ts_kw != Py_None) {  /* F-123: a second timestamp */",
                              "        if (0 && ts_kw != NULL) {   /* MUTANT */"),
    why="append(ts, obj, ts=X) ignores ts=X and stores the record at ts")

# ---- facade/views-ts-max (CP3): unbounded span queries reach TL_TS_MAX (F-010) -------------------------------------
_PSI = "core/src/query/tl_pagespan_iter.c"
mut("F-010", "core", "killed", (_PSI, "    bool t2_unbounded = (flags & TL_PAGESPAN_T2_UNBOUNDED) != 0;",
                                "    bool t2_unbounded = false;   /* MUTANT */"),
    why="the iterator reads t2 when told not to; no record at TL_TS_MAX is involved any more "
        "(f010_pagespan_t2_unbounded_does_not_read_t2)")
# F-010-py retired by core/U6 (D5): with no record at TL_TS_MAX, the binding dropping the open end passes
# t2 = TL_TS_MAX, which yields the same rows: an equivalent mutant.
# The oracle reaches the flag: fuzz_ops' pagespan check runs [a, +inf) with t2 = a after each [a, b) (plan-c-6).
mut("F-010-oracle", "oracle", "killed", (_PSI, "                if (!it->t2_unbounded && seg->min_ts >= it->t2) {",
                                         "                if (seg->min_ts >= it->t2) {   /* MUTANT */"),
    why="the L1 scan stops at t2, leaving later segments out; no record at TL_TS_MAX is involved any more "
        "(fuzz_ops: pagespan [a, +inf), t2 unread)")

# ---- bind/U7 (CP4): pin_lock and live_lock wait attached (F-167); the dead try-lock (F-101 item 1) ----------------
_SPIN = "#define TL_PY_MUTEX_LOCK(m)   tl_py_mutex_lock(m)\n#define TL_PY_MUTEX_UNLOCK(m) tl_py_mutex_unlock(m)\n"
mut("F-167", "py-ft-hooks", "killed", (PYC, _SPIN, "#define TL_PY_MUTEX_LOCK(m)   PyMutex_Lock((PyMutex*)&(m)->held)   "
                                       "/* MUTANT: v1.4.0's PyMutex */\n"
                                       "#define TL_PY_MUTEX_UNLOCK(m) PyMutex_Unlock((PyMutex*)&(m)->held)\n"),
    why="pin_lock waits detached again: a daemon frozen at exit owns it and the teardown hook hangs", threaded=True)
mut("F-101-trylock", "py", "killed", (PYC, _SPIN, _SPIN + "static inline int tl_py_mutex_trylock(tl_py_mutex_t* m)   "
                                      "/* MUTANT: the dead helper */\n{\n    uint8_t expected = _Py_UNLOCKED;\n"
                                      "    if (!_Py_atomic_compare_exchange_uint8(&m->_bits, &expected, _Py_LOCKED)) {\n"
                                      "        return 0;\n    }\n    return 1;\n}\n"),
    build_kills="has no member named '_bits'",  # GCC quotes the names with the locale's quote marks
    why="the dead try-lock that pokes PyMutex._bits is back (it no longer compiles: no PyMutex)")

# ---- bind/U8 (CP4): the op token (F-002), one core_lock hold per write (F-173), the backpressure wait outside
# core_lock (F-003). Their seam tests (test_concurrency_stalls.py, test_ft_deadlocks.py) run in py-ft-hooks.
mut("F-002", "py-ft-hooks", "killed",
    (PYT, "    PyThread_acquire_lock(self->op_lock, 1);\n    TL_PY_UNLOCK(self);\n}",
     "    PyThread_acquire_lock(self->op_lock, 1);\n}   /* MUTANT: core_lock stays held across the long call */"),
    (PYT, "    atomic_store_explicit(&self->op_busy, 0, memory_order_release);\n    PyThread_release_lock(self->op_lock);\n",
     ("    atomic_store_explicit(&self->op_busy, 0, memory_order_release);\n    PyThread_release_lock(self->op_lock);\n"
      "    PyThread_release_lock(self->core_lock);   /* MUTANT */\n")),
    why="a long engine call holds core_lock, detached, for its whole run: every read waits for it "
        "(test_f002_readers_do_not_wait_for_a_long_engine_call)", threaded=True)
mut("F-002-exclusion", "py-ft-hooks", "killed",
    (PYT, "        if (!atomic_load_explicit(&self->op_busy, memory_order_acquire)) {\n            return 0;\n        }",
     "        if (1) {   /* MUTANT: writes overlap long calls */\n            return 0;\n        }"),
    why="a write runs while another thread's flush is inside the engine, against the engine's single-writer rule "
        "(test_f002_a_writer_waits_for_a_long_call_detached)", threaded=True)
_GROW = "    for (int grow = 0;; grow = 1) {"
mut("F-173", "py-ft-hooks", "killed",
    (PYT, _GROW, "    tl_py_handle_ctx_decref(tl_py_acquire_owned_handle_ctx(self));   /* MUTANT: a hold of its own */\n" + _GROW),
    why="a write takes core_lock twice, its registration in a hold of its own as in 1.4.1 "
        "(test_f173_one_core_lock_hold_per_write)")
mut("F-173-grow", "py-ft-hooks", "killed",
    (PYT, _GROW, "    for (int grow = 1;; grow = 1) {   /* MUTANT: the rehash runs under core_lock */"),
    why="a write that grows the live table rehashes it, O(live), inside its core_lock hold "
        "(test_f173_one_core_lock_hold_per_write: the first insert takes core_lock once, not twice)")
mut("F-003", "py-ft-hooks", "killed",
    (PYT, "    cfg.sealed_wait_ms = 0;\n", "    /* MUTANT: the engine waits inside the write call, attached, under core_lock */\n"),
    why="a write waits for backpressure relief inside the engine call: a collection waits for it "
        "(test_f003_a_backpressure_wait_stalls_no_other_thread)", threaded=True)
mut("F-003-lock", "py-ft-hooks", "killed",
    (PYT, ("    tl_py_begin_long_op_locked(self);\n\n    Py_BEGIN_ALLOW_THREADS\n"
           "    st = tl_wait_backpressure(tl, wait_ms) == TL_OK ? TL_OK : TL_EBUSY;\n    tl_py_end_long_op(self);\n"),
     ("    Py_BEGIN_ALLOW_THREADS\n    st = tl_wait_backpressure(tl, wait_ms) == TL_OK ? TL_OK : TL_EBUSY;\n"
      "    TL_PY_UNLOCK(self);   /* MUTANT: the wait holds core_lock */\n")),
    why="the backpressure wait runs detached but holds core_lock: a read waits for it "
        "(test_f003_a_backpressure_wait_stalls_no_other_thread)", threaded=True)


# ---- perf/ooo-sort (CP5): the OOO head sort is an in-tree merge sort (F-166) ----------------------------------------
RV = "core/src/internal/tl_recvec.c"
mut("F-166-tiebreak", "core", "killed", (RV, "    return s[a] <= s[b];", "    return true;   /* MUTANT */"),
    why="equal (ts, handle) records keep their input order instead of seq order")
mut("F-166-skip-check", "core", "killed",
    (RV, "!recseq_le(r, s, mid - 1, mid)", "!recseq_le(r, s, lo, mid)   /* MUTANT */"),
    why="a merge is skipped when the runs' first records are in order, so the output is unsorted")
mut("F-166-tail", "core", "killed",
    (RV, "memcpy(&r2[k], &r[j], (hi - j) * sizeof(*r));", "memcpy(&r2[k], &r[j], 0);   /* MUTANT */"),
    why="the right run's remaining records are never copied")
mut("F-166-order-oracle", "oracle", "killed",
    (RV, "!recseq_le(r, s, mid - 1, mid)", "!recseq_le(r, s, lo, mid)   /* MUTANT */"),
    why="the head sort leaves out-of-order runs unsorted: reads over them miss records")
mut("F-166-pairing-oracle", "oracle", "killed",
    (RV, "                    s2[k++] = s[t];", "                    s2[k] = s[k]; k++;   /* MUTANT */"),
    why="a merged record gets the seq of another record, so deletes apply to the wrong records")

# ---- perf/intervals-splice (CP5): F-048, the tombstone insert as one splice ------------------------------------------
mut("F-048", "core", "killed", (IV, "        iv->len = iv->len - k + n;\n    }",
                                "        iv->len = iv->len - k + n;\n"
                                "        st = tl_intervals_validate(iv) ? st : TL_EINTERNAL;   /* MUTANT */\n    }"),
    why="every insert walks the whole set again, O(T) as v1.4.0's coalesce; the walk's result is used, since -Og "
        "drops a discarded call to it (f048_splice_cost_is_flat)")
_LO = (IV, "        if (!iv->data[mid].end_unbounded && iv->data[mid].end < t1) {")
mut("F-048-merge", "core", "killed", (*_LO, "        if (!iv->data[mid].end_unbounded && iv->data[mid].end <= t1) {   /* MUTANT */"),
    why="the splice skips the neighbour ending at t1, so it stays apart from a new piece with its seq "
        "(ds_intervals_coalesce_adjacent, f048_splice_matches_cell_model; the engine's deletes never share a seq, so "
        "the oracle cannot see it)")
mut("F-048-oracle", "oracle", "killed", (*_LO, "        if (iv->data[mid].start < t1) {   /* MUTANT */"),
    why="the splice finds its first interval by start: the one straddling t1 escapes the union")

# ---- perf/ooo-head-sink (CP5): the OOO head flush drops into a sink (F-046); an unsorted batch reserves each share,
# and a head a batch left far above its chunk size is freed (F-157 parts a and b) ----------------------------------
MT = "core/src/delta/tl_memtable.c"
mut("F-046", "core", "killed", (MT, "    if (st == TL_OK && n_drop > 0) {\n",
                                "    if (st == TL_OK && n_drop > 0 && !required) {   /* MUTANT: the 1.4.0 gate */\n"
                                "        tl__free(mt->alloc, copy_seqs);\n        tl__free(mt->alloc, copy);\n        return TL_OK;\n"
                                "    }\n    if (st == TL_OK && n_drop > 0) {\n"),
    why="the opportunistic head flush is skipped while a newer tombstone covers a head record: the head grows and every "
        "append rescans it (f046_head_flush_runs_past_a_covering_tombstone)")
mut("F-046-undo", "core", "killed", (MT, "            mt->pending_drops.len = drops_len;   /* undo this flush's drops */\n", ""),
    why="a head flush that fails after filling the sink keeps its drops, so the seal reports them twice "
        "(f046_failed_head_flush_leaves_no_drop)")
mut("F-046-oracle", "oracle", "killed",
    (MT, "            if (tl_intervals_cursor_max_seq(&cur, copy[i].ts) > copy_seqs[i]) {",
     "            if (tl_intervals_cursor_max_seq(&cur, copy[i].ts) > (required ? copy_seqs[i] : 0)) {   /* MUTANT */"),
    why="the opportunistic head flush also drops a record written after the tombstone that covers it")
mut("F-157", "core", "killed", (MT, "    if (mt->ooo_head.cap > 2 * mt->ooo_chunk_records) {", "    if (0) {   /* MUTANT */"),
    why="an emptied OOO head keeps the capacity a batch gave it: 41 B/record after flush and compaction "
        "(f157_unsorted_batch_memory)")
mut("F-157-reserve", "core", "killed", (MT, "st = memtable_run_reserve(mt, run_len + n_run);",   # re-anchored by run-sharing
                                        "st = memtable_run_reserve(mt, run_len + n);   /* MUTANT */"),
    why="an unsorted batch reserves itself in the active run as well as in the OOO head: peak 90 B/record, 33 after "
        "the batch (f157_unsorted_batch_memory)")

# ---- facade/extend-contract (CP3): validate first (F-007), invalid timestamps (F-019), skip counts (F-128), facade
# overheads (F-107), the raw extend item parse (F-099), and F-133 item 9 (its spec puts it in this unit) ------------
PYF = "python/timelog/__init__.py"
mut("F-007", "py", "killed", (PYF, "        if sized:\n            pairs = list(pairs)\n            if not done:\n"
                                   "                raise MemoryError(\"extend(): the input's check ended early; nothing was stored\")\n"
                                   "            if len(pairs) + done[0] != n:\n"
                                   "                raise ValueError(_LENGTH.format(n, len(pairs) + done[0]))\n"
                                   "            pairs = _chain(_floor_kept(self, floor), pairs)\n"
                                   "        return iter(pairs) if sized else pairs\n",
                              "        return pairs   # MUTANT: a sized input is stored while it is checked\n"),
    why="a sized extend() input is committed while it is validated: a bad row keeps floor(k/1024)*1024 rows")
mut("F-007-note", "py", "killed", (PYT, "    PyObject* own = committed > 0\n",
                                   "    PyObject* own = 0 && committed > 0   /* MUTANT */\n"),
    kills="test_f007_iterator_error_after_a_commit_carries_the_committed_count",
    why="an error that stops extend() after a commit does not say how many records were committed")
# F-019: re-expressed by extend-like-append, re-anchored by core/U6 (D5 added a second "if not insert_on_error:")
mut("F-019", "py", "killed", (PYF, "                    except (TypeError, OverflowError):\n"
                                   "                        if not insert_on_error:\n",
                              "                    except (TypeError, OverflowError):\n"
                              "                        if insert_on_error is False:   # MUTANT: the default skips again\n"),
    why="a default extend() skips a row whose timestamp append() rejects (owner D2; "
        "test_f019_extend_raises_what_append_raises)")
mut("F-128", "py", "killed", (PYF, "        finally:\n            if skipped:\n",
                              "        except BaseException:   # MUTANT: counted only at exhaustion\n            raise\n"
                              "        else:\n            if skipped:\n"),
    why="extend_skipped and the skip warning are lost when a later row aborts extend()")
mut("F-107", "py", "killed", (PYF, "        __setitem__ = _CTimelog.append\n",
                              "        def __setitem__(self, ts, obj):   # MUTANT: a Python layer again\n"
                              "            _CTimelog.append(self, _coerce_ts(ts), obj)\n"),
    why="log[ts] = obj runs through a Python method instead of the C append")
mut("F-099", "py", "killed", (PYT, "    if (tl_py_coerce_ts(PyTuple_GET_ITEM(pair, 0), ts) < 0 ||",
                              "    if ((tl_py_coerce_ts(PyTuple_GET_ITEM(pair, 0), ts) < 0 && (PyErr_Clear(),   /* MUTANT */\n"
                              "         tl_py_coerce_ts(PyTuple_GET_ITEM(pair, 0), ts) < 0)) ||"),
    why="raw extend clears an item's conversion error and converts it a second time")
mut("F-133-item9", "py", "killed", (PYF, "            if isinstance(objects, (str, bytes, bytearray)):",
                                    "            if False:   # MUTANT"),
    why="extend(timestamps, 'ab') stores one record per character")

# ---- facade/extend-like-append (CP3, owner D2 and D3 of 26 Oct): an iterator streams up to its bad row (F-007 under
# D3); insert_on_error, which 2.0 removes, warns. F-019's row above is re-expressed for the new default --------------
mut("F-007-stream", "py", "killed", (PYF, "        return iter(pairs) if sized else pairs\n",
                                     "        return iter(list(pairs))   # MUTANT: every input is read whole\n"),
    why="extend() reads an iterator whole before storing it; D3 streams it, so a bad row keeps the chunks before it "
        "(test_f007_an_iterator_streams_up_to_its_invalid_timestamp)")
mut("F-019-deprecated", "py", "killed", (PYF, "        if insert_on_error is not None:\n            warnings.warn(",
                                         "        if False:   # MUTANT: no warning\n            warnings.warn("),
    why="extend(insert_on_error=...) is accepted without a DeprecationWarning, though 2.0 removes the keyword "
        "(test_f019_insert_on_error_true_skips_with_a_deprecation_warning)")

# ---- perf/manifest-and-rebase (CP5): sorted builder validation (F-047), publish rebase (F-044) ----------------------
mut("F-047", "core", "killed",
    (MS, "    return len > 0 && bsearch(&seg, arr, len, sizeof(*arr), compare_seg_addr) != NULL;",
     "    for (size_t i = 0; i < len; i++) {   /* MUTANT: v1.4.0's linear membership */\n"
     "        if (arr[i] == seg) return true;\n    }\n    return false;"),
    why="builder membership is a linear scan again: O(n^2) per remove-and-re-add (f047_builder_cost_is_flat)")
mut("F-044", "core", "killed",  # re-anchored by cp5-fix-a: the rebase is in the publish loop; publish-first: it leaves
    # through publish_unlock_flush, or the request it never lowers would hang every later flush (F-214)
    (CMP, "        tl_manifest_t* live = tl_manifest_acquire(tl->manifest);\n        TL_UNLOCK_WRITER(tl);\n"
          "        tl_manifest_release(new_manifest);\n        tl_manifest_release(ctx->base_manifest);\n"
          "        ctx->base_manifest = live;\n",
     "        TL_UNLOCK_WRITER(tl);   /* MUTANT: v1.4.0's strict publish, the merge never lands */\n"
     "        publish_unlock_flush(tl);\n        tl_manifest_release(new_manifest);\n        return TL_EBUSY;\n"),
    why="publish discards the merge after any flush instead of rebasing (f044_publish_rebases_over_a_flush)")
mut("F-044-presence", "core", "killed", (MS, "    return (found == remove_len) ? TL_OK : TL_EINVAL;", "    return TL_OK;   /* MUTANT */"),
    why="a rebased publish skips the presence check: the second of two compactors publishes over inputs the first "
        "took (f044_conflicting_publish_is_refused; the oracle has one compactor and cannot see it)")
# F-044-order retired by F-350: its mutant, L0 additions appended, is now the code; F-350-sort puts its loop back.
L0ADD = "            m->l0[m->n_l0++] = tl_segment_acquire(mb->add_l0[i]);"
mut("F-350", "core", "killed",
    (MS, L0ADD, "            for (uint32_t k_ = m->n_l0++; k_ > 0; k_--) m->l0[k_] = m->l0[k_ - 1];   /* MUTANT */\n"
                "            m->l0[0] = tl_segment_acquire(mb->add_l0[i]);"),
    why="an L0 addition goes before the kept segments: a capped compaction retires a delete ahead of the rows it "
        "covers (f350_builder_keeps_l0_in_publication_order)")
mut("F-350-sort", "core", "killed",
    (MS, L0ADD, "            tl_segment_t* seg_ = mb->add_l0[i];   /* MUTANT: F-044's placement by generation */\n"
                "            uint32_t pos_ = m->n_l0++;\n"
                "            while (pos_ > 0 && (uint32_t)(m->l0[pos_ - 1]->generation - seg_->generation - 1u) < "
                "UINT32_MAX / 2) {\n"
                "                m->l0[pos_] = m->l0[pos_ - 1];\n                pos_--;\n            }\n"
                "            m->l0[pos_] = tl_segment_acquire(seg_);"),
    why="the builder places an L0 addition by generation again: a delete flushed more than 2^31 generations after its "
        "rows goes first, and a capped step brings the rows back "
        "(f350_capped_compaction_keeps_a_delete_past_half_the_generation_range, "
        "f350_builder_keeps_l0_in_publication_order)")
mut("F-350-validate", "core", "killed",
    (MS, "        if (m->l0[i]->level != TL_SEG_L0) {\n            return false;\n        }\n",
     "        if (m->l0[i]->level != TL_SEG_L0) {\n            return false;\n        }\n"
     "        if (i > 0 && (uint32_t)(m->l0[i]->generation - m->l0[i - 1]->generation) > UINT32_MAX / 2) {\n"
     "            return false;   /* MUTANT: F-197's check of the generation step */\n        }\n"),
    why="tl_validate reads L0 order off the generation again and calls a healthy log corrupt "
        "(f350_validate_accepts_l0_half_the_generation_range_apart)")
mut("F-044-drops", "core", "killed",
    (CMP, "        ctx->base_manifest = live;\n",
     "        ctx->base_manifest = live;\n        ctx->dropped_len = 0;   /* MUTANT: the rebase discards the merge's drops */\n"),
    why="a rebased publish loses the merge's deferred drop callbacks: the records it deleted are never reported, so "
        "the binding keeps their payloads until close() (f044_publish_rebases_over_a_flush)")

# ---- cp5-fix-a (CP5 fix-up a): the compaction publish holds flush_mu (CP5-A-1, F-044); the manifest builder's in-tree
# sort and L1 merge (CP5-A-4, F-047); the guards of the sort fixes (CP5-A-3, F-166) -------------------------------------
mut("F-044-flush-mu", "core", "killed",  # re-anchored by publish-first: no request either (F-214), as at 3b91e01
    (CMP, "    TL_LOCK_FLUSH(tl);\n    tl_manifest_t* new_manifest = NULL;", "    tl_manifest_t* new_manifest = NULL;   /* MUTANT */"),
    (CMP, "    tl_atomic_fetch_add_u32(&tl->publish_waiting, 1, TL_MO_SEQ_CST);\n", ""),
    (CMP, "    tl_atomic_fetch_sub_u32(&tl->publish_waiting, 1, TL_MO_SEQ_CST);\n    tl_cond_broadcast(&tl->publish_done);\n"
          "    TL_UNLOCK_FLUSH(tl);\n", "    (void)tl;   /* MUTANT */\n"),
    why="the publish takes no flush_mu: a flush lands between each build and its compare, and an application that "
        "flushes faster than a manifest build starves compaction (f044_flush_in_the_publish_window_waits)")
mut("F-047-resort", "core", "killed",
    (MS, "        TL_ASSERT(mb->add_l1_len == 0);\n    }\n",
     "        TL_ASSERT(mb->add_l1_len == 0);\n    }\n"
     "    tl__sort((void*)m->l1, m->n_l1, sizeof(*m->l1), compare_l1_by_window_start);   /* MUTANT: 1.4.0's re-sort */\n"),
    why="every build sorts the whole L1 array again: O(B log B) per flush with B L1 segments "
        "(f047_build_merges_l1_instead_of_sorting)")
mut("F-047-insertion", "core", "killed",
    ("core/src/internal/tl_sort.h", "    unsigned char* a = (unsigned char*)base;\n    size_t start = n / 2;",
     "    unsigned char* a = (unsigned char*)base;\n"
     "    for (size_t i = 1; i < n; i++) {   /* MUTANT: an insertion sort, O(n^2) */\n"
     "        for (size_t j = i; j > 0 && cmp(a + (j - 1) * size, a + j * size) > 0; j--) {\n"
     "            tl__sort_swap(a + (j - 1) * size, a + j * size, size);\n        }\n    }\n"
     "    n = 0;\n    size_t start = n / 2;"),
    why="the builder's in-tree sort is quadratic; the results are the same (f166_in_tree_sorts_make_n_log_n_comparisons)")
# The oracle reaches both builder paths: every flush and compaction publishes through them (CP5-V-5).
mut("F-047-merge-oracle", "oracle", "killed",
    (MS, "            while (j < mb->add_l1_len && mb->add_l1[j]->window_start < seg->window_start) {",
     "            while (0 && j < mb->add_l1_len && mb->add_l1[j]->window_start < seg->window_start) {   /* MUTANT */"),
    why="the L1 additions land after the base: the release-mode overlap check refuses the publish")
mut("F-047-heap-oracle", "oracle", "killed",
    ("core/src/internal/tl_sort.h", "cmp(a + child * size, a + (child + 1) * size) < 0",
     "cmp(a + child * size, a + (child + 1) * size) > 0   /* MUTANT */"),
    why="the heap sort leaves lists unsorted: the builder's bsearch and L1 merge fail")
mut("F-166-insertion", "core", "killed",
    (RV, "    for (size_t width = 1; width < n; width *= 2) {",
     "    for (size_t a = 1; a < n; a++) {   /* MUTANT: an insertion sort, O(n^2) */\n"
     "        for (size_t b = a; b > 0 && (cmps++, !recseq_le(r, s, b - 1, b)); b--) {\n"
     "            tl_record_t tr = r[b]; r[b] = r[b - 1]; r[b - 1] = tr;\n"
     "            tl_seq_t tq = s[b]; s[b] = s[b - 1]; s[b - 1] = tq;\n        }\n    }\n"
     "    for (size_t width = n; width < n; width *= 2) {"),
    why="the out-of-order head sort is quadratic; the results are the same (f166_in_tree_sorts_make_n_log_n_comparisons)")
mut("F-166-qsort", "ci", "killed",
    (MS, "    tl__sort((void*)arr, len, sizeof(*arr), compare_seg_addr);",
     "    qsort((void*)arr, len, sizeof(*arr), compare_seg_addr);   /* MUTANT */"),
    why="core/src calls the C library's qsort again: its worst case and glibc's hidden buffer are the platform's "
        "(test_f166_core_src_calls_no_qsort, the static leg's rule)")

# ---- bind/U5 (CP3): GC and context-manager lifecycle (F-097, F-098) --------------------------------------------------
mut("F-097", "py", "killed", (PYT, "    (void)pytimelog_close_no_raise(self, 1, 0);\n    tl_py_timelog_drop_handle_ctx(self);",
                              "    if (!self->closed && self->tl != NULL) {   /* MUTANT: 1.4.0 leaves an open log alone */\n"
                              "        return 0;\n    }\n    tl_py_timelog_drop_handle_ctx(self);"),
    why="tp_clear leaves an open log alone: a garbage cycle through a subclass with __del__ and a tuple payload leaks "
        "the log and its worker thread")
mut("F-098", "py", "killed", (PYT, "        PyErr_Clear();\n        (void)pytimelog_close_no_raise(self, 1, 1);\n",
                              "        PyErr_Clear();   /* MUTANT: the log stays open */\n"),
    why="__exit__ clears close()'s error after a raising body and leaves the log open, its worker alive")

# ---- bind/U4 (CP3): small binding fixes (F-009, F-013, F-096, F-101 items 2 and 4) -----------------------------------
_PSO = "bindings/cpython/src/py_span_objects.c"
mut("F-009", "py", "killed",
    (_PSO, "    } else if (index < 0 || index >= (Py_ssize_t)span->len) {",
     "    } else if ((index < 0 && (index += (Py_ssize_t)span->len) < 0) || index >= (Py_ssize_t)span->len) {   "
     "/* MUTANT: len() added again */"),
    why="the objects view adds len() to a negative index CPython already adjusted: view[-4] of 3 is view[-1] "
        "(test_f009_objects_view_negative_index_out_of_range_raises)")
mut("F-013", "py", "killed", (_PSO, "    if (self->view == NULL || self->exhausted) {",
                              "    if (self->view == NULL) {   /* MUTANT: exhaustion not latched */"),
    why="an exhausted objects-view iterator raises ValueError once its span closes "
        "(test_f013_exhausted_objects_iterator_stays_exhausted_after_close)")
mut("F-096", "py", "killed", ("bindings/cpython/src/py_iter.c", "    Py_ssize_t cap = n < 4096 ? n : 4096;",
                              "    Py_ssize_t cap = n;   /* MUTANT: 1.4.0 preallocates n slots */"),
    why="next_batch(n) preallocates n slots: 160 MB for next_batch(10**7) on 3 rows, MemoryError for sys.maxsize "
        "(test_f096_next_batch_allocates_for_the_rows_it_returns)")
mut("F-101-nd-strides", "py", "killed",
    ("bindings/cpython/src/py_span.c", "        if ((flags & PyBUF_STRIDES) == PyBUF_STRIDES) {",
     "        if (flags & PyBUF_STRIDES) {   /* MUTANT: PyBUF_ND alone gets strides */"),
    why="a PyBUF_ND buffer request gets strides it did not ask for (C f101_nd_buffer_has_no_strides)")
mut("F-101-new-closed", "py", "killed",
    (PYT, "    return PyBool_FromLong(\n        atomic_load_explicit(&self->closed, memory_order_acquire) ||\n"
          "        atomic_load_explicit(&self->tl, memory_order_acquire) == NULL ||\n",
     "    return PyBool_FromLong(\n        atomic_load_explicit(&self->closed, memory_order_acquire) ||   "
     "/* MUTANT: no engine reads as open */\n"),
    why="Timelog.__new__(Timelog), which has no engine, reports closed=False "
        "(test_f101_uninitialised_instance_reports_closed)")

# ---- python-tests-that-can-fail (CP3): F-066, F-067; F-070 and F-143 are the gil-used and decref-under-lock rows ------
mut("F-066", "py", "killed",
    ("pyproject.toml", '    "error::pytest.PytestUnhandledThreadExceptionWarning",\n', ""),
    why="an exception in a thread only warns, so a failed assert in a reader thread passes its test; killed by "
        "test_f066_thread_and_unraisable_exceptions_fail_the_run")
# The review's two read mutants (R/verify-codex-ci/ft/mut_plugin.py, MUT=empty and MUT=wrong), confined to threads other
# than the main one: only the threaded read stress can see them, which v1.4.0's version did not.
_OFF_MAIN = '__import__("threading").current_thread() is not __import__("threading").main_thread()'
_SLICE = "            return _slice_to_iter(self, key)\n"
mut("F-067-empty", "py-ft", "killed",
    (PYF, "        return self.page_spans(_coerce_ts(t1), _coerce_ts(t2), kind=kind)\n",
     f"        if {_OFF_MAIN}:   # MUTANT\n            t1 = t2 = 0\n"
     "        return self.page_spans(_coerce_ts(t1), _coerce_ts(t2), kind=kind)\n"),
    (PYF, _SLICE, f"            if {_OFF_MAIN}:   # MUTANT\n                key = slice(0, 0)\n" + _SLICE),
    why="views() and slices return nothing in a reader thread; killed by test_f067_readers_check_their_rows_while_gc_"
        "runs")
mut("F-067-garbage", "py-ft", "killed",
    (PYF, _SLICE, f"            if {_OFF_MAIN}:   # MUTANT\n                return iter([(-1, object())] * 3)\n" + _SLICE),
    why="slices return three garbage rows in a reader thread; killed by test_f067_readers_check_their_rows_while_gc_"
        "runs")

# ---- perf/selection-and-first-window (CP5): L1 selection by what the merge changes (F-045) --------------------------
mut("F-045", "core", "killed",
    (CMP, "                if (!iv->end_unbounded && l1->min_ts >= iv->end) {\n                    break;\n                }\n", ""),
    why="an input tombstone selects every L1 segment from its start on: a cutoff next to fresh appends rewrites the "
        "retained history again (f045_cutoff_selects_only_covered_windows)")
mut("F-045-records-oracle", "oracle", "killed",
    (CMP, "            tl_segment_iter_seek(&it, w_end);\n", "            break;   /* MUTANT */\n"),
    why="only the first window of each input L0 segment selects its L1 segment: the merge emits a second segment "
        "for a window it did not select and the publish fails (TL_EINVAL)")
mut("F-045-tombs-oracle", "oracle", "killed",
    (CMP, "                if (iv->max_seq > tl_segment_applied_seq(l1)) {",
     "                if (0 && iv->max_seq > tl_segment_applied_seq(l1)) {   /* MUTANT */"),
    why="an input tombstone selects no L1 segment: the records it deletes come back once the merge consumes it")
# The default window from the data (CP6d commit 2): a log without an explicit window_size picks, as one with
# target_records does. D6's widening, D31's small first compaction and F-205's window count went with it, and their rows
# (F-104-cap, F-104-evidence, F-104-freeze-oracle, F-104-small-alone, F-104-small-oracle, F-205-stop-oracle) retired; the
# names F-104, F-104-small and F-205 now plant the same findings in the picker.
mut("F-216", "core", "killed",
    (CMP, "                (tl->config.window_size == 0 || tl->config.adaptive.target_records > 0);",
     "                (tl->config.adaptive.target_records > 0);   /* MUTANT: the default keeps one hour in the unit */"),
    only("f216_the_unit_does_not_change_the_segments"),
    why="the default window stays one hour in time_unit: hourly data as ns integers takes 20,000 L1 segments "
        "(f216_the_unit_does_not_change_the_segments)")
mut("F-216-py", "py", "killed",
    (CMP, "                (tl->config.window_size == 0 || tl->config.adaptive.target_records > 0);",
     "                (tl->config.adaptive.target_records > 0);   /* MUTANT: the default keeps one hour in the unit */"),
    why="the same through bulk_append (test_f216_ns_and_ms_get_the_same_segments)")
# F-213 (CP6d commit 4): the six adaptive settings that do nothing since 1.5 warn.
mut("F-213", "py", "killed",
    (PYF, "_DEAD = (\"alpha\", \"warmup_flushes\", \"stale_flushes\", \"hysteresis_pct\", \"failure_backoff_threshold\",\n"
          "         \"failure_backoff_pct\")",
     "_DEAD: tuple[str, ...] = ()   # MUTANT: the dead keys warn nothing"),
    why="adaptive={'alpha': ...} warns nothing and adaptive_alpha warns only F-124's text "
        "(test_f213_old_adaptive_settings_warn_and_change_nothing)")
mut("F-213-iter", "py", "killed",
    (PYF, "    dead = [key for key in _DEAD if key in group] if isinstance(group, dict) else []",
     "    dead = [key for key in group if key in _DEAD] if isinstance(group, dict) else []   # MUTANT: iterates it"),
    why="the dead-key scan iterates the caller's adaptive dict: a thread changing it during the constructor raises "
        "RuntimeError (test_f213_the_dead_key_scan_never_iterates_the_callers_dict; on 3.14t also "
        "test_f004_config_dict_mutated_during_construction)")
mut("F-213-reopen", "py", "killed",
    (PYF, "        self._open({**self._options, **_fold_deprecated(changes, self._options)})",
     "        Timelog.__init__(self, **{**self._options, **_fold_deprecated(changes, self._options)})   # MUTANT"),
    why="cp6d-b-3: reopen() folds the stored options again, so a dead key the log was opened with warns once more: "
        "reopen() and configure(memtable_max_bytes=...) warn once, reopen(adaptive_alpha=...) twice "
        "(test_f213_reopen_warns_once_and_arms_the_unit_warning)")
# F-216's unit warning (CP6d commit 3): once per log opened without time_unit, above the ms value of 9999-12-31.
mut("F-216-warn", "py", "killed",
    (PYT, "static inline int tl_py_unit_check(PyTimelog* self, long long ts, int stacklevel)\n{\n",
     "static inline int tl_py_unit_check(PyTimelog* self, long long ts, int stacklevel)\n{\n"
     "    return 0;   /* MUTANT: no unit warning */\n"),
    why="ns timestamps without time_unit never warn (test_f216_ns_timestamps_warn_once_at_the_callers_line)")
mut("F-216-warn-stream", "py", "killed",
    (PYT, "        if (tl_py_unit_check(self, ts_ll, 2) < 0) {   /* 2: past the facade's extend */",
     "        if (0) {   /* MUTANT: the streaming extend never checks */"),
    why="the facade's extend() never warns (test_f216_ns_timestamps_warn_once_at_the_callers_line[extend_pairs])")
mut("F-216-warn-tuple", "py", "killed",
    (PYT, "            if (tl_py_unit_check(self, ts_ll, 1) < 0) {\n                goto error_seq;",
     "            if (0) {   /* MUTANT: the tuple path never checks */\n                goto error_seq;"),
    why="_CTimelog.extend(log, list) never warns (test_f216_ns_timestamps_warn_once_at_the_callers_line"
        "[extend_tuple])")
mut("F-216-warn-unit", "py", "killed",
    (PYT, "    atomic_store_explicit(&self->unit_hint, time_unit_set ? 0 : 1, memory_order_relaxed);",
     "    atomic_store_explicit(&self->unit_hint, 1, memory_order_relaxed);   /* MUTANT: armed with time_unit too */"),
    why="a log opened with time_unit='ms' warns about ns data (test_f216_no_unit_warning_when_time_unit_was_passed)")
mut("F-216-warn-sentinel", "py", "killed",
    (PYT, "#define TL_PY_UNIT_BOUND 253402300799999LL",
     "#define TL_PY_UNIT_BOUND 100000000000000LL   /* MUTANT: the bound at 10^14 */"),
    why="ms data up to 9999-12-31 warns (test_f216_no_unit_warning_when_time_unit_was_passed)")
# F-216-warn-max retired by core/U6 (D5): a write at TL_TS_MAX raises before the unit check, so its exemption went.
mut("F-104", "core", "killed",
    (CMP, "            pst = tl_adaptive_window(m, target, a, &tl->alloc, &w, &head);\n",
     "            pst = tl_adaptive_window(m, target, a, &tl->alloc, &w, &head);\n"
     "            w = TL_MIN(w, tl_window_default_size(tl->config.time_unit));   /* MUTANT: one hour at most */\n"),
    only("f104_sparse_data_gets_wide_windows"),
    why="the picked window is capped at one hour in the unit: daily data keeps one segment per record "
        "(f104_sparse_data_gets_wide_windows)")
mut("F-104-small", "core", "killed",
    (CMP, "                freeze = total >= warm;", "                freeze = true;   /* MUTANT: the first estimate freezes */"),
    only("f104_small_first_compaction_does_not_set_the_grid"),
    why="a small first compaction sets the grid for good: 10 records 1 ms apart, then 20,000 hourly ones, make "
        "20,001 L1 segments (f104_small_first_compaction_does_not_set_the_grid)")
mut("F-205", "core", "killed",
    ("core/src/maint/tl_adaptive.c",
     "        uint64_t r = TL_MIN(target / stride + (target % stride != 0), (uint64_t)k / 2);",
     "        uint64_t r = (uint64_t)k - 1;   /* MUTANT: one fill time, the span */"),
    only("f205_one_far_record_never_sets_the_grid"),
    why="the window is the span from the oldest record to the newest: one far record sets the grid of a dense log "
        "(f205_one_far_record_never_sets_the_grid)")
mut("F-206-straggler", "core", "killed",
    (CMP, "        if (basis == 0 || total / 2 >= basis || (total >= warm && basis < warm)) {",
     "        if (basis == 0) {   /* MUTANT: one estimate, at the first compaction */"),
    only("f206_stragglers_cost_no_more_than_an_hour"),
    why="CP6B-B-2: the backfill's estimate stays for good: the stream's stragglers rewrite its 65,536-hour window, "
        "more than twice what an explicit hour rewrites (f206_stragglers_cost_no_more_than_an_hour)")
_STATS = (TL, "        TL_LOCK_MAINT(tl);\n        out->adaptive_window = tl->effective_window_size;\n        TL_UNLOCK_MAINT(tl);\n",
          "        TL_LOCK_MAINT(tl);\n        if (tl->config.adaptive.target_records > 0) {\n"
          "            out->adaptive_window = tl->effective_window_size;   /* MUTANT: adaptive sizing only */\n"
          "        }\n        TL_UNLOCK_MAINT(tl);\n")  # re-anchored by CP6d commit 4: the EWMA fills went
mut("F-104-stats", "core", "killed", _STATS,
    why="tl_stats reports the window 0 without target_records: the picked default cannot be read back "
        "(f104_stats_report_the_effective_window)")
mut("F-104-stats-py", "py", "killed", _STATS,
    why="the same through stats()['adaptive']['window'] (test_stats_window_shows_the_widened_default)")
mut("F-045-seek", "core", "killed",
    (CMP, "            tl_segment_iter_seek(&it, w_end);\n", "            tl_segment_iter_seek(&it, w_end + 1);   /* MUTANT */\n"),
    why="the selection walk skips an input record on the next window's start: that window's L1 segment stays "
        "unselected and the publish fails (f045_record_on_a_window_start_selects_its_window)")
mut("F-048-heap", "core", "killed",
    (IV, "    if (k > 3) {\n        pieces.data = NULL;", "    if (k > 3 || iv != NULL) {   /* MUTANT: always the heap */\n        pieces.data = NULL;"),
    why="every delete allocates its pieces on the heap (f048_point_deletes_allocate_log_n_times)")
mut("F-048-buffer6", "core", "killed",
    (IV, "    tl_interval_t local[8];\n    tl_intervals_t pieces = {.data = local, .len = 0, .cap = 8, .alloc = iv->alloc};",
     "    tl_interval_t local[6];   /* MUTANT */\n    tl_intervals_t pieces = {.data = local, .len = 0, .cap = 6, .alloc = iv->alloc};"),
    why="a stack buffer of 6 cannot hold the 2k + 1 = 7 pieces of k = 3: the union reallocates a stack pointer "
        "(f048_splice_widest_stack_union_allocates_nothing)")
# Compaction due on 4,096 L0 tombstone intervals (F-102 item 5, D19); the oracle builds set the trigger to 64 and
# diff_model's delete burst checks that maintenance folds them.
_F102 = (CMP, "    if (tombs >= TL_COMPACT_TOMBSTONE_TRIGGER) {",
         "    if (0 && tombs >= TL_COMPACT_TOMBSTONE_TRIGGER) {   /* MUTANT */")
mut("F-102", "core", "killed", _F102,
    why="pending tombstones never make compaction due: they wait for max_delta_segments L0 segments, for good on an "
        "idle log (f102_tombstones_make_compaction_due)")
mut("F-102-oracle", "oracle", "killed", _F102,
    why="the same: diff_model's delete burst leaves 64 or more tombstone intervals after maintenance")

# ---- bind/U11 (CP4): the drain gate. Immortal payloads skip it (F-170); a limited drain gates at most max(limit,
# 4096) nodes (F-171 b); a closing reader hands its blocked nodes back in O(1) (F-171 c). F-171-restart, F-171-walk,
# F-152, F-152-never-blocks, F-152-handoff and F-094 above are re-expressed in the new gate. --------------------------
mut("F-170", "py", "killed", (PYH, "                if (_Py_IsImmortal(n->obj)) {",
                              "                if (0 && _Py_IsImmortal(n->obj)) {   /* MUTANT */"),
    why="None and the other immortal payloads wait for the gate: a parked reader keeps every removed record of them "
        "(test_f170_parked_reader_does_not_retain_immortal_payloads)")
mut("F-170-carry", "py", "killed",
    (PYH, "                slots[i].ins = tl_py_live_first_epoch_locked(ctx, slots[i].node->obj);\n",
     "                slots[i].ins = tl_py_live_first_epoch_locked(ctx, slots[i].node->obj);\n"
     "                tl_py_live_entry_t* e_ = tl_py_live_find_locked(ctx, slots[i].node->obj);   /* MUTANT */\n"
     "                if (e_ != NULL && atomic_load(&e_->count) > 1) {   /* the planned carry: a payload with */\n"
     "                    slots[i].ins = UINT64_MAX;                     /* another live record goes at once */\n"
     "                }\n"),
    why="plan-b-3's carry: a removed record whose payload has another live record is released at once, so one drain "
        "that claims r1 and r2 of one object drops its last reference while a reader can yield r2 "
        "(f170_shared_payload_removed_before_and_after_a_reader; re-expressed by bind/U9 on the compact table)")
mut("F-171-budget", "py-ft-hooks", "killed",
    (PYH, "                      : rel_head != NULL ? 0\n                      : limit > TL_PY_GATE_CHUNK ? limit : TL_PY_GATE_CHUNK;",
     "                      : SIZE_MAX;   /* MUTANT: a limited drain gates its whole claim */"),
    why="the first limited drain after a mass delete gates the whole backlog "
        "(test_f171_a_limited_drain_gates_at_most_max_limit_and_one_chunk counts the lock holds)")
mut("F-171-epochs", "py-ft-hooks", "killed",
    (PYH, "            TL_PY_MUTEX_LOCK(&ctx->live_lock);\n            for (size_t i = 0; i < k; i++) {\n"
          "                slots[i].ins = tl_py_live_first_epoch_locked(ctx, slots[i].node->obj);\n            }\n"
          "            TL_PY_MUTEX_UNLOCK(&ctx->live_lock);",
     "            for (size_t i = 0; i < k; i++) {   /* MUTANT: one live_lock hold per node */\n"
     "                TL_PY_MUTEX_LOCK(&ctx->live_lock);\n"
     "                slots[i].ins = tl_py_live_first_epoch_locked(ctx, slots[i].node->obj);\n"
     "                TL_PY_MUTEX_UNLOCK(&ctx->live_lock);\n            }"),
    why="the insert epochs take live_lock once per payload again (test_f167_lock_operations_per_call counts it)")
mut("F-171-exit", "py-ft-hooks", "killed",
    (PYH, "    tl_py_retired_push(ctx, pin->blocked, pin->blocked_tail);",
     "    for (tl_py_drop_node_t* n_ = pin->blocked; n_ != NULL; ) {   /* MUTANT: CP1's exit, node by node */\n"
     "        tl_py_drop_node_t* next_ = n_->next;\n        tl_py_retired_push(ctx, n_, n_);\n        n_ = next_;\n    }"),
    why="a closing reader moves its blocked payloads one by one under pin_lock, O(blocked) "
        "(test_f171_a_reader_exit_holds_pin_lock_no_longer_with_more_blocked_payloads counts the retired-stack pushes)")

# ---- cp2b-fix-a (CP2b fix-up, part a): the CI gates, the harness scripts and the E2E checker ------------------------
# The TSan counter and CI's gate (F-084: cp2b-a-9, -6, -12): the f084 tests in demo/tests/test_ci_harnesses.py.
mut("F-084-capi", "ci", "killed", (VM, "            called = any(TL_FRAME.search(s) for s in racing)\n",
                                   "            called = False\n"),
    why="a race inside a C-API call that timelog makes is the interpreter's own: F-004 reverted passes ft-tsan-full "
        "(cp2b-a-9)")
mut("F-084-names", "ci", "killed", (VM, 'elif kind == "WARNING" and not ours and any(map(cpython_known, racing)):',
                                    'elif kind == "WARNING" and any(map(cpython_known, racing)):'),
    why="CPython's list drops a race in which timelog made an access: a name-based suppression again (cp0-a-9)")
mut("F-084-nodir", "ci", "killed",
    (VM, '    if not rep.is_dir():\n        print(f"tsan: no report directory {rep}")\n        return 1\n', ""),
    why="CI's TSan gate passes when the reports went to a directory it does not read (cp2b-a-6)")
mut("F-084-gil", "ci", "killed",
    (SAN, '"${RUNNER_TEMP}/tsan" --gil-build || exit 1', '"${RUNNER_TEMP}/tsan" || exit 1'),
    why="the GIL-build TSan job drops a race after a finished thread or in the collector's traversal, exemptions only "
        "the stock free-threaded interpreter needs (cp2b-a-12)")
# The stock rule for the collector's traversal (F-067's reports): test_f084_the_collectors_traversal_counts_...
_TRAVERSE = '                  and any(map(collector_traverse, racing))):\n'
mut("F-084-traverse", "ci", "killed",
    (VM, '            elif (kind == "WARNING" and stock and body.startswith(": data race")\n' + _TRAVERSE
     + "                traversed += 1\n", ""),
    why="ft-tsan and CI's free-threaded job fail on the collector's traversal of an iterator a reader just made, "
        "which the stop-the-world orders (F-067's reports)")
mut("F-084-traverse-stock", "ci", "killed",
    (VM, 'stock and body.startswith(": data race")\n' + _TRAVERSE, 'body.startswith(": data race")\n' + _TRAVERSE),
    why="ft-tsan-full drops a race in a timelog tp_traverse too, where TSan sees the stop-the-world: a real race")
mut("F-084-traverse-kind", "ci", "killed", (VM, 'body.startswith(": data race")\n' + _TRAVERSE, "True\n" + _TRAVERSE),
    why="the stock rule drops a heap-use-after-free in a timelog tp_traverse: the collector walking freed memory")
mut("F-084-traverse-caller", "ci", "killed",
    (VM, "    return len(frames) > 1 and bool(TL_TRAVERSE.match(frames[0])) and not TL_FRAME.search(frames[1])\n",
     "    return any(map(TL_TRAVERSE.match, frames))\n"),
    why="the stock rule drops a race in a helper a tp_traverse slot calls: the live table's lock-free walk, whose "
        "writers need not be attached")
mut("F-203", "ci", "killed",
    ("demo/ci/revert_check.py", r'names(r"RUN_TEST(_OR_EXIT)?\([a-z0-9_]+\)"', r'names(r"RUN_TEST\([a-z0-9_]+\)"'),
    why="revert_check sees no RUN_TEST_OR_EXIT test: a revert of F-003's fixes reads as NOTEST (cp2b-c-1)")
# The Layer A rules (F-145, cp2b-a-1): test_f145_flags_file_scope_and_static_pointers.
mut("F-145-filescope", "ci", "killed", (LA, r're.compile(GLOBAL + r"(?:const\s+)?Py\w*Object',
                                        r're.compile(r"^\s*static\s+(?:const\s+)?Py\w*Object'),
    why="a file-scope PyObject* g_cache passes the Layer A gate: the rule needs static again (cp2b-a-1)")
mut("F-145-static-ptr", "ci", "killed",
    (LA, '        "process-global mutable pointer",\n        re.compile(GLOBAL',
     '        "process-global mutable pointer",\n        re.compile(r"(?!)" + GLOBAL'),
    why="module state cached in a static pointer passes the Layer A gate (cp2b-a-1)")
# The Correctness E2E leg (F-139, cp2b-a-8, cp2b-b-5): the f139 tests in demo/tests/test_correctness_ci.py.
mut("F-139-after-loop", "e2e", "killed", (CK, "            if not self.side_probe_runs:\n                self._side_probes()\n", ""),
    why="a leg that ends before operation 200 runs no side probe, and nothing fails it (cp2b-a-8)")
mut("F-139-repro", "e2e", "killed",
    (CK, '''            f"--ci-profile={cfg.ci_profile} "\n            f"--fail-statuses={','.join(sorted(cfg.fail_statuses))}"\n''',
     '''            f"--ci-profile={cfg.ci_profile}"\n'''),
    why="the published repro command drops the run's fail set: it passes a run that failed on another set (cp2b-b-5)")
# Every compat leg at full stress depth (F-083, cp2b-b-1): test_f083_ci_runs_the_stress_tests_at_full_depth_and_claims_no_soak.
mut("F-083-compat-main", "ci", "killed",
    (".github/workflows/compatibility-baseline-main.yml", _STRESS_ENV,
     _STRESS_ENV + '            "TIMELOG_SHORT_STRESS=1" \\\n'),
    why="the main-branch compat legs run the stress tests at their short counts again (cp2b-b-1)")
# The wheel hardening check (F-085, cp2b-c-8, cp2b-b-12): the f085 tests in demo/tests/test_ci_harnesses.py.
mut("F-085-relro", "ci", "killed",
    ("demo/ci/wheel_hardening.py", '    ("full RELRO (GNU_RELRO segment)", ["-lW"], r"\\bGNU_RELRO\\b"),\n', ""),
    why="the wheel check reads BIND_NOW only: a wheel linked with -z norelro passes as full RELRO (cp2b-b-12)")
mut("F-085-release", "ci", "killed",
    (".github/workflows/release-pypi.yml", "      - name: Verify wheel hardening (Linux wheels)\n"
     "        if: runner.os == 'Linux'\n        run: python demo/ci/wheel_hardening.py wheelhouse\n\n", ""),
    why="the wheels PyPI publishes are never checked for hardening, only packaging-pr's x86_64 ones (cp2b-c-8)")
# The core TSan step keeps ctest's status itself (F-059, cp2b-a-5): test_f059_ci_runs_the_core_suite_under_tsan_and_...
mut("F-059-pipestatus", "ci", "killed", (SAN, '            2>&1 | tee "${RUNNER_TEMP}/tsan-core.log"\n          exit "${PIPESTATUS[0]}"\n',
                                         '            2>&1 | tee "${RUNNER_TEMP}/tsan-core.log"\n'),
    why="the core TSan step's status is tee's unless the shell sets pipefail: a race fails it only by luck (cp2b-a-5)")
# The required-checks list the owner follows (F-059 docs, F-063; cp2b-b-2): test_f059_ci_docs_make_every_tsan_job_...
mut("F-059-docs", "ci", "killed", ("docs/CI_TESTS.md", "14. `Sanitizers / thread-sanitizer-core (ubuntu-latest)`\n", ""),
    why="CI_TESTS.md's required checks leave out a TSan job, so it never becomes a merge gate (cp2b-b-2)")
# The C stress group at full depth on main (cp2b-c-10): test_f059_main_runs_the_c_stress_group_at_full_depth.
mut("F-059-full-stress", "ci", "killed", (".github/workflows/compatibility-baseline-main.yml",
                                          "        run: TL_TEST_GROUPS=stress TIMELOG_STRESS_TESTS=1 build/test_timelog\n",
                                          "        run: TL_TEST_GROUPS=stress TIMELOG_STRESS_TESTS=1 TIMELOG_SHORT_STRESS=1 "
                                          "build/test_timelog\n"),
    why="no CI job runs the C stress group at full depth again: main runs its short mode (cp2b-c-10)")

# ---- facade/lifecycle-config (CP3): no delete at open (F-127), deprecated flat keywords (F-124), reopen() merges
# (F-121), constructor messages (F-125) --------------------------------------------------------------------------------
mut("F-127", "py", "killed", (PYF, "        _CTimelog._set_min_ts_floor(self, min_ts_val)\n",
                              "        _CTimelog._set_min_ts_floor(self, min_ts_val)\n"
                              "        if min_ts_val is not None:   # MUTANT: 1.4.0's delete at open\n"
                              "            super().delete_before(min_ts_val)\n"),
    why="Timelog(min_ts=X) deletes [TL_TS_MIN, X) from the empty engine: a tombstone on every new log")
mut("F-124", "py", "killed", (PYF, "    warnings.warn(\"Timelog(): deprecated keyword(s): \" + \", \".join(",
                              "    (lambda *a, **k: None)(   # MUTANT: silent, as in 1.4.0\n"
                              "        \"Timelog(): deprecated keyword(s): \" + \", \".join("),
    why="the 13 deprecated flat keywords warn nothing: -W error runs never find them")
mut("F-121", "py", "killed", (PYF, "        self._open({**self._options, **_fold_deprecated(changes, self._options)})",
                              "        self._open({\"min_ts\": self._options[\"min_ts\"],   # MUTANT: 1.4.0\n"
                              "            \"mostly_ordered_default\": self._options[\"mostly_ordered_default\"],\n"
                              "            **_fold_deprecated(changes)})"),  # re-anchored by CP6d commit 4: _open
    why="reopen() and configure() reset every option but min_ts and mostly_ordered_default: ms, a worker, raise")
mut("F-125", "py", "killed", (PYT, "        } else if (st == TL_EINVAL) {", "        } else if (0 && st == TL_EINVAL) {   /* MUTANT */"),
    why="a configuration tl_open rejects reads only 'invalid argument', with no parameter named")
_UNITS = "O" + "O&" * 27 + "OO"   # the first O: _min_ts_floor (F-298)
mut("F-125-name", "py", "killed", (PYT, f"\"|${_UNITS}:Timelog\", kwlist,", f"\"|{_UNITS}\", kwlist,   /* MUTANT */"),
    why="constructor errors say 'this function', and the raw type takes positional arguments")
mut("F-125-dict", "py", "killed", (PYT, "adaptive_hysteresis_pct, \"adaptive['hysteresis_pct']\",",
                                   "adaptive_hysteresis_pct, \"adaptive_hysteresis_pct\",   /* MUTANT */"),
    why="adaptive={'hysteresis_pct': -1} is named by the deprecated flat keyword")

# ---- facade/protocol-pickle-bool (CP3): pickling refuses at dump time (F-133 items 1, 11), the raw views alias
# (item 10), bool() of a closed log (F-020); killers in python/tests/test_facade.py::TestProtocols --------------------
mut("F-133", "py", "killed", (PYF, "    def __reduce__(self) -> NoReturn:\n",
                              "    def _reduce_mutant(self) -> NoReturn:   # MUTANT: no __reduce__, as in 1.4.0\n"),
    why="pickle.dumps(log, 0 or 1) raises copyreg's 'Timelog() takes no positional arguments' "
        "(test_f133_pickle_and_copy_refuse_at_dump_time[Timelog])")
mut("F-133-readers", "py", "killed",
    ("bindings/cpython/src/py_iter.c", "    {\"__reduce__\", (PyCFunction)tl_py_reduce_refuse, METH_NOARGS,\n"
     "     \"__reduce__($self, /)\\n--\\n\\nRaises TypeError: a reader cannot be pickled or copied.\"},\n", ""),
    why="pickle.dumps(iterator, 0 or 1) writes a payload that fails only at pickle.loads "
        "(test_f133_pickle_and_copy_refuse_at_dump_time[TimelogIter])")
mut("F-133-views", "py", "killed",
    (PYT, "    {\"__enter__\", (PyCFunction)PyTimelog_enter, METH_NOARGS,\n",
     "    {\"views\", (PyCFunction)(void(*)(void))PyTimelog_page_spans, METH_VARARGS | METH_KEYWORDS, NULL},   /* MUTANT */\n"
     "    {\"__enter__\", (PyCFunction)PyTimelog_enter, METH_NOARGS,\n"),
    why="_timelog.Timelog.views is a second name of page_spans again (test_f133_views_is_the_facade_name_only)")
mut("F-133-views-msg", "py", "killed",
    ("bindings/cpython/src/py_span_iter.c", "            \"kind must be 'segment', got '%s'\", kind ? kind : \"(null)\");",
     "            \"page_spans: kind must be 'segment', got '%s'\", kind ? kind : \"(null)\");   /* MUTANT */"),
    why="views(kind='other') names page_spans in its error (test_f133_views_is_the_facade_name_only)")
mut("F-020", "py", "killed", (PYF, "    def __bool__(self) -> bool:\n",
                              "    def _bool_mutant(self) -> bool:   # MUTANT: truthiness through __len__, as in 1.4.0\n"),
    why="bool() of a closed log raises TimelogError, so `if log: log.close()` raises after a close "
        "(test_f020_bool_is_open_and_non_empty)")

# ---- facade/typing-gates (CP3): the facade's types (F-120), its exports (F-126), the C methods' text signatures and
# the exceptions' names (F-132); killers in python/tests/test_facade.py (TestTyping needs mypy and pyright, which the
# py suite's TL_PY_313 has) ---------------------------------------------------------------------------------------------
mut("F-120", "py", "killed", (PYF, "    def __init__(self, **kwargs: Unpack[TimelogOptions]) -> None:\n",
                              "    def __init__(self, **kwargs: Any) -> None:   # MUTANT: keywords unchecked, as in 1.4.0\n"),
    why="Timelog(time_unit=5) and Timelog(bogus=True) type-check: client_bad.py's ignores go unused "
        "(test_f120_type_checkers_accept_client_ok_and_flag_every_line_of_client_bad)")
mut("F-120-loop", "py", "killed", (PYF, "    def __getitem__(self, key: slice, /) -> TimelogIter: ...\n",
                                   "    def __getitem__(self, key: slice, /) -> TimelogIter | list[object]: ...   # MUTANT\n"),
    why="for ts, obj in log[0:10], the loop of the README and the docstrings: object is not iterable "
        "(test_f120_type_checkers_accept_client_ok_and_flag_every_line_of_client_bad)")
mut("F-126", "py", "killed", (PYF, "    \"TL_TS_MAX\",\n    \"TL_TS_MIN\",\n", ""),
    why="from timelog import * leaves out TL_TS_MIN and TL_TS_MAX (test_f126_star_import_exports_the_documented_names)")
mut("F-132", "py", "killed", ("bindings/cpython/src/py_errors.c", "    error = PyErr_NewExceptionWithDoc(\"timelog.TimelogError\",\n",
                              "    error = PyErr_NewExceptionWithDoc(\"timelog._timelog.TimelogError\",   /* MUTANT */\n"),
    why="tracebacks print timelog._timelog.TimelogError again (test_f132_exceptions_are_documented_and_named_timelog)")
mut("F-132-sig", "py", "killed", (PYT, "     \"range($self, t1, t2, /)\\n--\\n\\n\"\n",
                                  "     \"range(t1, t2) -> TimelogIter\\n\\n\"   /* MUTANT: 1.4.0's docstring */\n"),
    why="inspect.signature(Timelog.range) raises ValueError (test_f132_every_c_method_has_a_signature)")

# ---- cp4-fix-a (CP4 fix-up a): the batch registration (F-208, F-211), the backpressure outcome (F-209), the op
# token's order (F-002-reattach), the probe count (F-212); suite py-hooks: the seam tests on a GIL build (CP4-A-2).
mut("F-208", "py-ft-hooks", "killed",
    (PYH, "    if (tl_py_live_ensure(ctx, n, 0) == TL_OK) {\n        return TL_OK;\n    }",
     "    if (1) {\n        return tl_py_live_ensure(ctx, n, grow);   /* MUTANT: room for every record */\n    }"),
    why="a batch reserves live-table room for all its records, 1M records of one payload a 2^21-slot table "
        "(test_f208_a_batch_of_one_payload_grows_the_live_table_by_one_entry)")
mut("F-211", "py-ft-hooks", "killed",
    (PYT, "    if (n > TL_PY_NOTE_CHUNK) {\n        return tl_py_prenote_large_and_lock(",
     "    if (0) {   /* MUTANT: a large batch registers inside the insert's core_lock hold */\n"
     "        return tl_py_prenote_large_and_lock("),
    why="a 1M-payload bulk_append registers all its payloads inside core_lock, in one live_lock hold "
        "(test_f211_a_large_batch_registers_its_payloads_outside_core_lock_a_chunk_per_hold)")
mut("F-211-chunk", "py-ft-hooks", "killed",
    (PYT, "            size_t k = n - done < TL_PY_NOTE_CHUNK ? n - done : TL_PY_NOTE_CHUNK;",
     "            size_t k = n - done;   /* MUTANT: the whole batch in one live_lock hold */"),
    why="a large batch registers outside core_lock but in one live_lock hold: a drain spins through it "
        "(test_f211_a_large_batch_registers_its_payloads_outside_core_lock_a_chunk_per_hold)")
mut("F-209", "py", "killed",
    (TL, _BP_WAIT, "    if (tl_atomic_load_relaxed_u32(&tl->maint_running) == 0) {   /* MUTANT: F-209 reverted */"),
    why="a write whose TL_EBUSY came from its insert (the OOO run limit) with room in the sealed queue reports "
        "success and counts a wait (test_f209_an_insert_side_ebusy_stays_busy_and_counts_no_wait)")
mut("F-003-timeout", "py-ft-hooks", "killed",
    (TL, "    TL_UNLOCK_MEMTABLE(tl);\n    if (!have_space) {\n        return TL_EBUSY;\n    }",
     "    TL_UNLOCK_MEMTABLE(tl);\n    if (!have_space) {\n        return TL_OK;   /* MUTANT: a timed-out wait reports success */\n    }"),
    why="a backpressure wait that ran out its timeout reports success: no TimelogBusyError, busy_events not counted "
        "(test_f003_a_timed_out_backpressure_wait_is_busy_a_relieved_one_is_not[300]; CP4-B-3)", threaded=True)
mut("F-002-reattach", "py-ft-hooks", "killed",
    (PYT, "    tl_py_test_hold_env(\"TL_PY_TEST_CALL_HOLD_US\");\n#endif\n    tl_py_end_long_op(self);\n    Py_END_ALLOW_THREADS\n",
     "    tl_py_test_hold_env(\"TL_PY_TEST_CALL_HOLD_US\");\n#endif\n    Py_END_ALLOW_THREADS\n"
     "    tl_py_end_long_op(self);   /* MUTANT: the op token given back after re-attaching */\n"),
    (PYT, "    st = tl_wait_backpressure(tl, wait_ms) == TL_OK ? TL_OK : TL_EBUSY;\n    tl_py_end_long_op(self);\n"
          "    Py_END_ALLOW_THREADS\n",
     "    st = tl_wait_backpressure(tl, wait_ms) == TL_OK ? TL_OK : TL_EBUSY;\n    Py_END_ALLOW_THREADS\n"
     "    tl_py_end_long_op(self);   /* MUTANT */\n"),
    why="a long call and the backpressure wait give the op token back after re-attaching: a daemon frozen at exit "
        "keeps it and a teardown close() hangs; on GIL builds a second writer deadlocks "
        "(test_f002_teardown_close_after_a_daemon_held_the_op_token, CP4-C-2)", threaded=True)
mut("F-171-walk", "py-ft-hooks", "killed",
    (PYH, "                while (p != NULL && p->stamp > slots[i].stamp) {",
     "                p = ctx->pin_tail;   /* MUTANT: each node searches from the youngest pin again */\n"
     "                while (p != NULL && p->stamp > slots[i].stamp) {"),
    why="F-171 (a): CP1's O(nodes x pins) walk; the gate counts chunk x readers pin steps per hold "
        "(test_f171_a_drain_gate_steps_over_each_open_reader_at_most_once_per_hold; lock_probes.py hold_readers, F-212)")
mut("F-002-oplock-rule", "ci", "killed",
    ("demo/ci/check_layer_a_static.py", "    return violations + check_heap_traverse_invariants(rel, text) + check_op_lock_waits(rel, text)\n",
     "    return violations + check_heap_traverse_invariants(rel, text)   # MUTANT: op_lock waits unchecked\n"),
    why="the Layer A gate checks core_lock waits only: an attached op_lock wait anywhere passes "
        "(test_f002_op_lock_is_taken_only_by_the_op_token_helpers, CP4-A-8)")
# CP4-A-2, CP4-B-10, CP4-C-5: the same seam rows on a GIL build, where F-002 and F-003 froze the interpreter.
for _r in [r for r in ROWS if r["suite"] == "py-ft-hooks" and r["name"] in
           ("F-002", "F-002-exclusion", "F-003", "F-003-lock", "F-173", "F-002-reattach")]:
    mut(_r["name"], "py-hooks", "killed", *_r["edits"], why=_r["why"] + "; a GIL build", threaded=_r["threaded"])
# ---- bind/U6 (CP3): live-table hygiene (F-158); the test runs in the py suite's binding ctests --------------------------
mut("F-158", "py", "killed",
    (PYH, "    tl_status_t st = tl_py_live_rebuild(ctx, needed);\n",
     "    tl_status_t st = tl_py_live_rebuild(ctx, needed);\n"
     "    if (st != TL_OK) {   /* MUTANT: a failed growth counts as a handle-tracking degradation */\n"
     "        atomic_fetch_add_explicit(&ctx->alloc_failures, 1, memory_order_relaxed);\n    }\n"),
    why="close() warns 'handle-tracking degradation' after a write whose live-table growth failed, although it raised "
        "MemoryError and stored nothing (f158_failed_table_growth_stores_nothing_and_close_does_not_warn; re-anchored "
        "by bind/U9 on the rebuild, by cp6c-fix-a on the rebuild in tl_py_live_ensure)")
# ---- facade/stub-corrections (CP3): the stub of timelog._timelog (F-119, F-012); the killers in python/tests/test_stub.py
# run mypy, pyright and stubtest, installed in TL_PY_313 ---------------------------------------------------------------
_PYI = "python/timelog/_timelog.pyi"
mut("F-119", "py", "killed",
    (_PYI, "    def maint_step(self) -> bool: ...\n    def __enter__(self) -> Self: ...\n",
     "    def maint_step(self) -> bool: ...\n    def __enter__(self) -> Timelog: ...   # MUTANT: the C class, as in 1.4.0\n"),
    why="`with Timelog() as log` types log as the C base class, so mypy and pyright reject extend(ts, objs), "
        "log[5] = x and to_dict() in the block (test_f119_with_keeps_the_facade_type)")
mut("F-012", "py", "killed",
    (_PYI, "    def range(self, t1: SupportsIndex, t2: SupportsIndex, /) -> TimelogIter: ...\n",
     "    def range(self, t1: SupportsIndex, t2: SupportsIndex) -> TimelogIter: ...   # MUTANT: no '/', as in 1.4.0\n"),
    why="the stub takes range(t1=1, t2=2), a TypeError at runtime, so client_bad.py's ignore is unused "
        "(test_f012_stub_rejects_what_the_runtime_rejects)")

# ---- cp3-fix-b (CP3 fix-up b): the facade's extend memory (F-223) and contract slips (F-019, F-101, F-121, F-133),
# extend_skipped's warning (F-224), the stub's append and its allowlist (F-012, CP3-C-8) ------------------------------
mut("F-223", "py", "killed", (PYF, "            if sized and not insert_on_error:\n",
                              "            if False:   # MUTANT: a new pair per row is held again\n"),
    why="extend(timestamps, objects) holds a zip pair per row while it checks them, 65 B/row on 3.13 "
        "(test_f223_two_argument_extend_holds_only_the_timestamps)")
mut("F-007-dual", "py", "killed", (PYF, "ts = list(map(_itemgetter(0), ", "ts = iter(map(_itemgetter(0), "),
    why="the timestamps of extend(timestamps, objects) are checked while the C stream stores them: a bad one keeps "
        "4,096 rows (test_f007_dual_form_with_a_floor_violation_inserts_nothing)")
mut("F-224", "py", "killed",
    (PYF, "        warnings.warn(\"extend_skipped is deprecated; timelog 2.0 removes it with insert_on_error\",\n",
     "        (lambda *a, **k: None)(\"extend_skipped is deprecated; timelog 2.0 removes it with insert_on_error\",\n"),
    why="reading extend_skipped warns nothing, though 2.0 removes it (test_f224_reading_extend_skipped_warns)")
mut("F-101-unit", "py", "killed",
    (PYF, "            return super().time_unit if hasattr(self, \"_options\") else None\n",
     "            return super().time_unit   # MUTANT: the zero enum, 's'\n"),
    why="a Timelog.__new__ object never opened reads time_unit 's' "
        "(test_f101_never_opened_facade_has_no_unit)")
mut("F-133-views-kind", "py", "killed",
    (PYF, "        if not isinstance(kind, str):   # else the C parser's error names page_spans()\n"
          "            raise TypeError(f\"views() kind must be str, not {type(kind).__name__}\")\n", ""),
    why="views(kind=1) raises 'page_spans() argument 3 must be str' (test_f133_views_is_the_facade_name_only)")
mut("F-121-flat", "py", "killed",
    (PYF, "        d = out[group] if group in out else (stored or {}).get(group)\n",
     "        d = out.get(group)   # MUTANT: a flat key replaces the stored group\n"),
    why="reopen(adaptive_alpha=0.3) drops the stored adaptive dict's target_records: adaptive sizing off "
        "(test_f121_a_flat_key_changes_one_key_of_the_stored_group)")
mut("F-121-flat-both", "py", "killed",
    (PYF, "        if key in (options.get(group) or {}):\n", "        if key in d:   # MUTANT: the stored dict conflicts too\n"),
    why="reopen(adaptive_alpha=0.3) of a log opened with adaptive={'alpha': ...} raises 'Cannot specify both' "
        "(test_f121_a_flat_key_changes_one_key_of_the_stored_group)")
mut("F-101-reopen", "py", "killed",
    (PYF, "        if not hasattr(self, \"_options\"):   # never opened: Timelog.__new__ only (F-101)\n"
          "            raise TimelogError(\"Timelog is closed\")\n", ""),
    why="reopen() on a Timelog.__new__ object raises AttributeError on the unset _options slot "
        "(test_f101_never_opened_facade_reopen_raises_closed)")
mut("F-019-closed", "py", "killed", (PYF, "        if self.closed:   # before a row is checked, skipped or counted\n"
                                          "            _CTimelog.min_ts(self)   # raises the binding's own error: in a "
                                          "fork() child, the fork rule (F-030)\n"
                                          "            raise TimelogError(\"Timelog is closed\")\n", ""),
    why="extend(..., insert_on_error=True) on a closed log warns about a skip and counts it, then raises 'closed' "
        "(test_f019_a_closed_log_raises_before_checking_a_row)")
mut("F-030-extend", "py", "killed",
    ("python/timelog/__init__.py", "            _CTimelog.min_ts(self)   # raises the binding's own error",
     "            pass   # MUTANT: the facade's own error"),
    why=f"extend() in a fork child says 'Timelog is closed', not the fork rule ({_F030_T})")
mut("F-019-hint", "py", "killed", ("python/timelog/_api.py",
                                   "            if type(x).__module__ == \"datetime\" and type(x).__qualname__ in (\"datetime\", \"date\"):\n",
                                   "            if any(c.__module__ == \"datetime\" and c.__qualname__ == \"datetime\" for c in type(x).__mro__):"
                                   "   # MUTANT: the 1.4.0 test, isinstance(x, datetime.datetime)\n"),
    why="a datetime.date gets the datetime hint from append() and the bare index error from extend(), a datetime "
        "subclass the reverse (test_f019_append_and_extend_give_one_hint)")
mut("F-012-append-names", "py", "killed",
    (_PYI, "    def append(self, obj_or_ts: SupportsIndex, obj_or_none: object, *, ts: None = None) -> None: ...\n",
     "    def append(self, t: SupportsIndex, obj: object, *, ts: None = None) -> None: ...   # MUTANT: other names\n"),
    why="append's stub names parameters the runtime lacks: stubtest reports them, and append(2, obj_or_none=...) "
        "fails the type checkers (test_f012_stub_matches_the_runtime, "
        "test_f363_the_stub_takes_every_append_form_the_runtime_takes)")
mut("F-012-append-loose", "py", "killed",
    (_PYI, "    def append(self, obj_or_ts: SupportsIndex, obj_or_none: object, *, ts: None = None) -> None: ...\n",
     "    def append(self, obj_or_ts: SupportsIndex, obj_or_none: object, *more: object, ts: None = None) -> None: ..."
     "   # MUTANT\n"),
    why="append's stub takes a third positional, a TypeError at runtime: client_bad.py's ignore is unused "
        "(test_f120_type_checkers_accept_client_ok_and_flag_every_line_of_client_bad, "
        "test_f012_stub_rejects_what_the_runtime_rejects)")
# ---- fin-ext, item 6 (F-363, Copilot on PR #24): the stub takes every call form of append() the runtime takes
_F363 = "test_f363_the_stub_takes_every_append_form_the_runtime_takes"
mut("F-363", "py", "killed",
    (_PYI, "    def append(self, obj_or_ts: object, *, ts: SupportsIndex | None = None) -> None: ...\n",
     "    def append(self, obj_or_ts: object, /, *, ts: SupportsIndex | None = None) -> None: ...   # MUTANT: as before\n"),
    why=f"append(obj_or_ts='a', ts=1) fails mypy and pyright, though it runs ({_F363})")
mut("F-363-ts", "py", "killed",
    (_PYI, "    def append(self, obj_or_ts: SupportsIndex, obj_or_none: object, *, ts: None = None) -> None: ...\n",
     "    def append(self, obj_or_ts: SupportsIndex, obj_or_none: object) -> None: ...   # MUTANT: no ts, as before\n"),
    why=f"append(4, 'd', ts=None) fails mypy and pyright, though it runs ({_F363})")

# ---- cp4-fix-b (CP4 fix-up b, the fresh verifier's CP4-V-1 and CP4-V-2): an insert's own busy survives a relieved
# backpressure wait (F-209; the binding ctest py_timelog_tests, py suite); a large write whose later chunk fails rolls
# its registered chunks back (F-211; the seam test, both hooks suites). --------------------------------------------------
mut("F-209-relieved", "py", "killed",
    (TL, "    return tl__finish_write(tl, tl->insert_busy ? TL_EBUSY : TL_OK);",
     "    return tl__finish_write(tl, TL_OK);   /* MUTANT: the insert's busy is lost after the seal */"),
    why="an out-of-order write whose head flush the run limit refuses, with the sealed queue full, reports success once "
        "its backpressure wait seals (f209_an_insert_side_ebusy_stays_busy_after_a_relieved_wait, CP4-V-1)")
for _s in ("py-hooks", "py-ft-hooks"):
    mut("F-211-rollback", _s, "killed",
        (PYT, "        tl_py_live_unnote_n(hctx, objs, done);",
         "        tl_py_live_unnote_n(hctx, objs, 0);   /* MUTANT: the registered chunks stay registered */"),
        why="a large write whose later chunk fails leaves the chunks before it in the live table: gc sees 4096 payloads "
            "and close() releases each one twice (test_f211_a_later_chunk_that_fails_rolls_back_the_registered_chunks, "
            "CP4-V-2)")


# ---- perf/run-sharing (CP6a): a capture shares the active run and tombstones instead of copying them under writer_mu
# (F-043); the cached memview is dropped before every memtable change and at both pops (F-161); the seal fits the run
# to its length (F-108 part a) -------------------------------------------------------------------------------------
MV = "core/src/delta/tl_memview.c"
mut("F-043", "core", "killed",
    (MV, "        mv->run_buf = tl_rcbuf_acquire(mt->run);\n        mv->run_seq_buf = tl_rcbuf_acquire(mt->run_seqs);\n",
     "        mv->run_buf = tl_rcbuf_create(alloc, mt->run_len, sizeof(tl_record_t));   /* MUTANT: copy the run */\n"
     "        mv->run_seq_buf = tl_rcbuf_create(alloc, mt->run_len, sizeof(tl_seq_t));\n"
     "        if (mv->run_buf == NULL || mv->run_seq_buf == NULL) {\n            status = TL_ENOMEM;\n            goto fail;\n"
     "        }\n        memcpy(mv->run_buf->data, mt->run->data, mt->run_len * sizeof(tl_record_t));\n"
     "        memcpy(mv->run_seq_buf->data, mt->run_seqs->data, mt->run_len * sizeof(tl_seq_t));\n"),
    why="every capture after a write copies the active run under writer_mu: 12 MB at 500,000 records "
        "(f043_capture_after_append_shares_the_run)")
mut("F-043-cache", "core", "killed",
    (TL, "    tl__drop_memview_cache(tl);\n    tl_status_t insert_st = tl_memtable_insert(&tl->memtable, ts, handle, seq);",
     "    tl_status_t insert_st = tl_memtable_insert(&tl->memtable, ts, handle, seq);   /* MUTANT: cache kept */"),
    why="an append keeps the stale cached memview, which shares the run: its growth copies the run and both stay live "
        "(f043_capture_after_append_shares_the_run)")
mut("F-043-grow", "core", "killed",
    ("core/src/internal/tl_rcbuf.h", "    if (b != NULL && !tl_rcbuf_shared(b)) {\n",
     "    if (b != NULL) {   /* MUTANT: grow in place under readers */\n"),
    why="the run grows in place while a memview shares it: the memview's buffer moves or is freed under it "
        "(f043_seal_keeps_what_a_memview_shares)")
_SEAL = "    bool shared = run_len > 0 && tl_rcbuf_shared(mt->run);\n"
mut("F-043-seal", "core", "killed", (MT, _SEAL, "    bool shared = false;   /* MUTANT: the seal ignores readers */\n"),
    why="a seal filters and fits a run in place while a memview still reads it (f043_seal_keeps_what_a_memview_shares)")
mut("F-043-seal-oracle", "oracle", "killed", (MT, _SEAL, "    bool shared = false;   /* MUTANT: the seal ignores readers */\n"),
    why="a seal filters a run in place while a held snapshot reads it: the snapshot sees survivors shifted over its "
        "records")
_IVS = (IV, "    if (first < iv->len && tl_rcbuf_shared(*rc)) {\n",   # re-anchored by cp6a-fix-a: the copy is gone
        "    if (0) {   /* MUTANT: a rewrite under readers writes in place */\n")
mut("F-043-tombs", "core", "killed", _IVS,
    why="a delete that rewrites an interval a memview holds splices in place under it, so the memview's tombstones "
        "change (f043_shared_splice_matches_cell_model: 'a reader's prefix changed'; f043_memviews_share_the_tombstones)")
_POPDROP = "    tl__drop_memview_cache(tl);   /* it pins the popped memrun (F-161) */\n"
mut("F-161", "core", "killed", (TL, "observed atomically. */\n" + _POPDROP, "observed atomically. */\n"),
    why="a published flush leaves the cached memview pinning its memrun until the next snapshot: 32.8 B/record "
        "(f161_flush_frees_the_cached_memrun)")
mut("F-161-discard", "core", "killed",
    (TL, "    TL_LOCK_WRITER(tl);\n" + _POPDROP, "    TL_LOCK_WRITER(tl);\n"),
    why="a discarded memrun (every record deleted) stays pinned by the flush's cached memview "
        "(f161_flush_frees_the_cached_memrun)")
mut("F-108", "core", "killed",
    (MT, "        tl_rcbuf_t* fit = tl_rcbuf_resize(run, run_len, sizeof(tl_record_t));\n        if (fit != NULL) {\n"
         "            run = fit;\n        }\n",
     "        (void)0;   /* MUTANT: the memrun keeps the doubled capacity */\n"),
    why="F-108 part a: a sealed memrun keeps the run's doubled capacity, 24 instead of 16 B/record "
        "(f108_seal_fits_the_run)")

# ---- bind/U9 (CP6c): the compact live table in first-insert order (F-095, F-105, F-194), its teardown (F-008), the
# context in the RAW domain (F-117 item 4). Killers: test_py_handle's f0xx tests in the py suite's binding ctests, and
# python/tests/test_retention.py. F-158 and F-170-carry above are re-expressed on the new table. ----------------------
mut("F-095", "py", "killed",
    (PYH, "    uint64_t cap = TL_PY_LIVE_MIN_CAP;\n",
     "    tl_py_live_table_t* o_ = atomic_load_explicit(&ctx->live_tab, memory_order_relaxed);\n"
     # F-238: bounded at 2^18 slots. Unbounded, each write that finds the doubled table sparse doubles it again, in any test
     # that writes in a loop, until malloc refuses: a 24 GiB peak here, and two such rows at once do not fit 60 GB.
     "    uint64_t cap = o_ != NULL && needed > 0 && o_->cap < (1u << 18) ? 2 * (uint64_t)o_->cap : TL_PY_LIVE_MIN_CAP;   /* MUTANT: doubles */\n"),
    why="a rebuild that makes room doubles the table, holes counted as load, as 1.4.0 did: its size follows every "
        "address ever stored (f095_address_churn_keeps_the_live_table_compact: 10,000 live payloads, 131,072 slots)")
mut("F-194", "py", "killed",
    (PYH, "    if (atomic_load_explicit(&ctx->traverse_readers, memory_order_seq_cst) == 0) {\n"
          "        tl_py_live_free_tables(ctx->retired_tables);\n",
     "    if (0 && atomic_load_explicit(&ctx->traverse_readers, memory_order_seq_cst) == 0) {   /* MUTANT */\n"
     "        tl_py_live_free_tables(ctx->retired_tables);\n"),
    why="every replaced table stays allocated until close(), as in 1.4.0 and 1.4.1: about 59 B more per distinct "
        "payload at 700,000 (test_f194_bytes_per_distinct_payload; f095_address_churn_keeps_the_live_table_compact "
        "sees the kept table first)")
mut("F-105", "py", "killed",
    (PYH, "        for (size_t i = 0; i < used && rc == 0; i++) {\n"
          "            PyObject* obj = atomic_load_explicit(&tab->e[i].obj, memory_order_seq_cst);\n",
     "        const uint32_t* ix_ = tl_py_live_index(tab);   /* MUTANT: every index slot, in pointer-hash order */\n"
     "        for (size_t s_ = 0; s_ < tab->cap && used != 0 && rc == 0; s_++) {\n"
     "            if (ix_[s_] < 2) {\n                continue;\n            }\n"
     "            size_t i = ix_[s_] - 2;\n"
     "            PyObject* obj = atomic_load_explicit(&tab->e[i].obj, memory_order_seq_cst);\n"),
    why="tp_traverse visits the payloads in pointer-hash order, as 1.4.0 did: 11x an ordered list's collection on 3.14 "
        "after a bulk load (f105_traverse_visits_live_payloads_in_first_insert_order)")
mut("F-008", "py", "killed",
    (PYH, "    /* No lock held: a __del__ may run Python freely. */\n",
     "    void* scratch_ = malloc(atomic_load(&tab->used) * sizeof(PyObject*) + 1);   /* MUTANT: 1.4.0's scratch */\n"
     "    if (scratch_ == NULL) {   /* out of memory: the payloads leak */\n        free(tab);\n        return;\n    }\n"
     "    free(scratch_);\n"
     "    /* No lock held: a __del__ may run Python freely. */\n"),
    why="close() needs a scratch array of one slot per record and leaks every payload when its malloc fails "
        "(f008_live_release_all_exact_refcounts_under_alloc_failure)")
mut("F-117", "py", "killed",
    (PYH, "    if (heap_allocated) {\n        PyMem_RawFree(ctx);\n    }\n",
     "    if (heap_allocated) {\n        PyMem_Free(ctx);   /* MUTANT: the MEM domain, which needs a thread state */\n    }\n"),
    why="the last decref with no thread state attached frees the context through the MEM domain, as 1.4.0 did; "
        "pymalloc crashes there (f117_detached_last_decref_calls_no_python_allocator)")

# ---- cp6c-fix-a (CP6c fix-up): the shrink moves from the drop to the next write (CP6C-A-2, C-3), the shrink's own row
# (C-7). Killers: test_py_handle's f095 and f008 tests in the py suite, test_ft_deadlocks.py in py-ft-hooks -------------
mut("F-095-shrink", "py", "killed",
    (PYH, "    int sparse = room && tab->cap > TL_PY_LIVE_MIN_CAP && ctx->live_len + needed < tab->cap / 16;\n",
     "    int sparse = 0;   /* MUTANT: deletes never shrink the table */\n"),
    why="a mass delete leaves the table at its largest until new payloads fill it: 16,384 index slots for 5 payloads "
        "(f095_a_write_after_a_mass_delete_shrinks_the_table: 'found room: the table never shrinks')")
_DROP_SHRINK = (PYH, "    ctx->live_len--;   /* O(1): the next write shrinks a table this leaves too sparse (tl_py_live_ensure) */\n",
                "    ctx->live_len--;\n"
                "    if (tab->cap > TL_PY_LIVE_MIN_CAP && ctx->live_len < tab->cap / 16) {   /* MUTANT: bind-u9's shrink */\n"
                "        (void)tl_py_live_rebuild(ctx, 0);\n    }\n")
mut("F-095-drain", "py", "killed", _DROP_SHRINK,
    why="the drop that leaves the table under 1/16 live rebuilds it, an O(table) live_lock hold in a drain, a reader's "
        "exit or close() (f095_a_write_after_a_mass_delete_shrinks_the_table: 'a drop rebuilt the table under live_lock')")
mut("F-095-drain-ft", "py-ft-hooks", "killed", _DROP_SHRINK,
    why="the same seen from Python: 'a drain rebuilt the payload table under live_lock', then their longest hold "
        "grows 8.6x to 15x from 100k to 1M payloads (test_f095_drains_of_a_mass_delete_hold_live_lock_no_longer_in_a_"
        "larger_table)")
_WALKER = "f095_lock_free_walkers_race_rebuilds_and_release_all, ASan: heap-use-after-free in tl_py_handle_ctx_traverse"
mut("F-095-walker", "py-san", "killed",
    (PYH, "    if (atomic_load_explicit(&ctx->traverse_readers, memory_order_seq_cst) == 0) {\n"
          "        tl_py_live_free_tables(ctx->retired_tables);\n",
     "    if (1 || atomic_load_explicit(&ctx->traverse_readers, memory_order_seq_cst) == 0) {   /* MUTANT */\n"
     "        tl_py_live_free_tables(ctx->retired_tables);\n"),
    why=f"a rebuild frees the table it replaced with a walker registered on it (CP6C-A-1; {_WALKER})")
mut("F-008-walker", "py-san", "killed",
    (PYH, "    while (atomic_load_explicit(&ctx->traverse_readers, memory_order_seq_cst) != 0) {\n"
          "        tl_py_cpu_yield();\n    }\n    tl_py_live_free_tables(retired);\n",
     "    tl_py_live_free_tables(retired);   /* MUTANT: no wait for the walkers */\n"),
    why=f"release_all frees the tables it detached with a walker still on one (CP6C-C-2; {_WALKER})")
mut("F-095-count", "py-ft-hooks", "killed",
    (PYH, "            atomic_init(&tab->e[n].count, atomic_load_explicit(&old->e[i].count, memory_order_relaxed));\n",
     "            atomic_init(&tab->e[n].count, 1);   /* MUTANT: a rebuild forgets how many records hold a payload */\n"),
    threaded=True,
    why="close() releases a payload stored 8 times once if a rebuild ran meanwhile: 7 references leak, and gc sees one "
        "(test_f095_rebuilds_shrinks_and_frees_race_gc_and_close: payloads alive after close())")
mut("F-194-entry", "py", "killed",
    (PYH, "    uint64_t          epoch;   /* pin_epoch at obj's first insert (F-152) */\n};\n",
     "    uint64_t          epoch;   /* pin_epoch at obj's first insert (F-152) */\n"
     "    uint64_t          pad_;    /* MUTANT: 1.4.1's 32-byte slot */\n};\n"),
    build_kills="static assertion failed: F-194: an entry is a payload",
    why="the entry grows to 1.4.1's 32-byte slot, F-194's own cause: 8 B more per distinct payload, which an RSS bound "
        "cannot tell from noise on 3.14t (CP6C-C-9; the _Static_assert next to the struct)")
mut("F-105-walk", "py", "killed",
    (PYH, "        for (size_t i = 0; i < used && rc == 0; i++) {\n"
          "            PyObject* obj = atomic_load_explicit(&tab->e[i].obj, memory_order_seq_cst);\n",
     "        for (size_t s_ = 0; s_ < tab->cap + used && rc == 0; s_++) {   /* MUTANT: every index slot too */\n"
     "            size_t i = s_ < tab->cap ? 0 : s_ - tab->cap;\n"
     "            PyObject* obj = s_ < tab->cap ? NULL : atomic_load_explicit(&tab->e[i].obj, memory_order_seq_cst);\n"),
    why="the walk examines every index slot before the entries, as 1.4.0 walked its whole table; the visit order "
        "holds (CP6C-A-4, C-6: f105_traverse_visits_live_payloads_in_first_insert_order's count of the slots one "
        "traverse examines)")
mut("F-008-teardown", "py", "killed",
    (PYH, "        TL_PY_MUTEX_UNLOCK(&ctx->pin_lock);\n    } else {\n",
     "        TL_PY_MUTEX_UNLOCK(&ctx->pin_lock);\n"
     "        TL_PY_MUTEX_LOCK(&ctx->live_lock);   /* MUTANT: the forced drain rebuilds the table release_all frees */\n"
     "        (void)tl_py_live_rebuild(ctx, 0);\n        TL_PY_MUTEX_UNLOCK(&ctx->live_lock);\n    } else {\n"),
    why="close() allocates a table it frees at once, as bind-u9's forced drain did when its drops shrank the table "
        "(f008_teardown_with_removed_payloads_allocates_nothing: 1 malloc)")


# ---- perf/shared-pages (CP6b): compaction keeps the full pages its merge cannot change (F-103, D7: a prefix) and builds
# the rest a page at a time (F-108 b); an in-order stream after a sparse backfill follows (F-206). diff_model's sharing
# phase reaches every path; the -oracle rows are its kills -------------------------------------------------------------
SEG = "core/src/storage/tl_segment.c"
_KEEP = (CMP, "            keep[i] = p;\n", "            keep[i] = 0;   /* MUTANT: 1.4.0 rewrites the window */\n")
mut("F-103", "core", "killed", _KEEP,
    why="every compaction rewrites each window it touches whole: 6 compactions of 2M in-order records in one window "
        "copy 5M records (f103_in_order_compactions_keep_the_window_pages)")
mut("F-206", "core", "killed", _KEEP, only("f206_backfill_then_dense_rewrites_new_records_only"),
    why="after a backfill freezes the default window at 65,536 minutes, an in-order stream rewrites that window at "
        "every compaction: 26 times the records and 14 times the rise of an explicit hour "
        "(f206_backfill_then_dense_rewrites_new_records_only, alone: the F-103 tests kill the same mutant first, "
        "cp6b-c-7; its backfill passes the warm-up, or the stream gets its own epoch and the row survives, CP6d)")
_SHORT = (CMP, "            while (p > 0 && s->catalog.pages[p - 1].count < cap) {",
          "            while (p > 0 && s->catalog.pages[p - 1].count < cap && 0) {   /* MUTANT */")
mut("F-103-short", "core", "killed", _SHORT,
    why="the short last page is kept too: one more page per compaction, 1,000 pages for 100,000 in-order records "
        "compacted 100 at a time (f103_kept_pages_stay_full)")
mut("F-103-short-oracle", "oracle", "killed", _SHORT,
    why="the same against the model: tl_validate finds a short page before an L1 segment's last (26 of 40 "
        "diff_model logs; the oracle passed it before that check, cp6b-c-4)")
_TOMB = (CMP, "            deleted = tl_intervals_get(tombs, j)->max_seq > s->applied_seq;",
         "            deleted = false;   /* MUTANT */")
mut("F-103-tomb", "core", "killed", _TOMB,
    why="pages are kept in a window whose records a newer delete covers: the deleted records come back "
        "(f103_shared_pages_match_a_full_rewrite)")
mut("F-103-tomb-oracle", "oracle", "killed", _TOMB, why="the same against the model")
mut("F-103-tomb-first", "core", "killed",
    (CMP, "               tl_intervals_get(tombs, t)->end <= s->min_ts) {",
     "               tl_intervals_get(tombs, t)->end <= s->min_ts + 1) {   /* MUTANT */"),
    why="a newer delete of exactly a segment's first record is skipped: its pages are kept and the record comes back "
        "(f103_delete_of_the_first_record_keeps_no_page; only the oracle killed it before, cp6b-a-3, cp6b-c-3)")
_STAY = (CMP, "        if (keep[i] == 0) {\n            ctx->input_l1[n_l1++] = ctx->input_l1[i];",
         "        if (1) {   /* MUTANT */\n            ctx->input_l1[n_l1++] = ctx->input_l1[i];")
mut("F-103-stay", "core", "killed", _STAY,
    why="a segment that keeps every page while its window gets no record leaves the manifest, and its records "
        "with it (f103_window_without_new_records_keeps_its_segment)")
mut("F-103-stay-oracle", "oracle", "killed", _STAY, why="the same, reached by diff_model's sharing phase")
mut("F-103-stay-twin", "core", "killed", _STAY, only("f103_shared_pages_match_a_full_rewrite"),
    why="the same against the twin-log test alone, whose deletes of the records past a full-paged segment reach the "
        "path (cp6b-c-1)")
mut("F-103-iter-oracle", "oracle", "killed",
    (CMP, "        tl_segment_iter_init_pages(&iters[iter_idx], ctx->input_l1[i], keep[i]);",
     "        tl_segment_iter_init_pages(&iters[iter_idx], ctx->input_l1[i], 0);   /* MUTANT */"),
    why="the merge also reads the pages it keeps: their records come twice, out of order at the page edge, and the "
        "segment build refuses them")
mut("F-103-edge", "core", "killed",
    (SEG, "        if (cat->pages[i - 1].max_ts > cat->pages[i].min_ts) {", "        if (0) {   /* MUTANT */"),
    why="an L1 segment from a page list takes pages out of order across an edge (f103_segment_from_pages)")
mut("F-103-acquire", "core", "killed",
    (SEG, "        if (st == TL_OK) {\n            tl_page_acquire(pages[i]);\n        }\n", ""),
    why="an L1 segment from a page list takes no reference: the merge's release frees its new pages "
        "(f103_segment_from_pages; the release check aborts on the underflow)")
mut("F-103-release", "core-san", "killed",
    (SEG, "        tl_page_release(seg->catalog.pages[i].page, alloc);\n", ""),
    why="a destroyed segment keeps its references: every page leaks (LSan)")
mut("F-103-build-leak", "core", "killed",
    (SEG, "    if (st != TL_OK) {\n        segment_destroy(seg);\n        return st;\n    }\n"
          "    seg->record_count = seg->page_prefix_counts[seg->page_count];",
     "    if (st != TL_OK) {\n        return st;   /* MUTANT: the failed segment keeps its page references */\n    }\n"
     "    seg->record_count = seg->page_prefix_counts[seg->page_count];"),
    why="an L1 build that fails after it took its pages leaks the segment, so the pages it shares with the old "
        "segment keep a second reference (f069_sharing_compaction_enomem_sweep; without LSan no other test sees it, "
        "cp6b-c-5)")
mut("F-103-page-order", "core-tsan", "killed",
    ("core/src/storage/tl_page.c", '    TL_REFCOUNT_RELEASE(&page->refcnt,\n                        tl_page_destroy(page, alloc),\n'
     '                        "page double-release: refcnt was 0 before decrement");',
     "    if (tl_atomic_fetch_sub_u32(&page->refcnt, 1, TL_MO_RELAXED) == 1) {   /* MUTANT: a relaxed release */\n"
     "        tl_page_destroy(page, alloc);\n    }"),
    why="a shared page's last release is relaxed, so its free is not ordered after the other holder's reads: TSan "
        "reports f103_page_release_orders_reads_before_the_free (the reader test passes it, cp6b-c-2)")
mut("F-108-b", "core", "killed",
    (CMP, "    out.buf = (tl_record_t*)tl__mallocarray(ctx->alloc, (size_t)TL_MIN((uint64_t)out.cap, n_in),",
     "    out.buf = (tl_record_t*)tl__mallocarray(ctx->alloc, (size_t)n_in,   /* MUTANT: room for the whole input */"),
    why="the merge reserves room for its whole input, as 1.4.0's window vector grew to: one dense window of 1M "
        "random-order records peaks at 48 bytes per record (f108_compaction_holds_one_page_of_its_window)")


# ---- cp3-fix-a (CP3 fix-up a): the binding's small defects and the seam-test machinery (CP3-A-1..9, CP3-B-1, CP3-B-4,
# CP3-C-1..13); the F-001 rows are killed by bind/U8's wait-seam test alone since the parked-reader cases are gone -----
mut("F-125-type", "py", "killed",
    (PYT, "    if (type == PyExc_TypeError || type == PyExc_ValueError || type == PyExc_OverflowError) {",
     "    if (0) {   /* MUTANT: getargs' text, no parameter named */"),
    why="time_unit=None reads 'Timelog() argument 1 must be str', memtable_max_bytes=2**70 'Python int too large to "
        "convert to C ssize_t' (test_f125_type_and_overflow_errors_name_the_parameter)")
mut("F-098-enter", "py", "killed",
    (PYT, "    CHECK_CLOSED(self);   /* closed, or never initialized (F-098) */",
     "    if (atomic_load_explicit(&self->closed, memory_order_acquire)) {   /* MUTANT: 1.4.0 */\n"
     "        return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, \"Timelog is closed\");\n    }"),
    why="with Timelog.__new__(Timelog): enters a log that reports closed (test_f098_with_on_a_never_initialised_log_"
        "raises)")
mut("F-174-new", "py", "killed",
    (PYT, "    self->core_lock = PyThread_allocate_lock();\n    self->op_lock = PyThread_allocate_lock();\n"
          "    if (self->core_lock == NULL || self->op_lock == NULL) {",
     "    if (0) {   /* MUTANT: the first __init__ allocates the locks */"),
    (PYT, "    if (TlPy_StateFromObject((PyObject*)self) == NULL) {\n        return -1;\n    }\n",
     "    if (TlPy_StateFromObject((PyObject*)self) == NULL) {\n        return -1;\n    }\n"
     "    if (self->core_lock == NULL) {\n        self->core_lock = PyThread_allocate_lock();\n    }\n"
     "    if (self->op_lock == NULL) {\n        self->op_lock = PyThread_allocate_lock();\n    }\n"
     "    if (self->core_lock == NULL || self->op_lock == NULL) {\n        PyErr_NoMemory();\n        return -1;\n"
     "    }\n"),
    why="CP3-A-5: core_lock is NULL until the first __init__, so a close() racing it can lock nothing and unlock the "
        "new lock (binding ctest f174_new_allocates_core_lock_and_op_lock)")
mut("F-066-unraisable", "py", "killed",
    ("pyproject.toml", '    "error::pytest.PytestUnraisableExceptionWarning",\n', ""),
    why="an exception Python ignores in a __del__ only warns, so the F-143 payloads' errors pass "
        "(test_f066_thread_and_unraisable_exceptions_fail_the_run)")
mut("F-066-child", "py", "killed",
    ("python/tests/conftest.py", '"-c", THREADS_FAIL + code,', '"-c", code,'),
    why="CP3-C-4: a run_isolated child whose thread raised exits 0 and its test passes "
        "(test_f066_a_thread_exception_in_a_child_fails_its_test)")
mut("F-005", "py-ft-hooks", "killed",
    (PYT, "    if (!atomic_compare_exchange_strong(&self->initializing, &idle, 1)) {",
     "    if (0 && !atomic_compare_exchange_strong(&self->initializing, &idle, 1)) {  /* MUTANT */"),
    why="CP2B-C-9: a reopen() inside another's config walk builds a second engine (test_f005_a_reopen_inside_another_"
        "is_refused: the overlap forced by the walk seam)", threaded=True)
mut("F-225", "ci", "killed",
    ("demo/ci/validate_matrix.py", '        if stray := sorted((SRC / "python" / "timelog").glob("_timelog*.so")):',
     "        if stray := []:   # MUTANT"),
    why="a leg runs with a module a dev build staged in the checkout's python/timelog "
        "(test_f225_a_leg_fails_on_a_module_staged_in_its_checkout)")

# ---- publish-first (CP8): a flush lets a compaction publish that asked for flush_mu go first (F-214) -----------------
mut("F-214", "core", "killed",
    (TL, "    while (tl_atomic_load_u32(&tl->publish_waiting, TL_MO_SEQ_CST) != 0) {",
     "    while (0 && tl_atomic_load_u32(&tl->publish_waiting, TL_MO_SEQ_CST) != 0) {   /* MUTANT */"),
    only("f214_a_waiting_publish_goes_before_the_next_flush", "f214_a_drain_of_many_memruns_lets_the_publish_go_first"),
    threaded=True,
    why="a flush no longer lets a waiting compaction publish go first: next to a tight flush loop, flush_mu's "
        "unfairness lets hundreds of flushes publish ahead of it, and on one CPU a drain publishes every memrun ahead "
        "of it (f214_a_waiting_publish_goes_before_the_next_flush, f214_a_drain_of_many_memruns_lets_the_publish_go_first)")
mut("F-214-per-memrun", "core", "killed",
    (TL, "    for (;;) {\n        flush_let_publish_first(tl);\n        tl_record_t* seal_dropped = NULL;",
     "    flush_let_publish_first(tl);   /* MUTANT: once per tl_flush */\n    for (;;) {\n"
     "        tl_record_t* seal_dropped = NULL;"),
    only("f214_a_drain_of_many_memruns_lets_the_publish_go_first"), threaded=True,
    why="a flush waits once per tl_flush, not before each memrun: a publish that asks in mid-drain waits for the whole "
        "drain (f214_a_drain_of_many_memruns_lets_the_publish_go_first)")
mut("F-214-failed-build", "core", "killed",
    (CMP, "        if (st != TL_OK) {\n            publish_unlock_flush(tl);\n            return st;\n        }\n"
          "#ifdef TL_TEST_HOOKS\n        if (tl_test_publish_hook != NULL) {",
     "        if (st != TL_OK) {\n            TL_UNLOCK_FLUSH(tl);   /* MUTANT: the request stays up */\n"
     "            return st;\n        }\n#ifdef TL_TEST_HOOKS\n        if (tl_test_publish_hook != NULL) {"),
    only("f104_enomem_in_an_estimating_step_keeps_every_row"),
    accept="the defect is the hang: every later flush waits for a request nobody lowers, so the named test ends at its watchdog",
    why="a failed build leaves the publish's request up: every later flush waits for good, and the 300 s test watchdog "
        "ends the run, the cost of this kill (f104_enomem_in_an_estimating_step_keeps_every_row)")
# ---- cp6a-fix-a (CP6a fix-up): the tombstones shared like the run (CP6A-A-1); the panel's missing killers: the
# cache drops (CP6A-A-3, C-5), the oracle and seq-pin rows (C-4), the TSan handoff (C-3) -----------------------------
mut("F-043-tombs-oracle", "oracle", "killed", _IVS,
    why="the same under the oracle: a held snapshot sees a later delete inside the pending ones")
mut("F-043-tombs-trim", "core", "killed",
    (IV, "    while (st == TL_OK && same < k && same < n &&\n", "    while (0 && st == TL_OK && same < k && same < n &&   /* MUTANT */\n"),
    why="a delete adjacent to the last one counts as a rewrite, so under a reader it copies every pending delete "
        "(f043_capture_after_a_delete_shares_the_tombstones: the deletes allocated 32,024, 320,024 and 1,024,568 B)")
mut("F-043-tombs-pred", "core-tsan", "killed",
    (IV, "        memcpy(&iv->data[lo + same], &pieces.data[same], (n - same) * sizeof(tl_interval_t));\n",
     "        memcpy(&iv->data[lo], pieces.data, n * sizeof(tl_interval_t));   /* MUTANT: rewrites the unchanged pieces */\n"),
    why="a delete adjacent to the last one writes the unchanged last interval again while a reader reads it: a data "
        "race on the same bytes (f043_tsan_handoff_of_shared_buffers, step 2)")
mut("F-043-tombs-pin", "core", "killed",
    (MV, "        mv->tombs_buf = tl_rcbuf_acquire(mt->tombs);\n        mv->active_tombs = TL_RCBUF_DATA(mv->tombs_buf, const tl_interval_t);\n",
     "        mv->tombs_buf = NULL;   /* MUTANT: the tombstones are not pinned */\n"
     "        mv->active_tombs = TL_RCBUF_DATA(mt->tombs, const tl_interval_t);\n"),
    why="a capture reads the tombstones without a reference: a copy on write frees them under it "
        "(f043_memviews_share_the_tombstones)")
_CAPSEQ = (MV, "        mv->run_seq_buf = tl_rcbuf_acquire(mt->run_seqs);\n        mv->active_run = TL_RCBUF_DATA(mv->run_buf, const tl_record_t);\n"
               "        mv->active_run_seqs = TL_RCBUF_DATA(mv->run_seq_buf, const tl_seq_t);\n",
           "        mv->run_seq_buf = NULL;   /* MUTANT: the seqs are not pinned */\n"
           "        mv->active_run = TL_RCBUF_DATA(mv->run_buf, const tl_record_t);\n"
           "        mv->active_run_seqs = TL_RCBUF_DATA(mt->run_seqs, const tl_seq_t);\n")
mut("F-043-seqs", "core", "killed", _CAPSEQ,
    why="a capture reads the run's seqs without a reference: a growth or seal frees them under it "
        "(f043_seal_keeps_what_a_memview_shares: mv.run_seq_buf == mt.run_seqs)")
mut("F-043-seqs-oracle", "oracle", "killed", _CAPSEQ,
    why="the same under the oracle's held snapshots (CP6A-C-4: fuzz_ops cfg 1, #429 verify held snapshot)")
mut("F-043-grow-oracle", "oracle", "killed",
    ("core/src/internal/tl_rcbuf.h", "    if (b != NULL && !tl_rcbuf_shared(b)) {\n",
     "    if (b != NULL) {   /* MUTANT: grow in place under readers */\n"),
    why="a buffer grows in place while a held snapshot reads it (CP6A-C-4: fuzz_ops cfg 1, #429 verify held snapshot)")
_RCB = "core/src/internal/tl_rcbuf.h"
mut("F-043-tsan-shared", "core-tsan", "killed",
    (_RCB, "    return tl_atomic_load_u32(&b->refcnt, TL_MO_ACQUIRE) > 1;\n",
     "    return tl_atomic_load_u32(&b->refcnt, TL_MO_RELAXED) > 1;   /* MUTANT */\n"), only("f043_tsan_handoff_of_shared_buffers"),
    why="the writer's sharing check is relaxed: a reader's reads no longer happen before the in-place growth that "
        "follows its release (f043_tsan_handoff_of_shared_buffers, step 1)")
mut("F-043-tsan-release", "core-tsan", "killed",
    (_RCB, "        TL_REFCOUNT_RELEASE(&b->refcnt, tl__free(b->alloc, b),\n"
           "                            \"rcbuf double-release: refcnt was 0 before decrement\");\n",
     "        if (tl_atomic_fetch_sub_u32(&b->refcnt, 1, TL_MO_RELAXED) == 1) { tl__free(b->alloc, b); }   /* MUTANT */\n"), only("f043_tsan_handoff_of_shared_buffers"),
    why="a reader's release of a shared buffer is relaxed: the same edge is lost (f043_tsan_handoff_of_shared_buffers, "
        "step 1)")
mut("F-043-cache-batch", "core", "killed",
    (TL, "    tl__drop_memview_cache(tl);\n    tl_status_t insert_st = tl_memtable_insert_batch(",
     "    tl_status_t insert_st = tl_memtable_insert_batch(   /* MUTANT: cache kept */"),
    why="a batch keeps the stale cached memview, which shares the run: crossing a doubling copies it and both stay "
        "live, 25,165,872 B instead of 12,582,736 (f043_capture_after_append_shares_the_run, the batch phase)")
mut("F-043-cache-delete", "core", "killed",
    (TL, "    tl__drop_memview_cache(tl);\n    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, t1, t2, seq);\n",
     "    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, t1, t2, seq);   /* MUTANT: cache kept */\n"),
    why="tl_delete_range keeps the cached memview, which shares the pending deletes: one inside them copies all of "
        "them, 32,056 B at 1,001 (f043_deletes_drop_the_cached_memview)")
mut("F-043-cache-before", "core", "killed",
    (TL, "    tl__drop_memview_cache(tl);\n    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, TL_TS_MIN, cutoff, seq);\n",
     "    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, TL_TS_MIN, cutoff, seq);   /* MUTANT: cache kept */\n"),
    why="the same for tl_delete_before over the pending deletes (f043_deletes_drop_the_cached_memview)")
mut("F-043-cache-flush", "core", "killed",
    (TL, "            tl__drop_memview_cache(tl);\n            st = tl_memtable_seal_ex(",
     "            st = tl_memtable_seal_ex(   /* MUTANT: cache kept */"),
    why="the tl_flush seal keeps a cached memview that shares the run, so the run is sealed unfitted: 32,768 slots "
        "for 21,845 records (f108_seal_fits_the_run, the tl_flush phase)")
mut("F-043-cache-tryseal", "core", "killed",
    (TL, "    tl__drop_memview_cache(tl);   /* a reader may have filled it while we waited */\n",
     "    /* MUTANT: the seal keeps the cache */\n"),
    why="the seal of tl_wait_backpressure keeps a cached memview a reader filled after the busy write, so the run "
        "is sealed unfitted: 32 slots for 22 records (f043_wait_backpressure_seal_drops_the_cached_memview)")
# ---- core/U8 (CP8): Windows sync (F-035, F-036). Both fixes sit in tl_sync.c's Windows branch, which no suite here
# compiles (D20: one isolated commit, pending the core-debug-windows job). F-035 has no row: only a race detector sees
# the plain owner field, and no Windows leg runs one. F-036's test runs on every platform; this row plants the clamp
# mistake it guards against, the largest wait made a zero timeout, in the POSIX branch the suite compiles.
mut("F-036", "core", "killed",
    ("core/src/internal/tl_sync.c", "    ts.tv_sec += timeout_ms / 1000;\n",
     "    if (timeout_ms == UINT32_MAX) {\n        timeout_ms = 0;   /* MUTANT: the largest wait made a zero timeout */\n"
     "    }\n    ts.tv_sec += timeout_ms / 1000;\n"),
    only("f036_sync_cond_timedwait_max_timeout_signalled"), threaded=True,
    why="a wait of UINT32_MAX ms times out at once, before the signal 10 ms later "
        "(f036_sync_cond_timedwait_max_timeout_signalled)")
# ---- claude-automation (CP9b): no workflow runs Claude Code (F-072, F-134). The deleted files cannot come back
# through an anchor, so each row puts the action back as a job of a workflow that stays.
mut("F-072", "ci", "killed",
    (".github/workflows/docs-check.yml", "\njobs:\n",
     "\njobs:\n  claude:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: anthropics/claude-code-action@v1\n"),
    why="an @claude job is back, with the action's App token (v1.4.0's claude.yml)")
mut("F-134", "ci", "killed",
    (".github/workflows/tests-pr.yml", "\njobs:\n",
     "\njobs:\n  claude-review:\n    runs-on: ubuntu-latest\n    steps:\n"
     "      - uses: anthropics/claude-code-action@v1\n        with:\n          prompt: /code-review:code-review\n"),
    why="the claude-review check is back on every pull request (v1.4.0's claude-code-review.yml)")
# ---- ci/packaging-metadata (CP9b): the sdist's contents (F-081) and the PEP 639 and extras metadata (F-018, F-088).
# Their defects live in pyproject.toml and show only in a built sdist or an installed distribution, which no suite here
# builds: the pkg leg judges them (revert_deferred.txt). These rows keep the guards themselves from going blind.
mut("F-081-check", "ci", "killed",
    (VM, "    extra, missing = sorted(top - set(SDIST_TOP)), sorted(set(SDIST_TOP) - top)\n", "    extra, missing = [], []\n"),
    why="the sdist check passes any top level: docs/, demo/ or a stray file ships unseen "
        "(test_f081_the_sdist_check_takes_only_what_builds_and_tests_the_package)")
mut("F-081-ci-check", "ci", "killed",
    (".github/workflows/packaging-pr.yml",
     ("      - name: Verify sdist contents\n        if: matrix.wheel_tag == 'cp313'\n"
      "        run: python demo/ci/validate_matrix.py sdist-check dist/timelog_lib-*.tar.gz\n"), ""),
    why="packaging-pr no longer checks the sdist it builds (test_f081_packaging_pr_checks_the_sdist_and_runs_the_"
        "suite_on_its_install)")
mut("F-081-ci-install", "ci", "killed",
    (".github/workflows/packaging-pr.yml",
     '          python -m pip install "${sdist_path}[test]"\n          python -m pytest python/tests -q\n',
     '          python -m pip install "${sdist_path}[test]"\n'),
    why="packaging-pr installs the sdist but runs no test on it, so a file the allow-list drops goes unseen "
        "(test_f081_packaging_pr_checks_the_sdist_and_runs_the_suite_on_its_install)")
# ---- binding-read-path (CP7): the binding halves of F-089 (with F-102 item 1) and F-049. The core halves are
# l1-read-path's; F-164 is decision D16 (documented, no code: no row) ------------------------------------------------
mut("F-089-lazy", "py", "killed",
    (PYT, "    return (PyObject*)pyit;\n",
     "    (void)PyObject_Length((PyObject*)pyit);   /* MUTANT: creation counts the range again, as 1.4.0 */\n"
     "    return (PyObject*)pyit;\n"),
    why="every iterator counts its range when it is created (binding ctest f089_iterator_creation_does_not_count)")
mut("F-089-retry", "py", "killed",
    ("bindings/cpython/src/py_iter.c", "        if (st != TL_OK) {\n            return st;\n        }\n        self->counted = 1;\n",
     "        if (st != TL_OK) {\n            self->counted = 1;   /* MUTANT: a failed count is never tried again */\n"
     "            return st;\n        }\n        self->counted = 1;\n"),
    why="after a failed count len(it) and repr(it) report 0 rows left instead of counting again (cp7-b-8; binding "
        "ctest f089_failed_count_raises_and_is_retried)")
mut("F-089-len-error", "py", "killed",
    ("bindings/cpython/src/py_iter.c", "        if (st != TL_OK) {\n            return st;\n        }\n        self->counted = 1;\n",
     "        if (st != TL_OK) {\n            return TL_OK;   /* MUTANT: a failed count reads as 0 rows left */\n"
     "        }\n        self->counted = 1;\n"),
    why="len(it) and repr(it) report 0 rows left on a failed count and raise nothing (cp7-c-3's m6; binding ctest "
        "f089_failed_count_raises_and_is_retried)")
mut("F-049-contains", "py", "killed",
    ("python/timelog/__init__.py", "            return next(it, None) is not None   # a record is a (ts, obj) tuple; no count (F-049)",
     "            return len(it) > 0   # MUTANT: 1.4.0 counts the point's matches"),
    why="`ts in log` counts every record at ts (test_f049_contains_reads_one_record_and_never_counts)")
# ---- ci/ci-matrix (CP9b): the OS by Python matrix, the debug CPython job and the seam tests on GitHub (F-071). The
# workflows run on GitHub only; WorkflowTests checks what they run.
TPR = ".github/workflows/tests-pr.yml"
mut("F-071", "ci", "killed",
    (TPR, "        os: [ubuntu-latest, windows-latest, macos-latest]\n", "        os: [ubuntu-latest, windows-latest]\n"),
    why="macOS builds and runs no core or binding test again (test_f071_every_os_runs_every_python_and_every_suite)")
mut("F-071-windows-debug", "ci", "killed",
    (TPR, "          cmake -S . -B build -DCMAKE_BUILD_TYPE=Debug\n          -DTIMELOG_BUILD_PYTHON=OFF\n",
     "          cmake -S . -B build -DCMAKE_BUILD_TYPE=Release\n          -DTIMELOG_BUILD_PYTHON=OFF\n"),
    why="no Windows job runs the TL_DEBUG code: assertions, lock tracker, mutex owner field (F-035, F-036; "
        "test_f071_every_os_runs_every_python_and_every_suite)")
mut("F-071-debug-cpython", "ci", "killed", (TPR, "          debug: true\n", ""),
    why="py-debug installs a release CPython: no Py_DEBUG assertion checks a deallocation (F-093; "
        "test_f071_a_debug_cpython_runs_the_facade_suite)")
mut("F-071-seams", "ci", "killed",
    (".github/workflows/compatibility-baseline-pr.yml",
     '            cmake-args: "-DCMAKE_C_FLAGS=-DTL_PY_MODULE_TEST_HOOKS"\n', ""),
    why="the compat freethreading leg builds no test seams, so no GitHub job runs a seam test "
        "(test_f071_the_free_threaded_compat_legs_build_and_run_the_test_seams)")
mut("cp12-e-2", "ci", "killed", (TPR, '"3.14", "3.15"]', '"3.14"]'),
    why="3.15 ships wheels that no PR leg tests (test_f071_every_os_runs_every_python_and_every_suite)")
# F-148: main runs the PR workflows, the release can call tests-pr and sanitizers, the badges show main.
mut("F-148", "ci", "killed", (TPR, "  push:\n    branches: [main]\n", ""),
    why="a push to main runs no Release-mode, Windows or macOS suite again (v1.4.0; "
        "test_f148_main_runs_the_pr_workflows_and_the_release_can_call_them)")
mut("F-148-call", "ci", "killed", (".github/workflows/sanitizers.yml", "  workflow_call:\n", ""),
    why="the release workflow cannot need the sanitizer jobs (F-061; "
        "test_f148_main_runs_the_pr_workflows_and_the_release_can_call_them)")
mut("F-148-badge", "ci", "killed",
    ("README.md", "/tests-pr.yml/badge.svg?branch=main&event=push)", "/tests-pr.yml/badge.svg)"),
    why="the Tests badge shows the last run of any branch, a pull request's too "
        "(test_f148_the_tests_and_packaging_badges_show_main)")
mut("F-148-group", "ci", "killed",
    (TPR, "  group: tests-pr-${{ github.workflow }}-${{ github.event_name }}-${{ github.ref }}\n",
     "  group: tests-pr-${{ github.ref }}\n"),
    why="a release run that calls tests-pr from main shares main's push group: either cancels the other "
        "(test_f148_main_runs_the_pr_workflows_and_the_release_can_call_them)")
# ---- ci/release-path (CP9b): a tag publishes only from main, after tests-pr, sanitizers and both builds, with the
# sdist installed and tested (F-061). The workflows run on GitHub only; WorkflowTests runs the ancestry step's script.
RPY, RTP = ".github/workflows/release-pypi.yml", ".github/workflows/release-testpypi.yml"
mut("F-061", "ci", "killed",
    (RPY, "    needs: [tests, sanitizers, build-sdist, build-wheels]\n", "    needs: [build-sdist, build-wheels]\n"),
    why="PyPI publishes a tag that no test ran on, as 1.4.0 did "
        "(test_f061_publishing_needs_the_tests_the_sanitizers_and_both_builds)")
mut("F-061-ancestry", "ci", "killed",
    (RPY, '--is-ancestor "$GITHUB_SHA" refs/remotes/origin/main;', '--is-ancestor "$GITHUB_SHA" HEAD;'),
    why="the tag is compared with the commit it tags, so a tag off main publishes "
        "(test_f061_a_tag_publishes_only_from_main)")
mut("F-061-sdist", "ci", "killed", (RPY, '          python -m pytest python/tests -q -m "not stress"\n', ""),
    why="the published sdist is installed but runs no test "
        "(test_f061_the_release_installs_its_sdist_and_runs_the_suite_before_publishing)")
mut("F-061-token", "ci", "killed",
    (RPY, "\npermissions:\n  contents: read\n", "\npermissions:\n  contents: read\n  id-token: write\n"),
    why="every job, tests-pr and sanitizers included, may mint the PyPI publish token "
        "(test_f061_publishing_needs_the_tests_the_sanitizers_and_both_builds)")
mut("F-061-testpypi", "ci", "killed",
    (RTP, "    needs: [tests, sanitizers, build-sdist, build-wheels]\n", "    needs: [build-sdist, build-wheels]\n"),
    why="the dry run publishes to TestPyPI before tests-pr and sanitizers pass "
        "(test_f061_publishing_needs_the_tests_the_sanitizers_and_both_builds)")
# F-063: CI_TESTS.md's required checks are the jobs that run on every pull request (its rulesets are settings).
mut("F-063", "ci", "killed", ("docs/CI_TESTS.md", "25. `Sanitizers / sanitizers`, the ASan and UBSan job\n", ""),
    why="the owner's list leaves out a job that runs on every pull request, as 1.4.0's left out ASan and CodeQL "
        "(test_f063_ci_docs_require_every_job_that_runs_on_each_pull_request)")
mut("F-063-path", "ci", "killed",
    ("docs/CI_TESTS.md", "27. `CodeQL / Analyze (python)`\n",
     "27. `CodeQL / Analyze (python)`\n28. `Correctness E2E (PR) / correctness-e2e-pr`\n"),
    why="a path-filtered check is required: a pull request outside its paths can never merge "
        "(test_f063_ci_docs_require_every_job_that_runs_on_each_pull_request)")

# ---- l1-read-path (CP7): reads allocate with malloc; point lookups stream past TL_POINT_EAGER_MAX matches; L1 is one
# chained source and counts and stats take the manifest's L1 prefix sums; page spans seek their first L1 segment (F-109,
# F-049, F-089, F-228)
mut("F-109", "core", "killed",
    (TL, "    tl_iter_t* it = tl__malloc(alloc, sizeof(*it));   /* F-109: see iter_create_internal */",
     "    tl_iter_t* it = TL_NEW(alloc, tl_iter_t);   /* MUTANT: calloc, then memset */"),
    only("f109_reads_make_no_calloc"),
    why="a point lookup's iterator comes from calloc again (f109_reads_make_no_calloc)")
_PT = "core/src/query/tl_point.c"
mut("F-049", "core", "killed",
    (_PT, "    if (result->count == TL_POINT_EAGER_MAX) {",
     "    if (0 && result->count == TL_POINT_EAGER_MAX) {   /* MUTANT */"),
    only("f049_point_lookup_streams_many_duplicates"),
    why="a point lookup holds every match before its first record again: 3 MB for 100,000 at one timestamp "
        "(f049_point_lookup_streams_many_duplicates)")
mut("F-049-oracle", "oracle", "killed",
    (TL, "        return (st == TL_EOVERFLOW) ? tl_iter_equal(snap, ts, out) : st;",
     "        return (st == TL_EOVERFLOW) ? tl_iter_since(snap, ts, out) : st;   /* MUTANT */"),
    why="past TL_POINT_EAGER_MAX matches the streaming fallback reads [ts, +inf), not [ts, ts + 1): diff_model, "
        "built with a cap of 8, compares point lookups with the model")
_SN = "core/src/query/tl_snapshot.c"
_F089 = only("f089_reads_visit_as_many_l1_segments_at_500_as_at_8000")
mut("F-089", "core", "killed",
    (_SN, "    total += m->l1_prefix[hi - 1] - m->l1_prefix[lo + 1];",
     "    for (size_t j = lo + 1; j + 1 < hi; j++) {   /* MUTANT: the inner segments one by one */\n"
     "        total += tl_manifest_l1_get(m, j)->record_count;\n    }"), _F089,
    why="a count, and so len() and stats, visits every L1 segment of its range again "
        "(f089_reads_visit_as_many_l1_segments_at_500_as_at_8000)")
mut("F-089-start", "core", "killed",
    ("core/src/query/tl_plan.c", "    if (tl_iter_source_l1_open(src, tl_manifest_l1_find_first_overlap(m, plan->t1),",
     "    if (tl_iter_source_l1_open(src, 0,   /* MUTANT */"), _F089,
    why="the L1 source starts at the first segment, not at the first that reaches t1: a read late in the log opens "
        "every earlier segment (f089_reads_visit_as_many_l1_segments_at_500_as_at_8000)")
mut("F-089-stats", "core", "killed",
    (TL, "    uint64_t total_pages = manifest->l1_pages_total;",
     "    uint64_t total_pages = 0;   /* MUTANT: the L1 pages summed one segment at a time */\n"
     "    for (uint32_t j = 0; j < tl_manifest_l1_count(manifest); j++) {\n"
     "        total_pages += tl_manifest_l1_get(manifest, j)->page_count;\n    }"), _F089,
    why="stats walks every L1 segment for its page total again "
        "(f089_reads_visit_as_many_l1_segments_at_500_as_at_8000)")
mut("F-089-count-oracle", "oracle", "killed",
    (_SN, "    total += m->l1_prefix[hi - 1] - m->l1_prefix[lo + 1];",
     "    total += m->l1_prefix[hi - 1] - m->l1_prefix[lo];   /* MUTANT: the first edge segment twice */"),
    why="a count over three or more L1 segments counts its first segment twice: diff_model compares every count "
        "API with the model")
mut("F-089-oracle", "oracle", "killed",
    ("core/src/query/tl_merge_iter.c", "            size_t i = tl_manifest_l1_find_first_overlap(src->l1, target);",
     "            size_t i = tl_manifest_l1_find_first_overlap(src->l1, target) + 1;   /* MUTANT */"),
    why="a seek of the L1 source skips the segment that holds its target: diff_model's deletes over compacted data, "
        "with the memtable empty of records, make the filter seek")
mut("F-089-cover", "core", "killed",
    (_SN, "        if (f->max_seq > m->l1_max_applied_seq) {", "        if (0 && f->max_seq > m->l1_max_applied_seq) {   /* MUTANT */"),
    _F089,
    why="a count under a pending delete newer than all of L1 steps over each L1 segment the delete covers again: "
        "251 visits at 500 segments and 4,001 at 8,000 under [n / 2, TL_TS_MAX) (cp7-a-2; "
        "f089_reads_visit_as_many_l1_segments_at_500_as_at_8000)")
mut("F-089-cover-oracle", "oracle", "killed",
    (_SN, "                total -= m->l1_prefix[b - 1] - m->l1_prefix[i + 1];",
     "                total -= m->l1_prefix[b] - m->l1_prefix[i + 1];   /* MUTANT: the last covered segment twice */"),
    why="a count deducts the last L1 segment a newer pending delete covers twice: diff_model compares every count "
        "API with the model")
mut("F-089-search", "core", "killed",
    (_SN, "        for (; i < hi - 1; i++) {\n            const tl_segment_t* seg = tl_manifest_l1_get(m, i);\n",
     "        for (i = lo + 1; i < hi - 1; i++) {   /* MUTANT: the step starts at the first inner segment */\n"
     "            const tl_segment_t* seg = tl_manifest_l1_get(m, i);\n"),
    only("f089_counts_after_a_later_compaction_visit_as_many_l1_segments_at_500_as_at_8000"),
    why="once a compaction ran after a pending delete, a count steps over every inner L1 segment before it too, "
        "with the same results (cp7-c-2's m1, on the per-segment loop; "
        "f089_counts_after_a_later_compaction_visit_as_many_l1_segments_at_500_as_at_8000)")
_MI = "core/src/query/tl_merge_iter.c"
_KEEP = ("uint32_t keep_pr = src->priority;   /* MUTANT: the first segment's tie key and watermark for all of L1 */\n"
         "tl_seq_t keep_wm = src->watermark;\n")
_BACK = "src->priority = keep_pr;\nsrc->watermark = keep_wm;\n"
mut("F-089-watermark", "core", "killed",
    (_MI, "        /* The L1 source goes on with its next segment (F-089). */\n",
     "        /* The L1 source goes on with its next segment (F-089). */\n" + _KEEP),
    (_MI, "            st = tl_segment_iter_next(si, out);\n        }\n", "            st = tl_segment_iter_next(si, out);\n"
     "        }\n" + _BACK),
    (_MI, "            (void)tl_iter_source_l1_open(src, TL_MAX(i, src->l1_next),\n"
          "                                         target, si->t2, si->t2_unbounded);\n",
     _KEEP + "            (void)tl_iter_source_l1_open(src, TL_MAX(i, src->l1_next),\n"
     "                                         target, si->t2, si->t2_unbounded);\n" + _BACK),
    only("f089_l1_source_takes_each_segments_watermark"),
    why="the L1 source keeps the watermark of the first segment it opens: once that segment was compacted after a "
        "pending delete, the delete's records in later, older segments come back (cp7-a-6; "
        "f089_l1_source_takes_each_segments_watermark)")
# F-233's partial stop, at an L1 segment as new as the delete, is unreachable. Compaction filters with every
# snapshot delete, so such a segment holds no record under one. A record newer than the delete and in its
# range merges only together with the delete's carrier: a capped merge takes an L0 prefix, and L0 keeps
# publication order (F-350). That merge applies the delete and leaves no residual one (F-041). A cut L1
# segment keeps its source's records, generation and watermark. So a walk that never stops there is an
# equivalent mutant (cp7-c's m4).
mut("F-233", "core", "killed",
    (_MI, "            it->l1_src = src;\n",
     "            it->l1_src = src;\n"
     "            it->max_watermark = TL_MAX(it->max_watermark, src->l1->l1_max_applied_seq);   /* MUTANT: all of L1 */\n"),
    only("f233_bounded_reads_drop_as_many_records_after_another_window_is_compacted"),
    why="a skip past a pending delete needs it newer than every L1 segment again, as at 675cae4: after a "
        "compaction of any other window a bounded read drops 30,000 deleted records one by one where it dropped 1 "
        "(f233_bounded_reads_drop_as_many_records_after_another_window_is_compacted)")
_PS = ("core/src/query/tl_pagespan_iter.c",
       "            it->seg_idx = (uint32_t)tl_manifest_l1_find_first_overlap(it->manifest, t1);")
mut("F-228", "core", "killed", (*_PS, "            it->seg_idx = 0;   /* MUTANT: the walk starts at the first segment */"),
    only("f228_late_window_span_visits_as_many_l1_segments_at_500_as_at_8000"),
    why="a page-span read over a late window steps over every earlier L1 segment "
        "(f228_late_window_span_visits_as_many_l1_segments_at_500_as_at_8000)")
mut("F-228-oracle", "oracle", "killed",
    (*_PS, "            it->seg_idx = (uint32_t)tl_manifest_l1_find_first_overlap(it->manifest, t1) + 1;   /* MUTANT */"),
    why="a page-span read skips the first L1 segment that reaches t1: fuzz_ops compares page spans with its model")
# ---- ci/workflow-hardening (CP9b): no schedule (F-064), path filters (F-074), read-only tokens (F-073), job, pytest
# and ctest timeouts (F-147), pinned actions and tools (F-062), Dependabot (F-065). The workflows run on GitHub only;
# WorkflowTests checks what they run.
_WF = ".github/workflows/"
mut("F-064", "ci", "killed",
    (_WF + "codeql.yml", "  pull_request:\n  workflow_dispatch:\n",
     '  pull_request:\n  schedule:\n    - cron: "0 4 * * 1"\n  workflow_dispatch:\n'),
    why="CodeQL has a schedule again: 60 days without activity disable it, and then it runs on no trigger "
        "(test_f064_no_workflow_has_a_schedule)")
mut("F-074", "ci", "killed", (_WF + "correctness-e2e-main.yml", '      - "CMakeLists.txt"\n', ""),
    why="a push to main that changes only CMakeLists.txt starts no Correctness E2E run, as the 1.4.0 release commit "
        "did (test_f074_path_filters_name_every_input_of_their_workflow)")
mut("F-073", "ci", "killed", (_WF + "tests-pr.yml", "\npermissions:\n  contents: read\n\njobs:\n", "\njobs:\n"),
    why="tests-pr takes the repository's default token permissions again, write if the setting says so "
        "(test_f073_every_token_reads_only_but_where_a_job_needs_more)")
mut("F-147", "ci", "killed",
    (_WF + "tests-pr.yml", "    runs-on: windows-latest\n    timeout-minutes: 30\n", "    runs-on: windows-latest\n"),
    why="a hung core-debug-windows job holds its runner for GitHub's six hours "
        "(test_f147_every_job_stops_before_githubs_six_hours)")
mut("F-147-pytest", "py", "killed", ("pyproject.toml", "timeout = 120\n", ""),
    why="no pytest test has a time limit: a hang holds the job (test_f147_a_hung_test_fails_at_its_time_limit)")
mut("F-147-ctest", "ci", "killed",
    ("bindings/cpython/CMakeLists.txt",
     "    set_tests_properties(\n        py_handle_tests py_timelog_tests py_iter_tests py_span_tests py_maint_b5_tests"
     " py_errors_tests\n        py_module_tests py_module_exec_tests\n        PROPERTIES TIMEOUT 300\n    )\n", ""),
    why="a hung binding ctest runs until the job's own limit (test_f147_every_binding_ctest_has_a_timeout)")
_RPY = _WF + "release-pypi.yml"
mut("F-062", "ci", "killed",
    (_RPY, "pypa/gh-action-pypi-publish@7245906fb61fa33a13554f9d5fb856fe61758086 # v1.14.3",
     "pypa/gh-action-pypi-publish@release/v1"),
    why="the job that holds the PyPI token runs whatever release/v1 names when it starts, as 1.4.0's did "
        "(test_f062_every_action_is_pinned_to_a_commit_with_its_version)")
mut("F-062-tools", "ci", "killed",
    (_RPY, "python -m pip install -c .github/release-requirements.txt cibuildwheel",
     "python -m pip install --upgrade pip cibuildwheel"),
    why="the release wheels are built by the latest cibuildwheel (test_f062_the_published_files_are_built_with_pinned_tools)")
mut("F-062-backend", "ci", "killed",
    (_RPY, "          CIBW_ENVIRONMENT: PIP_CONSTRAINT=.github/build-requirements.txt\n", ""),
    why="every isolated wheel build takes the latest scikit-build-core, as 1.4.0's took 1.0.3 "
        "(test_f062_the_published_files_are_built_with_pinned_tools)")
mut("F-065", "ci", "killed",
    (".github/dependabot.yml", '  - package-ecosystem: github-actions\n    directory: "/"\n    schedule:\n'
     '      interval: weekly\n    cooldown:\n      default-days: 7\n    groups:\n      actions:\n        patterns: ["*"]\n', ""),
    why="nothing proposes an update of the action pins, so they only age (test_f065_dependabot_proposes_updates_for_every_pin)")

# ---- backward-navigation (CP7): tl_max_ts and tl_prev_ts search with counts, not a walk of every record (F-106)
mut("F-106", "core", "killed",
    (TL, "        d = (d > INT64_MAX / 2) ? INT64_MAX : 2 * d + 1;",
     "        d = 0;   /* MUTANT: windows of one timestamp: the search walks down */"),
    only("f106_backward_navigation_costs_as_much_at_500_as_at_8000_records"),
    why="a backward search steps down one timestamp at a time, linear in the gap it crosses "
        "(f106_backward_navigation_costs_as_much_at_500_as_at_8000_records)")
mut("F-106-error", "core", "killed",
    (TL, "    *any = (n > 0);\n    return st;\n",
     "    *any = (n > 0);\n    (void)st;\n    return TL_OK;   /* MUTANT: a failed count reads as no record */\n"),
    only("f106_backward_navigation_returns_a_count_error"),
    why="max_ts and prev_ts read a count's allocation failure as an empty window and answer TL_EOF or an earlier "
        "record (plan-a-13; f106_backward_navigation_returns_a_count_error)")
mut("F-106-oracle", "oracle", "killed",
    (TL, "    tl_ts_t hi = TL_MIN(ts - 1, b.max_ts);",
     "    tl_ts_t hi = TL_MIN(ts, b.max_ts);   /* MUTANT: prev_ts may return ts itself */"),
    why="prev_ts searches [.., ts] instead of [.., ts - 1]: diff_model compares prev_ts with the model at "
        "existing timestamps")
mut("F-106-bounds", "core", "killed",
    (TL, "    return tl__nav_last_in(snap, b.min_ts, b.max_ts, out);",
     "    return tl__nav_last_in(snap, b.min_ts, snap->max_ts, out);   /* MUTANT: the snapshot's bound */"),
    (TL, "    tl_ts_t hi = TL_MIN(ts - 1, b.max_ts);", "    tl_ts_t hi = TL_MIN(ts - 1, snap->max_ts);   /* MUTANT */"),
    only("f106_max_ts_counts_from_the_largest_stored_record"),
    why="max_ts and prev_ts start their search at the snapshot's bound again, which spans pending deletes: 125 counts "
        "after delete_range(n - 10, TL_TS_MAX) where the gap to the last stored record allows 7 (cp7-b-2; "
        "f106_max_ts_counts_from_the_largest_stored_record)")
# ---- cp7-fix-a (CP7 fix-up): a count of a memtable run checks only the records under a delete (cp7-c-4)
mut("F-102-active", "core", "killed",
    (A, "    uint64_t visible = (uint64_t)(hi - lo);\n    for (size_t k = 0; k < over.len; k++) {\n",
     "    tl_intervals_cursor_t cur;   /* MUTANT: the walk of every record in the range, as at 675cae4 */\n"
     "    tl_intervals_cursor_init(&cur, over);\n    TL_TEST_RECORD_CHECKS(hi - lo);\n    uint64_t visible = 0;\n"
     "    for (size_t i = lo; i < hi; i++) {\n"
     "        tl_seq_t tomb_seq = tl_intervals_cursor_max_seq(&cur, data[i].ts);\n"
     "        if (tomb_seq == 0 || tomb_seq <= ((seqs != NULL) ? seqs[i] : watermark)) {\n"
     "            visible++;\n        }\n    }\n    return visible;\n"
     "    for (size_t k = 0; k < over.len; k++) {\n"),
    only("f102_counts_check_only_the_memtable_records_under_a_delete"),
    why="a count checks every memtable record in its range once any delete lies in the range: 10,000 and 100,000 "
        "checks for a delete over L1 only (cp7-c-4; f102_counts_check_only_the_memtable_records_under_a_delete)")
mut("F-102-active-oracle", "oracle", "killed",
    (A, "        size_t a = TL_MAX(lo, tl_record_lower_bound(data, len, f->start));",
     "        size_t a = TL_MAX(lo, tl_record_lower_bound(data, len, f->start) + 1);   /* MUTANT */"),
    why="a count of a memtable run skips the first record under each delete: diff_model compares every count API "
        "with the model")
# ---- tombstone-slices (CP7): F-102 items 2 to 4. Two binary searches find each source's deletes over a read's range;
# a read takes one source's slice in place and unions only when two or more sources contribute; each count deduction
# takes only the deletes over its own source.
_TU = "core/src/internal/tl_tombstone_utils.h"
_F102V = only("f102_reads_walk_as_many_tombstones_at_10k_as_at_100k")
mut("F-102-scan", "core", "killed",
    (_TU, "    while (lo < hi) {   /* the first interval that ends past t1 */\n        size_t mid = lo + (hi - lo) / 2;\n"
          "        if (!tombs.data[mid].end_unbounded && tombs.data[mid].end <= t1) {\n            lo = mid + 1;\n"
          "        } else {\n            hi = mid;\n        }\n    }\n",
     "    while (lo < hi && !tombs.data[lo].end_unbounded && tombs.data[lo].end <= t1) {   /* MUTANT: a scan from the "
     "first */\n        TL_TEST_TOMB_VISITS(1);\n        lo++;\n    }\n"), _F102V,
    why="a read scans each source's deletes from the first again (1.4.0): a narrow count or iterator and next_ts walk "
        "every pending delete before their range (f102_reads_walk_as_many_tombstones_at_10k_as_at_100k)")
mut("F-102-borrow", "core", "killed",
    (_TU, "    if (v->len == 0) {\n        *v = s;\n        return TL_OK;\n    }\n",
     "    if (0) {   /* MUTANT: the first source's slice is copied too */\n        *v = s;\n        return TL_OK;\n    }\n"),
    only("f102_narrow_reads_copy_no_pending_tombstones"),
    why="a read copies the deletes over its range though one source holds them all (1.4.0): 256 B for one delete, "
        "next_ts every delete past its timestamp (f102_narrow_reads_copy_no_pending_tombstones)")
mut("F-102-deduct", "core", "killed",
    (A, "    tl_intervals_imm_t over = tl_tombstones_slice((tl_intervals_imm_t){tombs, tomb_count},\n"
        "                                                  eff_lo, eff_hi, false);\n"
        "    tl_seq_t watermark = tl_segment_applied_seq(seg);",
     "    tl_intervals_imm_t over = {tombs, tomb_count};   /* MUTANT: every delete of the range */\n"
     "    tl_seq_t watermark = tl_segment_applied_seq(seg);"), _F102V,
    why="a segment deducts every delete of the count's range, not only those over its records (1.4.0): a count over "
        "narrow runs walks the pending deletes once per run (f102_reads_walk_as_many_tombstones_at_10k_as_at_100k)")
mut("F-102-slice-oracle", "oracle", "killed",
    (_TU, "        if (!tombs.data[mid].end_unbounded && tombs.data[mid].end <= t1) {",
     "        if (tombs.data[mid].start < t1) {   /* MUTANT: by start, so the delete that straddles t1 is missed */"),
    why="a read's slice of the deletes leaves out the one that straddles t1: diff_model's ranges start inside deletes "
        "(39 of 40 logs mismatch)")
mut("F-102-union-oracle", "oracle", "killed",
    (_TU, "    tl_status_t st = tl_tombstones_union_into(acc, *v, s);\n    if (st == TL_OK) {\n"
          "        *v = tl_intervals_as_imm(acc);\n    }\n    return st;\n",
     "    (void)acc;\n    return TL_OK;   /* MUTANT: a second source's deletes are dropped */\n"),
    why="a read keeps the deletes of the first source that holds some: diff_model's logs hold deletes in the "
        "memtable, sealed memruns and L0 at once (37 of 40 logs mismatch)")

# ---- adaptive-review (CP6d): the window from the data, in epochs through the warm-up (F-104, F-205, F-216, F-221,
# F-222, F-213); the validator's watermark check across L0 and L1 -----------------------------------------------------
mut("watermark-check", "core", "killed",
    (TL, "                if (tl_segment_iter_next(&it, &rec) == TL_OK) {\n"
         "                    return TL_EINTERNAL;   /* an applied delete over a live record */",
     "                if (0 && tl_segment_iter_next(&it, &rec) == TL_OK) {   /* MUTANT */\n"
     "                    return TL_EINTERNAL;   /* an applied delete over a live record */"),
    only("f104_validate_checks_the_watermark_across_levels"),
    why="tl_validate checks no L0 delete against the L1 segments it overlaps: a cut that took a newer watermark "
        "would hide a pending delete unseen (f104_validate_checks_the_watermark_across_levels)")
mut("grid-no-trim", "core", "killed",
    ("core/src/storage/tl_window.c", "    if (i + 1 < g->n && (*unbounded || *end > g->e[i + 1].start)) {",
     "    if (0 && i + 1 < g->n && (*unbounded || *end > g->e[i + 1].start)) {   /* MUTANT */"),
    why="a window over an epoch's end reaches past the next epoch's start: two L1 windows would overlap "
        "(f104_the_grid_maps_and_splits)")
mut("debt-epoch-size", "core", "killed",
    (CMP, "        double ratio = (double)covered / (double)((uint64_t)w_end - (uint64_t)w_start);",
     "        double ratio = (double)covered / (double)g->e[tl_grid_epoch(g, w_start)].size;   /* MUTANT */"),
    only("f104_delete_debt_reads_each_window_by_its_own_length"),
    why="CP6D-1B-1: delete debt divides by the epoch's window size: a delete over a whole epoch-trimmed window reads "
        "a share of the full size (f104_delete_debt_reads_each_window_by_its_own_length)")
AD = "core/src/maint/tl_adaptive.c"
mut("F-221", "core", "killed", (AD, "    double wd = (double)d[(s - 1) / 2] *", "    double wd = (double)d[s - 1] *   /* MUTANT */"),
    why="the window is the longest fill time, not the median: one record at ts 0 sets a 229-year window "
        "(f221_one_record_at_ts0_does_not_set_the_adaptive_window)")
mut("F-222", "core", "killed", (AD, "(wd >= 0x1p63) ? TL_TS_MAX :", "(wd >= 0x1p63) ? 0 :   /* MUTANT */"),
    why="an estimate past int64 gives no window, and the open-time hour stays (f222_an_estimate_past_int64_saturates)")
mut("F-104-doubling", "core", "killed",
    (CMP, "        if (basis == 0 || total / 2 >= basis || (total >= warm && basis < warm)) {",
     "        if (1) {   /* MUTANT: an estimate at every compaction of the warm-up */"),
    why="the warm-up estimates at every compaction: a denser block below a doubling switches "
        "(f104_warmup_switches_once_per_doubling)")
mut("F-213-bounds", "core", "killed",
    (AD, "    if (cfg->max_window > 0 && w > cfg->max_window) {",
     "    if (0 && cfg->max_window > 0 && w > cfg->max_window) {   /* MUTANT */"),
    why="the picked window ignores max_window (f213_target_bounds_and_quantum_shape_the_window)")
mut("cut-watermark", "core", "killed",
    (CMP, "false, old->generation, old->applied_seq, &ctx->output_l1[0]);",
     "false, old->generation, tl->op_seq, &ctx->output_l1[0]);   /* MUTANT */"),
    why="the cut segment takes the newest watermark: a newer delete still in L0 no longer applies to it, 101 records "
        "read instead of 98 (f104_a_cut_changes_no_read)")
mut("cut-watermark-oracle", "oracle", "killed",
    (CMP, "false, old->generation, old->applied_seq, &ctx->output_l1[0]);",
     "false, old->generation, tl->op_seq, &ctx->output_l1[0]);   /* MUTANT */"),
    why="the cut segment takes the newest watermark: diff_model's provisional phase deletes two records of the cut "
        "window, the merge consumes the delete without applying it, and they come back (CP6d commit 5)")
mut("picker-moves-oracle", "oracle", "killed",
    (CMP, "                if (n_l1 == 0) {\n                    candidate_window = w;",
     "                if (1) {   /* MUTANT: the estimate replaces the grid with L1 too */\n"
     "                    candidate_window = w;"),
    why="an estimate replaces the grid while L1 exists: a compaction of the provisional phase builds a window over "
        "an old one and fails H-14 with TL_EINVAL (CP6d commit 5)")
mut("cut-generation", "core", "killed",
    (CMP, "false, old->generation, old->applied_seq, &ctx->output_l1[0]);",
     "false, tl->next_gen, old->applied_seq, &ctx->output_l1[0]);   /* MUTANT */"),
    why="the cut segment takes a new generation: a range read flips a tie with a newer L0 record "
        "(f104_a_cut_changes_no_read)")
mut("no-resume", "core", "killed",
    ("core/src/storage/tl_window.c", "    if (resume) {\n        out->e[out->n].start = c;",
     "    if (0 && resume) {   /* MUTANT */\n        out->e[out->n].start = c;"),
    why="a switch into the gap below L1 does not resume the old grid at the next segment's window: a late record there "
        "builds an overlapping window, TL_EINVAL (f104_history_below_live_data_keeps_both_grids)")
mut("epoch-cap", "core", "killed",
    ("core/src/storage/tl_window.c", "    if (n > TL_GRID_MAX) {\n        return false;",
     "    if (0 && n > TL_GRID_MAX) {   /* MUTANT */\n        return false;"),
    why="a split past TL_GRID_MAX epochs writes past the grid (f104_the_grid_maps_and_splits)")
mut("head-newest", "core", "killed",
    (CMP, "            pst = tl_adaptive_window(m, target, a, &tl->alloc, &w, &head);\n",
     "            pst = tl_adaptive_window(m, target, a, &tl->alloc, &w, &head);\n"
     "            for (uint32_t i = 0; i < tl_manifest_l0_count(m); i++) {   /* MUTANT: head, the newest L0 record */\n"
     "                const tl_segment_t* s0 = tl_manifest_l0_get(m, i);\n"
     "                if (s0->record_count > 0 && s0->record_max_ts > head) head = s0->record_max_ts;\n"
     "            }\n"),
    why="the newest L0 record places the epoch: a far record in L0 puts it past the dense block "
        "(f104_far_records_do_not_place_the_epoch)")
mut("picker-enomem", "core", "killed",
    (AD, "        return TL_ENOMEM;   /* never \"no estimate\"", "        return TL_OK;   /* MUTANT */ /* never \"no estimate\""),
    why="no sample buffer reads as no estimate: the first compaction builds L1 on the open-time window "
        "(f104_enomem_in_an_estimating_step_keeps_every_row)")
mut("no-cut", "core", "killed",
    (CMP, "    if (lo != NULL && (lo->window_end_unbounded || lo->window_end > b)) {\n        *cut = tl_segment_acquire(lo);",
     "    if (0 && lo != NULL && (lo->window_end_unbounded || lo->window_end > b)) {   /* MUTANT */\n"
     "        *cut = tl_segment_acquire(lo);"),
    only("f104_switch_beside_readers"), threaded=True,
    why="a switch cuts nothing: the next compaction builds a window over lo's, H-14 refuses it with TL_EINVAL for good, "
        "and the worker's L0 never drains beside the readers (f104_switch_beside_readers)")
# Re-expressed by core/U6 (D5): no record reaches TL_TS_MAX, so b = lo->max_ts + 1 cannot overflow, and the guard
# stops a switch at TL_TS_MAX, the only gap past a segment that reaches TL_TS_MAX - 1. The mutant: the pre-D5 guard.
mut("gap-ts-max", "core", "killed",
    (CMP, "    if (lo != NULL && lo->max_ts >= TL_TS_MAX - 1) {",
     "    if (lo != NULL && lo->max_ts == TL_TS_MAX) {   /* MUTANT: the guard before D5 */"),
    only("f222_no_switch_past_ts_max"),
    why="a switch puts an epoch at TL_TS_MAX, where no record can be: 2 epochs for 1 (f222_no_switch_past_ts_max)")

# ---- core/U6 (CP8): assertion policy and dead paths (F-112, F-037, F-041, F-111, F-034); D5, no record at TL_TS_MAX
# (F-010's delete side). F-037, F-041 and F-111 have no row: their changes delete or retype code no input reaches, so a
# mutant that restores it is equivalent.
mut("F-112", "core", "killed",
    (A, "        gross = (dec <= gross) ? (gross - dec) : 0;\n    }\n\n    return gross;",
     "        TL_ASSERT(dec <= gross);   /* MUTANT: an assert before the fallback */\n"
     "        gross = (dec <= gross) ? (gross - dec) : 0;\n    }\n\n    return gross;"),
    only("f112_count_segment_overlapping_tombstones_clamps"),
    why="an assert before the segment count's clamp: Debug aborts, and release drops the clamp, 2^64 - 10 for 0 "
        "(f112_count_segment_overlapping_tombstones_clamps)")
mut("F-034-tsan", "core-tsan", "killed",
    ("CMakeLists.txt", "    add_compile_definitions(_POSIX_C_SOURCE=200809L)\n",
     "    add_compile_definitions(_POSIX_C_SOURCE=200809L)\n    add_compile_definitions(TL_DEBUG=1)   # MUTANT: the Debug counter, for TSan\n"),
    ("core/src/query/tl_snapshot.h", "    tl_atomic_u32   iter_count; ", "    uint32_t        iter_count; "),
    ("core/src/query/tl_snapshot.c", "    tl_atomic_fetch_add_u32(&snap->iter_count, 1, TL_MO_RELAXED);",
     "    snap->iter_count++;   /* MUTANT: 1.4.0's plain counter */"),
    ("core/src/query/tl_snapshot.c", "uint32_t prev = tl_atomic_fetch_sub_u32(&snap->iter_count, 1, TL_MO_RELAXED);",
     "uint32_t prev = snap->iter_count--;"),
    ("core/src/query/tl_snapshot.c", "tl_atomic_init_u32(&snap->iter_count, 0);", "snap->iter_count = 0;"),
    ("core/src/query/tl_snapshot.c", "tl_atomic_load_relaxed_u32(&snap->iter_count) == 0", "snap->iter_count == 0"),
    why="the Debug iterator counter is a plain uint32_t again: threads sharing a snapshot race on it, and TSan reports "
        "the race in tl_snapshot_iter_created or _destroyed, on any CPU count (f034_shared_snapshot_iterators, the "
        "group core_group_concurrency). Replaces row F-034, whose kill by assert was luck")
mut("F-010-d5", "core", "killed",
    (TL, "    if (ts == TL_TS_MAX) {\n        return TL_EINVAL;   /* D5",
     "    if (0 && ts == TL_TS_MAX) {   /* MUTANT */\n        return TL_EINVAL;   /* D5"),
    only("f010_append_at_ts_max_is_rejected"),
    why="tl_append stores a record at TL_TS_MAX, which no delete reaches (f010_append_at_ts_max_is_rejected)")
mut("F-010-d5-py", "py", "killed",
    (PYT, "    if (v == TL_TS_MAX) {\n        PyErr_Format(PyExc_ValueError,",
     "    if (0 && v == TL_TS_MAX) {   /* MUTANT */\n        PyErr_Format(PyExc_ValueError,"),
    why="the binding leaves TL_TS_MAX to the core's TL_EINVAL: append() raises 'invalid argument', which does not "
        "name the limit (test_f010_deletes_reach_every_record, test_f010_writes_at_ts_max_raise_and_store_nothing)")
mut("F-010-d5-facade", "py", "killed",
    ("python/timelog/__init__.py", "                    if ts == TL_TS_MAX:   # append()'s error (D5)",
     "                    if False:   # MUTANT"),
    why="extend()'s check of a list lets TL_TS_MAX through to the engine's chunks: 4,096 records of the list are "
        "stored before the row raises (test_f019_one_bad_row_in_a_list_stores_nothing[list-TL_TS_MAX])")
mut("F-010-d5-batch", "core", "killed",
    (TL, "        if (records[i].ts == TL_TS_MAX) {", "        if (0 && records[i].ts == TL_TS_MAX) {   /* MUTANT */"),
    only("f010_append_at_ts_max_is_rejected"),
    why="tl_append_batch stores a batch that holds a record at TL_TS_MAX (f010_append_at_ts_max_is_rejected)")
# ---- cp9a-contract (CP9a): the contract tests of F-136 and F-087: TL_EBUSY means applied, a failed publish, TL_TS_MIN
# through the public API, the allocation sweep, starts and stops next to a writer
_F136_API = only("f136_ebusy_means_committed")
_BUSY_EARLY = "    if (tl_memtable_should_seal(&tl->memtable)) {   /* MUTANT */\n        TL_UNLOCK_WRITER(tl);\n        return TL_EBUSY;\n    }\n"
for _n, _a in [("append", "    tl_status_t insert_st = tl_memtable_insert(&tl->memtable, ts, handle, seq);\n"),
               ("batch", "    tl_status_t insert_st = tl_memtable_insert_batch(&tl->memtable, records, n,\n"),
               ("delete", "    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, t1, t2, seq);\n")]:
    mut(f"F-136-busy-{_n}-not-applied", "core", "killed", (TL, _a, _BUSY_EARLY + _a), _F136_API,
        why=f"a {_n} that finds the sealed queue full returns TL_EBUSY without taking effect (f136_ebusy_means_committed)")
mut("F-136-wait-timeout-ok", "core", "killed",
    (TL, "    if (!have_space) {\n        return TL_EBUSY;\n    }\n\n    seal_st = try_seal_once", "    if (!have_space) {\n        return TL_OK;   /* MUTANT */\n    }\n\n    seal_st = try_seal_once"),
    only("f136_write_wait_times_out_busy_and_stored"), threaded=True,
    why="a write whose in-write wait timed out reports TL_OK: the caller never learns of the backpressure "
        "(f136_write_wait_times_out_busy_and_stored)")
mut("F-136-raising-row-rolled-back", "py", "killed",
    (PYT, "        /* Record IS in engine; do NOT rollback INCREF, un-register or retry. */\n",
     "        (void)tl_delete_range(self->tl, ts, ts + 1);   /* MUTANT: the row that raises is rolled back */\n"),
    why="append() rolls back the row that raises TimelogBusyError (ebusy_raise_triggers_exception, binding ctest)")
mut("F-136-extend-busy-rolled-back", "py", "killed",
    (PYT, "    if (st == TL_OK || st == TL_EBUSY) {\n        /* The payloads were registered before the engine call",
     "    if (st == TL_OK || (st == TL_EBUSY && atomic_load_explicit(&self->busy_policy, memory_order_relaxed) == TL_PY_BUSY_RAISE)) {   /* MUTANT */\n        /* The payloads were registered before the engine call"),
    why="extend() under flush or silent treats a busy chunk as failed: it raises and loses rows "
        "(test_f091_f136_extend_under_backpressure_commits_every_row_once[...-flush], [...-silent])")
mut("F-087-compaction-drops-on-failure", "core", "killed",
    (CMP, "    st = tl_compact_publish(&ctx);\n    if (st == TL_OK) {",
     "    st = tl_compact_publish(&ctx);\n    if (st == TL_EBUSY && ctx.on_drop_handle != NULL) {   /* MUTANT */\n        for (size_t i = 0; i < ctx.dropped_len; i++) {\n            ctx.on_drop_handle(ctx.on_drop_ctx, ctx.dropped_records[i].ts, ctx.dropped_records[i].handle);\n        }\n    }\n    if (st == TL_OK) {"),
    only("f087_compaction_drops_each_handle_once"),
    why="a compaction whose publish failed fires its drops, and the retry fires them again (F-087 item 3)")
_F087_MIN = only("f087_ts_min_end_to_end_origin_zero", "f087_ts_min_end_to_end_origin_1000")
mut("F-087-ts-min-prev", "core", "killed",
    (TL, "    if (ts == TL_TS_MIN) {\n        return TL_EOF;\n    }\n\n    /* The stored records' bounds", "    /* MUTANT: ts - 1 wraps */\n\n    /* The stored records' bounds"),
    _F087_MIN, why="tl_prev_ts(TL_TS_MIN) wraps to the top of the domain and answers the last record (F-087 item 5)")
mut("F-087-ts-min-until", "core", "killed",
    (TL, "    return iter_create_internal((tl_snapshot_t*)snap, TL_TS_MIN, t2, false, out);", "    return iter_create_internal((tl_snapshot_t*)snap, TL_TS_MIN + 1, t2, false, out);   /* MUTANT */"),
    _F087_MIN, why="tl_iter_until skips a record at TL_TS_MIN (F-087 item 5)")
mut("F-087-ts-min-delete", "core", "killed",
    (TL, "    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, t1, t2, seq);", "    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, t1 == TL_TS_MIN ? t1 + 1 : t1, t2, seq);   /* MUTANT */"),
    _F087_MIN, why="a delete of [TL_TS_MIN, x) misses the record at TL_TS_MIN (F-087 item 5)")
mut("F-087-ts-min-compact", "core", "killed", ("core/src/storage/tl_window.c", "    int64_t start = (ps == TL__WPOS_VAL) ? s : TL_TS_MIN;", "    if (ps == TL__WPOS_BELOW) {   /* MUTANT */\n        *out_start = TL_TS_MIN;\n        *out_end = TL_TS_MIN;\n        *end_unbounded = false;\n        return;\n    }\n    int64_t start = s;"),
    _F087_MIN, why="F-024's empty bottom window: a record at TL_TS_MIN never compacts (F-087 item 5)")
mut("F-022-sweep", "core", "killed", (IV, "    if (st == TL_OK) {\n        st = (rc != NULL) ? intervals_reserve_shared(",
                                      "    if (st == TL_OK) {\n        memcpy(&iv->data[lo], pieces.data, TL_MIN(n, k) * sizeof(tl_interval_t));   /* MUTANT */\n"
                                      "        st = (rc != NULL) ? intervals_reserve_shared("),
    only("f022_sweep_delete"), why="the splice writes its pieces before the reserve: the public API's half-applied delete (f022_sweep_delete)")
mut("F-087-sweep-open-leak", "core", "killed",
    (TL, "fail_manifest:\n    tl_memtable_destroy(&tl->memtable);\n", "fail_manifest:\n"),   # MUTANT
    only("f087_sweep_open"), why="tl_open's ladder leaks the memtable (f087_sweep_open counts the blocks left)")
mut("F-087-sweep-batch-enomem-busy", "core", "killed",
    (TL, "        /* All-or-nothing batch semantics: on failure no records are inserted,\n         * so the caller may safely retry the entire batch. */\n        return insert_st;",
     "        return TL_EBUSY;   /* MUTANT */"),
    only("f087_sweep_append"), why="tl_append_batch reports a batch that took TL_ENOMEM as stored (f087_sweep_append)")
mut("F-087-sweep-flush-leak", "core", "killed",
    (TL, "    tl_manifest_builder_destroy(&builder);\n    if (st != TL_OK) {\n        tl_manifest_release(base);\n        tl_segment_release(seg);\n        return st;",
     "    tl_manifest_builder_destroy(&builder);\n    if (st != TL_OK) {\n        tl_manifest_release(base);   /* MUTANT */\n        return st;"),
    only("f087_sweep_flush"), why="a flush whose manifest build failed leaks its segment (f087_sweep_flush counts the blocks left)")
mut("F-087-sweep-compact-leak", "core", "killed",
    (CMP, "            *capped = ctx.capped;\n        }\n    }\n    tl_compact_ctx_destroy(&ctx);\n    return st;",
     "            *capped = ctx.capped;\n        }\n    }\n    if (st == TL_OK) {   /* MUTANT */\n        tl_compact_ctx_destroy(&ctx);\n    }\n    return st;"),
    only("f087_sweep_compact"), why="a compaction that failed keeps its snapshot and outputs (f087_sweep_compact: tl_close's assertion in Debug, the blocks left in Release)")
mut("F-087-sweep-nav-false-eof", "core", "killed",
    (TL, "    tl_status_t st = tl_iter_since(snap, t1, &it);\n    if (st != TL_OK) {\n        return st;\n    }\n\n    tl_record_t rec;",
     "    tl_status_t st = tl_iter_since(snap, t1, &it);\n    if (st != TL_OK) {\n        return TL_EOF;   /* MUTANT */\n    }\n\n    tl_record_t rec;"),
    only("f087_sweep_reads"), why="tl_next_ts answers TL_EOF, no record, when its iterator cannot allocate (f087_sweep_reads)")
_F087_RACE = only("f087_start_stop_race_keeps_every_record")
mut("F-087-stop-busy-says-ok", "core", "killed",
    (TL, "            return TL_EBUSY;  /* Another thread is joining; TL_OK means quiesced. */", "            return TL_OK;  /* MUTANT */"),
    _F087_RACE, threaded=True, why="a tl_maint_stop that finds another stop in flight reports TL_OK, quiesced, before the worker exited")
mut("F-087-stop-loses-sealed", "core", "killed",
    (TL, "    TL_LOCK_MAINT(tl);\n    if (st == TL_OK) {\n        tl->maint_state = TL_WORKER_STOPPED;",
     "    TL_LOCK_WRITER(tl);   /* MUTANT */\n    tl__drop_memview_cache(tl);\n    TL_LOCK_MEMTABLE(tl);\n    if (tl_memtable_has_sealed(&tl->memtable)) {\n        tl_memtable_pop_oldest(&tl->memtable, &tl->memtable_cond);\n    }\n    TL_UNLOCK_MEMTABLE(tl);\n    TL_UNLOCK_WRITER(tl);\n    TL_LOCK_MAINT(tl);\n    if (st == TL_OK) {\n        tl->maint_state = TL_WORKER_STOPPED;"),
    _F087_RACE, threaded=True, why="a stop drops the oldest sealed memrun: the records written next to starts and stops are not all stored")

# ---- cp8-fix-a: what the CP8 panel and its verifier confirmed --------------------------------------------------------
mut("F-041-mul", "core", "killed",
    ("core/src/internal/tl_math.h", "            if (a < INT64_MAX / b) {\n", "            if (a != -1 && a < INT64_MAX / b) {   /* MUTANT */\n"),
    only("ds_math_overflow_i64"),
    why="the multiply's check misses -1 * INT64_MIN, whose result does not fit, once its redundant INT64_MIN case is "
        "gone (ds_math_overflow_i64)")
mut("F-010-d5-parse", "py", "killed",
    (PYT, "    if (tl_py_coerce_ts(PyTuple_GET_ITEM(pair, 0), ts) < 0 ||\n        tl_py_validate_record_ts(*ts) < 0) {\n",
     "    if (tl_py_coerce_ts(PyTuple_GET_ITEM(pair, 0), ts) < 0) {   /* MUTANT */\n"),
    why="the raw type's extend stops naming TL_TS_MAX: the engine's TL_EINVAL refuses the record with a bare invalid "
        "argument (test_f010_raw_extend_names_the_limit_at_ts_max)")
mut("F-100-shape", "ci", "killed",
    ("demo/ci/check_docs_consistency.py", """LOCK_DECL_RE = re.compile(r"^\\s*(?:PyThread_type_lock|tl_py_mutex_t|PyMutex|pthread_mutex_t)\\s*\\**\\s*"
                          r"(\\w+(?:\\s*,\\s*\\**\\s*\\w+)*)\\s*;", re.MULTILINE)
""", """LOCK_DECL_RE = re.compile(r"^\\s*(?:PyThread_type_lock|tl_py_mutex_t)\\s+(\\w+)\\s*;", re.MULTILINE)   # MUTANT
"""),
    why="the lock check reads two declaration shapes again: a new PyMutex field goes unnamed in the lock docs "
        "(test_f100_every_binding_lock_is_named_where_the_locks_are_described)")
mut("F-040-ext", "py", "killed",
    ("bindings/cpython/CMakeLists.txt", "target_link_libraries(_timelog PRIVATE timelog)\n",
     "target_link_libraries(_timelog PRIVATE timelog_hooks)   # MUTANT\n"),
    why="the extension links the tests' library and carries its 15 tl_test_ symbols, where the consumer suite's check "
        "of libtimelog.a cannot see them (test_f040_the_extension_carries_no_test_seams)")
mut("F-216-warn-top", "py", "killed",
    (PYT, "    if (ts <= TL_PY_UNIT_BOUND || ts == (long long)TL_TS_MAX - 1 ||\n", "    if (ts <= TL_PY_UNIT_BOUND ||   /* MUTANT */\n"),
    why="the sentinel D5 advises, TL_TS_MAX - 1, warns and spends the warning, so -W error refuses it and a real ns "
        "write goes unwarned (test_f216_the_sentinel_at_ts_max_minus_1_does_not_spend_the_warning)")
mut("fuzz-no-new-execs", "ci", "killed",
    ("demo/ci/validate_matrix.py", "        elif new < 1:\n", "        elif False:   # MUTANT\n"),
    why="a fuzz run that replayed its corpus and ran no new input passes the leg, as every full tier did before F-236 "
        "(test_f236_a_fuzz_run_that_only_replays_its_corpus_fails_the_leg)")
mut("F-075", "ci", "killed", (".github/workflows/coverage.yml", "--xml native.xml --fail-under-line ", "--xml native.xml --print-summary "),
    why="the native coverage job has no ratchet any more; killed by test_f075_native_coverage_runs_every_suite_and_fails_under_its_ratchet")
mut("F-087-lab-drain", "ci", "killed",
    ("lab/harness.py", "            if not self.log.maint_step():\n                break\n", "            break\n"),
    why="the lab's compact() only arms a request in manual mode and never compacts (test_f087_the_lab_really_compacts_in_manual_mode)")
mut("F-150-ci-names-lab", "ci", "killed", (".github/workflows/compatibility-baseline-pr.yml", "the long soak runs locally.", "the long soak is the local lab."),
    why="a workflow names the private lab (test_f150_no_workflow_names_the_lab)")
mut("F-150-no-lab-skip", "ci", "killed", (VM, "    if not tracked([\"lab/run_lab.py\"]):\n        L.notes.append(f\"lab: {NO_LAB}\")\n        return 0, \"\"\n", ""),
    why="ft-tsan-full fails in a checkout without the lab instead of noting it (test_f150_the_lab_legs_say_why_without_a_lab)")
mut("F-150-strip-keeps-lab", "ci", "killed", ("demo/ci/strip_lab.py", 'kept = [e for e in entries if e.split(b"\\t", 1)[1] != LAB.encode()]', "kept = entries"),
    why="strip_lab.py leaves lab/ in the history (test_f150_strip_lab_filters_the_history_and_the_maps)")
mut("F-150-strip-keeps-ids", "ci", "killed", ("demo/ci/strip_lab.py", 'lambda m: new_id(m.group()) or m.group()', "lambda m: m.group()"),
    why="strip_lab.py leaves the old commit IDs in the revert map (test_f150_strip_lab_filters_the_history_and_the_maps)")


# ---- cp9a-ratchet: the ratchet's own verdict (F-227), the oracle's seeds (F-215) and its flush check ------------------
_F227 = "test_f227_a_row_counts_as_killed_only_by_the_test_it_names"
mut("F-227", "ci", "killed",
    (MU, '            return "KILLED-OTHER", name\n', '            return "KILLED", name   # MUTANT\n'),
    why=f"a row counts as killed when any test fails: F-014 stood on a type checker's test ({_F227})")
mut("F-227-rerun", "ci", "killed", (MU, "        if kills and not hit and rc != 124 and self.name in STOPS:\n", "        if False:   # MUTANT\n"),
    why=f"pytest -x stops at another test's failure and the row reads KILLED-OTHER though its test fails too ({_F227})")
mut("F-227-timeout", "ci", "killed",
    (MU, '        return "TIMEOUT" if cut or name.endswith(TIMED_OUT) else "KILLED" if hit else "KILLED-OTHER", name\n',
     '        return "KILLED" if hit else "KILLED-OTHER", name   # MUTANT\n'),
    why=f"a test that timed out counts as a test that asserted ({_F227})")
mut("F-227-gate", "ci", "killed", (MU, '(bool(r["accept"]) and (r["result"] == "TIMEOUT" or not r.get("kills")))\n', '(r["result"] == "TIMEOUT" or not r.get("kills"))\n'),
    why="a kill by another test passes the leg with no reason (test_f227_a_kill_by_another_test_or_a_timeout_fails_the_"
        "leg_unless_the_row_accepts_it)")
mut("F-227-proven", "ci", "killed", (RC, '(bool(r.get("accept")) and (r["result"] == "TIMEOUT" or not r.get("kills")))', '(r["result"] == "TIMEOUT" or not r.get("kills"))'),
    why="revert_check covers a finding with a row killed by another test (test_f227_a_kill_by_another_test_or_a_timeout_"
        "fails_the_leg_unless_the_row_accepts_it)")
mut("F-227-names", "ci", "killed", (MU, '"no-open-log": "api_custom_logger",\n', "\n"),
    why="a row names no killer and nothing says so before the leg runs (test_f227_every_row_names_its_killer)")
mut("F-215", "oracle", "killed", ("core/tests/oracle/fuzz_ops.c", "    return rnd();\n}\n", "    return g_rng;   /* MUTANT */\n}\n"),
    why="fuzz_ops seed s + 1 replays seed s one draw later: setup() refuses seeds so few draws apart")
mut("F-044-flush-busy-oracle", "oracle", "killed",
    (TL, "        tl__maint_request_compact(tl);\n    }\n    return TL_OK;\n}\n\n/*====",
     "        tl__maint_request_compact(tl);\n    }\n    return tl->config.maintenance_mode == TL_MAINT_BACKGROUND ? TL_EBUSY : "
     "TL_OK;   /* MUTANT */\n}\n\n/*===="),
    kills="oracle_fuzz_ops:10:",
    why="tl_flush returns TL_EBUSY with the worker running: fuzz_ops took that as allowed until CP9a, though no flush "
        "returns it since F-044")


# ---- cp9b-fix-a: what the CP9b panel and its verifier confirmed ---------------------------------------------------
mut("F-120-path", "ci", "killed",
    (TPR, "        env:\n          PYTHONPATH: python\n        run: python -m pytest python/tests/test_facade.py -k f120 -rs\n",
     "        run: python -m pytest python/tests/test_facade.py -k f120 -rs\n"),
    why="the typing clients step cannot import timelog: required check 22 and both releases stay red (cp9b-a-2; "
        "test_f120_the_typing_job_runs_every_check_at_the_baseline_versions)")
mut("F-147-thread", "py", "killed", ("pyproject.toml", 'timeout_method = "thread"\n', ""),
    why="the signal method never ends a deadlock in C: it holds the job to its limit, no test named (cp9b-c-1; "
        "test_f147_a_deadlock_in_c_ends_at_the_time_limit)")
mut("F-076-f4", "py", "killed", (BS, '        "all_correct": total_timestamps == state.runner.rows_fed,\n', ""),
    why="F4 reads no timestamp and passes: nothing compares its count with the rows fed (cp9b-b-1; "
        "test_f076_an_engine_with_empty_spans_fails_f4)")
mut("F-076-j2", "py", "killed", ("demo/timelog_demo.py", "exponent <= 1.5,  # a true", "exponent <= 1.2,  # a true"),
    why="J2's limit of 1.2 fails a pristine engine in 12 of 300 runs at load (cp9b-c-12; "
        "test_f076_j2_and_j3_judge_scaling_not_noise)")
mut("F-076-j3", "py", "killed",
    ("demo/timelog_demo.py", "            samples = []\n            for _ in range(3):\n",
     "            samples = []\n            for _ in range(1):\n"),
    why="J3 reads one scan per size: a pristine engine reads 3.5 or more in 18 of 300 runs (cp9b-c-12; "
        "test_f076_j2_and_j3_judge_scaling_not_noise)")
mut("F-076-numpy", "ci", "killed",
    (".github/workflows/benchmark-methodology-pr.yml", "        run: python -m pip install numpy==2.5.3\n",
     "        run: python -m pip --version\n"),
    why="F4 and F5 read nothing in CI and pass with 0 records (cp9b-b-2; "
        "test_f076_f077_the_benchmark_workflows_measure_with_numpy_and_open_no_pull_request)")
mut("F-081-cmake", "ci", "killed",
    (VM, '    rc = L.sh(["cmake", "-S", next(into.iterdir()), "-B", into / "build", *opts])\n', "    rc = 0\n"),
    why="the pkg leg no longer runs plain cmake on the unpacked sdist: the README's configure line can fail on it again, "
        "as with demos on by default (cp9b-b-3; test_f081_the_pkg_leg_runs_plain_cmake_on_the_unpacked_sdist)")
mut("F-081-below", "ci", "killed",
    (VM, '                   and not m.name.endswith(SDIST_BELOW) and "/lf_seeds/" not in m.name)\n',
     '                   and False)\n'),
    why="a private file below the top level ships and sdist-check stays green (cp9b-b-4; "
        "test_f081_the_sdist_check_takes_only_what_builds_and_tests_the_package)")
mut("F-081-release", "ci", "killed",
    (RPY, "      - name: Verify sdist contents\n        run: python demo/ci/validate_matrix.py sdist-check dist/timelog_lib-*.tar.gz\n\n", ""),
    why="the sdist that gets published is the one no check reads (cp9b-b-4; test_f081_each_release_checks_the_sdist_it_publishes)")
# The WorkflowTests read each workflow as GitHub does (PyYAML). Each row is a spelling or a switch that their text
# matching never saw (cp9b-c-3 to c-9, a-4).
_GATING, _RELEASE_GATE = ("test_every_workflow_parses_and_no_job_or_step_can_stop_gating",
                          "test_f061_nothing_opens_the_release_gate")
_DOCS, _CORR = _WF + "docs-check.yml", _WF + "correctness-e2e-main.yml"
_CHECKOUT = "uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0"
_PUBLISH = "  publish-pypi:\n    needs: [tests, sanitizers, build-sdist, build-wheels]\n"
_ANCESTRY = "      - name: Verify the tag is on main\n        shell: bash\n"
mut("F-061-publish-if", "ci", "killed", (_RPY, _PUBLISH, _PUBLISH + "    if: ${{ always() }}\n"),
    why=f"publish runs though the tests failed: if: always() overrides needs ({_GATING})")
mut("F-061-env", "ci", "killed", (_RPY, "    environment:\n      name: pypi\n", ""),
    why=f"the publish job names no environment, so no reviewer stands before PyPI ({_RELEASE_GATE})")
mut("F-061-upload", "ci", "killed",
    (_RPY, "\n  publish-pypi:\n", "\n  fast-publish:\n    needs: build-sdist\n    runs-on: ubuntu-latest\n"
     "    timeout-minutes: 30\n    steps:\n      - name: up\n        env:\n          TWINE_PASSWORD: ${{ secrets.PYPI_TOKEN }}\n"
     "        run: twine upload dist/*\n\n  publish-pypi:\n"),
    why=f"a second job uploads, past every gate of the publish job ({_RELEASE_GATE})")
mut("F-061-ancestry-if", "ci", "killed", (_RPY, _ANCESTRY, _ANCESTRY.replace("        shell", "        if: false\n        shell")),
    why=f"the step that keeps a tag on main never runs ({_RELEASE_GATE})")
mut("F-062-spelling", "ci", "killed", (_DOCS, _CHECKOUT, '"uses": actions/checkout@v4'),
    why="a floating action in a spelling a text match misses (test_f062_every_action_is_pinned_to_a_commit_with_its_version)")
mut("F-062-nameless", "ci", "killed",
    (_RPY, "      - name: Install wheel build tools\n        run: python -m pip install -c .github/release-requirements.txt cibuildwheel",
     "      - run: python -m pip install cibuildwheel"),
    why="the wheels' tool floats again, in a step with no name "
        "(test_f062_the_published_files_are_built_with_pinned_tools)")
mut("F-062-actionlint", "ci", "killed",
    (_DOCS, "          actionlint -shellcheck= -pyflakes=\n", "          actionlint -version\n"),
    why=f"nothing checks the workflows against GitHub's schema: an invalid file runs no job and fails no check ({_GATING})")
mut("F-064-flow", "ci", "killed",
    (_WF + "coverage.yml", "on:\n  pull_request:\n    types: [opened, synchronize, reopened, ready_for_review]\n  push:\n"
     "    branches: [main]\n  workflow_dispatch:\n",
     'on: {schedule: [{cron: "0 4 * * 1"}], pull_request: {}, push: {branches: [main]}, workflow_dispatch: {}}\n'),
    why="a schedule in flow style: 60 quiet days disable the workflow (test_f064_no_workflow_has_a_schedule)")
mut("F-071-coe", "ci", "killed",
    (TPR, "  test:\n    name: test (${{ matrix.os }}, ${{ matrix.python-version }})\n",
     "  test:\n    name: test (${{ matrix.os }}, ${{ matrix.python-version }})\n    continue-on-error: true\n"),
    why=f"the test job goes green whatever fails ({_GATING})")
mut("F-071-exit0", "ci", "killed",
    (TPR, '            python -m pytest python/tests -q \\\n            2>&1 | tee "${RUNNER_TEMP}/pytest-facade-${{ runner.os }}-'
     '${{ matrix.python-version }}.log"\n          exit_code=${PIPESTATUS[0]}\n          exit $exit_code\n',
     '            python -m pytest python/tests -q \\\n            2>&1 | tee "${RUNNER_TEMP}/pytest-facade-${{ runner.os }}-'
     '${{ matrix.python-version }}.log"\n          exit_code=${PIPESTATUS[0]}\n          exit 0\n'),
    why=f"a suite's failure no longer fails its step ({_GATING})")
mut("F-071-no-tests", "ci", "killed",
    (TPR, "-R '^py_.*_tests$' --no-tests=error", "-R '^py_.*_tests$' -E '.*' --no-tests=ignore"),
    why=f"ctest selects no binding test and passes ({_GATING})")
mut("F-073-block8", "ci", "killed",
    (TPR, "    runs-on: windows-latest\n    timeout-minutes: 30\n",
     "    runs-on: windows-latest\n    timeout-minutes: 30\n    permissions:\n        contents: write\n"),
    why="a job widens its token, indented as a text match misses "
        "(test_f073_every_token_reads_only_but_where_a_job_needs_more)")
mut("F-074-negation", "ci", "killed",
    (_CORR, '      - ".github/workflows/correctness-e2e-main.yml"\n',
     '      - ".github/workflows/correctness-e2e-main.yml"\n      - "!CMakeLists.txt"\n'),
    why="a later negation drops the input an earlier filter names (test_f074_path_filters_name_every_input_of_their_workflow)")
mut("F-074-engine", "ci", "killed", (_CORR, '      - "core/**"\n', ""),
    why="a change to the engine starts no run of the workflow that tests it "
        "(test_f074_path_filters_name_every_input_of_their_workflow)")
mut("F-074-star", "ci", "killed", (_CORR, '      - ".github/workflows/correctness-e2e-main.yml"\n', '      - ".github/*"\n'),
    why="GitHub's * stops at a slash, fnmatch's does not: a change to the workflow starts no run "
        "(test_f074_path_filters_name_every_input_of_their_workflow)")
mut("F-147-commented-job", "ci", "killed",
    (TPR, "  core-debug-windows:\n    # The test job", "  core-debug-windows: # win\n    # The test job"),
    (TPR, "    runs-on: windows-latest\n    timeout-minutes: 30\n", "    runs-on: windows-latest\n"),
    why="a job with a comment after its key has no limit and a text match does not see it "
        "(test_f147_every_job_stops_before_githubs_six_hours)")
mut("F-148-push-paths", "ci", "killed",
    (TPR, "  push:\n    branches: [main]\n", "  push:\n    branches: [main]\n    paths: ['docs/**']\n"),
    why="a push to main starts tests-pr only for the docs (test_f148_a_push_to_main_starts_every_check_in_full)")
mut("F-yaml-duplicate-key", "ci", "killed",
    (_DOCS, "\njobs:\n", "\njobs:\n  docs-check:\n    runs-on: ubuntu-latest\n    timeout-minutes: 30\n    steps:\n"
     "      - name: x\n        run: echo\n"),
    why=f"a duplicate job key: GitHub rejects the file, and a plain YAML load keeps the last one ({_GATING})")
mut("F-061-shadow", "ci", "killed",
    (RPY, '--is-ancestor "$GITHUB_SHA" refs/remotes/origin/main;', '--is-ancestor "$GITHUB_SHA" origin/main;'),
    why="a tag named origin/main on a commit off main passes the ancestry step (cp9b-a-7; "
        "test_f061_a_tag_publishes_only_from_main)")
mut("F-237", "ci", "killed", (TPR, '          - os: ubuntu-24.04-arm\n            python-version: "3.14t"\n', ""),
    why="free-threaded CPython, the build that races most, runs on no hardware that reorders under Linux "
        "(cp9b-b-9; test_f237_two_test_legs_run_on_native_arm)")
mut("F-237-artifact", "ci", "killed",
    (TPR, "          name: tests-pr-${{ matrix.os }}-${{ matrix.python-version }}\n",
     "          name: tests-pr-${{ runner.os }}-${{ matrix.python-version }}\n"),
    why="two Linux legs at one Python upload one artifact name, and the second upload fails its job "
        "(test_f237_two_test_legs_run_on_native_arm)")

# ---- cp9a-fix-a: the ratchet's verdict on a failed build and a cut-off oracle run (F-227) ------------------------------
mut("F-227-build-text", "ci", "killed",
    (MU, 'text = unquote("\\n".join(re.findall(r"^(?:\\S+:\\d+:\\d+: )?(?:fatal )?error: .*", log.read_text(errors="replace"), re.M)))' + "\n",
     'text = unquote(log.read_text(errors="replace"))   # MUTANT\n'),
    why="a failed build reads KILLED by words in the row's why= or the source a compiler echoes (test_f187_kills_must_hold_up)")
mut("F-227-oracle-hung", "ci", "killed",
    (MU, """{' - hung' if rc in (124, -9) else ''}\\n")""" + "\n", '\\n")   # MUTANT\n'),
    why="an oracle run that was cut off reads as a seeded failure, KILLED (test_f227_an_oracle_run_cut_off_reads_as_a_timeout)")

# ---- cp9a-fix-a: the wiring no row reveals by itself: each of these leaves every row reading KILLED (F-227) --------------
_WIRE = "test_f227_the_leg_passes_a_rows_killer_through_and_its_exit_says_so"
mut("F-227-wiring", "ci", "killed", (MU, 'named = r["kills"] if r["expect"] == "killed" else "."  # any kill surprises a row expected to survive\n', 'named = "."   # MUTANT\n'),
    why=f"Suite.run stops passing the row's killer: any failure kills every row, F-227 undone ({_WIRE})")
mut("F-227-exit-ok", "ci", "killed", (MU, '        r["ok"] = row_ok(r)\n', '        r["ok"] = True   # MUTANT\n'),
    why=f"main ignores row_ok: no row can fail the leg ({_WIRE})")
mut("F-227-exit-differ", "ci", "killed", (MU, 'differ = [r for r in rows if r["result"] in ("KILLED", "KILLED-OTHER", "TIMEOUT", "SURVIVED") and not r["ok"]]\n',
                                         'differ = [r for r in rows if r["result"] in ("KILLED", "SURVIVED") and not r["ok"]]\n'),
    why=f"the exit ignores KILLED-OTHER and TIMEOUT ({_WIRE})")
mut("F-227-dead-killer", "ci", "killed", (MU, '"no-open-log": "api_custom_logger",\n', '"no-open-log": "api_custom_logger_gone",\n'),
    why="a row's killer matches no test in the tree: found in 1 s, not after 2 hours (test_f227_every_killer_matches_a_test_in_the_tree)")

# ---- cp9a-fix-a: the strip script's moved-file check and the pre-push hook (F-150) ---------------------------------------
_STRIP, _HOOK = "demo/ci/strip_lab.py", "demo/ci/pre-push"
mut("F-150-strip-moved", "ci", "killed", (_STRIP, 'if moved := objects(tip, "--", LAB) - {EMPTY_BLOB} & objects(top):\n', "if moved := set():\n"),
    why="strip_lab.py passes a lab file under another name (test_f150_strip_lab_filters_the_history_and_the_maps)")
mut("F-150-strip-branch-first", "ci", "killed",
    (_STRIP, '    if bad:\n        return 1\n    git("update-ref", f"refs/heads/{branch}", top, "")  # "": the ref must not exist\n    return 0\n',
     '    git("update-ref", f"refs/heads/{branch}", top, "")\n    return 1 if bad else 0\n'),
    why="a failed check leaves a branch to push (test_f150_strip_lab_filters_the_history_and_the_maps)")
mut("F-150-hook-path", "ci", "killed", (_HOOK, '"$sha" -- lab)', '"$sha" -- labx)'),
    why="the pre-push hook lets a commit that holds lab/ through (test_f150_the_pre_push_hook_refuses_what_holds_the_lab)")
mut("F-150-hook-tree", "ci", "killed",
    (_HOOK, '    if ! git rev-parse -q --verify "$sha^{commit}" >/dev/null; then\n', "    if false; then\n"),
    why="the pre-push hook lets a bare tree or blob through, which rev-list passes with nothing printed "
        "(test_f150_the_pre_push_hook_refuses_what_holds_the_lab)")
# ---- FIN-HT: the hook and the stripper read the raw history and refuse what they cannot read (F-311) ---------------------
_F311 = "(test_f311_the_hook_and_the_stripper_read_the_raw_history_and_refuse_what_they_cannot_read)"
mut("F-311-hook-scan", "ci", "killed",
    (_HOOK, '    if ! held=$(git rev-list -1 --full-history "$sha" -- lab); then\n',
     '    held=$(git rev-list -1 --full-history "$sha" -- lab)\n    if false; then\n'),
    why="the hook drops the scan's exit status: a scan that fails with nothing printed lets the push through " + _F311)
mut("F-311-hook-raw", "ci", "killed", (_HOOK, "export GIT_NO_REPLACE_OBJECTS=1\n", ""),
    why="the hook reads through a replace ref that hides the commit holding lab/ " + _F311)
mut("F-311-strip-raw", "ci", "killed", (_STRIP, '    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"', "    pass"),
    why="the stripper reads through a replace ref: nothing to strip, while the push sends lab/ " + _F311)
mut("F-311-strip-shallow", "ci", "killed",
    (_STRIP, '    if text("rev-parse", "--is-shallow-repository") != "false":\n', "    if False:\n"),
    why="the stripper makes a branch from a shallow clone, whose cut can hide lab/ " + _F311)
# ---- FIN-HT: a binding build names its job's interpreter, a free-threaded job imports its build (CI26-314T-WRONG-PYTHON)
_CI26 = "(test_ci26_a_binding_build_names_its_python_and_a_free_threaded_job_imports_the_build)"
mut("CI26-python-path", "ci", "killed",
    (".github/workflows/tests-pr.yml", '          -DTIMELOG_BUILD_PY_TESTS=ON\n'
     '          -DPython3_EXECUTABLE="${{ steps.python.outputs.python-path }}"\n', '          -DTIMELOG_BUILD_PY_TESTS=ON\n'),
    why="tests-pr's binding build lets FindPython3 pick, which took ubuntu-latest's GIL 3.14 for the 3.14t job " + _CI26)
mut("CI26-import-step", "ci", "killed",
    (".github/workflows/compatibility-baseline-pr.yml", "      - name: Import the built extension (3.14t only)\n"
     "        if: matrix.python-version == '3.14t'\n        shell: bash\n        run: cmake -E env "
     '"PYTHONPATH=${GITHUB_WORKSPACE}/python" python -c "import timelog._timelog as m; print(m.__file__)"\n', ""),
    why="the freethreading baseline runs its tests on a build it never imported: a wrong build shows only as skips "
        + _CI26)
# ---- FIN-REL: the release path's claims 8, 10 and 3, and COORD-34 (F-313) ------------------------------------------------
mut("F-313-c8-timing", "ci", "killed",
    (SAN, '            python -m pytest python/tests -q -m "not timing" \\\n',
     '            python -m pytest python/tests -q \\\n'),
    why="the ASan job runs the timing tests, which pyproject.toml says every sanitizer leg deselects "
        "(test_f313_claim8_the_asan_job_deselects_the_timing_tests)")
mut("F-313-c8-bound", "ci", "killed",
    ("docs/CI_TESTS.md", "`python/tests/test_durability.py` has 3,600 s", "the durability slice has its own bound"),
    why="the 120 s rule names no test that sets its own bound (test_f313_claim8_the_ci_docs_name_each_test_with_its_own_time_limit)")
mut("F-313-c10-group", "ci", "killed",
    (SAN, "  group: sanitizers-${{ github.workflow }}-${{ github.event_name }}-${{ github.ref }}\n",
     "  group: sanitizers-${{ github.event_name }}-${{ github.ref }}\n"),
    why="a TestPyPI rehearsal of a branch and a Sanitizers run started by hand on it share one group: each cancels "
        "the other (test_f313_claim10_a_called_workflow_never_shares_a_group_with_its_own_run)")
_F313C3 = "(test_f313_claim3_each_cmake_file_declares_the_floor_its_features_need)"
mut("F-313-c3-top", "ci", "killed",
    ("CMakeLists.txt", "cmake_minimum_required(VERSION 3.21)\n", "cmake_minimum_required(VERSION 3.15)\n"),
    why="the root declares 3.15 while it sets C_STANDARD 17, new in CMake 3.21 " + _F313C3)
mut("F-313-c3-binding", "ci", "killed",
    ("bindings/cpython/CMakeLists.txt", "cmake_minimum_required(VERSION 3.18)\n",
     "cmake_minimum_required(VERSION 3.15)\n"),
    why="the binding declares 3.15 while it asks FindPython3 for Development.Module, new in CMake 3.18 " + _F313C3)
mut("F-313-coord34", "ci", "killed",
    ("docs/CI_TESTS.md", "```bash\npython -m pip install -r requirements-test.txt\ncmake -S", "```bash\ncmake -S"),
    why="the dry run runs demo/tests without PyYAML, and the WorkflowTests error at import yaml "
        "(test_f313_coord34_a_doc_that_runs_demo_tests_installs_pyyaml_first)")
# ---- FIN-CI2: each Linux wheel builds on a runner of its own arch, and no workflow sets up QEMU (F-368) ------------------
_F368 = "(test_f368_each_linux_wheel_builds_on_a_runner_of_its_arch_and_nothing_emulates)"
mut("F-368-archs", "ci", "killed", ("pyproject.toml", 'archs = ["auto64"]\n', 'archs = ["x86_64", "aarch64"]\n'),
    why="the release's ubuntu-latest job builds the aarch64 wheels again, which an x86 runner can only emulate " + _F368)
mut("F-368-runner", "ci", "killed",
    (".github/workflows/packaging-pr.yml", "            os: ubuntu-24.04-arm\n", "            os: ubuntu-latest\n"),
    why="packaging-pr's cp314t-aarch64 leg runs on an x86 runner again, as on 4 Dec when it was cancelled " + _F368)
mut("F-368-qemu", "ci", "killed",
    (".github/workflows/release-testpypi.yml", "      - name: Install wheel build tools\n",
     "      - name: Setup QEMU\n        uses: docker/setup-qemu-action@c7c53464625b32c7a7e944ae62b3e17d2b600130 # v3.7.0\n\n"
     "      - name: Install wheel build tools\n"),
    why="a release job sets up QEMU again, a privileged binfmt image where the wheels are built " + _F368)
mut("F-368-wheel-set", "ci", "killed",
    (".github/workflows/release-pypi.yml", "        os: [ubuntu-latest, ubuntu-24.04-arm, macos-latest, windows-latest]\n",
     "        os: [ubuntu-latest, macos-latest, windows-latest]\n"),
    why="the release publishes no aarch64 wheel " + _F368)

# ---- cp9a-fix-a: the native coverage floor, and the shell that lets it fail the step (F-075) -----------------------------
_COV, _F075 = ".github/workflows/coverage.yml", "test_f075_native_coverage_runs_every_suite_and_fails_under_its_ratchet"
mut("F-075-floor", "ci", "killed", (_COV, "--fail-under-line 92 ", "--fail-under-line 91 "),
    why=f"the floor falls back to 91, which allows 233 lines of loss against the 136 of 92 ({_F075})")
mut("F-075-shell", "ci", "killed", (_COV, "        shell: bash\n        run: |\n          gcovr --root .", "        run: |\n          gcovr --root ."),
    why=f"with no shell: bash the step runs without pipefail, so tee swallows gcovr's failure and the floor cannot fail ({_F075})")

# ---- cp9a-fix-a: what the panel's mutants left: a stored batch or a waited write that fails to seal, a held reader, the
# bottom of the domain, a stop between flushes (F-136, F-087) -----------------------------------------------------------
_RLP = "the record is stored"
for _n, _new in (("enomem", "return flush_st == TL_ENOMEM ? TL_ENOMEM : TL_EBUSY;"), ("ok", "return TL_OK;")):
    mut(f"F-136-batch-head-{_n}", "core", "killed",
        ("core/src/delta/tl_memtable.c", "             * backpressure so the caller can retry the maintenance step. */\n            return TL_EBUSY;",
         "             * backpressure so the caller can retry the maintenance step. */\n            " + _new),
        only("f136_batch_flush_head_enomem_returns_ebusy"), why=f"a batch whose head flush fails says {_n}, not TL_EBUSY: {_RLP}")
mut("F-136-seal-after-wait", "core", "killed",
    (TL, "     * the inner error so the caller does not retry an already-applied write. */\n    return TL_EBUSY;",
     "     * the inner error so the caller does not retry an already-applied write. */\n    return seal_st;"),
    only("f136_seal_fails_after_the_writes_wait"), threaded=True, why=f"a write whose seal fails after its wait says TL_ENOMEM: {_RLP}")
mut("F-136-seal-after-bp-wait", "core", "killed",
    (TL, "    TL_LOCK_WRITER(tl);\n    return tl__finish_write(tl, tl->insert_busy ? TL_EBUSY : TL_OK);",
     "    TL_LOCK_WRITER(tl);\n    (void)tl__finish_write(tl, tl->insert_busy ? TL_EBUSY : TL_OK);\n    return TL_OK;"),
    only("f136_seal_fails_after_tl_wait_backpressure"), threaded=True, why="tl_wait_backpressure reports a relieved wait though its seal failed")
mut("F-087-sweep-held-kept", "core", "killed",
    ("core/src/delta/tl_memtable.c", "        if (kept == NULL) {\n            st = TL_ENOMEM;\n            goto cleanup;\n        }",
     "        if (kept == NULL) {\n            mt->run_len = 0;\n            st = TL_ENOMEM;\n            goto cleanup;\n        }"),
    only("f087_sweep_held_reader"), why="a seal under a held reader wipes the active run when its kept buffer cannot be allocated")
_MIN_TESTS = only("f087_ts_min_end_to_end_origin_zero", "f087_ts_min_end_to_end_origin_1000")
mut("F-087-ts-min-point", "core", "killed",
    (TL, "    *out = NULL;\n\n    tl_alloc_ctx_t* alloc = snap->alloc;\n    tl_iter_t* it = tl__malloc(alloc, sizeof(*it));   /* F-109: see iter_create_internal */",
     "    *out = NULL;\n    if (ts == TL_TS_MIN) { return tl_iter_range(snap, 1, 0, out); }\n\n    tl_alloc_ctx_t* alloc = snap->alloc;\n    tl_iter_t* it = tl__malloc(alloc, sizeof(*it));   /* F-109: see iter_create_internal */"),
    _MIN_TESTS, why="tl_iter_point(TL_TS_MIN) is empty")
mut("F-087-ts-min-equal", "core", "killed",
    (TL, "    tl__range_end_from_inclusive_max(ts, &t2, &t2_unbounded);\n    return iter_create_internal((tl_snapshot_t*)snap, ts, t2, t2_unbounded, out);",
     "    tl__range_end_from_inclusive_max(ts, &t2, &t2_unbounded);\n    if (ts == TL_TS_MIN) { t2 = ts; }\n    return iter_create_internal((tl_snapshot_t*)snap, ts, t2, t2_unbounded, out);"),
    _MIN_TESTS, why="tl_iter_equal(TL_TS_MIN) is empty")
mut("F-087-ts-min-batch", "core", "killed",
    (TL, "        if (records[i].ts == TL_TS_MAX) {\n            return TL_EINVAL;   /* D5, as tl_append: the batch stores nothing */",
     "        if (records[i].ts == TL_TS_MAX || records[i].ts == TL_TS_MIN) {\n            return TL_EINVAL;   /* D5, as tl_append: the batch stores nothing */"),
    _MIN_TESTS, why="tl_append_batch refuses a record at TL_TS_MIN")
mut("F-087-ts-min-range", "core", "killed",
    (TL, "    return iter_create_internal((tl_snapshot_t*)snap, t1, t2, false, out);",
     "    return iter_create_internal((tl_snapshot_t*)snap, t1 == TL_TS_MIN ? t1 + 1 : t1, t2, false, out);"),
    _MIN_TESTS, why="tl_iter_range from TL_TS_MIN skips the record there")
mut("F-087-stop-drops-next", "core", "killed",
    (TL, "            while (tl_atomic_load_relaxed_u32(&tl->maint_running) != 0 &&\n                   (st = tl__flush_one(tl)) == TL_OK) {",
     "            while (tl_atomic_load_relaxed_u32(&tl->maint_running) != 0 &&\n                   (st = tl__flush_one(tl)) == TL_OK) {\n"
     "                if (tl_atomic_load_relaxed_u32(&tl->maint_running) == 0) {   /* MUTANT */\n"
     "                    TL_LOCK_WRITER(tl); tl__drop_memview_cache(tl); TL_LOCK_MEMTABLE(tl);\n"
     "                    if (tl_memtable_has_sealed(&tl->memtable)) { tl_memtable_pop_oldest(&tl->memtable, &tl->memtable_cond); }\n"
     "                    TL_UNLOCK_MEMTABLE(tl); TL_UNLOCK_WRITER(tl);\n                }"),
    only("f042_stop_returns_after_step_in_flight"),
    why="a worker stopped in the flush drain loses the memrun it would flush next; the start and stop race kills this 12 to 19 times of 20, so f042 names it")

# ---- cp9a-fix-a: extend's chunk that the engine refuses (F-136) ----------------------------------------------------------
for _s in ("py-hooks", "py-ft-hooks"):
    mut("F-136-extend-chunk-no-raise", _s, "killed",
        (PYT, "    (void)TL_PY_RAISE_STATUS(self, st);\n    return -1;\n}\n\n/*\n * Parse one extend() item", "    return -1;   /* MUTANT */\n}\n\n/*\n * Parse one extend() item"),
        why="a chunk the engine refuses returns NULL with no exception: SystemError, as in 1.4.0 "
            "(test_f136_a_chunk_the_engine_refuses_raises_and_keeps_the_chunks_before_it)", threaded=True)

# ---- cp9a-fix-a: what no count can see: a walk to the tail under pin_lock (F-171) ----------------------------------------
mut("F-171-exit-walk", "py-ft-hooks", "killed",
    (PYH, "    tl_py_retired_push(ctx, pin->blocked, pin->blocked_tail);",
     "    tl_py_drop_node_t* tail_ = pin->blocked;   /* MUTANT: O(blocked) under pin_lock */\n"
     "    while (tail_ != NULL && tail_->next != NULL) { tail_ = tail_->next; }\n    tl_py_retired_push(ctx, pin->blocked, tail_);"),
    threaded=True, why="a closing reader walks its blocked list under pin_lock to find the tail, then pushes once "
                       "(test_f171_a_reader_exit_holds_pin_lock_no_longer_with_more_blocked_payloads)")

# ---- cp9a-fix-a: the oracle's seeded runs on GitHub (F-087) ----------------------------------------------------------------
mut("F-087-oracle-step", "ci", "killed", (".github/workflows/tests-pr.yml", '          "$d"/oracle_fuzz_ops 0 2 4000 30\n', ""),
    why="a seeded oracle run leaves the Linux test job: GitHub stops seeing the faults' defects "
        "(test_f087_the_linux_test_job_runs_the_seeded_oracle)")

# ---- contract-text (CP10): the behaviour the docs now state (F-051, F-053, F-090, F-131, F-140) ---------------------
mut("F-051", "core", "killed",
    (TL, "    if (t1 == t2) {\n        return TL_OK;  /* empty range */\n", "    if (t1 == t2) {\n        return TL_EINVAL;  /* MUTANT */\n"),
    why="an empty delete returns TL_EINVAL, as v1.4.0's header said; del log[7:7] would raise")
mut("F-053", "py", "killed",
    ("docs/getting-started.md", "    ts_view.release()               # a span cannot close while its buffer is exported\n", ""),
    why="the views() example keeps its memoryview across span.close(): BufferError, as on v1.4.0")
mut("F-090", "py", "killed",
    (PYF, "            super().delete_range(t1, t2)\n        else:\n            ts = _coerce_ts(key, self)\n",
     "            if t1 <= t2:  # MUTANT\n                super().delete_range(t1, t2)\n        else:\n            ts = _coerce_ts(key, self)\n"),
    why="del log[8:7] silently does nothing, while docs/python-api.md says it raises")
mut("F-131", "py", "killed",
    (PYF, "t2: SupportsIndex | None = None, *,\n              kind: str = \"segment\") -> PageSpanIter:",
     "t2: SupportsIndex | None = None,\n              kind: str = \"segment\") -> PageSpanIter:"),
    why="views() takes kind positionally, against the documented signature (test_f131_documented_call_forms)")
mut("F-140", "py", "killed",
    (PYH, "    if (TL_PY_IS_FINALIZING()) {\n        /* The process (or interpreter) is going away",
     "    if (0) {  /* MUTANT */\n        /* The process (or interpreter) is going away"),
    (PYH, "    if (tl_py_attached_to_interp(ctx) &&\n        tl_py_pins_count(ctx) == 0) {\n        (void)tl_py_drain_retired(ctx, 1);",
     "    if (!TL_PY_IS_FINALIZING() && tl_py_attached_to_interp(ctx) &&  /* MUTANT */\n        tl_py_pins_count(ctx) == 0) {\n        (void)tl_py_drain_retired(ctx, 1);"),
    why="interpreter exit prints the handle context's warning, as docs/operations.md used to promise")
# ---- comparison-docs: the comparison with plain structures (F-151) -----------------------------------------------------
_CB = "demo/compare_baselines.py"
mut("F-151", "py", "killed", (_CB, "rows += len([r[1] for r in store[a:a + 1000]])", "rows += len([r[1] for r in store[a:a]])"),
    why="timelog's range cell reads nothing: a row of the comparison would publish the time of no work "
        "(test_f151_the_documented_smoke_command_measures_every_cell)")
mut("F-151-count", "ci", "killed", (_CB, '    if result["answer"] != result["expected"]:\n', "    if False:\n"),
    why="a cell that counted wrong still gives a number (test_f151_a_cell_that_counted_wrong_has_no_number)")
mut("F-151-failed-cell", "ci", "killed", (_CB, "    return 1 if failed else 0\n", "    return 0\n"),
    why="a run with a failed cell exits 0 and CI's smoke stays green "
        "(test_f151_a_failed_cell_fails_the_run_and_stays_in_the_file)")
mut("F-151-check", "ci", "killed", (_CB, '                problems.append(f"{name}: missing")\n', "                pass\n"),
    why="the check takes a results file that lost a cell (test_f151_the_check_refuses_a_file_that_lost_a_cell_or_a_number)")
mut("F-151-workflow", "ci", "killed",
    (".github/workflows/benchmark-methodology-pr.yml",
     "          python demo/compare_baselines.py --check demo/benchmark_runs/compare_baselines_${{ runner.os }}.json\n", ""),
    why="CI no longer checks the smoke's file (test_f151_the_methodology_pr_measures_the_comparison_and_checks_its_file)")
mut("F-151-docs", "ci", "killed", ("docs/performance.md", "| `late` | One `append`, with 5 % of the records up to 1,000 positions late |",
                                   "| late | One `append`, with 5 % of the records up to 1,000 positions late |"),
    why="the page drops a workload the harness measures (test_f151_the_docs_check_holds_the_section_to_the_harness)")
mut("F-151-docs-main", "ci", "killed",
    ("demo/ci/check_docs_consistency.py", "                  _check_comparison, _check_stated_versions,", "                  _check_stated_versions,"),
    why="the docs gate stops asking for the comparison (test_f151_the_docs_check_holds_the_section_to_the_harness)")
# ---- CP10 docs-errors-busy: the error docs against what the calls do (F-017, F-129, F-016) --------------------------------
mut("F-017-doc-table", "py", "killed",
    ("docs/errors-and-retry-semantics.md", "| `TL_EINVAL` | `ValueError` |", "| `TL_EINVAL` | `TimelogError` |"),
    why="the mapping table says a bad argument raises TimelogError, as 1.4.0's 'TimelogError hierarchy' line did "
        "(test_f017_the_status_table_names_what_each_status_raises)")
mut("F-017-enomem-class", "py", "killed",
    ("bindings/cpython/src/py_errors.c", "        case TL_ENOMEM:\n            return PyExc_MemoryError;\n",
     "        case TL_ENOMEM:\n            return PyExc_RuntimeError;   /* MUTANT */\n"),
    why="TL_ENOMEM leaves the class the mapping table names, which only a binding C test can reach "
        "(f017_each_status_raises_its_documented_class)")
mut("F-017-bulk-busy-unreported", "py", "killed",
    (PYT, """                if (tl_py_handle_write_ebusy(self,
                        "Backpressure during bulk insert. "
                        "All records were committed. "
                        "Do not retry this write. "
                        "Call flush() or wait for background maintenance "
                        "to relieve.") < 0) {""",
     """                if (0) {   /* MUTANT */"""),
    why="bulk_append swallows backpressure the retry table names "
        "(test_f017_a_write_that_raises_busy_stands_in_every_form_of_the_retry_table)")
mut("F-017-note-miscounts", "py", "killed",
    (PYT, "            committed += n;\n            n = 0;\n            /* F-267: a C input",
     "            committed += n + 1;   /* MUTANT */\n            n = 0;\n            /* F-267: a C input"),
    why="extend()'s note names one row too many per chunk: a retry as the table says loses rows "
        "(test_f017_extend_retried_as_the_table_says_stores_every_row_once)")
mut("F-129-default-policy", "py", "killed",
    (PYT, """    if (s == NULL || strcmp(s, "raise") == 0) {\n""",
     """    if (s == NULL) { *out = TL_PY_BUSY_SILENT; return 0; }   /* MUTANT */\n    if (strcmp(s, "raise") == 0) {\n"""),
    why="the default policy stops being the documented one "
        "(test_f129_the_default_policy_and_the_plain_loop_are_as_documented)")
mut("F-016-clock-not-utc", "py", "killed",
    (PYT, "    long long sec = (long long)tsp.tv_sec;\n",
     "    long long sec = (long long)tsp.tv_sec + 3600;   /* MUTANT */\n"),
    why="append(obj) stamps a local time an hour off, not the UTC wall clock the Write API names "
        "(test_autotimestamp_unit_scaling)")

# ---- static-checkers (CP10): the docs check runs its self-check and reads the root guides (F-144) ----------------------
_DC = "demo/ci/check_docs_consistency.py"
mut("F-144-fixture", "ci", "killed", (_DC, "for name in REQUIRED_PY_METHODS)\n", "for name in REQUIRED_PY_METHODS[:15])   # MUTANT\n"),
    why="the self-check's fixture lacks the last required methods, as v1.4.0's lacked to_dict and to_numpy, and every run "
        "fails (test_f144_the_self_check_passes_and_fails_on_a_planted_break)")
mut("F-144-main", "ci", "killed", (_DC, "    if _run_self_check():\n", "    if False:   # MUTANT\n"),
    why="a run skips the self-check, as docs-check.yml did: the parsers can rot unseen (test_f144_main_runs_the_self_check_first)")
mut("F-144-guides", "ci", "killed", (_DC, 'ROOT_GUIDES = ("README.md", "CLAUDE.md", "ONE_PAGER.md", "SECURITY.md")\n', "ROOT_GUIDES = ()   # MUTANT\n"),
    why="the checks read docs/ alone again: a broken link in the README passes (test_f144_a_broken_link_in_a_root_guide_fails)")
mut("F-144-version", "ci", "killed", (_DC, "for stated in CURRENT_VERSION_RE.findall(text) if stated != version]", "for stated in CURRENT_VERSION_RE.findall(text) if False]   # MUTANT"),
    why="a README that calls 1.3.0 current passes, as F-054's did (test_f144_a_stale_current_version_fails)")
mut("F-144-paths", "ci", "killed", (_DC, "if not path.endswith(NOT_IN_TREE) and not any(repo_root.glob(path))]", "if False]   # MUTANT"),
    why="a backtick path that does not exist passes, as F-142's docs/archive/ did (test_f144_a_backtick_path_that_does_not_exist_fails)")
mut("F-144-generated", "ci", "killed", (_DC, 'NOT_IN_TREE = (".so", ".csv", ".json", ".out")', "NOT_IN_TREE = ()   # MUTANT"),
    why="the path check fails on the build output and the data the docs rightly name (test_f144_build_outputs_and_generated_data_are_not_paths)")
mut("F-144-history", "ci", "killed", (_DC, 'HISTORY = ("docs/release-notes.md", "docs/superpowers/")\n', "HISTORY = ()   # MUTANT\n"),
    why="a release note that names its own version or a file since deleted fails the docs gate (test_f144_release_notes_and_specs_are_history)")
mut("F-144-workflows", "ci", "killed", (_DC, "if not any(fnmatch.fnmatch(wf.name, name) for name in named)]", "if False]   # MUTANT"),
    why="docs/testing-and-ci.md can leave a workflow out, as F-142's left out sanitizers.yml (test_f144_testing_and_ci_names_every_workflow)")
mut("F-082", "py", "killed",
    ("bindings/cpython/tests/py_test_harness.h", '        if (tests_failed == failed_before) printf("PASS\\n"); \\\n', '        if (tests_failed >= failed_before) printf("PASS\\n"); /* MUTANT */ \\\n'),
    kills="py_f082_harness_tests",
    why="a binding test prints PASS after its assertion failed, as in v1.4.0 (py_f082_harness_tests)")
mut("F-131-fence", "py", "killed",
    ("python/tests/test_docs_examples.py", """re.findall(r"`([^`\\n]+)`", path""", """re.findall(r"`([^`]+)`", path"""),
    why="the doc checks read the words after a fence inside out: prose counts as named and a real span as missing "
        "(test_f131_a_fence_does_not_invert_the_spans_after_it)")

# ---- guide-and-complexity (CP10): the API micro-benchmark behind docs/performance.md (F-057) -------------------------
mut("F-057", "py", "killed",
    ("demo/bench_api.py", """    print(f"Provenance: {build_line(a.cpu)}, N={a.n}, median of {a.runs} runs, {a.warmups} warm-ups.")\n""", ""),
    why="the API harness prints numbers with no commit, CPU, core or command, as the published tables were "
        "(test_f057_every_row_and_the_provenance_line)")

# ---- rel/1.5.0 (CP10): the upgrade notes run, against the doc and against the code --------------------------------------
mut("rel150-upgrade-doc", "py", "killed",
    ("docs/release-notes.md", 'log.extend([(1, "a"), (int(2.5), "b")])\n', 'log.extend([(1, "a"), (2.5, "b")])\n'),
    kills="test_rel150_the_upgrade_steps_run",
    why="the upgrade block's fixed list is not fixed: the release notes tell a reader a step that raises")
mut("rel150-upgrade-code", "py", "killed",
    (PYF, "        self._open({**self._options, **_fold_deprecated(changes, self._options)})",
     "        self._open({\"min_ts\": self._options[\"min_ts\"],   # MUTANT: 1.4.0\n"
     "            \"mostly_ordered_default\": self._options[\"mostly_ordered_default\"],\n"
     "            **_fold_deprecated(changes)})"),
    kills="test_rel150_the_upgrade_steps_run",
    why="configure() resets what it was not passed, as in 1.4.0: the upgrade notes' step says it keeps it")

# ---- cp10-fix-a (CP10 fix-up): honest harnesses for CP11, examples that cannot go false in silence, a tag with no notes --
mut("F-057-count", "py", "killed", ("demo/bench_api.py", "            ap(o)\n", "            pass\n"),
    why="a row of the API harness measures nothing and still prints a number (test_f057_every_row_and_the_provenance_line)")
mut("F-057-provenance", "py", "killed",
    ("demo/bench_api.py", """            f"extension sha256 {hashlib.sha256(so).hexdigest()[:12]}, asserts {asserts}, "\n""", ""),
    why="a provenance line that cannot tell two builds apart, or a Debug build from a Release one "
        "(test_f057_every_row_and_the_provenance_line)")
mut("F-151-late", "py", "killed",
    ("demo/compare_baselines.py", """        due = [i + rng.randint(1, 1000) if rng.random() < 0.05 else i for i in range(n)]
        ts = [t for _, t in sorted(zip(due, ts))]
""", """        for i in range(n):
            if rng.random() < 0.05:
                j = min(n - 1, i + rng.randint(1, 1000))
                ts[i], ts[j] = ts[j], ts[i]
"""),
    why="the late load makes 99 % of its records arrive below the newest timestamp, as the first draft did (test_f151_late_means_late)")
mut("F-053-exact", "py", "killed",
    ("README.md", "print(log[10])             # ['B']", "print(log[10])             # [(10, 'B')]"),
    why="an example's stated output is only found somewhere in the block's output (test_f053_readme_examples_run)")
mut("F-131-signature", "py", "killed",
    ("docs/python-api.md", """`views(t1=None, t2=None, *, kind="segment")`""", """`views(t1=None, t2=None, kind="segment")`"""),
    why="F-131's wrong signature comes back to the page (test_f131_documented_signatures_are_the_real_ones)")
mut("F-230", "py", "killed",
    ("python/timelog/__init__.py", """raise ModuleNotFoundError('to_numpy() needs numpy: pip install "timelog-lib[numpy]"', name=exc.name) from exc""", "raise"),
    why="to_numpy() without numpy does not name the extra (test_f230_to_numpy_without_numpy_names_the_extra)")
mut("F-054-tag", "ci", "killed",
    (".github/workflows/release-pypi.yml", """if entry.split("\\n")[0] != project_version or "TBD" in entry:""", "if False:"),
    why="a tag publishes with TBD or no entry in the release notes (test_f054_a_tag_needs_its_release_notes)")


# ---- cp11-fix-a (CP11 fix-up): the verifier's killers for the panel's surviving plants, and the noisy-row gate ---------
mut("F-245-drain-guard", "py", "killed",
    (PYH, "    if (atomic_flag_test_and_set_explicit(&ctx->drain_guard,\n                                          memory_order_acquire)) {",
     "    if (0 && atomic_flag_test_and_set_explicit(&ctx->drain_guard,\n"
     "                                          memory_order_acquire)) {   /* MUTANT: no re-entry guard */"),
    kills="drain_reentrancy_guard",
    why="no re-entry guard: a payload's dealloc drains inside the drain and frees a node twice (test_py_handle.c's "
        "drain_reentrancy_guard; cp11-c-1)")
mut("F-002-ctrl-c", "py-hooks", "killed",
    (PYT, "    int sig = PyErr_CheckSignals();\n", "    int sig = 0;   /* MUTANT: no signal check */\n"),
    why="a Ctrl-C during a long call is taken and lost by a payload's __del__ in the drain "
        "(test_f002_a_ctrl_c_in_a_long_call_raises_and_the_drain_waits; cp11-c-2)")
mut("F-066-stalls", "py-hooks", "killed",
    ("bindings/cpython/src/py_span_iter.c", "    PyTimelog* tl_obj = (PyTimelog*)timelog;\n",
     "    PyTimelog* tl_obj = (PyTimelog*)timelog;\n"
     "    if (atomic_load_explicit(&tl_obj->op_busy, memory_order_acquire)) {   /* MUTANT */\n"
     '        PyErr_SetString(PyExc_RuntimeError, "views() during a long call");\n        return NULL;\n    }\n'),
    why="bl-bind1-1: views() raises while another thread's long call holds the op token; the stall test's reader "
        "thread dies, and only its child's thread hook fails it (test_f002_readers_do_not_wait_for_a_long_engine_call)")
mut("F-096-batch-tail", "py", "killed",
    ("bindings/cpython/src/py_iter.c", "            int rc = PyList_Append(list, tup);\n            Py_DECREF(tup);",
     "            int rc = PyList_Append(list, tup);   /* MUTANT: no Py_DECREF */"),
    why="next_batch leaks every row past its 4096 preallocated slots "
        "(test_f096_next_batch_frees_the_rows_past_its_first_4096; cp11-e-1)")
mut("F-019-floor", "py", "killed",
    ("python/timelog/__init__.py", "                    if ts < lo:\n", "                    if ts <= lo:   # MUTANT\n"),
    why="extend's conversion path refuses a timestamp on the min_ts floor that append() stores "
        "(test_f019_extend_raises_what_append_raises; cp11-e-2)")
mut("F-007-length", "py", "killed",
    ("python/timelog/__init__.py", "            if sized and n != len(objects):\n"
     "                raise ValueError(\"timestamps and objects must have same length\")\n",
     "            # MUTANT: the strict zip checks it\n"),
    why="two lists of unequal length store their first chunks before the strict zip raises "
        "(test_f007_two_lists_of_unequal_length_store_nothing; cp11-e-3)")
mut("publish-pop-one-hold", "core-san", "killed",
    (TL, "    tl__drop_memview_cache(tl);   /* it pins the popped memrun (F-161) */\n    TL_LOCK_MEMTABLE(tl);\n"
         "    tl_memtable_pop_oldest(&tl->memtable, &tl->memtable_cond);\n    TL_UNLOCK_MEMTABLE(tl);\n"
         "    TL_UNLOCK_WRITER(tl);\n\n    tl_manifest_release(base);",
     "    tl__drop_memview_cache(tl);   /* it pins the popped memrun (F-161) */\n"
     "    TL_UNLOCK_WRITER(tl);\n"
     "    TL_LOCK_WRITER(tl);   /* MUTANT: the pop in a second hold */\n    tl__drop_memview_cache(tl);\n"
     "    TL_LOCK_MEMTABLE(tl);\n    tl_memtable_pop_oldest(&tl->memtable, &tl->memtable_cond);\n"
     "    TL_UNLOCK_MEMTABLE(tl);\n    TL_UNLOCK_WRITER(tl);\n\n    tl_manifest_release(base);"),
    threaded=True, kills="conc_flush_never_shows_a_memrun_twice",
    why="a flush pops its memrun in a second writer_mu hold: a snapshot between counts it in its segment and in the "
        "queue (conc_flush_never_shows_a_memrun_twice; cp11-e-4). core-san: ASan's slower threads keep the race "
        "under load, where Release misses some runs")
mut("F-184-noisy-gate", "ci", "killed", (AB, "if sp >= NOISY and ratio <= gate:", "if sp >= NOISY:"),
    why="a row with spread 0.10 or more is never gated: an 8 times slower count_sealed_ooo reads NOISY "
        "(test_f184_a_noisy_row_above_its_gate_is_a_regression; cp11-d-3)")

# ---- cp12-fix-binding (CP12 fix round): the verifiers' killers --------------------------------------------------------
mut("cp12-d-1-hold", "py", "killed",
    (PYT, "    PyObject_GC_UnTrack(copy);\n", "    (void)0;   /* MUTANT: the copy stays tracked */\n"),
    kills="f250_a_call_holds_its_keyword_arguments",
    why="the kwargs copy stays tracked: a callback that clears the dicts gc.get_objects() returns empties it and frees "
        "what __init__, bulk_append and page_spans parsed (test_f250_a_call_holds_its_keyword_arguments; F-250, "
        "cp12-d-1, cp12f-a-1)")
mut("cp12f-a-1-copy", "py", "killed",
    (PYT, "    int rc = held ? pytimelog_init_impl(self, args, kwds ? held : NULL) : -1;\n",
     "    int rc = held ? pytimelog_init_impl(self, args, kwds) : -1;   /* MUTANT: the caller's dict */\n"),
    kills="f250_a_call_parses_its_own_copy_of_the_keywords",
    why="Timelog() parses the caller's dict: a converter's __index__ swaps a later keyword's value in, and the next swap "
        "frees what the parser read (test_f250_a_call_parses_its_own_copy_of_the_keywords; F-250, cp12f-a-1)")
mut("cp12f-a-1-nopython", "py", "killed",
    (PYT, "    PyObject* copy = PyDict_New();\n",
     "    PyObject* copy = PyDict_Copy(kwds);   /* MUTANT: PyDict_Copy runs a subclass's __getitem__ */\n"
     "    if (copy != NULL) {\n        PyObject_GC_UnTrack(copy);\n    }\n    return copy;\n"),
    kills="f250_a_call_parses_its_own_copy_of_the_keywords",
    why="the copy is made by PyDict_Copy: a dict subclass passed by reference runs __getitem__ while it fills the "
        "copy, keeps the copy and frees what it returned for kind (test_f250_a_call_parses_its_own_copy_of_the_keywords; "
        "F-250, cp12f-a-1)")
mut("cp12-c-1-datetime", "py", "killed",
    ("python/timelog/_api.py", "import operator\n", "import datetime   # MUTANT: the package imports datetime\nimport operator\n"),
    kills="f251_two_isolated_interpreters_import_timelog",
    why="CPython 3.12's and 3.13's _datetime crash the process in a second isolated interpreter that imports timelog "
        "(test_f251_two_isolated_interpreters_import_timelog; F-251, cp12-c-1, cp12-e-1)")
mut("cp12-a-1-again", "py", "killed",
    (PYH, "        atomic_store_explicit(&ctx->drain_again, 1, memory_order_seq_cst);\n",
     "        (void)0;   /* MUTANT: no second pass asked */\n"),
    kills="f252_a_reader_exit_inside_a_drain_strands_nothing",
    why="a reader that closes during a drain leaves its payloads queued after both calls return "
        "(test_py_handle.c's f252_a_reader_exit_inside_a_drain_strands_nothing; F-252, cp12-a-1)")
mut("F-002-ctrl-c-wait", "py-hooks", "killed",
    (PYT, "    if (PyErr_CheckSignals() < 0) {\n        if (st == TL_EBUSY) {\n",
     "    if (0) {   /* MUTANT: no signal check after the wait */\n        if (st == TL_EBUSY) {\n"),
    kills=r"f002_a_ctrl_c_in_a_writes_wait_raises_from_the_write(\[wait\]|$)",   # its own param only
    why="a Ctrl-C during a write's backpressure wait is taken and lost by a payload's __del__ in the write's drain "
        "(test_f002_a_ctrl_c_in_a_writes_wait_raises_from_the_write[wait]; cp11-c-2's other windows)")
mut("F-002-ctrl-c-busy", "py-hooks", "killed",
    (PYT, "        if (PyErr_CheckSignals() < 0) {\n            return -1;   /* a Ctrl-C during the flush, as in the wait above */\n"
          "        }\n", "        /* MUTANT: no signal check after the busy flush */\n"),
    kills=r"f002_a_ctrl_c_in_a_writes_wait_raises_from_the_write(\[busyflush\]|$)",   # its own param only
    why="a Ctrl-C during the flush that busy_policy='flush' runs on a write's EBUSY is taken and lost by a payload's "
        "__del__ in the write's drain (test_f002_a_ctrl_c_in_a_writes_wait_raises_from_the_write[busyflush]; "
        "cp11-c-2's other windows)")
mut("cp12f-a-3-count", "py-hooks", "killed",
    (PYT, "            atomic_fetch_add_explicit(&self->busy_events, 1, memory_order_relaxed);\n        }\n        return TL_EBUSY;\n",
     "            (void)0;   /* MUTANT: the timed-out wait is not counted */\n        }\n        return TL_EBUSY;\n"),
    kills=r"f002_a_ctrl_c_in_a_writes_wait_raises_from_the_write(\[waitbusy\]|$)",   # its own param only
    why="a Ctrl-C during a write's backpressure wait that times out leaves the busy event out of busy_events "
        "(test_f002_a_ctrl_c_in_a_writes_wait_raises_from_the_write[waitbusy]; cp12f-a-3, cp12f-d-2)")
# ---- F-261 (u-dur-c): the durability review's planted losses (7.3) that its table sends to enum (E: enum_ops, every
# short sequence), oracle (O: with its L3 runs: every-op checks, reader threads, cfg 15 and 16) and lf (L: lf_ops'
# replay of its seeds). Each row runs in every one of those suites the table names; Y, T and B are other layers'.
# PL-09's oracle row is F-103-stay-oracle, the same edit. A fault row dies only in a run with faults, a reader row
# only in a run with readers (threaded: 3 of 3). PL-38 and PL-39 widen their split with a spin, the work a real
# split would do there, so a reader can take writer_mu between the two holds.
# The oracle suite's L3 runs, after its classic ones: diff_model and fuzz_ops cfg 9 with the every-op check (and
# the held iterators), seeded; reader threads on cfg 1, cfg 15 and cfg 16, threaded. Seed 8 of cfg 16 draws a
# background log with 8 sealed slots and 8 L0 segments to a compaction: long drains, where the worker's stop lands.
ORACLE_RUNS += [["oracle_diff_model", 41, 10, 1], ["oracle_fuzz_ops", 9, 3, 4000, 0, 0, 1],
                ["oracle_fuzz_ops", 1, 3, 4000, 0, 2], ["oracle_fuzz_ops", 15, 1, 4000, 0, 2],
                ["oracle_fuzz_ops", 16, 8, 4000, 0, 2, 1]]
FL = "core/src/delta/tl_flush.c"
_ENUM_FAULT, _ORACLE_FAULT = r"oracle_enum_ops:\d+:\d+:[1-9]", r"oracle_fuzz_ops:\d+:\d+:\d+:[1-9]"
_READERS = r"oracle_fuzz_ops:\d+:\d+:\d+:\d+:[1-9]"
_SPIN = "    for (volatile int spin = 0; spin < 20000; spin++) {\n    }\n"
_PL = [  # name, suites, edits, why
    ("PL-01", "enum oracle lf", [(FL, "    size_t kept = i;\n", "    size_t kept = i > 0 ? i - 1 : 0;   /* MUTANT */\n")],
     "the flush keeps one record fewer: the last record of each flushed memrun is lost"),
    ("PL-02", "enum oracle", [(FL, "            srcs[src_idx].end = run->len;\n",
                               "            srcs[src_idx].end = run->len - (run->len > 1);   /* MUTANT */\n")],
     "the flush reads an out-of-order run one short: its last record is lost"),
    ("PL-03", "enum oracle", [(MT, "        if (tomb_seq > seqs[i]) {\n            count++;",
                               "        if (tomb_seq > seqs[i] * 0) {   /* MUTANT */\n            count++;"),
                              (MT, "            if (tomb_seq > seqs[i]) {\n                /* Reserved above",
                               "            if (tomb_seq > seqs[i] * 0) {   /* MUTANT */\n                /* Reserved above")],
     "the seal drops a record any delete covers, also one written after the delete"),
    ("PL-04", "enum oracle lf", [(MT, "                continue;\n            }\n            TL_ASSERT(dst != NULL);\n",
                                  "            }   /* MUTANT: kept and dropped */\n            TL_ASSERT(dst != NULL);\n")],
     "the seal's drop branch falls through: a deleted record is kept and handed to on_drop"),
    ("PL-05", "enum oracle", [(MT, "            mt->pending_drops.len = drops_len;   /* undo this flush's drops */\n"
                                   "            return st;\n",
                               "            mt->pending_drops.len = drops_len;   /* undo this flush's drops */\n"
                               "            memtable_reset_ooo_head(mt);   /* MUTANT: the head is lost */\n            return st;\n")],
     "a head flush that fails on memory resets the head: its out-of-order records are lost behind a stored status"),
    ("PL-06", "enum oracle", [(MT, "        st = tl_recvec_reserve(&mt->ooo_head, ooo_len + (n - n_run));\n        if (st != TL_OK) {\n"
                                   "            return st;\n        }\n        st = tl_seqvec_reserve(&mt->ooo_head_seqs, ooo_len + (n - n_run));\n"
                                   "        if (st != TL_OK) {\n            return st;\n        }\n",
                               "        /* MUTANT: the head is reserved at its first record */\n"),
                              (MT, "            } else {\n                st = tl_recvec_push(&mt->ooo_head, ts, handle);\n",
                               "            } else {\n                if ((st = tl_recvec_reserve(&mt->ooo_head, ooo_len + (n - n_run))) != TL_OK ||\n"
                               "                    (st = tl_seqvec_reserve(&mt->ooo_head_seqs, ooo_len + (n - n_run))) != TL_OK) {\n"
                               "                    return st;\n                }\n                st = tl_recvec_push(&mt->ooo_head, ts, handle);\n")],
     "a batch pushes its in-order share before the head is reserved: a batch that reports TL_ENOMEM stored part of it"),
    ("PL-07", "enum oracle", [(RV, "        memcpy(seqs, s, n * sizeof(*s));\n", "        (void)0;   /* MUTANT */\n")],
     "the head sort moves the records without their seqs: a record takes another's seq, and a delete applies to it"),
    ("PL-08", "enum oracle", [("core/src/delta/tl_memtable.h", "    if (head >= cap - offset) {\n",
                               "    if (head > cap - offset) {   /* MUTANT */\n")],
     "the sealed ring's wrap test is off by one: a queued memrun lands past the ring and is lost"),
    ("PL-09", "enum", [_STAY], "an untouched L1 input is removed with the others: a window's segment and its records"),
    ("PL-10", "enum oracle", [(CMP, "        tl_segment_iter_init_pages(&iters[iter_idx], ctx->input_l1[i], keep[i]);\n",
                               "        tl_segment_iter_init_pages(&iters[iter_idx], ctx->input_l1[i], "
                               "keep[i] + (keep[i] < ctx->input_l1[i]->page_count));   /* MUTANT */\n")],
     "the merge starts one page past the kept ones: the first page after them is lost"),
    ("PL-11", "enum oracle", [(CMP, "    for (size_t i = 0; i < ctx->output_l1_len; i++) {\n        st = tl_manifest_builder_add_l1",
                               "    for (size_t i = 0; i + 1 < ctx->output_l1_len; i++) {   /* MUTANT */\n"
                               "        st = tl_manifest_builder_add_l1")],
     "the compaction's publish leaves out its last output window: that window's records are lost"),
    ("PL-12", "enum oracle", [(CMP, "        tl_status_t cst = tl_compact_cut_init(&c, tl, cut, cut->max_ts + 1);\n",
                               "        tl_status_t cst = tl_compact_cut_init(&c, tl, cut, cut->max_ts);   /* MUTANT */\n")],
     "the cut ends its segment's window at its last record, which then lies outside it"),
    ("PL-13", "enum oracle lf", [(IV, "        if (ts < iv->end) {\n            break;\n        }\n",
                                  "        if (ts <= iv->end) {   /* MUTANT */\n            break;\n        }\n"),
                                 (IV, "    if (ts >= iv->start && (iv->end_unbounded || ts < iv->end)) {\n        return iv->max_seq;\n",
                                  "    if (ts >= iv->start && (iv->end_unbounded || ts <= iv->end)) {   /* MUTANT */\n"
                                  "        return iv->max_seq;\n")],
     "the interval cursor counts a delete's end as covered: the record at t2 of [t1, t2) is lost"),
    ("PL-14", "enum oracle", [(IV, "        if (prev->max_seq == max_seq && prev->end == start) {\n",
                               "        if (prev->end == start) {   /* MUTANT */\n")],
     "touching delete pieces join whatever their max_seq: a newer record falls to an older delete's seq, or back"),
    ("PL-15", "enum oracle lf", [(CMP, "        if (tomb_seq > min_entry.watermark) {\n",
                                  "        if (tomb_seq > 0) {   /* MUTANT */\n")],
     "the compaction drops a record any delete covers, also one written after the delete"),
    ("PL-16", "enum oracle", [("core/src/query/tl_merge_iter.h",
                               "    return !it->has_variable_watermark && tomb_seq > it->max_watermark;\n",
                               "    return it != NULL || tomb_seq > 0;   /* MUTANT: always */\n")],
     "a read always skips past a delete: records written after it are skipped"),
    ("PL-18", "enum oracle", [(CMP, "        if (!current_end_unbounded && min_entry.ts >= current_window_end) {\n",
                               "        if (!current_end_unbounded && min_entry.ts > current_window_end) {   /* MUTANT */\n")],
     "a record at a window's end stays in the window before it: the output breaks the window bound"),
    ("PL-19", "enum oracle", [_S8], "row S8's edit: the compaction publishes on a stale manifest and drops the L0 "
                                    "segment a flush added during its merge"),
    ("PL-20", "enum oracle lf", [(CMP, "            }\n            continue;\n        }\n\n        /* Window advance",
                                  "            }\n        }   /* MUTANT: kept and dropped */\n\n        /* Window advance")],
     "the compaction's drop branch falls through: a deleted record is kept and handed to on_drop"),
    ("PL-29", "enum oracle", [(TL, "        tl->config.sealed_wait_ms == 0) {\n        return TL_EBUSY;\n",
                               "        tl->config.sealed_wait_ms == 0) {\n        return TL_ENOMEM;   /* MUTANT */\n")],
     "a write that stored its record reports TL_ENOMEM on a full sealed queue: the caller rolls back a stored record"),
    ("PL-38", "oracle", [(TL, "    tl_manifest_t* old = tl->manifest;\n    tl->manifest = new_manifest;\n",
                          "    tl_manifest_t* old = tl->manifest;   /* MUTANT: the swap after the pop, in a second hold */\n"),
                         (TL, "    TL_UNLOCK_MEMTABLE(tl);\n    TL_UNLOCK_WRITER(tl);\n\n    tl_manifest_release(base);\n",
                          "    TL_UNLOCK_MEMTABLE(tl);\n    TL_UNLOCK_WRITER(tl);\n" + _SPIN +
                          "    TL_LOCK_WRITER(tl);\n    tl->manifest = new_manifest;\n    TL_UNLOCK_WRITER(tl);\n\n"
                          "    tl_manifest_release(base);\n")],
     "a flush pops its memrun, then swaps the manifest in a second writer_mu hold: a reader between misses the memrun"),
    ("PL-39", "oracle", [(TL, "observed atomically. */\n" + _POPDROP,
                          "observed atomically. */\n    TL_UNLOCK_WRITER(tl);   /* MUTANT: the pop in a second hold */\n" +
                          _SPIN + "    TL_LOCK_WRITER(tl);\n" + _POPDROP)],
     "a flush swaps the manifest, then pops its memrun in a second writer_mu hold: a reader between counts it twice"),
    ("PL-40", "enum oracle", [(TL, "    tl__drop_memview_cache(tl);\n    tl_status_t insert_st = tl_memtable_insert(&tl->memtable, ts, handle, seq);\n",
                               "    tl_status_t insert_st = tl_memtable_insert(&tl->memtable, ts, handle, seq);   /* MUTANT */\n"),
                              ("core/src/query/tl_snapshot.c",
                               "    if (tl->memview_cache != NULL && tl->memview_cache_epoch == epoch) {\n",
                               "    if (tl->memview_cache != NULL) {   /* MUTANT: the epoch is ignored */\n")],
     "an append keeps the cached memview and a capture ignores its epoch: reads miss the records just written"),
]
for _n, _suites, _edits, _why in _PL:
    for _s in _suites.split():
        _kills = {("PL-05", "enum"): _ENUM_FAULT, ("PL-06", "enum"): _ENUM_FAULT, ("PL-05", "oracle"): _ORACLE_FAULT,
                  ("PL-06", "oracle"): _ORACLE_FAULT, ("PL-19", "oracle"): "oracle_fuzz_ops:15:",
                  ("PL-38", "oracle"): _READERS, ("PL-39", "oracle"): _READERS}.get((_n, _s), "")
        mut(_n, _s, "killed", *_edits, why=f"F-261: {_why}", kills=_kills,
            threaded=_s == "lf" or _n in ("PL-19", "PL-38", "PL-39") and _s == "oracle")
for _n in ("iter-drops-every-second", "delete-wipes-all"):  # the controls: each new suite sees a broken engine
    for _s in ("enum", "oracle", "lf"):
        mut(_n, _s, "killed", *CODEX[_n], why="verify-codex-ci; F-261's control", threaded=_s == "lf",
            accept=_CONTROL)
# The stochastic plan's reused rows for its C part (CD) that ran only in core, now against O with their engine edits.
# The others have oracle rows: S8 is PL-19, then F-046, F-043-seal, M06c, F-089, F-228 and F-103-iter; F-116-high-volume
# is the control iter-drops-every-second. F-048-merge stays core's: no two deletes share a seq, so no read can see it.
# The stop rows die only where the worker runs (threaded), in fuzz_ops' stop that lands in the worker's drain.
for _n in ("F-087-ts-min-until", "F-087-ts-min-range", "F-103-tomb-first", "F-045-seek",
           "F-087-stop-loses-sealed", "F-087-stop-drops-next"):
    _r, _stop = next(r for r in ROWS if r["name"] == _n), _n.startswith("F-087-stop")
    mut(_n, "oracle", "killed", *[e for e in _r["edits"] if e[0].startswith("core/src/")], why=f"F-261, reused: {_r['why']}",
        kills=r"oracle_fuzz_ops:(10|14|15|16):" if _stop else "", threaded=_stop)

# ---- verify-dur-b: lens b's planted losses that every enum_ops run missed (dur-b-1 to dur-b-5), each now killed there
mut("DC-P1", "enum", "killed", (CMP, "start <= s->max_ts", "start < s->max_ts /* MUTANT */"),
    why="page sharing keeps the page whose last record a newer delete starts at: the deleted record comes back (lens "
        "c's resurrection; E3 from bm,F,M,a1,F,M: d13 a2 F M)")
mut("DB-1", "enum", "killed",
    ("core/src/query/tl_snapshot.c", "                total -= m->l1_prefix[b - 1] - m->l1_prefix[i + 1];\n",
     "                /* MUTANT: the inner segments' deduction is gone */\n"),
    why="a count over 5 or more L1 segments keeps what a delete newer than all of them covers in the inner ones (E3: "
        "bs F M dall)")
mut("DB-2", "enum", "killed",
    (MT, "    TL_UNLOCK(mu, TL_LOCK_MEMTABLE_MU);\n\n    tl_status_t st = TL_OK;\n    tl_memrun_t* mr = NULL;\n",
     "    TL_UNLOCK(mu, TL_LOCK_MEMTABLE_MU);\n    mt->last_inorder_ts = TL_TS_MIN;   /* MUTANT: reset first */\n\n"
     "    tl_status_t st = TL_OK;\n    tl_memrun_t* mr = NULL;\n"),
    (MT, "    mt->last_inorder_ts = TL_TS_MIN;\n    mt->active_bytes_est = 0;\n    mt->epoch++;\n",
     "    mt->active_bytes_est = 0;\n    mt->epoch++;\n"), kills=_ENUM_FAULT,
    why="a seal resets the run's in-order bound before its allocations: one that fails on memory leaves it at TL_TS_MIN, "
        "and the next earlier append lands at the run's end (E2: bs a0, the fault on bs)")
mut("DB-3", "enum", "killed",
    ("core/src/query/tl_point.c", "        memcpy(new_arr, result->records, result->count * sizeof(tl_record_t));\n",
     "        memcpy(new_arr, result->records, (result->count - 1) * sizeof(tl_record_t));   /* MUTANT */\n"),
    why="a point result's growth copies one record fewer: its first match is garbage (E0: a0 a0)")
mut("DB-4", "enum", "killed",
    ("core/src/query/tl_segment_iter.c", "    if (first_page >= it->page_end) {\n",
     "    if (first_page + 1 >= it->page_end) {   /* MUTANT */\n"),
    why="a merge input that keeps all but its last page counts as fully kept: that page is neither kept nor merged (E2 "
        "from a0,a1,F,M: a1 F M)")

# ---- verify-dur-d: a stored write reports no MemoryError (F-263); extend's note never goes on a shared one (F-264)
mut("F-263", "py", "killed",
    (PYT, "    if (exc == NULL) {\n        PyErr_Clear();\n        return 0;\n    }\n    PyErr_SetObject(",
     "    if (exc == NULL) {\n        return -1;   /* MUTANT: the MemoryError stands */\n    }\n    PyErr_SetObject("),
    kills="test_f263_a_stored_write_never_raises_memory_error",
    why="a write stored on a busy log raises MemoryError when its TimelogBusyError cannot be built: the retry table "
        "reads it as nothing stored (test_f263_a_stored_write_never_raises_memory_error)")
mut("F-264", "py", "killed",
    (PYT, "        err = tl_py_made(PyObject_CallNoArgs(PyExc_MemoryError), keep, &exc);   /* F-264 */\n",
     "        err = tl_py_noted(Py_NewRef(exc), keep);   /* MUTANT: the note goes on the MemoryError itself */\n"),
    kills="test_f264_extend_never_notes_a_memory_error_cpython_shares",
    why="extend() notes CPython's shared MemoryError, and a later extend() that stored nothing raises it with the old "
        "count (test_f264_extend_never_notes_a_memory_error_cpython_shares)")
# ---- verify-dur-d2: a write passes on no other write's busy error (F-265); an extend() note is the call's own (F-266);
# a Ctrl-C stops extend()'s C stream at a chunk, with its note (F-267)
mut("F-265", "py", "killed",
    (PYT, "    if (st != NULL && tl_py_foreign(exc, st->exc_timelog_busy_error, 0, &visits)) {\n",
     "    if (0 && st != NULL && tl_py_foreign(exc, st->exc_timelog_busy_error, 0, &visits)) {   /* MUTANT */\n"),
    kills="test_f265_a_write_never_passes_on_another_write_s_busy_error",
    why="a write lets out as its own the TimelogBusyError of another write that its input or a timestamp's __index__ "
        "made: the caller reads rows never stored as stored (test_f265_a_write_never_passes_on_another_write_s_busy_error)")
mut("F-265-step", "py", "killed",   # dur-e-4
    (PYF, "            except BaseException as e:   # another write's busy error, from the step's __ne__ or __repr__ (F-265)\n",
     "            except ZeroDivisionError as e:   # MUTANT: the step's busy error passes as the delete's own\n"),
    kills="test_f265_a_write_never_passes_on_another_write_s_busy_error",
    why="del log[a:b:step] lets out the TimelogBusyError of another write that its int subclass step's __ne__ made, "
        "with the delete not applied: the caller reads the delete as applied "
        "(test_f265_a_write_never_passes_on_another_write_s_busy_error)")
mut("F-266", "py", "killed",
    (PYT, "        if (s != NULL && tl_py_is_extend_note(s)) {\n",
     "        if (0 && s != NULL && tl_py_is_extend_note(s)) {   /* MUTANT: other notes stay */\n"),
    kills="test_f266_an_extend_note_is_only_ever_the_call_s_own",
    why="an extend() run by the input leaves its note on the error, before the call's own or alone: a caller resuming "
        "after it skips rows never stored (test_f266_an_extend_note_is_only_ever_the_call_s_own)")
mut("F-266-ctrl-c", "py", "killed",   # dur-e-3: lens e's plant P2
    (PYF, "        except BaseException as e:      # an extend() the input ran left its note (F-266)\n",
     "        except Exception as e:          # MUTANT: a Ctrl-C keeps the note\n"),
    kills="test_f266_an_extend_note_is_only_ever_the_call_s_own",
    why="a Ctrl-C that stops an extend() run by a sized input's __iter__ keeps that call's note on the error of an extend() "
        "that stored nothing: a caller resuming after it skips rows never stored "
        "(test_f266_an_extend_note_is_only_ever_the_call_s_own)")
mut("F-267", "py", "killed",
    (PYT, "            if (!PyGen_Check(it) && PyErr_CheckSignals() < 0) {\n                goto error_stream;\n            }\n"
          "            continue;\n",
     "            continue;   /* MUTANT: a Ctrl-C waits for the input's end */\n"),
    kills="test_f267_a_ctrl_c_stops_extend_s_stream_at_a_chunk_with_its_note",
    why="extend()'s C stream takes a Ctrl-C only at the input's end, with the rows of every chunk stored: the note "
        "counts them all (test_f267_a_ctrl_c_stops_extend_s_stream_at_a_chunk_with_its_note)")
mut("F-266-whole", "py", "killed",   # dur-e-5
    (PYT, "    return digits > 0 && strcmp(s + 10 + digits, TL_PY_EXTEND_NOTE_TAIL) == 0;\n",
     "    return (void)digits, strncmp(s, \"extend(): \", 10) == 0;   /* MUTANT: the prefix alone */\n"),
    kills="test_f266_an_extend_note_is_only_ever_the_call_s_own",
    why="the C stream drops a caller's own note that only starts as extend()'s does "
        "(test_f266_an_extend_note_is_only_ever_the_call_s_own)")
# ---- u-f269: the skip warning that replaces extend()'s error when it closes its input carries that error's note (F-269)
mut("F-269", "py", "killed",
    (PYF, "                    _CTimelog._renote(self, c, e)\n",
     "                    _CTimelog._renote(self, c, None)   # MUTANT: the skip warning carries no note\n"),
    kills="test_f269_a_skip_warning_that_replaces_extend_s_error_carries_its_note",
    why="under insert_on_error=True the skip warning, raised as an error when extend() closes its input, replaces the "
        "C stream's error and its note: a retry doubles the rows stored "
        "(test_f269_a_skip_warning_that_replaces_extend_s_error_carries_its_note)")
# ---- verify-dur-e: timelog changes no error other code can hold; a copy, or TimelogError, carries the note (F-270)
_F270 = "test_f270_a_shared_error_is_copied_with_the_call_s_own_note"
_F270_FB = "test_f270_a_shared_error_that_cannot_be_copied_comes_as_timelog_error"
mut("F-270", "py", "killed",
    (PYT, "    return Py_REFCNT(obj) == 1;\n", "    return obj != NULL;   /* MUTANT: every error changes in place */\n"),
    kills=_F270,
    why="extend() notes a Future's stored exception, which every caller of result() raises: the next extend() whose "
        f"input raises it drops or swaps the note, and a loader resuming after it loses or doubles rows ({_F270})")
mut("F-270-ft", "py-ft", "killed",
    (PYT, "    return PyUnstable_Object_IsUniquelyReferenced(obj);\n",
     "    return obj != NULL;   /* MUTANT: every error changes in place */\n"),
    kills=_F270, why=f"the same on the free-threaded build ({_F270})")
mut("F-270-common", "py", "killed",
    (PYT, "    return Py_REFCNT(obj) == 1;\n", "    return obj == NULL;   /* MUTANT: every error is copied */\n"),
    kills="test_f270_an_error_only_the_input_holds_is_raised_itself_with_its_note",
    why="the common failure, a bad row after a commit, raises a copy of the input's error, not the error itself "
        "(test_f270_an_error_only_the_input_holds_is_raised_itself_with_its_note)")
mut("F-270-copy", "py", "killed",
    (PYT, "    PyObject* c = st != NULL ? PyObject_CallMethod(st->copy_module, \"copy\", \"O\", exc) : NULL;\n",
     "    PyObject* c = NULL;   /* MUTANT: no copy */\n"),
    kills=_F270, why=f"a shared error that copy.copy can rebuild comes as TimelogError, not as its own type ({_F270})")
mut("F-289-lazy-copy", "py", "killed",   # MC-L-1
    (PYT, "    PyObject* c = st != NULL ? PyObject_CallMethod(st->copy_module, \"copy\", \"O\", exc) : NULL;\n",
     "    PyObject* mod = st != NULL ? PyImport_ImportModule(\"copy\") : NULL;   /* MUTANT: a copy imports its module */\n"
     "    PyObject* c = mod != NULL ? PyObject_CallMethod(mod, \"copy\", \"O\", exc) : NULL;\n    Py_XDECREF(mod);\n"),
    kills="test_f289_a_write_imports_no_module",
    why="the process's first copy imports Python's copy module: made near the stack's end, the import can leave "
        "CPython's import lock held, and the process hangs at its exit (test_f289_a_write_imports_no_module)")
mut("F-270-fallback", "py", "killed",
    (PYT, "        } else if ((err = tl_py_noted(err, keep)) == NULL && st != NULL) {\n",
     "        } else if ((err = tl_py_noted(err, keep)) == NULL && 0 && st != NULL) {   /* MUTANT */\n"),
    kills=_F270_FB,
    why="a shared error that cannot be copied comes without the call's note, which reads as nothing stored: a retry "
        f"doubles the rows ({_F270_FB})")
# ---- verify-dur-f: one notes core, tl_py_renote, for the C stream and the facade, which calls Timelog._renote; the
# facade's copy of the logic is gone with its rows F-270-facade, F-270-facade-fallback and F-266-whole-facade, whose
# properties rows F-270, F-270-fallback and F-266-whole now guard on both paths (F-271 to F-274)
_F270_HELD = "test_f270_a_held_error_at_the_skip_warning_stays_as_it_was"
_F272 = "test_f272_an_error_that_cannot_take_the_note_comes_as_timelog_error_with_it"
_F272M = "test_f272_a_failed_write_never_leaves_another_call_s_note"
_COPY_TEST = "    if (c != NULL && (c == exc || !Py_IS_TYPE(c, Py_TYPE(exc)) || !tl_py_unshared(c))) {\n"
mut("F-270-q1", "py", "killed",   # dur-f-6: lens f's plant Q1
    (PYT, _COPY_TEST, "    if (c != NULL && (c == exc || !tl_py_unshared(c))) {   /* MUTANT: a copy of another type */\n"),
    kills=_F270_FB,
    why="a shared error whose __copy__ gives another type comes as that type, which neither a handler of its own type "
        f"nor except TimelogError catches ({_F270_FB})")
mut("F-270-q4", "py", "killed",   # dur-f-7: lens f's plant Q4, in the core both paths share
    (PYT, "    if (own != NULL && keep != NULL && PyList_Append(keep, own) == 0) {\n",
     "    PyObject* mine = own != NULL && keep != NULL && !change && seq != NULL\n"   # MUTANT
     "        ? PyObject_GetAttrString(exc, \"__notes__\") : NULL;   /* MUTANT: add_note()'s way */\n"
     "    if (mine != NULL) {   /* the list a copy shares with the error */\n"
     "        Py_SETREF(keep, mine);\n"
     "    }\n"
     "    PyErr_Clear();\n"
     "    if (own != NULL && keep != NULL && PyList_Append(keep, own) == 0) {\n"),
    kills=_F270_HELD,
    why="with no note to drop, the call's note goes on the error's own notes list, which its copy shares: a held error "
        f"with a note of its own gains the call's note ({_F270_HELD})")
mut("F-271", "py", "killed",
    (PYF, "                except BaseException as c:   # in e's place, such as the skip warning as an error: e's note (F-269)\n",
     "                except TimelogBusyError:   # MUTANT: another write's busy error passes as the extend's own\n"
     "                    raise\n"
     "                except BaseException as c:   # in e's place, such as the skip warning as an error: e's note (F-269)\n"),
    kills="test_f271_another_write_s_busy_error_at_extend_s_close_comes_as_timelog_error",
    why="a warning hook's write at extend()'s close lets that write's TimelogBusyError out as the extend's own: a loader "
        "that never retries a busy error loses the rows not stored "
        "(test_f271_another_write_s_busy_error_at_extend_s_close_comes_as_timelog_error)")
mut("F-272", "py", "killed",
    (PYT, "    if (now != notes) {\n        Py_CLEAR(err);\n    }\n", "    (void)notes;   /* MUTANT: a setattr that failed counts */\n"),
    kills=_F272M,
    why="a write that fails, as under memory exhaustion, counts: the error keeps another extend()'s note, which a loader "
        f"reads as this call's. Since F-294 no error that refuses a note reaches a write ({_F272M})")
_F272R = "test_f272_a_copy_that_changes_its_class_never_passes_another_call_s_note"
mut("F-272-readback", "py", "killed",   # VF-DUR-O-4: since F-294 only a copy whose code changes its class reaches it
    (PYT, "                       : PyObject_DelAttrString(err, \"__notes__\")) < 0) {\n        PyErr_Clear();\n    }\n",
     "                       : PyObject_DelAttrString(err, \"__notes__\")) < 0) {\n        PyErr_Clear();\n"
     "        Py_CLEAR(err);   /* MUTANT: the setattr's status alone decides */\n    }\n    return err;\n"),
    kills=_F272R,
    why="a __setattr__ that drops the write counts as the note taken. Since F-294 every error written has the generic "
        "setattr when its notes are read, and tl_py_made ignores what its write took, so only copy.copy's Python code "
        "can reach the read-back: a __copy__ that gives the class a __setattr__ that drops writes. The copy then comes "
        f"with another extend()'s note 2048, which a loader reads as this call's ({_F272R})")
mut("F-273", "py", "killed",
    (PYT, _COPY_TEST, "    if (c != NULL && (c == exc || !Py_IS_TYPE(c, Py_TYPE(exc)))) {   /* MUTANT: a shared copy */\n"),
    kills="test_f273_a_copy_other_code_holds_never_takes_the_note",
    why="a __copy__ or __reduce_ex__ that gives one cached instance gets the note: every call raises that object with "
        "the last call's note, and a loader resuming after it loses rows "
        "(test_f273_a_copy_other_code_holds_never_takes_the_note)")
mut("F-274", "py", "killed",
    (PYT, "            raised = err == NULL ? PyErr_GetRaisedException() : NULL;\n",
     "            raised = NULL;   /* MUTANT: a Ctrl-C in the copy is lost */\n            PyErr_Clear();\n"),
    kills="test_f274_a_ctrl_c_in_the_copy_comes_with_the_call_s_note",
    why="a KeyboardInterrupt or SystemExit raised while extend() copies a shared error is cleared, and TimelogError "
        "comes: the Ctrl-C is lost, and a service does not stop on SIGTERM "
        "(test_f274_a_ctrl_c_in_the_copy_comes_with_the_call_s_note)")
# ---- verify-dur-g: a held Ctrl-C or exit raised in the copy takes the same steps (F-275), what the copy raised is the
# TimelogError's context on both paths (F-274), a group that holds another write's busy error converts (F-276), and
# lens g's plants P2 and P4 (dur-g-5, dur-g-6)
_F274 = "test_f274_a_ctrl_c_in_the_copy_comes_with_the_call_s_note"
_F275 = "test_f275_a_held_ctrl_c_or_exit_in_the_copy_comes_with_the_call_s_own_note"
_F276 = "test_f276_another_write_s_busy_error_in_an_exception_group_comes_as_timelog_error"
mut("F-274-context", "py", "killed",   # dur-g-2
    (PYT, "                PyException_SetContext(err, Py_NewRef(raised));   /* the copy's error is kept, not lost (F-274) */\n",
     "                (void)raised;   /* MUTANT: the copy's error is lost */\n"),
    kills=_F274,
    why="a watchdog's TimeoutError raised while extend() copies a held error is cleared: the TimelogError that takes "
        f"the note keeps no trace of it ({_F274})")
mut("F-274-facade", "py", "killed",   # dur-g-2, on the facade's paths
    (PYT, "    if (err != args[0]) {\n        PyErr_SetRaisedException(err);   /* steals err */\n        return NULL;\n    }\n",
     "    (void)0;   /* MUTANT: the facade raises it */\n"),
    (PYF, "            _CTimelog._renote(self, e, None)\n            raise\n",
     "            r = _CTimelog._renote(self, e, None)   # MUTANT: raised in the except clause\n"
     "            if r is e:\n                raise\n            raise r\n"),
    (PYF, "                    _CTimelog._renote(self, c, e)\n                    raise\n",
     "                    r = _CTimelog._renote(self, c, e)   # MUTANT: raised in the except clause\n"
     "                    if r is c:\n                        raise\n                    raise r\n"),
    kills=_F274,
    why="the facade raises the core's TimelogError in its except clause, which sets its __context__ to the held error "
        f"in place of the TimeoutError the copy raised ({_F274})")
mut("F-274-p2", "py", "killed",   # dur-g-5: lens g's plant P2
    (PYT, "            if (tl_py_unshared(raised)) {\n                PyException_SetContext(raised, exc);   /* steals exc */\n"
          "            } else {\n                in = exc;\n            }\n",
     "            PyException_SetContext(raised, exc);   /* MUTANT: P2, a held one takes the context too */\n"),
    kills=_F275,
    why="a SystemExit other code holds, raised while extend() copies a held error, gets that error as its __context__: "
        f"timelog changes an object other code holds and keeps the error alive ({_F275})")
mut("F-273-p4", "py", "killed",   # dur-g-6: lens g's plant P4
    (PYT, _COPY_TEST,
     "    if (c != NULL && (c == exc || !Py_IS_TYPE(c, Py_TYPE(exc)) || Py_REFCNT(c) > 2)) {   /* MUTANT: P4 */\n"),
    kills="test_f273_a_copy_other_code_holds_never_takes_the_note",
    why="the copy's test allows one more reference, copy.copy's say: a cached instance only its module holds takes the "
        "note, and the next call raises it with that count (test_f273_a_copy_other_code_holds_never_takes_the_note)")
mut("F-275", "py", "killed",
    (PYT, "        } else if (known) {\n            err = tl_py_copy(st, exc);\n",
     "        } else if (known && !sig) {   /* MUTANT: a held Ctrl-C or exit is never copied */\n"
     "            err = tl_py_copy(st, exc);\n"),
    kills=_F275,
    why="a SystemExit other code holds, raised while extend() copies a held error, comes as TimelogError, not as a "
        f"SystemExit with its code ({_F275})")
mut("F-275-fallback", "py", "killed",
    (PYT, "        } else if ((err = tl_py_noted(err, keep)) == NULL && st != NULL) {\n",
     "        } else if ((err = tl_py_noted(err, keep)) == NULL && !sig && st != NULL) {   /* MUTANT */\n"),
    kills=_F275,
    why="a held stop that copy.copy cannot rebuild, raised while extend() copies a held error, comes as it is after a "
        f"commit, with no note: a retry doubles the rows ({_F275})")
mut("F-276", "py", "killed",
    (PYT, "    if (!PyObject_TypeCheck(exc, (PyTypeObject*)PyExc_BaseExceptionGroup)) {\n",
     "    if (exc != NULL) {   /* MUTANT: a group never holds another write's busy error */\n"),
    kills=_F276,
    why="an extend() input that lets out an ExceptionGroup holding another write's TimelogBusyError passes it as is: "
        f"except* TimelogBusyError takes it for the write's own and never retries ({_F276})")
mut("F-276-depth", "py", "killed",
    (PYT, "        found = tl_py_foreign(PyTuple_GET_ITEM(excs, i), busy, depth + 1, visits);\n",
     "        found = PyObject_TypeCheck(PyTuple_GET_ITEM(excs, i), (PyTypeObject*)busy);   /* MUTANT: one level */\n"),
    kills=_F276,
    why=f"a busy error two groups deep, as nested task groups raise it, passes as the write's own ({_F276})")
mut("F-276-facade", "py", "killed",
    ("python/timelog/_api.py", "            _CTimelog._renote(log, e, None)\n",
     "            if not isinstance(e, BaseExceptionGroup):   # MUTANT: a group passes\n"
     "                _CTimelog._renote(log, e, None)\n"),
    (PYF, "                _CTimelog._renote(self, e, None)   # the notes core, as the C deletes' errors take it (F-283)\n",
     "                if not isinstance(e, BaseExceptionGroup):   # MUTANT: a group passes\n"
     "                    _CTimelog._renote(self, e, None)\n"),
    kills=_F276,
    why="delete(), cutoff() and del log[...] let out a group holding another write's TimelogBusyError from a bound's "
        f"__index__ or a step's __ne__: except* TimelogBusyError reads the delete as applied ({_F276})")

# ---- verify-dur-h: a group whose member carries another extend()'s note converts (F-281); the facade runs no code of
# a timestamp or a group before its busy test, which is the C one (F-282); lens h's plant P1 (dur-h-6); a group too
# deep to search counts on every build (dur-h-5)
_F281 = "test_f281_another_extend_s_note_on_a_group_member_comes_as_timelog_error"
_F282 = "test_f282_the_facade_runs_no_code_of_a_timestamp_or_group_before_its_busy_test"
_WALK = "    if (!PyObject_TypeCheck(exc, (PyTypeObject*)PyExc_BaseExceptionGroup)) {\n"
mut("F-281", "py", "killed",
    (PYT, "    if (PyObject_TypeCheck(exc, (PyTypeObject*)busy) || (depth > 0 && tl_py_has_extend_note(exc, visits))) {\n",
     "    if (PyObject_TypeCheck(exc, (PyTypeObject*)busy) || (depth < 0 && tl_py_has_extend_note(exc, visits))) {"
     "   /* MUTANT: a member's extend() note passes */\n"),
    kills=_F281,
    why="an extend() input lets out a group whose member is another log's failed extend() error with that call's "
        f"note: an except* loader reads it on the member and resumes after rows never stored ({_F281})")
mut("F-282", "py", "killed",
    ("python/timelog/_api.py",
     "    try:   # every line that runs code of x's, its __index__, __repr__ or type's, runs in here (F-282)\n"
     "        if type(x) is bool:\n            raise TypeError(\"timestamp must be int (bool not allowed)\")\n",
     "    if isinstance(x, bool):   # MUTANT: its __class__ runs before the busy test\n"
     "        raise TypeError(\"timestamp must be int (bool not allowed)\")\n    try:\n"),
    kills=_F282,
    why="delete(ts), whose __class__ property makes another write, lets that write's TimelogBusyError out plain with the "
        f"delete not applied: the caller reads it as applied ({_F282})")
mut("F-282-slice", "py", "killed",
    (PYF, "        if type(key) is slice:   # no code of key's runs: a __class__ property can make another write (F-282)\n",
     "        if isinstance(key, slice):   # MUTANT: key's __class__ runs\n"),
    kills=_F282,
    why="del log[ts], whose __class__ property makes another write, lets that write's TimelogBusyError out plain with "
        f"the delete not applied: the caller reads it as applied ({_F282})")
# ---- verify-dur-i: the facade's deletes take the notes core, as the C deletes do (F-283)
_F283 = "test_f283_a_delete_drops_another_extend_s_note_as_the_c_deletes_do"
mut("F-283", "py", "killed",
    ("python/timelog/_api.py", "            _CTimelog._renote(log, e, None)\n",
     "            if _CTimelog._foreign(e):   # MUTANT: the busy test alone\n"
     "                raise TimelogError(_NOT_OWN) from e\n"),
    kills=_F283,
    why="delete() and cutoff() pass on another extend()'s note on an error of a bound's __index__, where the C deletes "
        f"drop it ({_F283})")
mut("F-283-step", "py", "killed",
    (PYF, "                _CTimelog._renote(self, e, None)   # the notes core, as the C deletes' errors take it (F-283)\n",
     "                if _CTimelog._foreign(e):   # MUTANT: the busy test alone\n"
     "                    raise TimelogError(\"another write's busy error\") from e\n"),
    kills=_F283,
    why="del log[a:b:step] passes on another extend()'s note on an error of the step's __ne__, where the C deletes "
        f"drop it ({_F283})")
mut("F-283-start", "py", "killed",   # dur-k-4: lens k's plant P2
    (PYF, "            t1 = TL_TS_MIN if key.start is None else _coerce_ts(key.start, self)\n",
     "            t1 = TL_TS_MIN if key.start is None else _coerce_ts(key.start)   # MUTANT: P2, as the reads coerce it\n"),
    kills=_F283,
    why="del log[ts:b] passes on another extend()'s note on an error of its start bound's __index__: a loader that "
        f"replaces a window resumes after rows never stored ({_F283})")
mut("F-276-base-group", "py", "killed",   # dur-h-6: lens h's plant P1
    (PYT, _WALK,
     "    if (!PyObject_TypeCheck(exc, (PyTypeObject*)PyExc_BaseExceptionGroup)\n"
     "        || !PyObject_TypeCheck(exc, (PyTypeObject*)PyExc_Exception)) {   /* MUTANT: P1, a busy error is an Exception */\n"),
    kills=_F276,
    why="a BaseExceptionGroup, as a cancelled task beside a write that met backpressure makes it, passes as is: except* "
        f"TimelogBusyError takes it for the write's own and never retries ({_F276})")
mut("F-276-bound", "py", "killed",   # dur-h-5
    (PYT, "    if (depth == TL_PY_GROUP_DEPTH) {\n", "    if (depth == -1) {   /* MUTANT: no bound of the walk's own */\n"),
    kills=_F276,
    why="a group nested deeper than the walk's bound is searched to its end, so a build's recursion guard decides: 3.13 "
        f"and 3.14 give two answers for one group ({_F276})")
# ---- verify-dur-h: a held stop's copy keeps its arguments (dur-h-8, lens h's plant P3) and the input's error as its
# context (dur-h-4)
mut("F-275-args", "py", "killed",   # dur-h-8: lens h's plant P3
    (PYT, "        } else if (known) {\n            err = tl_py_copy(st, exc);\n",
     "        } else if (known) {\n"
     "            err = sig ? PyObject_CallNoArgs((PyObject*)Py_TYPE(exc)) : tl_py_copy(st, exc);   /* MUTANT: P3 */\n"),
    kills=_F275,
    why="a held SystemExit(3) raised while extend() copies a held error comes as SystemExit() with no code: the process "
        f"exits 0, and a supervisor reads the stop as a clean exit ({_F275})")
mut("F-275-context", "py", "killed",   # dur-h-4
    (PYT, "                PyException_SetContext(exc, in);   /* steals in: only this code holds what comes (dur-h-4) */\n"
          "                in = NULL;\n",
     "                (void)0;   /* MUTANT: the input's error is in no chain */\n"),
    kills=_F275,
    why="a held stop raised while extend() copies the input's error comes as a copy whose chain holds only the stop: "
        f"why the load stopped is lost ({_F275})")
# ---- verify-dur-h: a bad step's repr runs inside the busy test (dur-h-7, lens h's plant P2)
mut("F-265-step-repr", "py", "killed",   # dur-h-7: lens h's plant P2
    (PYF, "            try:\n                if step is not None and (isinstance(step, bool) or not isinstance(step, int) "
          "or step != 1):\n                    raise ValueError(f\"slice step must be None or 1, not {step!r}\")\n",
     "            try:\n                bad = step is not None and (isinstance(step, bool) or not isinstance(step, int) "
     "or step != 1)   # MUTANT: P2\n"),
    (PYF, "                raise\n            t1 = TL_TS_MIN if key.start is None",
     "                raise\n            if bad:   # MUTANT: P2, its repr after the busy test\n"
     "                raise ValueError(f\"slice step must be None or 1, not {step!r}\")\n"
     "            t1 = TL_TS_MIN if key.start is None"),
    kills="test_f265_a_write_never_passes_on_another_write_s_busy_error",
    why="del log[a:b:step] whose bad step's __repr__ makes another write lets that write's TimelogBusyError out plain, "
        "the delete not applied: the caller reads it as applied (test_f265_a_write_never_passes_on_another_write_s_busy_error)")

# ---- verify-dur-i: the walk's recursion guard is back beside its bound (dur-i-2) and it visits at most a million errors
# (dur-i-4); lens i's plants P1 to P3 (dur-i-6 to dur-i-8)
# F-281-guard retired by verify-dur-o (F-294): the walk runs no code of an error's type, so no __notes__ property
# makes a write whose walk nests, and its C frames stop at TL_PY_GROUP_DEPTH; the guard stays for the stack's end,
# where F-285-refusal holds it, and the tuple hold this row's second edit anchored on is gone.
mut("F-285-refusal", "py", "killed",   # dur-k-3: lens k's plant P1
    (PYT, "    if (Py_EnterRecursiveCall(\" in an exception group walk\")) {\n        PyErr_Clear();   /* its RecursionError */\n"
          "        return 1;\n    }\n",
     "    if (Py_EnterRecursiveCall(\" in an exception group walk\")) {\n        PyErr_Clear();   /* its RecursionError */\n"
     "        return 0;   /* MUTANT: P1, not searched, so not known to be another call's */\n    }\n"),
    kills="test_f285_a_group_the_recursion_guard_refuses_comes_as_timelog_error",
    why="near the stack's end, a group the recursion guard refuses counts as nothing found: one that holds another "
        "write's busy error 50 groups down passes, and except* TimelogBusyError reads a write that stored nothing, "
        "or a delete not applied, as standing (test_f285_a_group_the_recursion_guard_refuses_comes_as_timelog_error)")
mut("F-276-visits", "py", "killed",   # dur-i-4
    (PYT, "    if (--*visits < 0) {\n        return 1;\n    }\n",
     "    if (*visits < -1) {   /* MUTANT: the budget never runs out */\n        return 1;\n    }\n"),
    kills="test_f276_a_group_whose_tuples_share_members_ends_its_walk",
    why="a group whose tuples share a member is walked once per path, 2**40 reads for 40 levels: the write never ends "
        "(test_f276_a_group_whose_tuples_share_members_ends_its_walk)")
mut("F-276-notes", "py", "killed",   # dur-k-6
    (PYT, "    int found = !tl_py_notes(e, &seq) || (seq != NULL && (*visits -= PyTuple_GET_SIZE(seq)) < 0);\n",
     "    int found = !tl_py_notes(e, &seq);   /* MUTANT: a member's notes cost no visits */\n"),
    kills="test_f276_a_group_whose_tuples_share_members_ends_its_walk",
    why="the walk reads every note of each member it visits, so a million visits of a member with 10,000 notes read "
        "ten billion: the write does not end (test_f276_a_group_whose_tuples_share_members_ends_its_walk)")
mut("F-281-last-note", "py", "killed",   # dur-i-6: lens i's plant P1
    (PYT, "    for (Py_ssize_t i = 0; !found && seq != NULL && i < PyTuple_GET_SIZE(seq); i++) {\n"
          "        PyObject* note = PyTuple_GET_ITEM(seq, i);\n"
          "        const char* s = PyUnicode_Check(note) ? PyUnicode_AsUTF8(note) : NULL;\n"
          "        PyErr_Clear();\n        found = s != NULL && tl_py_is_extend_note(s);\n    }\n",
     "    if (seq != NULL && PyTuple_GET_SIZE(seq) > 0) {   /* MUTANT: P1, extend()'s note comes last (F-007) */\n"
     "        PyObject* note = PyTuple_GET_ITEM(seq, PyTuple_GET_SIZE(seq) - 1);\n"
     "        const char* s = PyUnicode_Check(note) ? PyUnicode_AsUTF8(note) : NULL;\n"
     "        PyErr_Clear();\n        found = s != NULL && tl_py_is_extend_note(s);\n    }\n"),
    kills=_F281,
    why="a task that adds a note of its own after another log's extend() note hides that note from the walk: an "
        f"except* loader resumes after rows never stored ({_F281})")
mut("F-281-group-depth", "py", "killed",   # dur-i-7: lens i's plant P2
    (PYT, "        found = tl_py_foreign(PyTuple_GET_ITEM(excs, i), busy, depth + 1, visits);\n",
     "        PyObject* m = PyTuple_GET_ITEM(excs, i);   /* MUTANT: P2, the bound counts nested groups, not members */\n"
     "        found = tl_py_foreign(m, busy, PyObject_TypeCheck(m, (PyTypeObject*)PyExc_BaseExceptionGroup) ? depth + 1 "
     ": depth, visits);\n"),
    kills=_F281,
    why="another log's failed extend() error right in the group, as asyncio.TaskGroup raises it, keeps its note: an "
        f"except* loader resumes after rows never stored ({_F281})")
mut("F-281-leaf-notes", "py", "killed",   # dur-i-8: lens i's plant P3
    (PYT, "    if (PyObject_TypeCheck(exc, (PyTypeObject*)busy) || (depth > 0 && tl_py_has_extend_note(exc, visits))) {\n",
     "    if (PyObject_TypeCheck(exc, (PyTypeObject*)busy)\n"
     "        || (depth > 0 && !PyObject_TypeCheck(exc, (PyTypeObject*)PyExc_BaseExceptionGroup)\n"
     "            && tl_py_has_extend_note(exc, visits))) {   /* MUTANT: P3, a group's own notes are F-266's */\n"),
    kills=_F281,
    why="a member group that another extend() noted, as its input ran tasks too, passes: except* copies its notes onto "
        f"the group it hands over, and a loader resumes after rows never stored ({_F281})")

# ---- verify-dur-k: extend()'s except clause runs no code that can raise before its raise (F-286); when neither a copy
# nor TimelogError can be built, what that call raised takes the notes (F-287)
mut("F-286", "py", "killed",   # dur-k-1
    (PYF, "            if type(stream) is _GeneratorType:\n",
     "            if isinstance(stream, Generator):   # MUTANT: an ABC's check, which can raise near the stack's end\n"),
    kills="test_f286_extend_keeps_its_note_at_the_stack_s_end",
    why="near the stack's end, extend()'s except clause raises RecursionError from an ABC's isinstance() in place of "
        "its noted error: a loader that reads no note sends the 1,024 rows stored again "
        "(test_f286_extend_keeps_its_note_at_the_stack_s_end)")
# ---- verify-dur-m: notes a read missed, as near the stack's end or under memory exhaustion, are unknown, not none
# (dur-m-1)
_F288 = "test_f288_a_notes_read_that_fails_hides_no_other_extend_s_note"
mut("F-288", "py", "killed",   # dur-m-1, the walk
    (PYT, "    int found = !tl_py_notes(e, &seq) || (seq != NULL && (*visits -= PyTuple_GET_SIZE(seq)) < 0);\n",
     "    int found = (tl_py_notes(e, &seq), seq != NULL) && (*visits -= PyTuple_GET_SIZE(seq)) < 0;"
     "   /* MUTANT: unknown notes are none */\n"),
    kills=_F288,
    why="a group member whose notes are unknown, as a __notes__ property makes them, counts as no note: near the "
        "stack's end such a property can answer [] or fail, so a group holding another extend()'s error passed, and an "
        f"except* loader resumed after rows never stored ({_F288})")
mut("F-288-renote", "py", "killed",   # dur-m-1, the renote
    (PYT, "    int known = tl_py_notes(exc, &seq);\n",
     "    int known = (tl_py_notes(exc, &seq), 1);   /* MUTANT: unknown notes are none */\n"),
    kills=_F288,
    why="a held error whose notes are unknown, as a __notes__ property makes them, takes the notes as none: near the "
        "stack's end the error passed as it is, and a loader that read its notes later resumed after another "
        f"extend()'s 2,048 rows, never stored ({_F288})")
# F-288-memory and F-288-fresh retired by verify-dur-o (F-294): tl_py_unread and the renote's fresh flag are gone.
# tl_py_notes counts any failed read as unknown, whatever its error, and a read of a type it may read makes no
# AttributeError, so the TimelogError the renote just built reads as known near the stack's end too.
_F287 = "test_f287_a_write_passes_on_no_other_extend_s_note_at_the_stack_s_end"
_F287M = "test_f287_an_error_that_cannot_take_the_notes_never_brings_back_another_call_s_note"
_F287_CALL = ("            err = tl_py_made(PyObject_CallFunction(st->exc_timelog_error, \"s\",\n"
              "                \"the error of code this write called, or a copy of it, could not take this call's notes: \"\n"
              "                \"it is this error's __cause__\"), keep, &exc);\n")
_F287_MADE = "            PyObject* made_ = PyObject_CallFunction(st->exc_timelog_error, \"s\", \"x\");\n"
mut("F-287", "py-ft", "killed",   # dur-k-5; re-anchored by verify-dur-p (VF-DUR-O-4)
    (PYT, _F287_CALL,
     _F287_MADE + "            err = made_ != NULL ? tl_py_made(made_, keep, &exc) : NULL;   /* MUTANT: as it came */\n"),
    kills=f"{_F287}|{_F287M}",
    why="near the stack's end on 3.14, a delete whose bound raises a held error with another extend()'s note raises "
        "it as it is, when neither its copy nor TimelogError can be built, and so does a write under memory "
        f"exhaustion: a loader resumes after rows never stored ({_F287}, {_F287M})")
mut("F-287-raised", "py-ft", "killed",   # dur-m-2: lens m's plant P3; re-anchored by verify-dur-p (VF-DUR-O-4)
    (PYT, _F287_CALL,
     _F287_MADE + "            err = made_ != NULL || raised != NULL ? tl_py_made(made_, keep, &exc) : NULL;"
                  "   /* MUTANT: P3, only when the copy failed too */\n"),
    kills=f"{_F287}|{_F287M}",
    why="near the stack's end on 3.14, an error only the raise holds, whose tuple of notes holds another extend()'s "
        "note, is never copied; when TimelogError cannot be built it passes as it is: a delete not applied reads as one "
        f"that stored 2,048 rows ({_F287}, {_F287M})")
# ---- verify-dur-o: CPython's display of a write's warning imports linecache and tokenize, so the facade loads both
# (F-292); notes are read only where no code runs (F-294): a plant of mine, and lens o's plants PL1 and PL2 in their
# nearest forms on that reader (dur-o-5)
_F294 = "test_f294_a_write_reads_notes_only_where_no_code_runs"
mut("F-292", "py", "killed",   # dur-o-1
    (PYF, "import linecache  # noqa: F401 - CPython's display of a write's warning imports these two (F-292)\n", ""),
    (PYF, "import tokenize  # noqa: F401\n", ""),
    kills="test_f289_a_write_imports_no_module",
    why="a write's first shown warning imports tokenize, and linecache where -c did not load it: made near the stack's "
        "end on 3.14, the import leaves CPython's import lock held, and a later first import elsewhere hangs "
        "(test_f289_a_write_imports_no_module)")
mut("F-294", "py", "killed",   # dur-o-4: a plant of verify-dur-o's, the MRO check off
    (PYT, "                && _PyType_Lookup(tp, name) == NULL && TL_PY_GET_OPTIONAL_ATTR(e, name, &notes) >= 0\n",
     "                && TL_PY_GET_OPTIONAL_ATTR(e, name, &notes) >= 0   /* MUTANT: a __notes__ property runs */\n"),
    kills=_F294,
    why="a write reads a __notes__ property: near the stack's end a defensive one answers [], so a held wrapper of "
        f"another extend()'s error passes as it is, and a loader resumes after rows never stored ({_F294})")
mut("F-294-subclass", "py", "killed",   # dur-o-5: lens o's plant PL1, its nearest form
    (PYT, "                && (notes == NULL || (PyList_CheckExact(notes) && (*seq = PyList_AsTuple(notes)) != NULL));\n",
     "                && (notes == NULL || PyList_Check(notes));   /* MUTANT: PL1, a list subclass is a list */\n"
     "    *seq = known && notes != NULL ? PySequence_Tuple(notes) : NULL;   /* as except* reads it; a failure is none */\n"),
    kills=f"{_F294}|test_f288_a_wrapper_s_note_at_the_stack_s_end_is_never_the_write_s",
    why="notes kept in a list subclass are read through its Python __iter__, which fails near the stack's end: the "
        "read counts as none, a group holding such a member with another extend()'s note passes, and a loader resumes "
        f"after rows never stored ({_F294})")
mut("F-294-ours", "py", "killed",   # dur-o-5: lens o's plant PL2, its nearest form
    (PYT, "    int known = tl_py_notes(exc, &seq);\n",
     "    int known = st != NULL && Py_IS_TYPE(exc, (PyTypeObject*)st->exc_timelog_error)   /* MUTANT: PL2 */\n"
     "        ? 1 : tl_py_notes(exc, &seq);   /* a TimelogError's notes are ours */\n"),
    kills="test_f283_a_delete_drops_another_extend_s_note_as_the_c_deletes_do",
    why="a delete whose bound lets out another extend()'s TimelogError, which a busy error made, passes it with that "
        "call's note: a window loader resumes after 1,024 rows never stored "
        "(test_f283_a_delete_drops_another_extend_s_note_as_the_c_deletes_do)")
mut("F-294-mro", "py", "killed",   # dur-p-1: lens p's plant PLp4, the MRO check ported to the public PyType_GetDict
    (PYT, "static int tl_py_notes(PyObject* e, PyObject** seq)\n{\n",
     "static int tl_py_class_defines(PyTypeObject* tp, PyObject* name)   /* MUTANT: the class's own dict only */\n{\n"
     "    PyObject* d = PyType_GetDict(tp);\n    int r = d == NULL || PyDict_Contains(d, name) != 0;\n"
     "    Py_XDECREF(d);\n    return r;\n}\n\nstatic int tl_py_notes(PyObject* e, PyObject** seq)\n{\n"),
    (PYT, "                && _PyType_Lookup(tp, name) == NULL && TL_PY_GET_OPTIONAL_ATTR(e, name, &notes) >= 0\n",
     "                && !tl_py_class_defines(tp, name) && TL_PY_GET_OPTIONAL_ATTR(e, name, &notes) >= 0\n"),
    kills=f"{_F294}|test_f288_a_wrapper_s_note_at_the_stack_s_end_is_never_the_write_s",
    why="the class's own dict misses a __notes__ property a base class defines: an application's error under a "
        "framework's defensive wrapper passes at the stack's end with another extend()'s note, and a loader resumes "
        f"after 2,048 rows never stored ({_F294})")
# ---- verify-dur-r: lens r's plants R1 and R2, which write on an error other code holds (dur-r-1), and one site of
# free-threaded CPython's PyList_New crash put back (F-295, dur-r-5)
_SHARED = "        Py_SETREF(*exc, err);\n        return NULL;\n"
mut("F-287-shared-notes", "py", "killed",   # dur-r-1: lens r's plant R1
    (PYT, _SHARED, "        Py_DECREF(err);   /* MUTANT: R1, the input's error says more than CPython's MemoryError */\n"
                   "        Py_XDECREF(tl_py_noted(Py_NewRef(*exc), notes));\n        return NULL;\n"),
    kills=_F287M,
    why="when the error built to take the notes cannot be built and CPython's shared MemoryError comes, the input's "
        "error comes with this call's notes written on it: a held error changes, and under two failures CPython's "
        f"shared MemoryError takes the note, which a later write raises with a count of rows it never stored ({_F287M})")
mut("F-287-shared-cause", "py", "killed",   # dur-r-1: lens r's plant R2
    (PYT, _SHARED, "        return err;   /* MUTANT: R2, CPython's MemoryError, raised from the input's error */\n"),
    kills=_F287M,
    why="CPython's shared MemoryError comes raised from the input's error: its __cause__ keeps another call's error, "
        f"with that call's note, and shows it on every later raise of that object ({_F287M})")
mut("F-295", "py-ft", "killed",   # dur-r-5: next_batch's list preallocated on a free-threaded build again
    ("bindings/cpython/src/py_iter.c", "    PyObject* list = tl_py_list_new(cap, &cap);\n",
     "    PyObject* list = PyList_New(cap);   /* MUTANT: preallocated on every build */\n"),
    kills="test_f295_a_call_that_builds_a_list_survives_one_allocation_failure",
    why="on 3.14t next_batch() preallocates its list, and free-threaded CPython's PyList_New releases it before its "
        "item pointer is set when the item array cannot be allocated: one allocation failure crashes the process, "
        "and every open log is lost (test_f295_a_call_that_builds_a_list_survives_one_allocation_failure)")
_F295 = "test_f295_a_call_that_builds_a_list_survives_one_allocation_failure"
mut("codex-16-bulk-records", "py", "killed",   # codex-16: verifier d's plant, a short write that returns
    (PYT, "    if (records == NULL) {\n        PyBuffer_Release(&ts_view);\n        Py_DECREF(seq);\n"
          "        return PyErr_NoMemory();\n    }\n",
     "    if (records == NULL) {\n        PyBuffer_Release(&ts_view);\n        Py_DECREF(seq);\n"
     "        Py_RETURN_NONE;   /* MUTANT: the batch is dropped and the call returns */\n    }\n"),
    kills=_F295,
    why="when bulk_append() cannot allocate its records it returns normally with nothing stored, and the caller reads "
        f"every row as stored. No other test fails that allocation, and only the destination's rows show it ({_F295})")
mut("codex-16-bulk-busy", "py", "killed",   # fin-ext, CB-107-2: the same failure booked as a busy write
    (PYT, "    if (records == NULL) {\n        PyBuffer_Release(&ts_view);\n        Py_DECREF(seq);\n"
          "        return PyErr_NoMemory();\n    }\n",
     "    if (records == NULL) {\n        PyBuffer_Release(&ts_view);\n        Py_DECREF(seq);\n"
     "        *stored = 1; return TL_PY_RAISE_STATUS(self, TL_EBUSY);   /* MUTANT: busy, the batch dropped */\n    }\n"),
    why="when bulk_append() cannot allocate its records it raises TimelogBusyError, which says the batch is stored, "
        "with nothing stored: the F-263 sweep's busy writes must be in the log "
        "(test_f263_a_stored_write_never_raises_memory_error)")
mut("F-295-copy", "py-ft", "killed",   # dur-s-1: extend()'s copy calls copy.copy again on a free-threaded build
    (PYT, "    PyObject* c = st != NULL ? tl_py_copy_steps(st->copy_module, exc) : NULL;\n",
     "    PyObject* c = st == NULL ? NULL : 0 ? tl_py_copy_steps(st->copy_module, exc)\n"
     "        : PyObject_CallMethod(st->copy_module, \"copy\", \"O\", exc);   /* MUTANT: copy.copy's list again */\n"),
    kills=_F295,
    why="on 3.14t extend()'s copy of a held error calls copy.copy, whose _reconstruct(x, None, *rv) is a list display: "
        f"after a collection, which empties the list free list, one allocation failure there crashes the process ({_F295})")
mut("F-295-warm", "py-ft", "killed",   # dur-s-2: lens s's plant PW1
    (PYT, "    PyObject* warm[4];\n    for (int i = 0; i < 4; i++) {\n        warm[i] = PyList_New(0);\n    }\n"
          "    for (int i = 0; i < 4; i++) {\n",
     "    PyObject* warm[1];   /* MUTANT: PW1, one list */\n    for (int i = 0; i < 1; i++) {\n"
     "        warm[i] = PyList_New(0);\n    }\n    for (int i = 0; i < 1; i++) {\n"),
    kills=_F295,
    why="on 3.14t the copy frees one list before an error class's copy code runs, not four: a class whose copy keeps "
        f"four new lists builds three with the free list empty, and one allocation failure crashes the process ({_F295})")
mut("F-295-sub", "py-ft", "killed",   # dur-s-3: lens s's plant PSUB
    ("bindings/cpython/include/timelogpy/py_compat.h", "    if (!PyList_CheckExact(v) && !PyTuple_CheckExact(v)) {\n",
     "    if (!PyList_Check(v) && !PyTuple_Check(v)) {   /* MUTANT: PSUB, a subclass is a list or tuple too */\n"),
    kills=_F295,
    why="on 3.14t bulk_append() hands a list subclass to PySequence_Tuple, which builds a PyList_New(16) list past 8 "
        f"items: one allocation failure crashes the process ({_F295})")
mut("F-297", "py", "killed",   # dur-s-6: the check of a sized input unguarded
    (PYF, "            pairs = list(pairs)\n            if not done:\n",
     "            pairs = list(pairs)\n            if False:   # MUTANT: a check that ended early is stored\n"),
    kills="test_f297_a_check_that_ends_early_stores_nothing",
    why="a sized extend() input whose check ends early, as CPython 3.12 ends it when it drops the check's error, is "
        "stored short, and extend() returns: on 3.12 a bad last row and one allocation failure stored the rows before "
        "it (test_f297_a_check_that_ends_early_stores_nothing)")
mut("F-297-two", "py", "killed",   # verify-dur-s's plant P2: the two-argument form unguarded
    (PYF, "                if not done:\n", "                if False:   # MUTANT: a check that ended early is stored\n"),
    kills="test_f297_a_check_that_ends_early_stores_nothing",
    why="extend(timestamps, objects) whose check ends early stores a chunk and raises zip()'s ValueError "
        "(test_f297_a_check_that_ends_early_stores_nothing)")
mut("F-268-subclass", "py", "killed",   # dur-s-4: lens s's plant PNOTE
    (PYF, "                if row >= 0 and not it.closed and type(exc) is not MemoryError:",
     "                if row >= 0 and not it.closed and not isinstance(exc, MemoryError):   # MUTANT: PNOTE"),
    why="to_numpy() drops the row note of an app's own MemoryError subclass, which is never CPython's shared one "
        "(test_to_numpy_custom_exception_gets_note)")
# ---- fix-notes: what a failed TimelogError build for another write's busy error raised takes the call's note (FO-2);
# a TimelogError built here takes the notes though it reads as shared, verify-dur-p's plant PC (VF-DUR-P-2)
_FO2 = "test_f265_what_a_failed_timelog_error_build_raised_keeps_the_call_s_note"
mut("F-265-made", "py", "killed",   # FO-2: the code before it
    (PYT, "            PyErr_SetRaisedException(raised);\n            if ((err = tl_py_made(NULL, notes, &exc)) != NULL) {\n",
     "            Py_SETREF(exc, raised);   /* MUTANT: what the build raised comes as it came */\n            if (0) {\n"),
    kills=_FO2,
    why="when the TimelogError for another write's busy error cannot be built, what its build raised comes with no "
        f"note and no cause, though only the write holds it, so the note of the rows stored is lost ({_FO2})")
_FO2L = "test_f295_a_write_survives_a_failed_timelog_error_build_and_an_allocation_failure_after_it"
mut("F-295-own", "py-ft", "killed",   # land-fold: fix-notes's first patch, the note's list built with its item again
    (PYT, "            PyObject* notes = own != NULL ? PyList_New(0) : NULL;"
          "   /* empty, then appended: no PyList_New(1) (F-295) */\n"
          "            if (notes != NULL && PyList_Append(notes, own) < 0) {\n"
          "                Py_CLEAR(notes);   /* none built: it is missing (D6) */\n            }\n",
     "            PyObject* notes = own != NULL ? Py_BuildValue(\"[O]\", own) : NULL;   /* MUTANT: PyList_New(1) */\n"),
    kills=_FO2L,
    why="on 3.14t, when the TimelogError for another write's busy error cannot be built, the list of the call's note "
        "is PyList_New(1): when its item array cannot be allocated either, the process crashes and every open log is "
        f"lost ({_FO2L})")
mut("F-295-guard", "ci", "killed",   # land-fold: row F-295's plant, a list sized on every build, against the static gate
    ("bindings/cpython/src/py_iter.c", "    PyObject* list = tl_py_list_new(cap, &cap);\n",
     "    PyObject* list = PyList_New(cap);   /* MUTANT: preallocated on every build */\n"),
    kills="test_f145_live_tree_is_clean",
    why="a list built with its items in the binding, PyList_New(n > 0) or a format with \"[\", passes the Layer A gate: "
        "on a free-threaded build one allocation failure there crashes the process (test_f145_live_tree_is_clean)")
_PC = "test_f287_a_timelog_error_built_here_takes_the_notes_though_it_reads_as_shared"
mut("F-287-ours", "py", "killed",   # VF-DUR-P-2: verify-dur-p's plant PC
    (PYT, "    if (err != NULL && !ours && !tl_py_unshared(err)) {\n",
     "    if (err != NULL && !tl_py_unshared(err)) {   /* MUTANT: PC, no ours */\n"),
    kills=_PC,
    why="a TimelogError built to take the notes that reads as shared, as near the stack's end on 3.14t and always on "
        "3.13t, comes in the input's error's place with no note and no cause, so the note of the rows stored and the "
        f"error that stopped the call are both lost ({_PC})")

# ---- contract round 2, unit S0 (F-299 to F-310, F-314): the outside review's small fixes ----------------------------
_F314 = "test_f314_the_constructor_survives_one_allocation_failure_after_a_collection"
_F314_WHY = ("CPython 3.12 to 3.15 with a GIL crashes when the result tuple of a dict's items iterator cannot be "
             "allocated, so one failed allocation in Timelog() kills the process and every open log")
mut("F-314", "py", "killed",
    (PYF, "    out = {k: options[k] for k in options if k not in _FLAT}\n",
     "    out = {k: v for k, v in options.items() if k not in _FLAT}   # MUTANT: the items view\n"),
    kills=_F314, why=f"the fold of a deprecated keyword loops over the options' items view: {_F314_WHY} ({_F314})")
mut("F-314-open", "py", "killed",
    (PYF, "        for name in options:   # noqa: PLC0206 - by key: the items view is what F-314 forbids\n"
          "            value = options[name]\n",
     "        for name, value in options.items():   # MUTANT: the items view\n"),
    kills=_F314, why=f"the open saves its options by a loop over their items view: {_F314_WHY} ({_F314})")
mut("F-314-guard", "ci", "killed",
    (PYF, "    out = {k: options[k] for k in options if k not in _FLAT}\n",
     "    out = {k: v for k, v in options.items() if k not in _FLAT}   # MUTANT: the items view\n"),
    kills="test_f145_live_tree_is_clean",
    why="a loop over a dict's items view in the package passes the Layer A gate: on a GIL build one failed allocation "
        "there crashes the process (test_f145_live_tree_is_clean)")
mut("F-314-rule", "ci", "killed",
    (LA, '        if rel.startswith(PACKAGE_DIR) and rel.endswith(".py"):\n',
     '        if rel.startswith(PACKAGE_DIR) and rel.endswith(".pyi"):   # MUTANT: the stubs only\n'),
    kills="test_f314_the_gate_reads_the_package_s_python_files",
    why="the Layer A gate reads no .py file of the package, so a loop over a dict's items view there passes "
        "(test_f314_the_gate_reads_the_package_s_python_files)")
_F300 = "test_f300_a_reopen_that_raises_leaves_the_log_closed_with_its_options"
mut("F-300", "py", "killed",
    (PYF, "        self._options = saved\n",
     "        self._options = {**saved, **{k: dict(folded[k]) for k in folded if isinstance(folded[k], dict)}}   "
     "# MUTANT: the copy after the open\n"),
    kills=_F300,
    why="the group dicts are copied after the native open: a copy that raises leaves the log open on the new engine "
        f"with the options of the old one, and the next reopen() refuses ({_F300})")
mut("F-300-early", "py", "killed",
    (PYF, "        super().__init__(**native)\n",
     "        self._options = saved   # MUTANT: saved before the open\n        super().__init__(**native)\n"),
    kills=_F300,
    why="the options are saved before the native open: a reopen() the open refuses leaves the refused options saved, "
        f"and a reopen() with no argument then fails as that call did ({_F300})")
_F300_STORES = ("        self._mostly_ordered_default = mostly_ordered_default\n        self._extend_skipped = 0\n"
                "        _CTimelog._set_min_ts_floor(self, min_ts_val)\n        self._options = saved\n")
mut("F-300-signal", "py", "killed",
    (PYF, _F300_STORES,
     "        try:   # MUTANT: an exception in the stores closes the log\n"
     + "".join("    " + line + "\n" for line in _F300_STORES.splitlines())
     + "        except BaseException:\n            _CTimelog.close(self)\n            raise\n"),
    kills="test_f300_an_exception_after_the_open_closes_no_log",
    why="an exception in the stores after the native open, such as a signal handler's, closes the log: the log that "
        "another call's close() and reopen() put there meanwhile, and that call's row is gone "
        "(test_f300_an_exception_after_the_open_closes_no_log)")
mut("F-300-other", "py", "killed",
    (PYF, "        super().__init__(**native)\n" + _F300_STORES,
     "        was_closed = self.closed\n        try:   # MUTANT: round 2's guard\n"
     + "".join("    " + line + "\n" for line in ("        super().__init__(**native)\n" + _F300_STORES).splitlines())
     + "        except BaseException:\n            if was_closed and not self.closed:\n"
     "                _CTimelog.close(self)\n            raise\n"),
    kills="test_f300_a_reopen_that_raises_leaves_another_call_s_log_open",
    why="a reopen() whose native open raised closes a log that reads open: another thread's reopen() opened it, that "
        "call and its append returned, and the row is gone "
        "(test_f300_a_reopen_that_raises_leaves_another_call_s_log_open)")
_F300_OPEN = "        super().__init__(**native)\n" + _F300_STORES
mut("F-300-floor-first", "py", "killed",
    (PYF, _F300_OPEN,
     "        _CTimelog._set_min_ts_floor(self, min_ts_val)   # MUTANT: the floor before the open\n"
     "        super().__init__(**native)\n        self._mostly_ordered_default = mostly_ordered_default\n"
     "        self._extend_skipped = 0\n        self._options = saved\n"),
    why="the floor is set before the native open: a reopen() that the open refuses leaves its floor on the closed log, "
        "and the log that a reopen() from min_ts's __index__ opened gets the outer call's floor, which refuses rows "
        "its options allow (test_f300_a_refused_min_ts_leaves_the_log_closed_with_its_floor, "
        "test_f300_a_reopen_that_min_ts_runs_keeps_the_log_it_opened)")
mut("F-300-stores-first", "py", "killed",
    (PYF, _F300_OPEN,
     "        self._mostly_ordered_default = mostly_ordered_default   # MUTANT: the stores before the open\n"
     "        self._extend_skipped = 0\n        super().__init__(**native)\n"
     "        _CTimelog._set_min_ts_floor(self, min_ts_val)\n        self._options = saved\n"),
    why="the stores run before the native open: a reopen() that the open refuses resets the closed log's skip counter "
        "(test_f300_a_refused_min_ts_leaves_the_log_closed_with_its_floor)")
mut("F-300-default-first", "py", "killed",
    (PYF, _F300_OPEN,
     "        self._mostly_ordered_default = mostly_ordered_default   # MUTANT: the default before the open\n"
     "        super().__init__(**native)\n        self._extend_skipped = 0\n"
     "        _CTimelog._set_min_ts_floor(self, min_ts_val)\n        self._options = saved\n"),
    why="the default is set before the native open: the log that a reopen() from min_ts's __index__ opened gets the "
        "outer call's mostly_ordered_default, which its stats() reports "
        "(test_f300_a_reopen_that_min_ts_runs_keeps_the_log_it_opened)")
_F302 ="test_f302_reopen_reads_no_option_it_was_not_passed"
_F302_WHY = "and the log reopens with another value, or fails on an option the call never named"
mut("F-302", "py", "killed",
    (PYF, "                native[name] = value if name in _TEXT else _read_once(saved, name)\n",
     "                native[name] = value   # MUTANT: as passed\n"),
    kills=_F302, why=f"an option with __index__ or __float__ is saved as passed: a reopen() that does not pass it asks "
                     f"it again, {_F302_WHY} ({_F302})")
mut("F-302-group", "py", "killed",
    (PYF, "                native[name] = {key: _read_once(value, key) for key in value}\n",
     "                native[name] = value   # MUTANT: as passed\n"),
    kills=_F302, why=f"a value of adaptive or compaction with __index__ or __float__ is saved as passed: a reopen() "
                     f"that does not pass the dict asks it again, {_F302_WHY} ({_F302})")
mut("F-302-exact", "py", "killed",
    (PYF, "    if (value is None or kind in (int, float, str, bool) or isinstance(value, dict)\n",
     "    if (value is None or isinstance(value, (int, float, str, dict))   # MUTANT: subclasses too\n"),
    kills=_F302, why="an int, float or str subclass with a conversion of its own is saved as passed: an integer "
                     f"option takes a float's or a str's __index__, a float option an int's __float__, and a reopen() "
                     f"asks it again ({_F302})")
mut("F-302-text", "py", "killed",
    (PYF, "                native[name] = value if name in _TEXT else _read_once(saved, name)\n",
     "                native[name] = _read_once(saved, name)   # MUTANT: the str options too\n"),
    kills=_F302, why="a str option goes through a _ReadOnce: the open's TypeError for a value that is no str names "
                     f"that private class, not the caller's ({_F302})")
mut("F-302-parse", "py", "killed",
    (PYF, "            or not (hasattr(kind, \"__index__\") or hasattr(kind, \"__float__\"))):\n",
     "            ):   # MUTANT: any other type is wrapped\n"),
    kills=_F302, why="a value with no __index__ and no __float__ goes through a _ReadOnce, whose float() parses bytes: "
                     f"delete_debt_threshold=b\"0.5\" is accepted, which the open refuses ({_F302})")
mut("F-302-float", "py", "killed",
    (PYF, "        self._saved[self._key] = x = (float.__float__ if issubclass(type(self._value), float) else float)"
          "(self._value)\n",
     "        self._saved[self._key] = x = float(self._value)   # MUTANT: a float subclass by its own __float__\n"),
    kills="test_f302_a_float_subclass_is_read_by_its_value",
    why="the facade reads a float subclass by its own __float__, which the native open never calls: "
        "delete_debt_threshold 5.0 or NaN whose __float__ says 0.5 opens, and 0.5 whose __float__ says 5.0 is refused "
        "(test_f302_a_float_subclass_is_read_by_its_value)")
mut("F-302-float-class", "py", "killed",
    (PYF, "        self._saved[self._key] = x = (float.__float__ if issubclass(type(self._value), float) else float)"
          "(self._value)\n",
     "        self._saved[self._key] = x = (float.__float__ if isinstance(self._value, float) else float)(self._value)"
     "   # MUTANT: a __class__ that says float\n"),
    kills="test_f302_a_float_subclass_is_read_by_its_value",
    why="the facade believes a __class__ that says float and reads such an object with float.__float__, which refuses "
        "it: Timelog() raises TypeError where the native open reads it by its __float__ "
        "(test_f302_a_float_subclass_is_read_by_its_value)")
_F302_SAVES = "test_f302_a_float_option_saves_the_float_the_open_read"
mut("F-302-float-int", "py", "killed",
    (PYF, "        self._saved[self._key] = x = (float.__float__ if issubclass(type(self._value), float) else float)"
          "(self._value)\n",
     "        self._saved[self._key] = x = (float.__float__ if issubclass(type(self._value), (float, int)) else float)"
     "(self._value)   # MUTANT: an int subclass by float.__float__\n"),
    kills=_F302_SAVES,
    why="the facade reads an int subclass with float.__float__, which refuses it: Timelog(delete_debt_threshold=) "
        f"with an IntEnum member raises TypeError, where BASE opens ({_F302_SAVES})")
mut("F-302-float-same", "py", "killed",
    (PYF, "        self._saved[self._key] = x = (float.__float__ if issubclass(type(self._value), float) else float)"
          "(self._value)\n",
     "        self._saved[self._key] = x = self._value if issubclass(type(self._value), float) else float(self._value)"
     "   # MUTANT: the subclass itself\n"),
    kills=_F302_SAVES,
    why="the facade gives the native open the float subclass itself: CPython warns that __float__ returned a "
        f"non-float at each open, numpy's float64 included, and the log saves the subclass ({_F302_SAVES})")
_F303 = "test_f303_to_numpy_raises_the_payload_s_error_when_its_class_takes_no_note"
_F303_EXC = "                    except Exception:  # noqa: BLE001, S110 - the note is extra, the error is what the caller needs\n"
mut("F-303", "py", "killed",
    (PYF, _F303_EXC, "                    except ZeroDivisionError:   # MUTANT: the note's own failure comes out\n"),
    kills=_F303, why="to_numpy() raises what the error class's own add_note() raised in place of the payload's "
                     f"conversion error ({_F303})")
mut("F-303-once", "py", "killed",
    (PYF, "                        if note not in getattr(exc, \"__notes__\", ()):\n",
     "                        if True:   # MUTANT: a note per export\n"),
    kills="test_f303_to_numpy_notes_one_error_object_once_per_row",
    why="one error object that a payload raises at every export gains the same row note at every export "
        "(test_f303_to_numpy_notes_one_error_object_once_per_row)")
mut("F-303-ctrl-c", "py", "killed",
    (PYF, _F303_EXC, "                    except BaseException:   # MUTANT: a Ctrl-C in add_note() is dropped\n"),
    kills="test_f303_a_ctrl_c_in_add_note_passes",
    why="a Ctrl-C taken while to_numpy() adds its note is dropped with the note, and the payload's error comes out in "
        "its place (test_f303_a_ctrl_c_in_add_note_passes)")
_F304 = "test_f304_a_numpy_that_lacks_a_module_of_its_own_is_not_called_missing"
mut("F-304", "py", "killed",
    (PYF, "            if exc.name != \"numpy\":   # numpy is installed and a module of its own is missing: no advice fits (F-304)\n",
     "            if False:   # MUTANT: every missing module reads as numpy missing\n"),
    kills=_F304, why="a numpy that is installed and fails on a missing module of its own is reported as numpy missing, "
                     f"with the advice to install it ({_F304})")
mut("F-304-never", "py", "killed",
    (PYF, "            if exc.name != \"numpy\":   # numpy is installed and a module of its own is missing: no advice fits (F-304)\n",
     "            if True:   # MUTANT: no advice at all\n"),
    kills="test_f230_to_numpy_without_numpy_names_the_extra",
    why="to_numpy() without numpy no longer names the timelog-lib[numpy] extra "
        "(test_f230_to_numpy_without_numpy_names_the_extra)")
_F301 = "test_f301_a_group_key_is_known_by_its_whole_text"
mut("F-301", "py", "killed",
    (PYT, "        while (i < nkeys && PyUnicode_CompareWithASCIIString(key, known_keys[i]) != 0) {\n",
     "        const char* ks = PyUnicode_AsUTF8(key);   /* MUTANT: up to the first NUL */\n"
     "        if (ks == NULL) {\n            rc = -1;\n            break;\n        }\n"
     "        while (i < nkeys && strcmp(ks, known_keys[i]) != 0) {\n"),
    kills=_F301, why="a key of adaptive= or compaction= is compared up to its first NUL: a known name, a NUL and more "
                     f"text is accepted as that name, where the key nope raises ValueError ({_F301})")
mut("F-301-read", "py", "killed",
    (PYT, "    return rc == 0 ? out : NULL;\n",
     "    return rc == 0 ? dict : NULL;   /* MUTANT: read by a lookup in the caller's dict */\n"),
    kills=_F301, why="the open checks a key by its text and reads its value by a dict lookup: a str subclass key whose "
                     f"hash and equality are not str's passes the check and its value is never read ({_F301})")
mut("F-301-twice", "py", "killed",
    (PYT, "        if (i == nkeys || twice) {\n",
     "        if (i == nkeys) {   /* MUTANT: the second of two keys with one text replaces the first */\n"),
    kills=_F301, why="two keys of one group dict with the same text are accepted, and the value of one is dropped with "
                     f"no error ({_F301})")
mut("F-301-untrack", "py", "killed",
    (PYT, "        rc = PyDict_SetItemString(kwds, slot, out);\n        PyObject_GC_UnTrack(kwds);\n",
     "        rc = PyDict_SetItemString(kwds, slot, out);   /* MUTANT: kwds is tracked again */\n"),
    kills="test_f250_a_call_holds_its_keyword_arguments",
    why="the call's private copy of its keywords is tracked again once it holds the group dict as read (3.12 and "
        "3.13 track a dict on such an insert): a converter reaches it through gc.get_objects(), clears it, and frees "
        "a str option the open still reads (test_f250_a_call_holds_its_keyword_arguments)")
_F299 = "test_f299_reopen_releases_the_kept_payloads_before_it_opens"
mut("F-299", "py", "killed",
    (PYT, "    tl_py_handle_ctx_decref(prev);   /* NULL-safe */\n", "    /* MUTANT: released after the publication */\n"),
    (PYT, "    atomic_store_explicit(&self->closed, 0, memory_order_release);\n    TL_PY_UNLOCK(self);\n    return 0;\n",
     "    atomic_store_explicit(&self->closed, 0, memory_order_release);\n    TL_PY_UNLOCK(self);\n"
     "    tl_py_handle_ctx_decref(prev);   /* MUTANT: the kept payloads go after the publication */\n    return 0;\n"),
    kills=_F299, why="reopen() releases the payloads a closed log kept after it published the new engine: a kept "
                     "payload's __del__ that calls close() closes the new engine inside reopen(), which returns "
                     f"normally with the log closed, and one that appends writes into the new log ({_F299})")
# ---- fin-ext, item 1 (F-298, RT-1 with M1's build): an extend() whose log is closed and reopened, or closed, after
# its first commit raises the lifecycle rule's error; the floor its rows were checked against is compared
_F298 = "test_f298_extend_raises_when_its_log_is_closed_after_its_first_commit"
_F298F = "test_f298_a_reopen_with_another_floor_before_the_first_commit_stores_nothing"
mut("F-298", "py", "killed",
    (PYT, "    return now != *opens;\n", "    return 0;   /* MUTANT: a later commit goes to whatever log is open */\n"),
    kills=rf"{_F298}(\[(between|tail)-reopen|$)", why="an extend() whose input or another thread closes and reopens the "
    f"log between two chunks returns normally with the rows after it in the reopened log and the ones before gone ({_F298})")
_F298P = "test_f298_a_write_that_finds_a_reopen_s_new_engine_finds_its_floor"   # fin-ext's verifier
mut("F-298-floor-publish", "py", "killed",
    (PYF, "        native[\"_min_ts_floor\"] = min_ts_val   # published with the engine: no write finds it without its "
          "floor (F-298)\n", "        pass   # MUTANT: the floor is set after the open, as before\n"),
    kills=_F298P, why="the floor is set after the native open published the engine: a write that lands between the two "
    f"is checked against the old floor and stores 100 rows below the new one ({_F298P})")
mut("F-298-count", "py", "killed",
    (PYT, "    atomic_fetch_add_explicit(&self->opens, 1, memory_order_release);   /* F-298 */\n",
     "    /* MUTANT: an open is not counted */\n"),
    kills=rf"{_F298}(\[(between|tail)-reopen|$)", why=f"a reopen is not counted, so no commit sees it ({_F298})")
mut("F-298-error", "py", "killed",
    (PYT, "    if (reopened) {   /* F-298: its own error, in place of the rolled-back chunk's */\n",
     "    if (0) {   /* MUTANT: the rolled-back chunk's error */\n"),
    kills=rf"{_F298}(\[(between|tail)-reopen|$)", why="a commit that finds the log reopened raises \"Timelog is closed\" "
    f"with the note of the rows stored, though they went with the closed log and the log is open ({_F298})")
mut("F-298-drain", "py", "killed",
    (PYT, "    if (opens != 0 && (atomic_load_explicit(&self->closed, memory_order_acquire) ||\n",
     "    if (0 && (atomic_load_explicit(&self->closed, memory_order_acquire) ||   /* MUTANT */\n"),
    kills=rf"{_F298}(\[(end|drain)|$)", why="an extend() whose log is closed, or closed and reopened, after its last commit "
    f"by its input's end or a payload's __del__ in its last drain returns normally with none of its rows ({_F298})")
mut("F-298-input-error", "py", "killed",   # fin-ext's verifier: an error of the input after a reopen
    (PYT, "    if (opens != 0 && atomic_load_explicit(&self->opens, memory_order_acquire) != opens) {\n"
          "        committed = 0;\n    }\n", "    /* MUTANT: the note counts the rows that went with the closed log */\n"),
    why="an extend() whose log is closed and reopened after its first commit, and whose input then raises before the "
        "next commit, raises that error with the note of 1,024 committed rows while the reopened log holds none "
        "(test_f298_an_error_after_a_reopen_notes_no_row)")
mut("F-298-first-floor", "py", "killed",
    (PYT, "        return tl_py_floor_now(self) != floor0;\n", "        return 0;   /* MUTANT: the floor is not compared */\n"),
    kills=rf"{_F298F}(\[(iterator|raw_iterator|objects_iterator)\]|$)", why="an iterator that reopens the log with another "
    f"min_ts before the first commit has its rows, checked against the old floor, stored below the new one ({_F298F})")
_F298A = "test_f298_a_reopen_between_the_check_and_the_c_stream_stores_nothing"   # fin-ext's verifier
mut("F-298-floor", "py", "killed",
    (PYF, "            pairs = _chain(_floor_kept(self, floor), pairs)\n",
     "            pass   # MUTANT: the floor is not compared after the check\n"),
    kills=rf"({_F298A}|{_F298F})(\[pairs\]|$)", why="a row's __index__ that reopens the log with min_ts=100 during the "
    f"facade's check of a sized input has 100 rows stored below the new floor ({_F298F}), and so does another "
    f"thread's reopen before the C stream reads its floor ({_F298A})")
mut("F-298-floor-two", "py", "killed",
    (PYF, "                return _chain(_floor_kept(self, floor), zip(ts, objects, strict=True))\n",
     "                return zip(ts, objects, strict=True)   # MUTANT: the floor is not compared after the check\n"),
    kills=rf"({_F298A}|{_F298F})(\[(two_containers|objects_iter)\]|$)", why="the same in the two-argument form, "
    f"and a sized objects container whose __iter__ reopens when the zip is made ({_F298F})")
mut("F-298-check-floor", "py", "killed",   # fin-ext's verifier: the check compares the call's floor first
    (PYF, "        if _CTimelog._min_ts_floor(self) != floor:\n            raise TimelogError(_REOPENED)\n",
     "        pass   # MUTANT: the call's floor is not compared before the check\n"),
    kills=rf"({_F298A}|{_F298F})(\[(iterator|objects_unsized)\]|$)", why="the facade checks an input that the C stream "
    "reads as it goes against the floor the call read, not compared with the log's: a reopen with min_ts=100 before "
    f"the stream's first read stores its rows, 100 below the new floor, and extend() returns ({_F298A}, {_F298F})")
_F298L = "test_f298_a_reopen_that_lowers_the_floor_fails_the_extend_at_a_row_between_the_floors"   # fin-ext, 2nd check
mut("F-298-lowered-floor", "py", "killed",
    (PYF, "                    if ts < lo:\n                        if _CTimelog._min_ts_floor(self) != floor:   # a reopen "
     "lowered it during the check\n                            raise TimelogError(_REOPENED_AT_ROW)\n",
     "                    if ts < lo and _CTimelog._min_ts_floor(self) == floor:   # MUTANT: left to the compare after\n"),
    kills=rf"{_F298L}(\[(pairs|two_containers|iterator|after_a_commit)\]|$)", why="a row below the call's floor once a "
    "reopen lowered the floor goes on to the floor compare after the check: a second reopen that puts the floor back "
    f"before it has the row stored below the floor, and extend() returns ({_F298L})")
# ---- fin-ext, item 2 (F-007, finding M9): the facade compares the rows its check read with the input's len()
_F007L = "test_f007_a_sized_input_whose_len_differs_from_its_rows_stores_nothing"
mut("F-007-len", "py", "killed",
    (PYF, "            if len(pairs) + done[0] != n:\n", "            if False:   # MUTANT: len() is not compared\n"),
    kills=rf"{_F007L}(\[pairs|$)", why="a sized input whose len() says 2 and that yields 1 row returns normally with 1 "
    f"row stored ({_F007L})")
mut("F-007-len-two", "py", "killed",
    (PYF, "                if len(ts) != n:\n", "                if False:   # MUTANT: len() is not compared\n"),
    kills=rf"{_F007L}(\[two_containers-|$)", why="two containers that both say 2 and yield 1 return normally with 1 row "
    f"stored ({_F007L})")
mut("F-007-len-once", "py", "killed",   # fin-ext's verifier: len() is read once, before the check
    (PYF, "            if len(pairs) + done[0] != n:\n",
     "            n = len(rows)   # MUTANT: len() read again, after the floor compare\n"
     "            if len(pairs) + done[0] != n:\n"),
    kills=rf"{_F007L}(\[pairs|$)", why="the facade reads the input's len() again after the floor compare: a __len__ "
    f"that reopens the log with another min_ts there puts rows below the new floor, and extend() returns ({_F007L})")
mut("F-007-len-skips", "py", "killed",
    (PYF, "            done.append(skipped)\n", "            done.append(0)   # MUTANT: a skipped row is not counted\n"),
    kills=rf"{_F007L}(\[pairs_one_skipped|$)", why="under insert_on_error=True a skipped row is not counted as read: "
    f"a true len() raises ValueError, and a false one names the wrong count ({_F007L})")
mut("F-007-len-none", "py", "killed",   # fin-ext's verifier: __len__ = None says "no len()"
    (PYF, '        sized = getattr(rows, "__len__", None) is not None and (objects is None or\n',
     '        sized = hasattr(rows, "__len__") and (objects is None or   # MUTANT: __len__ = None counts as sized\n'),
    why="an iterable whose class sets __len__ = None raises TypeError from len() in the facade's check and stores "
        "nothing (test_f007_an_input_whose_class_sets_len_to_none_is_streamed)")
# ---- fin-ext, item 3 (F-320, codex-verify-c's claim on mostly_ordered): extend() reads it before the check
_F320 = "test_f320_mostly_ordered_is_read_before_the_input_is_checked"
mut("F-320", "py", "killed",
    (PYF, "            mostly_ordered = bool(mostly_ordered)   # its __bool__ runs before the check, not after it "
          "(F-320)\n", ""),
    kills=_F320, why="mostly_ordered's __bool__ runs in the C parse after the check: it cuts the checked rows, "
    f"or reopens the log with min_ts=100 and 100 rows are stored below it ({_F320})")
# ---- fin-ext, item 4 (RC-EXTEND-SKIPPED, F-101): extend_skipped of a log never opened reads 0
mut("F-101-skipped", "py", "killed",
    (PYF, "        return getattr(self, \"_extend_skipped\", 0)   # 0 on a log never opened, as busy_events "
          "(F-101)\n", "        return self._extend_skipped   # MUTANT: AttributeError on a log never opened\n"),
    why="extend_skipped of a Timelog.__new__ object raises AttributeError naming the private slot "
        "_extend_skipped (test_f101_extend_skipped_of_a_log_never_opened_reads_0)")
mut("F-308", "py", "killed",
    ("bindings/cpython/src/py_iter.c", "    if (unbounded) {   /* [t1, +inf); range(t1, TL_TS_MAX)",
     "    if (unbounded || t2 == TL_TS_MAX) {   /* MUTANT: the end tells the form; range(t1, TL_TS_MAX)"),
    kills="test_f308_an_iterator_bounded_at_ts_max_prints_its_end",
    why="repr() of an iterator prints the open form `[t1..)` whenever its range ends at TL_TS_MAX: range(0, TL_TS_MAX) "
        "and until(TL_TS_MAX), both bounded, read as since(0) and all() "
        "(test_f308_an_iterator_bounded_at_ts_max_prints_its_end)")
_F307 = "test_f307_a_reader_closes_when_an_allocation_fails_after_its_cursor_moved"
mut("F-307", "py", "killed",
    ("bindings/cpython/src/py_iter.c", "    Py_DECREF(list);\n    pytimelogiter_cleanup(self);\n    return NULL;\n",
     "    Py_DECREF(list);   /* MUTANT: the iterator stays open and advanced */\n    return NULL;\n"),
    kills=_F307, why="next_batch() drops the rows it fetched when the append of one fails and raises MemoryError with "
                     "the iterator open and advanced: a caller who catches the error and reads on gets the rows after "
                     f"a gap of 4,097 rows or more ({_F307})")
mut("F-307-span", "py", "killed",
    ("bindings/cpython/src/py_span_iter.c", "        tl_pagespan_view_release(&view);\n        pagespaniter_cleanup(self);\n",
     "        tl_pagespan_view_release(&view);   /* MUTANT: the iterator stays open and advanced */\n"),
    kills=_F307, why="a PageSpanIter whose span object cannot be allocated raises MemoryError open and advanced: a "
                     f"caller who reads on gets the spans after the one it lost, a page of rows passed over ({_F307})")
_F306 = "test_f306_with_span_raises_what_close_raises_while_a_view_is_alive"
mut("F-306", "py", "killed",
    ("bindings/cpython/src/py_span.c", "        if (!body_raised) {\n            return NULL;     /* close()'s BufferError */\n",
     "        if (0 && !body_raised) {   /* MUTANT: the refusal is dropped whatever the block did */\n            return NULL;\n"),
    kills=_F306, why="a `with span:` block that leaves a memoryview of span.timestamps alive ends normally with the "
                     f"span open and pinned, where span.close() raises BufferError ({_F306})")
mut("F-306-body", "py", "killed",
    ("bindings/cpython/src/py_span.c", "    int body_raised = PyTuple_GET_SIZE(args) > 0 && PyTuple_GET_ITEM(args, 0) != Py_None;",
     "    int body_raised = 0 && PyTuple_GET_SIZE(args) > 0;   /* MUTANT: the block's error is not looked at */"),
    kills=_F306, why="a `with span:` block that raises with a memoryview of span.timestamps alive ends in close()'s "
                     f"BufferError in place of the block's own error ({_F306})")
# F-309 is a 3.12-only defect and no suite builds on 3.12, so the row plants 3.12's probe in the 3.13+ branch that the
# py suite compiles: a subinterpreter switches PyGILState_Check() off there too.
mut("F-309", "py", "killed",
    (PYH, "    PyThreadState* ts = PyThreadState_GetUnchecked();\n",
     "    PyThreadState* ts = PyGILState_Check() ? PyThreadState_Get() : NULL;   /* MUTANT: 3.12's probe */\n"),
    kills="f309_detached_last_decref_after_a_subinterpreter_was_created",
    why="the handle code takes PyGILState_Check() for an attached thread state: once a subinterpreter was created it "
        "answers 1 from every thread, and the last decref with no thread state, which is guarded to leak, dies in "
        "CPython's fatal error (f309_detached_last_decref_after_a_subinterpreter_was_created)")
mut("F-310", "py", "killed",
    (PYH, "    TL_PY_PRESERVE_EXC_BEGIN;\n    while (rel_head != NULL) {\n",
     "    PyObject* tl_py_saved_exc = NULL;   /* MUTANT: the pending exception stays set under the releases */\n"
     "    while (rel_head != NULL) {\n"),
    (PYH, "        count++;\n    }\n    TL_PY_PRESERVE_EXC_END;\n", "        count++;\n    }\n    (void)tl_py_saved_exc;\n"),
    kills="test_f310_a_drain_keeps_the_exception_its_caller_is_raising",
    why="a drain releases the removed payloads with the caller's exception still set: a log released by a failed call "
        "is torn down under that call's error, and a payload whose deallocator clears the error indicator turns it "
        "into SystemError (test_f310_a_drain_keeps_the_exception_its_caller_is_raising)")
mut("F-310-ref", "py", "killed",
    (PYH, "        count++;\n    }\n    TL_PY_PRESERVE_EXC_END;\n",
     "        count++;\n    }\n    PyErr_SetRaisedException(Py_XNewRef(tl_py_saved_exc));   /* MUTANT: one reference too many */\n"),
    kills="test_f310_a_drain_keeps_the_exception_its_caller_is_raising",
    why="a drain gives the caller's exception back with a reference of its own kept: every failing call whose "
        "temporary log drains leaks its error, the traceback and the frames it holds "
        "(test_f310_a_drain_keeps_the_exception_its_caller_is_raising)")
mut("F-300-min-ts-late", "py", "killed",
    (PYF, "        min_ts_val = None if min_ts is None else _coerce_ts(min_ts)\n",
     "        min_ts_val = min_ts   # MUTANT: converted after the open\n"),
    (PYF, "_CTimelog._set_min_ts_floor(self, min_ts_val)\n",
     "min_ts_val = saved[\"min_ts\"] = None if min_ts is None else _coerce_ts(min_ts); "
     "_CTimelog._set_min_ts_floor(self, min_ts_val)\n"),
    kills="test_f300_a_reopen_that_min_ts_runs_keeps_the_log_it_opened",
    why="min_ts is converted after the native open: a reopen() that its __index__ calls finds the log open and "
        "raises, and the outer call raises TimelogError, where the docs say the inner call opens the log and the "
        "outer one raises TypeError (test_f300_a_reopen_that_min_ts_runs_keeps_the_log_it_opened)")


# ---- F-261: the durability harness, demo/ci/durability.py (suites durability and durability-ft) ----------------------
# review.md 7.3: the planted losses whose "Must die in" names Y, and the rows it reuses for Y, the practical plan's 58,
# each with the edits of its own row (a core test filter left out). durability runs the harness's programs with faults
# and interrupts on a hook build of 3.13, durability-ft its threads on 3.14t; a row dies when a program fails the check
# it names, or when the run ends with the reach counter it names below its floor (both suites pass --floors):
# _DUR_KILLS. Rows whose kill needs the background worker's timing run three times.
_DUR_REUSED = ("iter-drops-every-second delete-wipes-all F-136-raising-row-rolled-back F-091 F-136-extend-busy-rolled-back "
               "F-017-note-miscounts F-087-sweep-batch-enomem-busy F-046-oracle M05x M05e F-043-seal-oracle "
               "F-043-grow-oracle F-087-sweep-held-kept F-087-stop-loses-sealed F-087-stop-drops-next M09a M09b M17 M18 "
               "F-102-slice-oracle F-087-ts-min-delete S8 M08b F-103-stay S7b F-045-seek "
               "F-045-records-oracle F-045-tombs-oracle F-087-ts-min-compact F-103-tomb-first F-103-iter-oracle M10d "
               "enomem-wipes-data M01 M02 M03 M07 M08a M08c F-087-ts-min-until "
               "F-087-ts-min-range F-087-ts-min-batch M06 M06b M06c S1 S2 F-089-oracle F-089-count-oracle "
               "F-102-active-oracle F-228-oracle F-006 F-170-carry F-245-drain-guard F-092").split()
# Left out, killed by their core tests: no Python build reaches these plants (u-dur-py's final power run, all three
# 0/1). F-048-merge: every delete takes a fresh op_seq, so both splices give one set. F-044-presence: a log has one
# compactor. F-087-compaction-drops-on-failure: its TL_EBUSY comes only from a TL_TEST_HOOKS failpoint.
_DUR_TIMED = {"S8", "F-087-stop-loses-sealed", "F-087-stop-drops-next", "M09a", "M09b"}   # the worker's timing decides
for _n in _DUR_REUSED:
    _r = next(r for r in ROWS if r["name"] == _n)
    mut(_n, "durability-ft" if _n == "F-092" else "durability", "killed",
        *[e for e in _r["edits"] if not e[0].startswith("core/tests/")], why=_r["why"], threaded=_n in _DUR_TIMED)
FL, PYI, PYS = "core/src/delta/tl_flush.c", "bindings/cpython/src/py_iter.c", "bindings/cpython/src/py_span_objects.c"
_SWAP = "    tl_manifest_t* old = tl->manifest;\n    tl->manifest = new_manifest;\n\n"
_POP = ("    tl__drop_memview_cache(tl);   /* it pins the popped memrun (F-161) */\n    TL_LOCK_MEMTABLE(tl);\n"
        "    tl_memtable_pop_oldest(&tl->memtable, &tl->memtable_cond);\n    TL_UNLOCK_MEMTABLE(tl);\n"
        "    TL_UNLOCK_WRITER(tl);\n\n    tl_manifest_release(base);\n")
for _name, _suite, _why, *_edits in [
    ("PL-01", "durability", "the flush keeps one record fewer",
     (FL, "    size_t kept = i;\n", "    size_t kept = i - (i > 1);   /* MUTANT */\n")),
    ("PL-03", "durability", "the seal drops a record on any covering delete, also one written after it",
     (MT, "        tl_seq_t tomb_seq = tl_intervals_cursor_max_seq(&cur, records[i].ts);\n        if (tomb_seq > seqs[i]) {\n",
      "        tl_seq_t tomb_seq = tl_intervals_cursor_max_seq(&cur, records[i].ts);\n        if (tomb_seq > 0) {   /* MUTANT */\n"),
     (MT, "            tl_seq_t tomb_seq = tl_intervals_cursor_max_seq(&cur, src[i].ts);\n            if (tomb_seq > seqs[i]) {\n",
      "            tl_seq_t tomb_seq = tl_intervals_cursor_max_seq(&cur, src[i].ts);\n            if (tomb_seq > 0) {   /* MUTANT */\n")),
    ("PL-04", "durability", "the seal's drop branch falls through: a deleted record is kept and its payload dropped",
     (MT, "                if (st != TL_OK) {\n                    goto cleanup;\n                }\n                continue;\n            }\n"
          "            TL_ASSERT(dst != NULL);\n",
      "                if (st != TL_OK) {\n                    goto cleanup;\n                }\n                /* MUTANT: no continue */\n"
      "            }\n            TL_ASSERT(dst != NULL);\n")),
    ("PL-10", "durability", "the merge starts one page past the pages an L1 input keeps",
     (CMP, "        tl_segment_iter_init_pages(&iters[iter_idx], ctx->input_l1[i], keep[i]);\n",
      "        tl_segment_iter_init_pages(&iters[iter_idx], ctx->input_l1[i], keep[i] + 1);   /* MUTANT */\n")),
    ("PL-11", "durability", "the publish leaves out the last output window",
     (CMP, "    for (size_t i = 0; i < ctx->output_l1_len; i++) {\n        st = tl_manifest_builder_add_l1(&builder, ctx->output_l1[i]);\n",
      "    for (size_t i = 0; i + 1 < ctx->output_l1_len; i++) {   /* MUTANT */\n        st = tl_manifest_builder_add_l1(&builder, ctx->output_l1[i]);\n")),
    # review.md's edit of the second test alone is dead code: the loop stops only at an interval whose end lies above ts
    ("PL-13", "durability", "the delete cursor counts an interval's end as covered",
     (IV, "        if (ts < iv->end) {\n            break;\n        }\n\n        cur->pos++;\n    }\n\n    if (cur->pos >= cur->len) {\n"
          "        return 0;\n    }\n\n    const tl_interval_t* iv = &cur->data[cur->pos];\n"
          "    if (ts >= iv->start && (iv->end_unbounded || ts < iv->end)) {\n",
      "        if (ts <= iv->end) {   /* MUTANT */\n            break;\n        }\n\n        cur->pos++;\n    }\n\n"
      "    if (cur->pos >= cur->len) {\n        return 0;\n    }\n\n    const tl_interval_t* iv = &cur->data[cur->pos];\n"
      "    if (ts >= iv->start && (iv->end_unbounded || ts <= iv->end)) {   /* MUTANT */\n")),
    ("PL-14", "durability", "touching delete fragments join whatever their max_seq",
     (IV, "        if (prev->max_seq == max_seq && prev->end == start) {\n", "        if (prev->end == start) {   /* MUTANT */\n")),
    ("PL-15", "durability", "the compaction drops a record on any covering delete, also one written after it",
     (CMP, "        if (tomb_seq > min_entry.watermark) {\n", "        if (tomb_seq > 0) {   /* MUTANT */\n")),
    ("PL-16", "durability", "a read skips past a delete over records written after it (can_skip always true)",
     ("core/src/query/tl_merge_iter.h", "    return !it->has_variable_watermark && tomb_seq > it->max_watermark;\n",
      "    (void)it; (void)tomb_seq; return true;   /* MUTANT */\n")),
    ("PL-17", "durability", "a point delete also covers ts + 1",
     (PYF, "        super().delete_range(ts, ts + 1)\n", "        super().delete_range(ts, ts + 2)   # MUTANT\n")),
    ("PL-18", "durability", "a record on a window's end stays in the window: the release validation refuses the "
                            "publish, and maintenance fails (G2)",
     (CMP, "        if (!current_end_unbounded && min_entry.ts >= current_window_end) {\n",
      "        if (!current_end_unbounded && min_entry.ts > current_window_end) {   /* MUTANT */\n")),
    ("PL-20", "durability", "the compaction's drop branch falls through: a deleted record is kept and its payload dropped",
     (CMP, "                st = tl__push_dropped_record(ctx, min_entry.ts, min_entry.handle);\n                if (st != TL_OK) {\n"
           "                    goto cleanup;\n                }\n            }\n            continue;\n",
      "                st = tl__push_dropped_record(ctx, min_entry.ts, min_entry.handle);\n                if (st != TL_OK) {\n"
      "                    goto cleanup;\n                }\n            }\n            /* MUTANT: no continue */\n")),
    ("PL-21", "durability", "the drain gate never holds a node back from an open reader",
     (PYH, "                if (p != NULL && p->stamp > slots[i].ins) {\n",
      "                if (0 && p != NULL && p->stamp > slots[i].ins) {   /* MUTANT */\n")),
    ("PL-21", "durability-ft", "the drain gate never holds a node back from an open reader",
     (PYH, "                if (p != NULL && p->stamp > slots[i].ins) {\n",
      "                if (0 && p != NULL && p->stamp > slots[i].ins) {   /* MUTANT */\n")),
    ("PL-22", "durability", "one extra release of a payload another reference holds, once per drain",
     (PYH, "        Py_DECREF(node->obj);\n        free(node);\n        count++;\n",
      "        if (count == 0 && Py_REFCNT(node->obj) > 1 && !_Py_IsImmortal(node->obj)) {   /* MUTANT */\n"
      "            Py_DECREF(node->obj);\n        }\n        Py_DECREF(node->obj);\n        free(node);\n        count++;\n")),
    ("PL-23", "durability", "the teardown releases the live table before the force drain: a retired payload is released "
                            "twice (G1)",
     (PYH, "        (void)tl_py_drain_retired(ctx, 1);\n        tl_py_live_release_all(ctx);\n",
      "        tl_py_live_release_all(ctx);   /* MUTANT: swapped */\n        (void)tl_py_drain_retired(ctx, 1);\n")),
    ("PL-24", "durability", "a re-insert keeps the payload's newest epoch: the gate releases what an older reader yields",
     (PYH, "        if (ins_epoch < e->epoch) {\n            e->epoch = ins_epoch;   /* keep the oldest (most conservative) */\n        }\n",
      "        e->epoch = ins_epoch;   /* MUTANT: the newest */\n")),
    ("PL-25", "durability", "tp_traverse visits each payload twice: gc.get_referents counts each reference twice (G1)",
     (PYH, "            for (; c > 0 && rc == 0; c--) {\n                rc = visit(obj, arg);\n            }\n",
      "            for (; c > 0 && rc == 0; c--) {\n                rc = visit(obj, arg);\n                rc = rc ? rc : visit(obj, arg);   /* MUTANT */\n            }\n")),
    ("PL-26", "durability", "bulk_append keeps only TL_OK: a busy batch is rolled back while stored",
     (PYT, "        if (st == TL_OK || st == TL_EBUSY) {\n            PyMem_Free(records);\n            if (st == TL_EBUSY) {\n",
      "        if (st == TL_OK) {   /* MUTANT */\n            PyMem_Free(records);\n            if (st == TL_EBUSY) {\n")),
    ("PL-27", "durability", "a busy append raises MemoryError: a stored row reported failed",
     (PYT, "    if (st == TL_EBUSY) {\n        /* Record IS in engine; do NOT rollback INCREF, un-register or retry. */\n",
      "    if (st == TL_EBUSY) {\n        tl_py_handle_ctx_decref(hctx);\n        return TL_PY_RAISE_STATUS(self, TL_ENOMEM);   /* MUTANT */\n"
      "        /* Record IS in engine; do NOT rollback INCREF, un-register or retry. */\n")),
    ("PL-28", "durability", "a Ctrl-C in the backpressure wait returns a failure: the stored write is rolled back",
     (PYT, "            atomic_fetch_add_explicit(&self->busy_events, 1, memory_order_relaxed);\n        }\n        return TL_EBUSY;\n",
      "            atomic_fetch_add_explicit(&self->busy_events, 1, memory_order_relaxed);\n        }\n        return TL_ENOMEM;   /* MUTANT */\n")),
    ("PL-30", "durability", "extend()'s stream counts its second chunk without inserting it",
     (PYT, "        if (n == chunk_cap) {\n            tl_status_t st;\n",
      "        if (n == chunk_cap && committed == chunk_cap) {   /* MUTANT: counted, not inserted */\n"
      "            for (size_t i = 0; i < n; i++) {\n                Py_DECREF(objs[i]);\n            }\n"
      "            committed += n;\n            n = 0;\n            continue;\n        }\n        if (n == chunk_cap) {\n            tl_status_t st;\n")),
    ("PL-31", "durability", "a sized extend() drops its last row",
     (PYF, "            pairs = _chain(_floor_kept(self, floor), pairs)\n",
      "            pairs = _chain(_floor_kept(self, floor), pairs[:-1])   # MUTANT\n")),
    ("PL-32", "durability", "to_numpy() reads one row short", (PYF, "            n = len(it)\n", "            n = max(0, len(it) - 1)   # MUTANT\n")),
    ("PL-33", "durability", "to_dict() stops one row early", (PYF, "            while len(it):\n", "            while len(it) > 1:   # MUTANT\n")),
    ("PL-34", "durability", "an iterator counts two rows consumed per row: len(it) and the exports run short",
     (PYI, "            self->consumed++;\n", "            self->consumed += 2;   /* MUTANT */\n")),
    ("PL-35", "durability", "next_batch() skips the row after each full batch",
     (PYI, "            PyList_SET_ITEM(list, i, tup);  /* steals ref */\n",
      "            PyList_SET_ITEM(list, i, tup);  /* steals ref */\n            if (i == n - 1) {   /* MUTANT */\n"
      "                int s2 = 0;\n                Py_XDECREF(pytimelogiter_step(self, NULL, &s2));\n            }\n")),
    ("PL-36", "durability", "a span's objects view yields its neighbour's payload",
     (PYS, "        obj = Py_NewRef(tl_py_handle_decode(span->h[index]));\n",
      "        obj = Py_NewRef(tl_py_handle_decode(span->h[index + (index + 1 < (Py_ssize_t)span->len)]));   /* MUTANT */\n")),
    ("PL-37", "durability", "an engine error ends iteration as StopIteration (G3: a read under faults that returns is exact)",
     (PYI, "        if (st == TL_EOF) {\n            *out_stop = 1;\n            return NULL;  /* StopIteration */\n        }\n"
           "        return TlPy_RaiseFromObject((PyObject*)self, st);\n",
      "        *out_stop = 1;   /* MUTANT: an error is the end */\n        return NULL;\n")),
    ("PL-38", "durability-ft", "the flush pops its memrun, then swaps the manifest in a second writer_mu hold",
     (TL, _SWAP, "    tl__drop_memview_cache(tl);\n    TL_LOCK_MEMTABLE(tl);\n    tl_memtable_pop_oldest(&tl->memtable, &tl->memtable_cond);\n"
                 "    TL_UNLOCK_MEMTABLE(tl);\n    TL_UNLOCK_WRITER(tl);   /* MUTANT: a second hold */\n    TL_LOCK_WRITER(tl);\n" + _SWAP),
     (TL, _POP, "    TL_UNLOCK_WRITER(tl);\n\n    tl_manifest_release(base);\n")),
    ("PL-39", "durability-ft", "the flush swaps the manifest, then pops its memrun in a second writer_mu hold",
     (TL, _SWAP, _SWAP + "    TL_UNLOCK_WRITER(tl);   /* MUTANT: a second hold */\n    TL_LOCK_WRITER(tl);\n")),
    ("PL-40", "durability", "an append keeps the cached memview and a capture ignores its epoch: reads miss new rows",
     (TL, "    tl__drop_memview_cache(tl);\n    tl_status_t insert_st = tl_memtable_insert(&tl->memtable, ts, handle, seq);\n",
      "    tl_status_t insert_st = tl_memtable_insert(&tl->memtable, ts, handle, seq);   /* MUTANT: the cache kept */\n"),
     ("core/src/query/tl_snapshot.c", "    if (tl->memview_cache != NULL && tl->memview_cache_epoch == epoch) {\n",
      "    if (tl->memview_cache != NULL) {   /* MUTANT */\n")),
]:
    mut(_name, _suite, "killed", *_edits, why=_why)
# verify-dur-a: lens a's and lens d's plants that the harness kills since its fixes, lens c's DC-P1 (p_share's last-row
# delete), and the ratchet rows of F-263 to F-270, the product bugs found after the harness was written. A row whose
# kill waits on wait_ki's kick thread or stream_ki's timer runs three times.
for _name, _why, *_edits in [
    ("dA-2", "equal(ts) is built as the range [ts, ts): the documented read yields nothing (dur-a-2)",
     (PYT, "            st = tl_iter_equal(snap, t1, &it);\n",
      "            st = tl_iter_range(snap, t1, t1, &it);   /* MUTANT: [ts, ts] read as half-open */\n")),
    ("dA-6", "append() waits for relief before its insert: a Ctrl-C in that wait stores nothing (dur-a-1)",
     (PYT, "    if (tl_py_prenote_and_lock(self, &obj, 1, &hctx) < 0) {\n        Py_DECREF(obj);\n        return NULL;\n"
           "    }\n    st = tl_append(self->tl, ts, h);\n    st = tl_py_unlock_after_write(self, st);\n",
      "    if (tl_py_prenote_and_lock(self, &obj, 1, &hctx) < 0) {\n        Py_DECREF(obj);\n        return NULL;\n    }\n"
      "    if (self->bp_wait_ms != 0) {   /* MUTANT: relief first, then the insert */\n"
      "        (void)tl_py_unlock_after_write(self, TL_EBUSY);\n"
      "        if (PyErr_Occurred() || tl_py_lock_writable(self, 1) < 0) {\n"
      "            tl_py_live_unnote_n(hctx, &obj, 1);\n            Py_DECREF(obj);\n"
      "            tl_py_handle_ctx_decref(hctx);\n            return NULL;\n        }\n    }\n"
      "    st = tl_append(self->tl, ts, h);\n    TL_PY_UNLOCK(self);   /* MUTANT: no wait after the insert */\n")),
    ("dA-7b", "bulk_append waits for relief, detached, before it takes core_lock and inserts: a Ctrl-C in that wait "
              "stores nothing (dur-a-1)",
     (PYT, "        if (tl_py_prenote_and_lock(self, items, (size_t)bn, &hctx) < 0) {\n"
           "            for (Py_ssize_t i = 0; i < bn; i++) {\n                Py_DECREF(PyTuple_GET_ITEM(seq, i));\n"
           "            }\n            PyMem_Free(records);\n            Py_DECREF(seq);\n            return NULL;\n"
           "        }\n        st = tl_append_batch(self->tl, records, (size_t)bn, flags);\n        *stored = 1;\n"
           "        st = tl_py_unlock_after_write(self, st);\n",
      "        if (self->bp_wait_ms != 0 && self->tl != NULL) {   /* MUTANT: relief first, detached */\n"
      "            tl_timelog_t* tl_ = self->tl;\n            uint32_t w_ = self->bp_wait_ms;\n"
      "            Py_BEGIN_ALLOW_THREADS\n            (void)tl_wait_backpressure(tl_, w_);\n            Py_END_ALLOW_THREADS\n"
      "            if (PyErr_CheckSignals() < 0) {   /* a Ctrl-C in the wait: nothing stored */\n"
      "                for (Py_ssize_t i = 0; i < bn; i++) {\n                    Py_DECREF(PyTuple_GET_ITEM(seq, i));\n"
      "                }\n                PyMem_Free(records);\n                Py_DECREF(seq);\n                return NULL;\n"
      "            }\n        }\n"
      "        if (tl_py_prenote_and_lock(self, items, (size_t)bn, &hctx) < 0) {\n"
      "            for (Py_ssize_t i = 0; i < bn; i++) {\n                Py_DECREF(PyTuple_GET_ITEM(seq, i));\n"
      "            }\n            PyMem_Free(records);\n            Py_DECREF(seq);\n            return NULL;\n"
      "        }\n        st = tl_append_batch(self->tl, records, (size_t)bn, flags);\n        *stored = 1;\n"
      "        TL_PY_UNLOCK(self);   /* MUTANT: no wait after the insert */\n")),
    ("dd4", "extend() adds no note when its error is a Ctrl-C: a caller resumes from row 0 and doubles every chunk "
            "(dur-d-4)",
     (PYT, "    PyObject* own = committed > 0\n",   # re-anchored at the merge on verify-dur-f's tl_py_not_own
      "    PyObject* own = committed > 0\n"
      "        && !PyErr_GivenExceptionMatches(exc, PyExc_KeyboardInterrupt)   /* MUTANT */\n")),
    ("dd7", "close() marks the log closed after its teardown: the rows a __del__ wrote after reopening it are out of "
            "reach (dur-d-7)",
     (PYT, "        TL_PY_PRESERVE_EXC_END;\n    }\n\n    if (!finalizing && alloc_failures > 0) {\n",
      "        TL_PY_PRESERVE_EXC_END;\n    }\n\n    atomic_store_explicit(&self->closed, 1, memory_order_release);   /* MUTANT */\n\n"
      "    if (!finalizing && alloc_failures > 0) {\n")),
    ("dd9", "append(obj) returns as stored and stores nothing (dur-d-9)",
     (PYT, "    if (ts_given && tl_py_unit_check(self, ts_ll, 1) < 0) {\n",
      "    if (!ts_given) {   /* MUTANT: append(obj) returns as stored and stores nothing */\n        Py_RETURN_NONE;\n"
      "    }\n    if (ts_given && tl_py_unit_check(self, ts_ll, 1) < 0) {\n")),
]:
    mut(_name, "durability", "killed", *_edits, why=_why, threaded=_name in ("dA-6", "dA-7b"))
# The facade rows went with verify-dur-f's one core. u-dur-shapes: the rows of F-270-q1 to F-276, whose shapes caller()
# draws since. Left out: F-274-context and F-274-facade, which change only the __context__ of the TimelogError timelog
# builds, where 7.1 states no rule: no row, note or error other code holds changes, so no program can fail on them.
# verify-dur-j: the rows of F-281 and F-282 and lens h's plants P1 and P2 (F-276-base-group, F-265-step-repr), whose
# shapes caller() draws since: groupnote, site 7, the group subclasses, a cancelled task's group and a step of 2; and
# F-049-oracle, whose fallback past 256 matches tss()'s bursts reach (dur-j-8). At the merge with verify-dur-i: lens i's
# plants P1 to P3, F-281-last-note, F-281-group-depth and F-281-leaf-notes, which groupnote's three shapes reach. At
# verify-dur-l: F-283 and F-283-step, since the nested kind reaches the delete sites 4 and 7 and a delete's error must
# carry no extend() note (dur-l-7). At verify-dur-n: F-283-start, whose bound site 7 draws at every position
# (dur-n-3); F-285-refusal, which the stack's end meets with a noted group 50 deep; F-288 and F-288-renote,
# through caller()'s wrapper whose notes read fails; and on 3.14t F-287 and F-287-raised, which the stack's end
# meets (dur-n-2). At the merge with verify-dur-o, F-288-memory and F-288-fresh left with their rows (F-294). At
# fix-core, F-272 and F-272-readback left (VF-DUR-P-4): the harness draws no failed notes write and no copy that
# changes its class, and timelog's allocation hook cannot fail CPython's allocations, so no program reaches either
# mutant; their py rows kill them.
for _n in ("DC-P1 F-263 F-264 F-265 F-265-step F-266 F-266-ctrl-c F-267 F-266-whole F-269 F-270 "
           "F-270-ft F-270-common F-270-copy F-270-fallback F-270-q1 F-270-q4 F-271 F-273 "
           "F-273-p4 F-274 F-274-p2 F-275 F-275-fallback F-276 F-276-depth F-276-facade "
           "F-281 F-282 F-282-slice F-276-base-group F-265-step-repr F-049-oracle "
           "F-281-last-note F-281-group-depth F-281-leaf-notes F-283 F-283-step F-283-start F-285-refusal F-288 "
           "F-288-renote F-287 F-287-raised").split():
    _r = next(r for r in ROWS if r["name"] == _n)
    mut(_n, "durability-ft" if _n in ("F-270-ft", "F-287", "F-287-raised") else "durability", "killed",
        *_r["edits"], why=_r["why"], threaded=_n == "F-267")
# verify-dur-j: lens j's plants, each dead since its check. j3's kill waits on wait_ki's kick thread or a timer, so it
# runs three times; j4 needs a free-threaded build.
for _name, _suite, _why, *_edits in [
    ("j1-pointlen", "durability", "point(ts) and equal(ts) count and view [ts, ts): len() and view() read no row (dur-j-1)",
     (PYT, "            pyit->range_t2 = (t1 < TL_TS_MAX) ? t1 + 1 : TL_TS_MAX;\n",
      "            pyit->range_t2 = t1;   /* MUTANT: the point's range written [t1, t1) */\n")),
    ("j2-countzero", "durability", "a failed count reads as no rows left: under memory pressure to_dict() and to_numpy() "
                                   "return empty (dur-j-2)",
     (PYI, "    if (st != TL_OK) {\n        (void)TlPy_RaiseFromObject((PyObject*)self, st);\n        return -1;\n    }\n"
           "    if (count > (uint64_t)PY_SSIZE_T_MAX) {\n",
      "    if (st != TL_OK) {\n        return 0;   /* MUTANT: a failed count reads as no rows left */\n    }\n"
      "    if (count > (uint64_t)PY_SSIZE_T_MAX) {\n")),
    ("j3-busynote", "durability", "extend()'s note leaves out a chunk the engine took with backpressure when a Ctrl-C "
                                  "ends the call in its wait or busy flush: a caller that resumes at the note doubles it",
     (PYT, "                 * DECREF it again. */\n                committed += (st == TL_OK || st == TL_EBUSY) ? n : 0;\n",
      "                 * DECREF it again. */\n                committed += (st == TL_OK) ? n : 0;   /* MUTANT */\n"),
     (PYT, "                                      /*drain_now=*/1, &busy_seen) < 0) {\n"
           "            committed += (st == TL_OK || st == TL_EBUSY) ? n : 0;\n",
      "                                      /*drain_now=*/1, &busy_seen) < 0) {\n"
      "            committed += (st == TL_OK) ? n : 0;   /* MUTANT */\n")),
    ("j4-livelock", "durability-ft", "the drain drops live-table entries without live_lock, one drainer at a time: a "
                                     "writer's note or the table's rebuild races it on a free-threaded build",
     (PYH, "    TL_PY_MUTEX_LOCK(&ctx->live_lock);\n    tl_py_live_drop_locked(ctx, obj);\n"
           "    TL_PY_MUTEX_UNLOCK(&ctx->live_lock);\n",
      "    tl_py_live_drop_locked(ctx, obj);   /* MUTANT: one drainer at a time, no live_lock */\n")),
    ("j5-spants", "durability", "copy_timestamps() reads one timestamp past the span's rows: a phantom row (dur-j-3)",
     ("bindings/cpython/src/py_span.c", "        n = (Py_ssize_t)self->len;\n        ts_local = self->ts;\n",
      "        n = (Py_ssize_t)self->len + 1;   /* MUTANT: through the span's end inclusive */\n"
      "        ts_local = self->ts;\n")),
]:
    mut(_name, _suite, "killed", *_edits, why=_why, threaded=_name == "j3-busynote",
        accept="the race frees a payload a row holds, so a later read can spin: its kill may be a hang"
        if _name == "j4-livelock" else "")
# verify-dur-l: lens l's plants, each dead since the harness reads its surface: batches past 4096 rows, strided buffers,
# navigation under faults, open ends inside the data (dur-l-3 to dur-l-6); l4 died already, in caller().
for _name, _why, *_edits in [
    ("l1-batchcap", "next_batch() past its 4096 preallocated rows ends the batch and drops the row it fetched (dur-l-3)",
     (PYI, "        } else {\n            int rc = PyList_Append(list, tup);\n            Py_DECREF(tup);\n"
           "            if (rc < 0) {\n                goto fail;\n            }\n        }\n",
      "        } else {\n            Py_DECREF(tup);   /* MUTANT: a batch holds its preallocated rows */\n"
      "            break;\n        }\n")),
    ("l2-strided", "bulk_append takes a strided buffer and reads it as contiguous: rows at timestamps never given "
                   "(dur-l-4)",
     (PYT, "    if (PyObject_GetBuffer(ts_obj, &ts_view,\n                           PyBUF_FORMAT | PyBUF_C_CONTIGUOUS) < 0) {\n",
      "    if (PyObject_GetBuffer(ts_obj, &ts_view,\n"
      "                           PyBUF_FORMAT | PyBUF_STRIDES) < 0) {   /* MUTANT: any 1-D buffer */\n")),
    ("l3-navnone", "min_ts() and max_ts() read a query that failed as no record: under memory pressure a loader that "
                   "resumes from max_ts() sees an empty log (dur-l-5)",
     (PYT, "    tl_status_t st = fn(snap, &out);\n    tl_py_release_snapshot_pinned(snap, hctx, ectx, pin);\n\n"
           "    if (st == TL_EOF) {\n",
      "    tl_status_t st = fn(snap, &out);\n    tl_py_release_snapshot_pinned(snap, hctx, ectx, pin);\n\n"
      "    if (st != TL_OK) {   /* MUTANT: no answer reads as no record */\n")),
    ("l4-sysexit", "a SystemExit passes extend() as it is, with no note: an extend() a SIGTERM handler stopped reads as "
                   "whole",
     (PYT, "static PyObject* tl_py_renote(tl_py_module_state_t* st, PyObject* exc, PyObject* own, int sig)\n{\n",
      "static PyObject* tl_py_renote(tl_py_module_state_t* st, PyObject* exc, PyObject* own, int sig)\n{\n"
      "    if (PyErr_GivenExceptionMatches(exc, PyExc_SystemExit)) {   /* MUTANT: an exit passes as it is */\n"
      "        return exc;\n    }\n")),
    ("l5-untilzero", "until() shares range()'s case: its len(), view() and to_numpy() start at the dummy 0, not "
                     "TL_TS_MIN (dur-l-6)",
     (PYT, "        case ITER_MODE_RANGE:\n            pyit->range_t1 = t1; pyit->range_t2 = t2; pyit->range_unbounded = 0;\n"
           "            break;\n        case ITER_MODE_SINCE:\n",
      "        case ITER_MODE_RANGE:\n        case ITER_MODE_UNTIL:   /* MUTANT: one case for both */\n"
      "            pyit->range_t1 = t1; pyit->range_t2 = t2; pyit->range_unbounded = 0;\n"
      "            break;\n        case ITER_MODE_SINCE:\n"),
     (PYT, "        case ITER_MODE_UNTIL:\n            pyit->range_t1 = TL_TS_MIN; pyit->range_t2 = t2; "
           "pyit->range_unbounded = 0;\n            break;\n", "")),
]:
    mut(_name, "durability", "killed", *_edits, why=_why)
# verify-dur-n: verify-dur-l's seven plants (VF-DUR-L-3 A), lens n's six (dur-n-4 to dur-n-8, dur-n-11) and one of
# this verification's per read class it draws: reversed slice bounds, next_batch(0) and (True), repr(it),
# memoryview(span), to_numpy's dtype, and extend_skipped's count. Each died since the harness draws its class.
for _name, _why, *_edits in [
    ("since-min", "since(t) counts and views from TL_TS_MIN: len(), the exports and the views of an open end read "
     "rows before t (dur-l-6)",
     (PYT, "        case ITER_MODE_SINCE:\n"
       "            pyit->range_t1 = t1; pyit->range_t2 = TL_TS_MAX; pyit->range_unbounded = 1;\n",
      "        case ITER_MODE_SINCE:\n"
      "            pyit->range_t1 = TL_TS_MIN; pyit->range_t2 = TL_TS_MAX; pyit->range_unbounded = 1;   /* MUTANT "
      "since-min */\n")),
    ("ro-refused", "bulk_append() asks a writable buffer: a read-only timestamps buffer is refused, its rows never "
     "stored (dur-l-4)",
     (PYT, "                           PyBUF_FORMAT | PyBUF_C_CONTIGUOUS) < 0) {\n",
      "                           PyBUF_FORMAT | PyBUF_C_CONTIGUOUS | PyBUF_WRITABLE) < 0) {   /* MUTANT ro-refused "
      "*/\n")),
    ("stats-countzero", "stats() reads a failed count as 0 records: under memory pressure len() and bool() of the "
     "log say it is empty (dur-l-5)",
     ("core/src/tl_timelog.c", "    if (count_st != TL_OK) {\n        return count_st;\n    }\n",
      "    if (count_st != TL_OK) {\n        out->records_estimate = 0;   /* MUTANT stats-countzero */\n    }\n")),
    ("spanopen-empty", "a span iterator that fails to open returns an empty one: under memory pressure views() show "
     "no row (dur-l-5)",
     ("bindings/cpython/src/py_span_iter.c", "        PyMem_Free(hook_ctx);\n"
       "        TlPy_RaiseFromObject((PyObject*)tl_obj, st);\n"
       "        return NULL;\n    }\n",
      "        PyMem_Free(hook_ctx);\n"
      "        PyPageSpanIter* none = (PyPageSpanIter*)((PyTypeObject*)mod_st->type_pagespan_iter)->tp_alloc(\n"
      "            (PyTypeObject*)mod_st->type_pagespan_iter, 0);   /* MUTANT spanopen-empty: no spans */\n"
      "        if (none != NULL) {\n            none->closed = 1;\n        }\n        return (PyObject*)none;\n"
      "    }\n")),
    ("export-onechunk", "to_dict() reads one chunk of an export: the rows past it are left out (dur-l-6)",
     (PYF, "            while len(it):\n",
      "            if len(it):   # MUTANT export-onechunk\n")),
    ("note-large-keep", "a large bulk_append() whose second registration chunk fails keeps the payloads it noted: "
     "references the log never releases (F-211)",
     (PYT, "        tl_py_live_unnote_n(hctx, objs, done);\n",
      "        (void)done;   /* MUTANT note-large-keep: no rollback */\n")),
    ("span-endts", "PageSpan.end_ts reads the first timestamp: a reader that resumes after a span's end reads it "
     "again (dur-l-5)",
     ("bindings/cpython/src/py_span.c", "TL_PY_DEFINE_SPAN_TS_GETTER(PyPageSpan_get_end_ts, PyPageSpan, last_ts)\n",
      "TL_PY_DEFINE_SPAN_TS_GETTER(PyPageSpan_get_end_ts, PyPageSpan, first_ts)   /* MUTANT span-endts */\n")),
    ("n1-byteorder", "bulk_append() takes a big-endian buffer as native: its rows are stored at byte-swapped "
     "timestamps (dur-n-4)",
     (PYT, "    if (*p == '@' || *p == '=') {\n"
       "        p++;                          /* native order, explicitly */\n"
       "    } else if (*p == '<' || *p == '>' || *p == '!') {\n#if PY_BIG_ENDIAN\n        if (*p == '<') {\n"
       "            return -1;                /* little-endian buffer on BE host */\n        }\n#else\n"
       "        if (*p == '>' || *p == '!') {\n"
       "            return -1;                /* big-endian buffer on LE host */\n        }\n#endif\n"
       "        p++;\n    }\n",
      "    if (*p == '@' || *p == '=' || *p == '<' || *p == '>' || *p == '!') {   /* MUTANT: any prefix, simplified "
      "*/\n        p++;\n    }\n")),
    ("n2-reopen-open", "reopen() and configure() close an open log first instead of refusing: every row is gone, and "
     "the caller is told nothing (dur-n-5)",
     (PYF, "        if not self.closed:\n            raise TimelogError(\"Timelog must be closed to reopen\")\n",
      "        if not self.closed:   # MUTANT: reopen() and configure() close an open log first\n"
      "            self.close()\n")),
    ("n3-zip-strict", "extend(timestamps, objects) of unsized containers zips without strict: the longer one's tail "
     "is dropped without an error (dur-n-6)",
     (PYF, "            rows = zip(rows, objects, strict=True)\n",
      "            rows = zip(rows, objects)   # MUTANT: no strict on the unsized path\n")),
    ("n4-ki-force", "a Ctrl-C in flush(), compact(), maint_step() or stop_maintenance() force-drains the retired "
     "payloads, those an open reader can still yield included (dur-n-7)",
     (PYT, "        if (sig == 0) {\n            tl_py_drain_retired(hctx, 0);\n        }\n",
      "        if (sig == 0) {\n            tl_py_drain_retired(hctx, 0);\n"
      "        } else {   /* MUTANT: a Ctrl-C releases them all now, so none waits for the next call */\n"
      "            TL_PY_PRESERVE_EXC_BEGIN;\n            tl_py_drain_retired(hctx, 1);\n"
      "            TL_PY_PRESERVE_EXC_END;\n        }\n")),
    ("n5-unit-after", "bulk_append() checks the time unit after its insert: under -W error it raises with its whole "
     "batch stored, which reads as nothing stored (dur-n-8)",
     (PYT, "            (has_floor && ts_ll < floor_v) ||\n"
       "            (armed && ts_ll > TL_PY_UNIT_BOUND && tl_py_unit_check(self, ts_ll, 1) < 0)) {\n",
      "            (has_floor && ts_ll < floor_v)) {   /* MUTANT: the unit check moved after the insert */\n"),
     (PYT, "        if (st == TL_OK || st == TL_EBUSY) {\n            PyMem_Free(records);\n"
       "            if (st == TL_EBUSY) {\n                if (tl_py_handle_write_ebusy(self,\n"
       "                        \"Backpressure during bulk insert. \"\n",
      "        if (st == TL_OK || st == TL_EBUSY) {\n"
      "            int warned = 0;   /* MUTANT: the time-unit check, once the batch is in */\n"
      "            for (Py_ssize_t i = 0; armed && i < bn && !warned; i++) {\n"
      "                warned = (long long)records[i].ts > TL_PY_UNIT_BOUND &&\n"
      "                         tl_py_unit_check(self, (long long)records[i].ts, 1) < 0;\n            }\n"
      "            PyMem_Free(records);\n            if (warned) {\n                tl_py_handle_ctx_decref(hctx);\n"
      "                Py_DECREF(seq);\n                return NULL;\n            }\n"
      "            if (st == TL_EBUSY) {\n                if (tl_py_handle_write_ebusy(self,\n"
      "                        \"Backpressure during bulk insert. \"\n")),
    ("n6-closed-return", "extend() on a closed log returns instead of raising: the rows are gone, and the caller is "
     "told nothing (dur-n-11)",
     (PYF, "        if self.closed:   # before a row is checked, skipped or counted\n"
       "            _CTimelog.min_ts(self)   # raises the binding's own error: in a fork() child, the fork rule (F-030)\n"
       "            raise TimelogError(\"Timelog is closed\")\n",
      "        if self.closed:   # MUTANT: a closed log takes no rows, quietly\n            return None\n")),
    ("v-rv-slice", "a reversed slice log[b:a] reads the rows between its bounds, not none",
     ("python/timelog/_api.py", "        return log.range(t1, t1)\n",
      "        return log.range(t2, t1)   # MUTANT: a reversed slice reads between its bounds\n")),
    ("v-nb-zero", "next_batch(0) steps past a row it never returns: a reader that asks for none loses one",
     (PYI, "    if (n == 0) {\n        return PyList_New(0);\n    }\n",
      "    if (n == 0) {   /* MUTANT: next_batch(0) steps past a row it never returns */\n        int skip = 0;\n"
      "        PyObject* row = pytimelogiter_step(self, NULL, &skip);\n        Py_XDECREF(row);\n"
      "        PyErr_Clear();\n        return PyList_New(0);\n    }\n")),
    ("v-nb-bool", "next_batch(True) reads no row: a reader stops early, as if the iterator were exhausted",
     (PYI, "    Py_ssize_t n = PyLong_AsSsize_t(arg_n);\n",
      "    Py_ssize_t n = PyBool_Check(arg_n) ? 0 : PyLong_AsSsize_t(arg_n);   /* MUTANT: a bool reads no row */\n")),
    ("v-repr-step", "repr() of an iterator peeks at its next row and drops it",
     (PYI, "    if (closed) {\n        return PyUnicode_FromString(\"<TimelogIter closed>\");\n    }\n",
      "    if (closed) {\n        return PyUnicode_FromString(\"<TimelogIter closed>\");\n    }\n"
      "    {   /* MUTANT: repr peeks at the next row and drops it */\n        int skip = 0;\n"
      "        PyObject* row = pytimelogiter_step(self, NULL, &skip);\n        Py_XDECREF(row);\n"
      "        PyErr_Clear();\n    }\n")),
    ("v-span-export", "a span's buffer export is one row short: memoryview(span) and span.timestamps lose its last "
     "timestamp",
     ("bindings/cpython/src/py_span.c", "        byte_len_local = (size_t)self->len * sizeof(tl_ts_t);\n",
      "        byte_len_local = (size_t)(self->len - (self->len > 1)) * sizeof(tl_ts_t);   /* MUTANT: one row short "
      "*/\n"),
     ("bindings/cpython/src/py_span.c", "        if (flags & PyBUF_ND) {\n            view->shape = self->shape;\n",
      "        if (flags & PyBUF_ND) {\n            view->shape = NULL;   /* MUTANT: the length comes from len */\n")),
    ("v-np-dtype", "to_numpy() ignores dtype=: the values come as float64, not the dtype asked for",
     (PYF, "        value_dtype = np.dtype(np.float64 if dtype is None else dtype)\n",
      "        value_dtype = np.dtype(np.float64)   # MUTANT: the values' dtype is ignored\n")),
    ("v-skip-uncounted", "extend_skipped, the docs' signal of rows insert_on_error=True skipped, stays 0: a caller "
     "who reads it believes every row was stored",
     (PYF, "                self._extend_skipped += skipped\n",
      "                pass   # MUTANT: the skips go uncounted\n")),
]:
    mut(_name, "durability", "killed", *_edits, why=_why)
# edge-plus: the stack's end draws a "+" kind at every site, pick B of verify-dur-n's owner question 2. Two plants of
# its own, each where the renote met the stack's end on an error another extend() noted, on a path that only sites
# 0 to 2 reach there: e1 bulk_append's (site 2), e2 the C stream's (site 0).
for _name, _suite, _why, *_edits in [
    ("e1-held-note", "durability", "near the stack's end, where bulk_append()'s renote could not copy the error of "
                                   "its objects, the TimelogError raised from that error keeps the error's notes: "
                                   "another extend()'s note reads as this call's, and a loader resumes after rows "
                                   "never stored",
     (PYT, "    return r == NULL && !stored ? tl_py_not_own(self, 0) : r;\n",
      "    if (r != NULL || stored) {\n        return r;\n    }\n"
      "    /* MUTANT: near the stack's end, where the copy failed with RecursionError, the TimelogError that comes "
      "takes\n     * the notes the error came with, so the caller still reads them */\n"
      "    PyObject* in = PyErr_GetRaisedException();\n    PyObject* seq = NULL;\n"
      "    Py_ssize_t visits = TL_PY_GROUP_VISITS;\n"
      "    int noted = in != NULL && !tl_py_unshared(in) && tl_py_notes(in, &seq) && seq != NULL\n"
      "                && tl_py_has_extend_note(in, &visits);\n"
      "    PyErr_SetRaisedException(noted ? Py_NewRef(in) : in);\n    (void)tl_py_not_own(self, 0);\n"
      "    if (noted) {\n        PyObject* out = PyErr_GetRaisedException();\n"
      "        PyObject* ctx = out != NULL ? PyException_GetContext(out) : NULL;\n"
      "        PyObject* notes = ctx != NULL && PyErr_GivenExceptionMatches(ctx, PyExc_RecursionError)\n"
      "                          ? PySequence_List(seq) : NULL;\n"
      "        if (notes != NULL && PyObject_SetAttrString(out, \"__notes__\", notes) < 0) {\n"
      "            PyErr_Clear();\n        }\n        Py_XDECREF(notes);\n        Py_XDECREF(ctx);\n"
      "        Py_DECREF(in);\n        PyErr_SetRaisedException(out);\n    }\n    Py_XDECREF(seq);\n"
      "    return NULL;\n")),
    ("e2-input-asis", "durability-ft", "near the stack's end, when the renote ends in a RecursionError, extend()'s C "
                                       "stream raises its input's error as it came: another extend()'s note, not "
                                       "this call's, and a loader resumes after rows never stored",
     (PYT, "    return tl_py_not_own(self, committed);\n",
      "    /* MUTANT: near the stack's end, when the renote ends in a RecursionError, the error of code the stream "
      "ran\n     * passes as it came, as its extend() note already tells what was stored */\n"
      "    PyObject* in = PyErr_GetRaisedException();\n    PyObject* seq = NULL;\n"
      "    Py_ssize_t visits = TL_PY_GROUP_VISITS;\n"
      "    int noted = in != NULL && !tl_py_unshared(in) && tl_py_notes(in, &seq) && seq != NULL\n"
      "                && tl_py_has_extend_note(in, &visits);\n    Py_XDECREF(seq);\n"
      "    PyErr_SetRaisedException(noted ? Py_NewRef(in) : in);\n    (void)tl_py_not_own(self, committed);\n"
      "    if (!noted) {\n        return NULL;\n    }\n    PyObject* out = PyErr_GetRaisedException();\n"
      "    PyObject* ctx = out != NULL ? PyException_GetContext(out) : NULL;\n"
      "    int edge = out != NULL && (PyErr_GivenExceptionMatches(out, PyExc_RecursionError)\n"
      "                               || (ctx != NULL && PyErr_GivenExceptionMatches(ctx, PyExc_RecursionError)));\n"
      "    Py_XDECREF(ctx);\n    if (edge) {\n        Py_XSETREF(out, in);\n    } else {\n        Py_DECREF(in);\n"
      "    }\n    PyErr_SetRaisedException(out);\n    return NULL;\n")),
]:
    mut(_name, _suite, "killed", *_edits, why=_why)
# ---- harness-q B5 (F-211): close() and reopen() while a batch write registers its payloads -----------------------------
# The write registers without the log's lock, takes the lock and compares the handle context it registered in with the
# log's. No test reached the compare or the unlock (retriage-rule: 340 races right, both lines free to delete). The
# race test places a close(), and a close() then reopen(), in that window by the seam TL_PY_TEST_NOTE_HOLD_US.
_F211R = F211_RACE.split("::")[1]
for _s in ("py-hooks", "py-ft-hooks"):
    mut("F-211-nocompare", _s, "killed",
        (PYT, "        if (rc == 0 && atomic_load_explicit(&self->handle_ctx, memory_order_acquire) == hctx) {\n",
         "        if (rc == 0) {   /* MUTANT: the context it registered in is not compared */\n"),
        why=f"a batch write that registered its payloads before a reopen() stores its rows in the new engine: they point "
            f"at payloads the old context released, 200,000 rows with no payload alive ({_F211R})")
    mut("F-211-nounlock", _s, "killed",
        (PYT, "        if (rc == 0) {\n            TL_PY_UNLOCK(self);   /* reopened meanwhile */\n        }\n",
         "        /* MUTANT: the lock stays held when the write starts over */\n"),
        why=f"a batch write that starts over after a reopen() keeps the log's lock and waits for it for ever ({_F211R})",
        accept="the defect is the hang: the write waits for the lock it holds, and the test's child is cut off")
# ---- harness-q: what kills a durability row (PRD-41, retriage-check M10) and the suites' floors (DUR-Q-9) ------------
_F261W = "test_f261_a_durability_row_dies_only_by_the_check_or_the_floor_it_names"
mut("F-261-witness", "ci", "killed",
    (MU, '    found = [n + why * n.startswith("durability:")   # the harness names a check by its words: the line stays whole\n',
     "    found = [n   # MUTANT\n"),
    why=f"the classifier reads a durability failure's name alone: no row can name the check that must fail ({_F261W})")
mut("F-261-witness-loose", "ci", "killed",
    (MU, '    "durability": {\n        "the log differs from its ledger": ', '    "durability": {\n        "durability:": '),
    why=f"the ledger rows name every line the harness prints: a crash, a stall or another program's check kills them ({_F261W})")
mut("F-261-suite-floors", "ci", "killed", (MU, '"--modes", modes, "--floors",\n', '"--modes", modes,\n'),
    why=f"the durability suites run without --floors: a plant that only keeps a seam from firing survives ({_F261W})")
mut("F-261-stop-floors", "ci", "killed",
    ("demo/ci/durability.py", "    if a.floors and low and not (a.stop and failed):", "    if a.floors and low:"),
    why="a run that --stop cut after a few programs prints their floors: a row that names a floor dies by a part of "
        "the run (test_f261_a_run_that_stop_cut_short_judges_no_floor)")
_F261T = "test_f261_a_floor_applies_where_its_draw_can_happen"   # COORD-33: a platform without signal.setitimer
mut("c33-floor", "ci", "killed",
    ("demo/ci/durability.py", '("stream_ki", .05, "interrupts+timers"),\n', '("stream_ki", .05, "interrupts"),\n'),
    why=f"stream_ki's floor asks for the timer's Ctrl-C where p_ki cannot draw it: the slice fails on Windows ({_F261T})")
mut("c33-draw", "ci", "killed",
    ("demo/ci/durability.py", "        f = r.choice([0, 2, 6] + [1, 5] * TIMERS + [3, 4] * HOOKS)\n",
     "        f = r.choice([0, 2, 6] + [1, 5] + [3, 4] * HOOKS)\n"),
    why=f"p_ki draws the timer cases where signal.setitimer is missing: an AttributeError in a program there ({_F261T})")
mut("q7-check-clears", "ci", "killed",   # DUR-Q-7
    ("demo/ci/durability.py",
     "        if ACT[0] is not None:   # one a phase left armed: this cleared it, so exact()'s guard never saw it "
     "(dur-q-7)\n"
     '            raise RuntimeError("the harness checks a log with a hostile __del__ action armed")\n',
     "        ACT[0] = None\n"),
    why="check() clears a hostile __del__ action that a phase left armed: its reads then drain without it, and the "
        "leak passes (test_f261_check_refuses_a_hostile_action_that_a_phase_left_armed)")
mut("c35-cut-rerun", "ci", "killed",
    (MU, 'spoke\n        return "TIMEOUT" if cut or name', 'spoke\n        return "TIMEOUT" if name'),
    why="a run that the driver cut off after another test's failure reads KILLED-OTHER, so a row that accepts its hang "
        "fails: py-ft's F-092 in the merge check of 2 Dec (test_f227_a_row_counts_as_killed_only_by_the_test_it_names, "
        "COORD-35)")
# Both suites pass --floors, so a plant that only keeps a seam from firing dies by its floor.
mut("c28-nosig", "durability", "killed",
    (PYT, "    if (PyErr_CheckSignals() < 0) {\n        if (st == TL_EBUSY) {",
     "    if (0 && PyErr_CheckSignals() < 0) {   /* MUTANT: no Ctrl-C taken after the wait */\n"
     "        if (st == TL_EBUSY) {"),
    (PYT, "        if (PyErr_CheckSignals() < 0) {\n            return -1;   /* a Ctrl-C during the flush, as in the wait above */",
     "        if (0 && PyErr_CheckSignals() < 0) {   /* MUTANT */\n"
     "            return -1;   /* a Ctrl-C during the flush, as in the wait above */"),
    why="a Ctrl-C in a write's wait for backpressure relief, or in the busy flush, is no longer taken there: it comes "
        "after the write's drain, where a payload's __del__ can take it and lose it (cp11-c-2). Programs fail first, "
        "\"a __del__ let out TimelogBusyError\", wait_ki's handler raising in the drain; the run to the end then fails "
        "the floor of ki_wait, 0 in 300 programs, which names it (lens q's c28-nosig)")
# ---- harness-q: lens q's items. Each has lens q's plant and a second one in the same branch of the product; both passed
# the suite's 300 programs before the item's draw, as the unmutated tip does. -------------------------------------------
# DUR-Q-1: a MemoryError that carries another extend()'s note, held or made in the raise (caller()'s kind memory+)
_F264 = "        err = tl_py_made(PyObject_CallNoArgs(PyExc_MemoryError), keep, &exc);   /* F-264 */\n"
mut("q1-mem-asis", "durability", "killed",
    (PYT, "    if (change && Py_IS_TYPE(exc, (PyTypeObject*)PyExc_MemoryError)) {\n" + _F264,
     "    if (change && own == NULL && Py_IS_TYPE(exc, (PyTypeObject*)PyExc_MemoryError)) {\n"
     "        /* MUTANT: no note to add, so the MemoryError comes as it is */\n"
     "    } else if (change && Py_IS_TYPE(exc, (PyTypeObject*)PyExc_MemoryError)) {\n" + _F264),
    why="a write that stored no row passes a nested extend()'s MemoryError on as it is, with that call's note: a loader "
        "reads another call's count for this one (lens q's q1-mem-asis)")
mut("q1-mem-keeps", "durability", "killed",
    (PYT, _F264,
     "        PyObject* all = seq != NULL ? PySequence_List(seq) : NULL;   /* MUTANT: the fresh one keeps every note */\n"
     "        if (all != NULL && own != NULL && PyList_Append(all, own) < 0) {\n            Py_CLEAR(all);\n        }\n"
     "        PyErr_Clear();\n"
     "        err = tl_py_made(PyObject_CallNoArgs(PyExc_MemoryError), all != NULL ? all : keep, &exc);   /* F-264 */\n"
     "        Py_XDECREF(all);\n"),
    why="the fresh MemoryError that F-264 raises keeps the notes of the one it replaces, another extend()'s too: a "
        "write that stored no row reports that call's count")
# DUR-Q-2: a signal handler's TimelogBusyError in a write's wait or busy flush passes as it is, the write stored
mut("q2-kb-converted", "durability", "killed",
    (PYT, "        return -1;   /* a Ctrl-C in the write's wait (tl_py_unlock_after_write) */",
     "        (void)tl_py_not_own(self, 0);   /* lens q q2: the wait's signal error through the notes core too */\n"
     "        return -1;   /* a Ctrl-C in the write's wait (tl_py_unlock_after_write) */"),
    why="a handler's TimelogBusyError that lands in a write's wait for backpressure relief comes as TimelogError, "
        "which says the write stored nothing: a loader retries a stored row (lens q's q2-kb-converted)")
mut("q2-flush-converted", "durability", "killed",
    (PYT, "        if (PyErr_CheckSignals() < 0) {\n"
         "            return -1;   /* a Ctrl-C during the flush, as in the wait above */",
     "        if (PyErr_CheckSignals() < 0) {\n"
     "            (void)tl_py_not_own(self, 0);   /* MUTANT */\n"
     "            return -1;   /* a Ctrl-C during the flush, as in the wait above */"),
    why="the same in the flush of busy_policy=\"flush\": the handler's busy error comes as TimelogError, and the "
        "write is stored")
mut("v2d-delete-converted", "durability", "killed",   # harness-q verify's plant v2d (HQV-1): a delete waits too
    (PYT, "        if (tl_py_handle_write_ebusy(self,\n                \"Tombstone inserted but backpressure",
     "        if (PyErr_Occurred()) {   /* MUTANT: a handler's error in a delete's wait goes through the notes core */\n"
     "            tl_py_handle_ctx_decref(hctx);\n            return tl_py_not_own(self, 0);\n        }\n"
     "        if (tl_py_handle_write_ebusy(self,\n                \"Tombstone inserted but backpressure"),
    why="a handler's TimelogBusyError that lands in a delete's wait for backpressure relief comes as TimelogError, "
        "which says the delete stored nothing while its tombstone is in")
mut("v2k-ki-dropped", "durability", "killed",   # harness-q verify 2's plant v2k: a Ctrl-C in a write's wait is dropped
    (PYT, "    if (PyErr_CheckSignals() < 0) {\n        if (st == TL_EBUSY) {",
     "    if (PyErr_CheckSignals() < 0 && !(PyErr_ExceptionMatches(PyExc_KeyboardInterrupt) && (PyErr_Clear(), 1))) {"
     "   /* MUTANT */\n        if (st == TL_EBUSY) {"),
    why="a Ctrl-C that lands in a write's wait for backpressure relief is taken there and dropped: the write returns "
        "as if no signal came, where the docs say the handler's exception comes out of the write")
mut("v2e-delete-dropped", "durability", "killed",   # harness-q verify 2's plant v2e: the same in a delete's wait
    (PYT, "        if (tl_py_handle_write_ebusy(self,\n                \"Tombstone inserted but backpressure",
     "        if (PyErr_Occurred()) {   /* MUTANT: a handler's error in a delete's wait is dropped */\n"
     "            PyErr_Clear();\n        }\n"
     "        if (tl_py_handle_write_ebusy(self,\n                \"Tombstone inserted but backpressure"),
    why="a handler's exception that lands in a delete's wait for backpressure relief is dropped: the delete returns, "
        "where the docs pass a handler's TimelogBusyError on as it is")
# DUR-Q-5 (COORD-28): wait_ki's two windows count apart, each with a floor, and backpressure has one
mut("c28-nowait", "durability", "killed",
    (PYT, "    if (st != TL_EBUSY || wait_ms == 0) {\n"
         "        TL_PY_UNLOCK(self);\n"
         "        return st;\n"
         "    }",
     "    if (st != TL_EBUSY || wait_ms == 0 || 1) {   /* lens q c28: no write waits */\n"
     "        TL_PY_UNLOCK(self);\n"
     "        return st;\n"
     "    }"),
    why="no write waits for backpressure relief: every wait_ki phase ends in a miss and no program fails; the floors "
        "of ki_wait and backpressure do (lens q's c28-nowait)")
mut("q5-noflush", "durability", "killed",
    (PYT, "    if (policy == TL_PY_BUSY_FLUSH) {\n"
         "        tl_status_t flush_st = tl_py_core_call_best_effort(self, tl_flush);\n",
     "    if (policy == TL_PY_BUSY_FLUSH) {\n"
     "        tl_status_t flush_st = self == NULL ? tl_py_core_call_best_effort(self, tl_flush) : TL_OK;   /* "
     "MUTANT: no flush */\n"),
    why="busy_policy=\"flush\" runs no flush: no interrupt lands in one and no program fails; the floor of ki_flush "
        "does")
# DUR-Q-4: an error other code holds keeps its cause and its context, as its notes (one() of caller())
for _s in ("durability", "durability-ft"):
    mut("W2-edge-held-cause", _s, "killed",
        (PYT, "static PyObject* tl_py_renote(tl_py_module_state_t* st, PyObject* exc, PyObject* own, int sig)\n"
             "{",
         "#include <pthread.h>\n"
         "extern int pthread_getattr_np(pthread_t, pthread_attr_t*);\n"
         "/* lens q plant: near the stack's end. 3.14+ checks the stack: under 160 KiB left, as in the harness's 512 KiB "
         "edge\n"
         " * thread. 3.12 and 3.13 count C recursion: 40 more levels cannot be entered. */\n"
         "static int q_at_edge(void)\n"
         "{\n"
         "    int edge = 0;\n"
         "    pthread_attr_t a;\n"
         "    void* lo = NULL;\n"
         "    size_t sz = 0;\n"
         "    char here = 0;\n"
         "    if (pthread_getattr_np(pthread_self(), &a) == 0) {\n"
         "        if (pthread_attr_getstack(&a, &lo, &sz) == 0 && (size_t)(&here - (char*)lo) < 160 * 1024) {\n"
         "            edge = 1;\n"
         "        }\n"
         "        pthread_attr_destroy(&a);\n"
         "    }\n"
         "#if PY_VERSION_HEX < 0x030E0000\n"
         "    int k = 0;\n"
         "    while (k < 40 && Py_EnterRecursiveCall(\"\") == 0) {\n"
         "        k++;\n"
         "    }\n"
         "    if (k < 40) {\n"
         "        PyErr_Clear();\n"
         "        edge = 1;\n"
         "    }\n"
         "    while (k-- > 0) {\n"
         "        Py_LeaveRecursiveCall();\n"
         "    }\n"
         "#endif\n"
         "    return edge;\n"
         "}\n"
         "\n"
         "static PyObject* tl_py_renote(tl_py_module_state_t* st, PyObject* exc, PyObject* own, int sig)\n"
         "{"),
        (PYT, "            PyObject* in = NULL;   /* the input's error, for a copy or TimelogError that comes in raised's "
             "place */\n"
             "            if (tl_py_unshared(raised)) {",
         "            PyObject* in = NULL;   /* the input's error, for a copy or TimelogError that comes in raised's "
         "place */\n"
         "            PyObject* q_orig = Py_NewRef(exc);   /* lens q */\n"
         "            if (tl_py_unshared(raised)) {"),
        (PYT, "            Py_XDECREF(ctx);\n"
             "            Py_XDECREF(in);\n"
             "        } else if ((err = tl_py_noted(err, keep)) == NULL && st != NULL) {",
         "            Py_XDECREF(ctx);\n"
         "            Py_XDECREF(in);\n"
         "            if (q_at_edge()) {   /* lens q W2: at the stack's end, the input's error, which other code holds, "
         "takes the stop as its cause */\n"
         "                PyException_SetCause(q_orig, Py_NewRef(exc));\n"
         "            }\n"
         "            Py_DECREF(q_orig);\n"
         "        } else if ((err = tl_py_noted(err, keep)) == NULL && st != NULL) {"),
        why="at the stack's end, in the F-274 stop path, the input's error, which other code holds, takes the stop as "
            "its cause: every later raise of it shows another call's stop (lens q's W2-edge-held-cause)")
    mut("q4-held-context", _s, "killed",
        (PYT, "            exc = tl_py_renote(st, raised, own, 1);   /* steals raised; held, it gets a copy (F-275) */\n",
         "            exc = tl_py_renote(st, raised, own, 1);   /* steals raised; held, it gets a copy (F-275) */\n"
         "            if (in != NULL) {   /* MUTANT: the input's error, which other code holds, is chained to what comes "
         "*/\n"
         "                PyException_SetContext(in, Py_NewRef(exc));\n"
         "            }\n"),
        why="in the F-274 stop path the input's error, which other code holds, is chained to what the write raises: "
            "its __context__ changes at any depth")
# DUR-Q-3 (COORD-27): CPython's own allocations fail inside the notes core, one, two or three in a row or all to the
# call's end, from each start the call reaches after its input's raise (the harness's mode nomem, suite
# durability-nomem). Lens r's R1 and R2 keep the edits of their python/tests rows.
mut("q4-append-fail-nochange", "durability-nomem", "killed",
    (PYT, "        } else if (PyList_Append(keep, note) < 0) {\n"
         "            Py_CLEAR(keep);\n"
         "            change = 1;\n"
         "        }",
     "        } else if (PyList_Append(keep, note) < 0) {\n"
     "            Py_CLEAR(keep);   /* lens q q4: the loop ends */\n"
     "        }"),
    why="a failed append to the list of notes to keep no longer counts as a change: the input's error comes as it is, "
        "with another extend()'s note (lens q's q4-append-fail-nochange)")
mut("q3-noted-nomem", "durability-nomem", "killed",
    (PYT, "                       : PyObject_DelAttrString(err, \"__notes__\")) < 0) {\n"
         "        PyErr_Clear();\n"
         "    }\n",
     "                       : PyObject_DelAttrString(err, \"__notes__\")) < 0) {\n"
     "        int nomem = PyErr_ExceptionMatches(PyExc_MemoryError);   /* MUTANT */\n"
     "        PyErr_Clear();\n"
     "        if (nomem) {\n"
     "            return err;   /* MUTANT: a write that failed for memory counts as taken */\n"
     "        }\n"
     "    }\n"),
    why="a notes write that failed for memory counts as taken: a copy leaves with the list it shares with the "
        "original, another extend()'s note in it")
mut("q3-shared-fresh", "durability-nomem", "killed",   # lens r's plant R3
    (PYT, _F264,
     "        (void)PyErr_NoMemory();   /* MUTANT: R3 */\n"
     "        err = tl_py_made(PyErr_GetRaisedException(), keep, &exc);\n"),
    why="F-264's fresh MemoryError comes from PyErr_NoMemory(): while 16 MemoryErrors live that is CPython's shared one, "
        "which takes the call's notes and its cause (lens r's R3)")
for _n in ("F-287-shared-notes", "F-287-shared-cause"):
    _r = next(r for r in ROWS if r["name"] == _n)
    mut(_n, "durability-nomem", "killed", *_r["edits"], why=_r["why"])
mut("v3a-notes-uncopied", "durability-nomem", "killed",   # harness-q verify's plant v3a (HQV-6)
    (PYT, "&& (notes == NULL || (PyList_CheckExact(notes) && (*seq = PyList_AsTuple(notes)) != NULL));",
     "&& (notes == NULL || (PyList_CheckExact(notes) && ((*seq = PyList_AsTuple(notes)) != NULL || 1)));"
     "   /* MUTANT: v3a */"),
    why="tl_py_notes counts notes it could not copy as none, so the input's error comes as it is: the copy of a short "
        "list allocates only past CPython's free lists of short tuples, which the pinned sweeps empty")
# DUR-Q-10: at the stack's end an import statement the package's code runs fails the program, of a module loaded or
# not: an earlier program of the child may have loaded it (Program.edge's spy on builtins.__import__)
mut("imp-edge", "durability", "killed",   # lens q's plant
    (PYF, "        except BaseException as e:      # an extend() the input ran left its note (F-266)\n"
          "            _CTimelog._renote(self, e, None)\n",
     "        except BaseException as e:      # an extend() the input ran left its note (F-266)\n"
     "            import colorsys  # noqa: F401 - MUTANT: a lazy import on the error path\n"
     "            _CTimelog._renote(self, e, None)\n"),
    why="an import in extend()'s first except clause, an F-289 class regression: cut off at the stack's end it can "
        "leave the import lock held; once an earlier program of the child loaded the module, only the spy sees it")
mut("q10-import-warm", "durability", "killed",
    ("python/timelog/_api.py", "    except BaseException as e:   # another write's busy error, from x's __index__ (F-265)\n",
     "    except BaseException as e:   # another write's busy error, from x's __index__ (F-265)\n"
     "        import warnings   # noqa: F401  MUTANT: an import statement at the stack's end, of a loaded module\n"),
    why="an import statement of a module every process has loaded, in a delete bound's except clause: sys.modules "
        "never changes there, the import statement runs")
# HQV-2 (harness-q verify): an import the spy cannot see, from C or by importlib, of a module the harness loaded; a rule
# over the sources kills it, whatever a run draws
mut("v10a-import-c", "py", "killed",   # harness-q verify's plant v10a
    (PYT, "    return r == NULL && !stored ? tl_py_not_own(self, 0) : r;\n}\n",
     "    if (r == NULL && !stored) {   /* MUTANT v10a: a lazy C import on the objects' error path, of a loaded module */\n"
     "        PyObject* x = PyErr_GetRaisedException();\n        Py_XDECREF(PyImport_ImportModule(\"json\"));\n"
     "        PyErr_Clear();\n        PyErr_SetRaisedException(x);\n    }\n"
     "    return r == NULL && !stored ? tl_py_not_own(self, 0) : r;\n}\n"),
    why="bulk_append()'s objects error path imports json from C, which the spy on builtins.__import__ never sees "
        "(test_f289_the_package_imports_only_as_it_loads)")
mut("v10b-import-importlib", "py", "killed",   # harness-q verify's plant v10b
    ("python/timelog/_api.py", "import operator\n", "import importlib   # MUTANT v10b\nimport operator\n"),
    ("python/timelog/_api.py", "    except BaseException as e:   # another write's busy error, from x's __index__ (F-265)\n",
     "    except BaseException as e:   # another write's busy error, from x's __index__ (F-265)\n"
     "        importlib.import_module(\"json\")   # MUTANT v10b: a lazy import by importlib, of a loaded module\n"),
    why="a delete bound's except clause imports json by importlib.import_module, which never calls __import__ "
        "(test_f289_the_package_imports_only_as_it_loads)")
# HQV2-2 (harness-q verify 2): the rule reads the binding's headers and refuses importlib in the package, by any name
mut("v2-import-hdr", "py", "killed",   # harness-q verify 2's plant hdr
    ("bindings/cpython/include/timelogpy/py_compat.h", "#endif /* TIMELOGPY_PY_COMPAT_H */",
     "static inline PyObject* tl_py_lazy_json(void) { return PyImport_ImportModule(\"json\"); }   /* MUTANT hdr */\n"
     "#endif /* TIMELOGPY_PY_COMPAT_H */"),
    (PYT, "    return r == NULL && !stored ? tl_py_not_own(self, 0) : r;\n}\n",
     "    if (r == NULL && !stored) {   /* MUTANT hdr: a lazy import through a header's helper, of a loaded module */\n"
     "        PyObject* x = PyErr_GetRaisedException();\n        Py_XDECREF(tl_py_lazy_json());\n"
     "        PyErr_Clear();\n        PyErr_SetRaisedException(x);\n    }\n"
     "    return r == NULL && !stored ? tl_py_not_own(self, 0) : r;\n}\n"),
    why="bulk_append()'s objects error path imports json through a helper in a binding header, which the rule did "
        "not read (test_f289_the_package_imports_only_as_it_loads)")
mut("v2-import-alias", "py", "killed",   # harness-q verify 2's plant alias
    ("python/timelog/_api.py", "import operator\n",
     "import operator\nfrom importlib import import_module as _im   # MUTANT alias\n"),
    ("python/timelog/_api.py", "    except BaseException as e:   # another write's busy error, from x's __index__ (F-265)\n",
     "    except BaseException as e:   # another write's busy error, from x's __index__ (F-265)\n"
     "        _im(\"json\")   # MUTANT alias: a lazy import by importlib under another name, of a loaded module\n"),
    why="a delete bound's except clause imports json by importlib's import_module under another name "
        "(test_f289_the_package_imports_only_as_it_loads)")
# DUR-Q-12: delete() applies the kind's then at caller()'s delete sites 4 and 7, as write() does
mut("m12-delete-cause", "durability", "killed",
    ("python/timelog/_api.py",
     "        if log is not None:   # it runs the busy test first, and drops another extend()'s note too (F-283)\n"
     "            _CTimelog._renote(log, e, None)\n",
     "        if log is not None:   # it runs the busy test first, and drops another extend()'s note too (F-283)\n"
     "            if _CTimelog._foreign(e):\n"
     "                raise TimelogError(_NOT_OWN) from None   # MUTANT: the chain to the other call's error is cut\n"
     "            _CTimelog._renote(log, e, None)\n"),
    why="a delete bound's error that is another call's comes as TimelogError from None, not raised from it: only "
        "the kind's then sees it, which delete() did not apply")
# DUR-Q-8: the shapes caller() did not draw. Lens q named no plant for them: one each, in the branch of the notes core
# only that shape reaches. frame_ki's Ctrl-C in the facade's except clause reaches no branch of its own: no row.
mut("q8-group-foreign", "durability", "killed",
    (PYT, "    if (depth == TL_PY_GROUP_DEPTH) {\n",
     "    if (depth >= 0) {   /* MUTANT: every group counts as another call's */\n"),
    why="every exception group counts as another call's outcome: asyncio.TaskGroup's group of ordinary errors comes as "
        "TimelogError, which says the write stored nothing but the rows a note names")
mut("q8-selfcopy", "durability", "killed",
    (PYT, "    if (c != NULL && (c == exc || !Py_IS_TYPE(c, Py_TYPE(exc)) || !tl_py_unshared(c))) {\n",
     "    if (c != NULL && c != exc && (!Py_IS_TYPE(c, Py_TYPE(exc)) || !tl_py_unshared(c))) {   /* MUTANT */\n"),
    why="a __copy__ that returns the error itself counts as its copy: an error other code holds takes the call's notes "
        "and loses another extend()'s")
mut("q8-deep", "durability", "killed",
    (PYT, "#define TL_PY_GROUP_DEPTH 100\n", "#define TL_PY_GROUP_DEPTH 1000   /* MUTANT */\n"),
    why="a group 101 deep is searched to its end: it finds nothing and comes as itself, where the docs promise "
        "TimelogError raised from a group too deep to search")
mut("q8-wide", "durability", "killed",
    (PYT, "#define TL_PY_GROUP_VISITS 1000000\n", "#define TL_PY_GROUP_VISITS 1000000000   /* MUTANT */\n"),
    why="a group whose tuples share a member is walked a million times and more: it comes as itself, where the docs "
        "promise TimelogError raised from a group too large to search")
mut("q8-surrogate", "durability", "killed",
    (PYT, "        if (s != NULL && tl_py_is_extend_note(s)) {\n",
     "        if (s == NULL || tl_py_is_extend_note(s)) {   /* MUTANT: a note UTF-8 cannot hold goes */\n"),
    why="a note UTF-8 cannot hold goes with another extend()'s, where it is the holder's own and is kept")
mut("q8-keptbare", "durability", "killed",
    (PYT, "            if (in != NULL && tl_py_unshared(exc) && (ctx = PyException_GetContext(exc)) == NULL) {\n",
     "            if (in != NULL && (ctx = PyException_GetContext(exc)) == NULL) {   /* MUTANT */\n"),
    why="a stop other code holds, which a held error's copy raised with no note of its own, takes the input's error "
        "as its __context__")
mut("q8-crx", "durability", "killed",
    (PYT, "    int change = !known || (seq != NULL && keep == NULL);\n",
     "    int change = (!known && !sig) || (seq != NULL && keep == NULL);   /* MUTANT */\n"),
    why="a stop that a held error's copy raised and that refuses every write comes as it is, where TimelogError "
        "raised from it takes the call's note")

# ---- contract round 2, unit S2 (F-337): tl_flush, tl_maint_step, tl_maint_stop and tl_close from a callback --------
_CB = "    if (tl__cb_tl != NULL) {\n        return TL_ESTATE;  /* from %s */\n    }\n"
for _name, _old, _new, _why in [
    ("F-337-flush", _CB % "a callback of a log: see tl__cb_tl", "    /* MUTANT */\n",
     "tl_flush() from a drop runs: a flush inside the append whose seal fired the drop, and a wait for its own "
     "thread's flush lock when a flush fired it (f337_seal_drop_calls_return_estate)"),
    ("F-337-step", _CB % "on_drop_handle of a log: see tl__cb_tl", "    /* MUTANT */\n",
     "tl_maint_step() from a drop runs a step (f337_seal_drop_calls_return_estate)"),
    ("F-337-stop", "    if (tl__cb_tl != NULL || tl__cb_user != 0) {\n        return TL_ESTATE;  /* from a callback of a "
     "log: the worker runs on */\n    }\n", "    /* MUTANT */\n",
     "tl_maint_stop() from a drop reports TL_OK, and on the worker joins itself: TL_EINTERNAL, then tl_close() "
     "aborts (f337_seal_drop_calls_return_estate)"),
    ("F-337-close", "    if (tl__cb_tl != NULL || tl__cb_user != 0) {\n        TL_LOG_ERROR(\"tl_close: called from a callback",
     "    if (0) {   /* MUTANT */\n        TL_LOG_ERROR(\"tl_close: called from a callback",
     "tl_close() from a callback is not refused: its own tl_maint_stop() is, so it aborts "
     "(f337_compaction_drop_calls_are_refused)"),
    ("F-337-emit", "        tl__cb_tl = tl;\n        for (size_t i = 0; i < dropped_len; i++) {",
     "        for (size_t i = 0; i < dropped_len; i++) {   /* MUTANT */",
     "a seal's and a flush's drop loop sets no mark, so nothing is refused in them "
     "(f337_seal_drop_calls_return_estate)"),
    ("F-337-any-log", _CB % "a callback of a log: see tl__cb_tl",
     "    if (tl__cb_tl == tl) {   /* MUTANT */\n        return TL_ESTATE;\n    }\n",
     "tl_flush() of a second log from a drop runs: that log's drop calls tl_flush() of the first, which waits for "
     "the flush lock its own thread holds (f337_cross_log_calls_are_refused)"),
    ("F-337-any-log-step", _CB % "on_drop_handle of a log: see tl__cb_tl",
     "    if (tl__cb_tl == tl) {   /* MUTANT */\n        return TL_ESTATE;\n    }\n",
     "tl_maint_step() of a second log from a drop runs a step there (f337_cross_log_calls_are_refused)"),
    ("F-337-any-log-stop", "    if (tl__cb_tl != NULL || tl__cb_user != 0) {\n        return TL_ESTATE;  /* from a callback of a "
     "log: the worker runs on */", "    if (tl__cb_tl == tl || tl__cb_user != 0) {   /* MUTANT */\n        return TL_ESTATE;",
     "tl_maint_stop() of a second log from a drop returns TL_OK (f337_cross_log_calls_are_refused)"),
    ("F-337-any-log-close", "    if (tl__cb_tl != NULL || tl__cb_user != 0) {\n        TL_LOG_ERROR(\"tl_close: called",
     "    if (tl__cb_tl == tl || tl__cb_user != 0) {   /* MUTANT */\n        TL_LOG_ERROR(\"tl_close: called",
     "tl_close() of a second log from a drop closes it: no refusal line (f337_cross_log_calls_are_refused)"),
]:
    mut(_name, "core", "killed", (TL, _old, _new), why=_why)
mut("F-337-emit-restore", "core", "killed",
    (TL, "        tl__cb_tl = outer;\n", "        (void)outer;\n        tl__cb_tl = NULL;   /* MUTANT */\n"),
    why="a drop loop inside another clears the outer mark: tl_flush() of the outer log from its drop waits for "
        "the flush lock its own thread holds (f337_nested_drop_loop_keeps_the_mark)")
mut("F-337-compact", "core", "killed", (CMP, "            tl__cb_tl = tl;\n", "            /* MUTANT */\n"),
    why="a compaction's drop loop sets no mark: tl_close() from it frees the log under tl_compact_one "
        "(f337_compaction_drop_calls_are_refused)")
# The caller's log_fn and allocator functions (B2 of the round's check): every call that takes a log is refused.
_F337A, _F337L = "f337_allocator_calls_are_refused", "f337_log_fn_close_is_refused"
_F337E = "f337_each_allocator_function_is_refused"
for _name, _file, _old, _new, _why in [
    ("F-337-user-check", TL, "        if (TL_IN_USER_CB()) return TL_ESTATE; \\\n", "        /* MUTANT */ \\\n",
     "a write from malloc_fn runs under the lock of the write that allocated: it waits for it forever (" + _F337A + ")"),
    ("F-337-user-snapshot", TL, "    if (TL_IN_USER_CB()) {\n        return TL_ESTATE;  /* from the caller's log_fn",
     "    if (0) {   /* MUTANT */\n        return TL_ESTATE;  /* from the caller's log_fn",
     "tl_snapshot_acquire() from malloc_fn takes the writer lock its write holds (" + _F337A + ")"),
    ("F-337-user-close", TL, "    if (tl__cb_tl != NULL || tl__cb_user != 0) {\n        TL_LOG_ERROR(",
     "    if (tl__cb_tl != NULL) {   /* MUTANT */\n        TL_LOG_ERROR(",
     "tl_close() from malloc_fn frees the log under the write that allocated (" + _F337A + ", " + _F337L + ")"),
    ("F-337-user-stop", TL, "    if (tl__cb_tl != NULL || tl__cb_user != 0) {\n        return TL_ESTATE;",
     "    if (tl__cb_tl != NULL) {   /* MUTANT */\n        return TL_ESTATE;",
     "tl_maint_stop() from the worker's log line joins the worker itself, and from malloc_fn returns TL_OK "
     "(f337_worker_log_line_calls_are_refused, " + _F337A + ")"),
    ("F-337-user-gate", TL, "        tl_atomic_store_relaxed_u32(&tl__cb_user_any, 1);  /* see TL_IN_USER_CB */\n",
     "        /* MUTANT */\n",
     "a process whose first log has an allocator never opens the gate: no call from it is refused (" + _F337A + ")"),
    ("F-337-alloc-mark", "core/src/internal/tl_alloc.h",
     "        if (!(ctx)->is_default) tl__cb_user++; \\\n        call; \\\n"
     "        if (!(ctx)->is_default) tl__cb_user--; \\\n", "        call; /* MUTANT */ \\\n",
     "a call of the caller's allocator is not counted: the calls from it run (" + _F337A + ")"),
    ("F-337-alloc-last-free", TL, "    TL__USER_CALL(&alloc, alloc.alloc.free_fn(alloc.alloc.ctx, tl));\n",
     "    alloc.alloc.free_fn(alloc.alloc.ctx, tl);   /* MUTANT */\n",
     "free_fn of the log's own block, the last call of tl_close(), is not counted: a write from it runs on the "
     "destroyed log (" + _F337A + ")"),
    ("F-337-log-mark", "core/src/internal/tl_log.c",
     "    tl__cb_user++;\n    log->fn(log->ctx, (int)level, buffer);\n    tl__cb_user--;\n",
     "    log->fn(log->ctx, (int)level, buffer);   /* MUTANT */\n",
     "a call of log_fn is not counted: tl_close() from the closing line frees the log under the close that "
     "logged it (" + _F337L + ")"),
    ("F-337-log-depth", "core/src/internal/tl_log.c", "    if (tl__cb_user >= 2) {\n", "    if (0) {   /* MUTANT */\n",
     "a log_fn that closes on each refusal line recurses through them until the stack ends (" + _F337L + ")"),
    ("F-337-alloc-calloc", "core/src/internal/tl_alloc.c",
     "        TL__USER_CALL(ctx, ptr = ctx->alloc.calloc_fn(ctx->alloc.ctx, count, size));\n",
     "        ptr = ctx->alloc.calloc_fn(ctx->alloc.ctx, count, size);   /* MUTANT */\n",
     "a call of calloc_fn is not counted: a write from it inside a flush runs (" + _F337E + ")"),
    ("F-337-alloc-realloc", "core/src/internal/tl_alloc.c",
     "    TL__USER_CALL(ctx, new_ptr = ctx->alloc.realloc_fn(ctx->alloc.ctx, ptr, new_size));\n",
     "    new_ptr = ctx->alloc.realloc_fn(ctx->alloc.ctx, ptr, new_size);   /* MUTANT */\n",
     "a call of realloc_fn is not counted: a write from it inside a write runs (" + _F337E + ")"),
    ("F-337-alloc-free", "core/src/internal/tl_alloc.c", "    TL__USER_CALL(ctx, ctx->alloc.free_fn(ctx->alloc.ctx, ptr));\n}",
     "    ctx->alloc.free_fn(ctx->alloc.ctx, ptr);   /* MUTANT */\n}",
     "a call of free_fn is not counted: a write from it inside a flush runs (" + _F337E + ")"),
    ("F-337-user-gate-alloc", TL, "    if (cfg->log_fn != NULL || cfg->allocator.malloc_fn != NULL) {",
     "    if (cfg->log_fn != NULL) {   /* MUTANT */",
     "a log with an allocator and no log_fn leaves the gate closed: no call from its allocator is refused (" + _F337E + ")"),
]:
    mut(_name, "core", "killed", (_file, _old, _new), why=_why)
# The configure check of the thread-local spelling: consumer check thread_local, a compiler without it by proxy.
mut("F-337-probe", "consumer", "killed", (CM, "if(NOT TIMELOG_THREAD_LOCAL_COMPILES)\n", "if(FALSE)   # MUTANT\n"),
    why="a compiler that cannot compile TL_THREAD_LOCAL configures: the core's first compile fails instead")

# ---- contract round 2, unit S2 (F-347): tl_close() with a snapshot of the caller's open ----------------------------
_F347 = "f347_close_with_a_snapshot_is_refused"
for _name, _old, _new, _test, _why in [
    ("F-347-close", "    if (outstanding != 0) {\n", "    if (0) {   /* MUTANT */\n", _F347,
     "tl_close() does not look at the count: it frees the log under the caller's three snapshots"),
    ("F-347-acquire", "        tl_atomic_fetch_add_u32(&((tl_timelog_t*)tl)->snapshot_count, 1, TL_MO_RELAXED);\n",
     "        /* MUTANT */\n", _F347,
     "an acquired snapshot is not counted: the first release takes the count below zero, and the refusal's line "
     "counts 4294967295 snapshots for three"),
    ("F-347-acquire-failed", "    if (st == TL_OK) {\n        /* One of the caller's",
     "    if (1) {   /* MUTANT */\n        /* One of the caller's", "f347_sweep_snapshot_acquire",
     "a failed tl_snapshot_acquire() counts a snapshot nobody holds: every later tl_close() is refused"),
    ("F-347-release", "        tl_atomic_fetch_sub_u32(&tl->snapshot_count, 1, TL_MO_RELAXED);\n",
     "        /* MUTANT */\n", _F347,
     "a released snapshot stays counted, tl_count()'s own too: the refusal's line counts four for three, and a "
     "close after every release is refused"),
]:
    mut(_name, "core", "killed", (TL, _old, _new), only(_test), why=f"{_why} ({_test})")

# ---- unit TN (F-343): native tests that passed the outcome they guard against, by Codex's second board; each row is
# the plant the old test passed, and the tightened test kills it -------------------------------------------------------
mut("F-343-held-view", "core", "killed",
    (MT, "    if (shared && active_drop_count > 0 && active_drop_count < run_len) {\n",
     "    if (0) {   /* MUTANT: no copy of a shared run's survivors */\n"),
    (MT, "        tl_record_t* dst = (kept != NULL) ? TL_RCBUF_DATA(kept, tl_record_t)\n"
         "                         : shared ? NULL : TL_RCBUF_DATA(run, tl_record_t);\n",
     "        tl_record_t* dst = TL_RCBUF_DATA(run, tl_record_t);   /* MUTANT: filters a shared run in place */\n"),
    only("f087_sweep_held_reader"),
    why="a seal filters a run that a held snapshot shares in place: the snapshot keeps its count and reads survivors "
        "shifted over its records (f087_sweep_held_reader)")
_DROP = "                                      dropped[i].ts,\n                                      dropped[i].handle);\n        }\n"
mut("F-343-drop-ts", "core", "killed",
    (TL, _DROP, _DROP.replace("dropped[i].ts,", "dropped[i].ts + 1,   /* MUTANT */")), only("f087_sweep_flush"),
    why="a seal's and a flush's drops name each record with the wrong timestamp (f087_sweep_flush)")
mut("F-343-drop-extra", "core", "killed",
    (TL, _DROP, _DROP + "        tl->config.on_drop_handle(tl->config.on_drop_ctx, 0, 0);   /* MUTANT */\n"),
    only("f087_sweep_flush"),
    why="a seal's and a flush's drop loop ends with a drop of handle 0, which no write gave: a binding decodes it as an "
        "object (f087_sweep_flush)")
mut("F-343-merge-order", "core", "killed",
    (_MI, "        tl_heap_replace_top(&it->heap, &new_entry);\n    } else if (st == TL_EOF) {",
     "        it->heap.data[0] = new_entry;   /* MUTANT */\n    } else if (st == TL_EOF) {"),
    only("f087_sweep_append"),
    why="the read merge replaces its top without the sift-down: a scan yields each source's rest before the next "
        "source, every record once, out of time order; the oracle sorted both sides first (f087_sweep_append)")
mut("F-343-idle-step", "core", "killed",
    (TL, "        return st;\n    }\n\n    return TL_EOF;\n}", "        return st;\n    }\n\n    return TL_OK;   /* MUTANT */\n}"),
    only("f087_sweep_append"),
    why="an idle tl_maint_step says it did work: a caller's drain loop never ends; the sweep's own loop hung to the "
        "watchdog before its step budget (f087_sweep_append)")
mut("F-343-wait-slice", "core", "killed",
    ("core/src/delta/tl_memtable.c", "        bool signaled = tl_cond_timedwait(cond, mu, wait_ms);",
     "        bool signaled = tl_cond_timedwait(cond, mu, wait_ms / 1000);   /* MUTANT */"),
    only("f003_wait_backpressure_timeout", "f136_write_wait_times_out_busy_and_stored"), threaded=True,
    why="a backpressure wait takes its milliseconds for seconds: a write or tl_wait_backpressure returns TL_EBUSY a "
        "thousandth into its wait; the timeout tests checked the count and the status, the relieved tests see the "
        "slot free within the cut wait (f136_write_wait_times_out_busy_and_stored, f003_wait_backpressure_timeout)")
mut("F-343-wait-half-slice", "core", "killed",
    ("core/src/delta/tl_memtable.c", "        bool signaled = tl_cond_timedwait(cond, mu, wait_ms);",
     "        bool signaled = tl_cond_timedwait(cond, mu, wait_ms / 2 + 1);   /* MUTANT */"),
    only("f003_wait_backpressure_timeout", "f136_write_wait_times_out_busy_and_stored"), threaded=True,
    why="a backpressure wait sliced in halves ends on its first slice: TL_EBUSY just past half its timeout, which "
        "a tolerance of half the timeout passed on POSIX (f003_wait_backpressure_timeout, "
        "f136_write_wait_times_out_busy_and_stored)")
mut("F-343-wait-100ms-slice", "core", "killed",
    ("core/src/delta/tl_memtable.c", "        bool signaled = tl_cond_timedwait(cond, mu, wait_ms);",
     "        bool signaled = tl_cond_timedwait(cond, mu, wait_ms < 100 ? wait_ms : 100);   /* MUTANT */"),
    only("f003_wait_backpressure_timeout"), threaded=True,
    why="a backpressure wait cut into slices of the worker's default wake-up ends on its first slice: TL_EBUSY "
        "100 ms into a longer wait, which waits of 50 ms or less never showed (f003_wait_backpressure_timeout)")
mut("F-343-wait-config-timeout", "core", "killed",
    (TL, "                                                   timeout_ms,\n",
     "                                                   tl->config.sealed_wait_ms,   /* MUTANT */\n"),
    only("f003_stop_ends_backpressure_wait"), threaded=True,
    why="tl_wait_backpressure waits the config's sealed_wait_ms, 0 under a binding, not its own timeout: it returns at "
        "once, and the stop test stopped a waiter that had already returned (f003_stop_ends_backpressure_wait)")
_CNT = "    return tl_snapshot_count_range_internal(snap, t1, t2, t2_unbounded != 0, out);\n}"
mut("F-343-count-unbounded", "core", "killed",
    (TL, _CNT, "    if (t2_unbounded) {\n        return TL_EINVAL;   /* MUTANT */\n    }\n" + _CNT),
    only("conc_flush_never_shows_a_memrun_twice"), threaded=True,
    why="tl_snapshot_count_range refuses an unbounded range: the double-visibility readers dropped the failed count "
        "and its zero passed their bound (conc_flush_never_shows_a_memrun_twice)")
_FL_END = "        tl_compact_needed(tl)) {\n        tl__maint_request_compact(tl);\n    }\n    return TL_OK;\n}"
mut("F-343-flush-busy", "core", "killed",
    (TL, _FL_END, _FL_END.replace("tl__maint_request_compact(tl);\n", "tl__maint_request_compact(tl);\n        return TL_EBUSY;   /* MUTANT */\n")),
    only("f044_flush_loop_next_to_the_worker"), threaded=True,
    why="tl_flush reports TL_EBUSY when it leaves a compaction due, a status the header says it no longer gives; the "
        "loop next to the worker took TL_EBUSY from tl_flush as fine (f044_flush_loop_next_to_the_worker)")
_F233 = only("f233_bounded_reads_drop_as_many_records_after_another_window_is_compacted")
_SKIP = "                if (next_ts > rec.ts) {\n                    tl_kmerge_iter_seek(it->merge, next_ts);\n                }\n"
mut("F-343-no-skip", "core", "killed",
    ("core/src/query/tl_filter.c", "            if (tl_kmerge_iter_can_skip(it->merge, tomb_seq)) {",
     "            if (0 && tl_kmerge_iter_can_skip(it->merge, tomb_seq)) {   /* MUTANT */"), _F233,
    why="no read skips past a pending delete: every bounded read drops its 30,000 deleted records one by one, the "
        "same number in each state, which F-233's equal-drops check took as fine "
        "(f233_bounded_reads_drop_as_many_records_after_another_window_is_compacted)")
mut("F-343-skip-leaks", "core", "killed",
    ("core/src/query/tl_filter.c", _SKIP,
     _SKIP.replace("next_ts);\n", "next_ts);\n                    *out = rec;   /* MUTANT */\n                    return TL_OK;\n")),
    _F233,
    why="the skip returns the deleted record it skips from: a read shows a deleted row, which F-233's count of "
        "expected rows did not see (f233_bounded_reads_drop_as_many_records_after_another_window_is_compacted)")
mut("F-343-select-newest", "core", "killed",
    (CMP, "        tl_segment_t* seg = tl_manifest_l0_get(m, i);\n",
     "        tl_segment_t* seg = tl_manifest_l0_get(m, n_l0 - 1 - i);   /* MUTANT: newest first */\n"),
    only("f350_capped_compaction_keeps_a_delete_past_half_the_generation_range"),
    why="a capped compaction step takes the newest L0 segment first, not the oldest: it retires a delete alone and "
        "the rows it covers come back; f197's wrap test passes it "
        "(f350_capped_compaction_keeps_a_delete_past_half_the_generation_range)")
mut("F-343-fork-late-worker", "core", "killed",
    (TL, "    if (tl->owner_pid != tl_process_id()) {\n        return;\n    }\n",
     "    if (tl->owner_pid != tl_process_id()) {\n        tl_cond_destroy(&tl->maint_cond);   /* MUTANT */\n"
     "        return;\n    }\n"),
    (TL, "    tl_timelog_t* tl = (tl_timelog_t*)arg;\n    /* One streak per operation",
     "    tl_timelog_t* tl = (tl_timelog_t*)arg;\n    tl_sleep_ms(100);   /* MUTANT: the worker reaches its wait late */\n"
     "    /* One streak per operation"),
    only("f030_fork_child_close_does_not_hang"), threaded=True,
    why="a fork child's tl_close destroys the worker's condvar, v1.4.0's hang, and the worker reaches its wait 100 ms "
        "late: the fork test slept 50 ms for that wait and saw no waiter (f030_fork_child_close_does_not_hang)")

# ---- unit C3 (F-340, F-351, F-352): the core lenses' claims on Codex's second board --------------------------------
_BATCH_GUARD = ("    if (tl__alloc_would_overflow(n, sizeof(tl_record_t))) {\n        return TL_EOVERFLOW;   /* no array "
                "holds n records: refused before the scan reads one */\n    }\n")
mut("F-351-batch-scan-first", "core", "killed",
    (TL, _BATCH_GUARD, ""),
    only("f351_batch_count_past_size_max_is_eoverflow"),
    why="tl_append_batch scans a count past SIZE_MAX/16 for TL_TS_MAX before it refuses it: the scan reads past the "
        "caller's array, 3cc6b7d's crash (f351_batch_count_past_size_max_is_eoverflow)")
mut("F-340-last-window-skipped", "core", "killed",
    (CMP, "        if (w_unbounded && w_start == w_end) {\n            break;\n",
     "        if (w_unbounded) {   /* MUTANT */\n            break;\n"),
    only("f340_delete_debt_counts_the_last_window"),
    why="the delete-debt loop leaves out the last window of the range again: a delete of all of it reads debt 0 and "
        "never triggers a compaction (f340_delete_debt_counts_the_last_window)")
_RATIO = "        double ratio = (double)covered / (double)((uint64_t)w_end - (uint64_t)w_start);\n"
mut("F-340-last-window-plus-one", "core", "killed",
    (CMP, _RATIO, _RATIO.replace("w_start);", "w_start + w_unbounded);   /* MUTANT */")),
    only("f340_delete_debt_counts_the_last_window"),
    why="unit C3's plant: the last window counts TL_TS_MAX as a tick of its own, so a delete of all 7 of its ticks "
        "reads 7/8 and one of 3 reads 3/8 (f340_delete_debt_counts_the_last_window)")
_F352 = only("f352_a_finished_l1_source_does_not_stop_a_skip", "f352_an_l1_segment_the_read_is_inside_does_not_stop_a_skip")
_STOP = "            tl_segment_iter_init(&si, seg, ts, *target, !bounded);\n"
mut("F-352-stop-at-min-ts", "core", "killed",
    (_MI, _STOP + "            if (tl_segment_iter_next(&si, &first) == TL_OK) {\n                *target = first.ts;\n",
     _STOP + "            if (tl_segment_iter_next(&si, &first) == TL_OK || 1) {   /* MUTANT */\n"
     "                *target = TL_MAX(seg->min_ts, ts);\n"),
    _F352,
    why="a skip stops at an L1 segment as new as the delete at max(min_ts, ts), as at 9bace75: once the read is inside "
        "the segment or past its end, every deleted record is dropped one by one (the two f352 tests)")
mut("F-352-stop-search-from-min-ts", "core", "killed",
    (_MI, _STOP, _STOP.replace("seg, ts,", "seg, seg->min_ts,   /* MUTANT */")),
    _F352,
    why="unit C3's plant: the stop's search starts at the segment's first record, behind the read, and stops every "
        "skip there (the two f352 tests)")
mut("F-352-stop-past-the-skip", "core", "killed",
    (_MI, _STOP, _STOP.replace("!bounded);", "bounded);   /* MUTANT: the search runs past a bounded skip */")),
    only("f352_an_l1_segment_the_read_is_inside_does_not_stop_a_skip"),
    why="unit C3's verifier plant V3: the stop's search runs to +inf on a bounded skip, finds the L1 segment's next "
        "record, 100,005, past the skip's end, and the seek passes the older L0 segment's live row 100,001 "
        "(f352_an_l1_segment_the_read_is_inside_does_not_stop_a_skip)")
_ABOVE = ("        *out_start = TL_TS_MAX;\n        *out_end = TL_TS_MAX;\n        *end_unbounded = false;\n"
          "        return;\n    }\n    int64_t start")
mut("F-351-window-above-unbounded", "core", "killed",
    ("core/src/storage/tl_window.c", _ABOVE, _ABOVE.replace("= false;", "= true;   /* MUTANT */")),
    only("f351_window_above_the_range_is_empty"),
    why="an id past the last window's reads as [TL_TS_MAX, +inf) again, a window no timestamp has "
        "(f351_window_above_the_range_is_empty)")
_CAP = "        if (ctx->input_l0_len > 0 && (windows_exceed || bytes_exceed)) {\n            break;\n"
mut("F-350-select-past-a-cap", "core", "killed",
    (CMP, _CAP, _CAP.replace("break;", "continue;   /* MUTANT: skip a segment over a cap, try the next */")),
    only("f350_capped_selection_takes_an_l0_prefix"),
    why="a capped step's selection skips an L0 segment over its byte cap and takes a later one: it merges a delete "
        "without the rows under it, retires it, and the 2,000 rows read back; C2a's verifier plant P3, killed then by "
        "one oracle seed only (f350_capped_selection_takes_an_l0_prefix)")
# ---- unit FIN-WRITE (F-333, F-331, F-338, F-336, F-327): the write paths in C ---------------------------------------
_COPY = "        records[i].ts = (tl_ts_t)((const int64_t*)ts_view.buf)[i];\n    }\n    PyBuffer_Release(&ts_view);\n"
mut("F-333-buffer-held", "py", "killed",
    (PYT, _COPY, _COPY.replace("    PyBuffer_Release(&ts_view);\n", "")),
    (PYT, "        records[i].handle = tl_py_handle_encode(obj);\n    }\n",
     "        records[i].handle = tl_py_handle_encode(obj);\n    }\n    PyBuffer_Release(&ts_view);   /* MUTANT */\n"),
    why="bulk_append() holds the timestamps buffer again while mostly_ordered's __bool__, the facade's default and a "
        "warning hook run, as before F-333: code there that resizes the exporter frees what it reads "
        "(test_f333_bulk_append_gives_the_buffer_back_before_the_callers_code_runs)")
_F338_RANGE = "    if (t1_ll < t2_ll && (tl_py_unit_check(self, t1_ll, 0) < 0 ||\n"
mut("F-338-range", "py", "killed",
    (PYT, _F338_RANGE, "    if (0 && t1_ll < t2_ll && (tl_py_unit_check(self, t1_ll, 0) < 0 ||   /* MUTANT */\n"),
    why="delete_range() checks no bound, so delete(), del log[...] and a range in ns delete unwarned "
        "(test_f338_a_doubtful_delete_bound_warns_once_at_the_callers_line)")
mut("F-338-before", "py", "killed",
    (PYT, "    if (cutoff_ll != (long long)TL_TS_MAX && tl_py_unit_check(self, cutoff_ll, 0) < 0) {\n",
     "    if (0) {   /* MUTANT: the cutoff is not checked */\n"),
    why="delete_before() and cutoff() in ns remove every row unwarned "
        "(test_f338_a_doubtful_delete_bound_warns_once_at_the_callers_line)")
mut("F-338-caller-level", "py", "killed",
    (PYT, "        f = back;\n        level++;\n", "        f = back;   /* MUTANT: no facade frame skipped */\n"),
    why="the warning of delete(), cutoff() and del log[...] names a line in timelog/__init__.py, not the caller's "
        "(test_f338_a_doubtful_delete_bound_warns_once_at_the_callers_line)")
mut("F-338-open-end", "py", "killed",
    (PYT, "                          (t2_ll != (long long)TL_TS_MAX && tl_py_unit_check(self, t2_ll, 0) < 0))) {\n",
     "                          tl_py_unit_check(self, t2_ll, 0) < 0)) {   /* MUTANT: TL_TS_MAX as an end warns */\n"),
    why="del log[a:], the open end TL_TS_MAX, warns and spends the hint "
        "(test_f338_no_hint_for_an_open_end_the_sentinel_or_an_empty_range)")
mut("F-336-drain", "py", "killed",
    (PYT, "    if (tl_py_retired_queue_len(hctx) > 0 && PyErr_CheckSignals() < 0) {\n",
     "    if (0) {   /* MUTANT: the drain runs with a Ctrl-C pending */\n"),
    why="a Ctrl-C pending as append(), log[ts] = obj, bulk_append() or a delete ends is taken by a retired payload's "
        "__del__, printed and lost (test_f336_a_write_raises_a_pending_ctrl_c_before_it_frees_payloads)")
mut("F-336-extend", "py", "killed",
    (PYT, "        if (drain_now && tl_py_write_drain(hctx) < 0) {\n",
     "        if (drain_now && (tl_py_drain_retired(hctx, 0), 0)) {   /* MUTANT: the drain runs with a Ctrl-C pending */\n"),
    why="a Ctrl-C pending as the raw extend() of a list ends, or as the last chunk of extend()'s stream is stored, is "
        "taken by a retired payload's __del__, printed and lost "
        "(test_f336_a_write_raises_a_pending_ctrl_c_before_it_frees_payloads)")
mut("F-327-digits-c", "py", "killed",
    (PYT, "            if (PyLong_AsDouble(idx) == -1.0 && PyErr_Occurred()) {\n",
     "            if (0) {   /* MUTANT: every int is printed */\n"),
    why="append(10**5000, obj) raises CPython's ValueError for the digit limit in place of OverflowError "
        "(test_f327_an_int_too_long_to_print_raises_overflow_error)")
mut("F-327-digits-py", "py", "killed",
    ("python/timelog/_api.py",
     "        try:\n            float(ts)\n",
     "        try:\n            pass   # MUTANT: every int is printed\n"),
    why="delete(10**5000) and extend([(10**5000, obj)]) raise CPython's ValueError for the digit limit, and "
        "insert_on_error=True raises where it skips (test_f327_an_int_too_long_to_print_raises_overflow_error)")
mut("F-327-floor", "py", "killed",
    (PYT, "    if (*ts < floor) {\n        Py_DECREF(pair);\n",
     "    if (0) {   /* MUTANT: the raw extend() stores a row below the floor */\n        Py_DECREF(pair);\n"),
    why="_timelog.Timelog.extend(log, [(9, obj)]) under min_ts=10 stores the row "
        "(test_f327_the_raw_extend_checks_the_min_ts_floor)")
mut("F-298-parse-floor", "py", "killed",   # merge 2, owed item 15: the stream's rows meet the floor it read
    (PYT, "        int prc = tl_py_parse_pair(self, item, floor0, &ts_ll, &obj);  /* obj: new reference */\n",
     "        int prc = tl_py_parse_pair(self, item, tl_py_floor_now(self), &ts_ll, &obj);"
     "  /* MUTANT: the floor now */\n"),
    why="after a reopen with a higher min_ts, a row of extend()'s stream below it raises the parse's ValueError, which "
        "names no rule, in place of the next commit's TimelogError "
        "(test_f298_a_reopen_s_higher_floor_meets_the_commit_check_not_a_row_check)")
mut("F-298-parse-reopened", "py", "killed",   # merge 2, owed item 17 b: fin-ext's N1 in the C parse
    (PYT, "        if (tl_py_floor_now(self) != floor) {\n            return -2;\n",
     "        if (0) {   /* MUTANT: the row's ValueError names the call's floor after a reopen */\n"
     "            return -2;\n"),
    why="the raw extend() of an iterator that reopens the log with a lower min_ts, then gives a row between the two "
        "floors, raises the ValueError of a floor the log no longer has, in place of the F-298 TimelogError "
        "(test_f298_a_raw_extend_whose_input_lowers_the_floor_fails_at_a_row_between_the_floors)")
# merge 2, owed item 17 b: the raw extend() of a list reads one floor a call and checks for a reopen at its commit
_F298R = "test_f298_the_raw_extend_of_a_list_whose_row_reopens_with_another_floor_stores_nothing"
mut("F-298-list-commit", "py", "killed",
    (PYT, "            reopened = tl_py_reopened_locked(self, &opens, floor0);"
     "   /* F-298: a row's code reopened the log */\n",
     "            reopened = (tl_py_reopened_locked(self, &opens, floor0), 0);"
     "   /* MUTANT: the reopen goes unseen */\n"),
    kills=rf"{_F298R}(\[raised(_with_rows_below_it)?-(list|tuple)\]|$)", why="the raw extend() of a list whose row "
    f"reopens the log with min_ts=100 stores its rows, checked against the old floor, 100 below the new one, and "
    f"returns ({_F298R})")
mut("F-298-list-floor", "py", "killed",
    (PYT, "            int prc = tl_py_parse_pair(self, PyTuple_GET_ITEM(seq, i), floor0, &ts_ll, &obj);\n",
     "            int prc = tl_py_parse_pair(self, PyTuple_GET_ITEM(seq, i), tl_py_floor_now(self), &ts_ll, &obj);"
     "   /* MUTANT */\n"),
    kills=rf"{_F298R}(\[raised_with_rows_below_it-(list|tuple)\]|$)", why="the raw extend() of a list checks the "
    f"rows after a reopen with min_ts=100 against the new floor: the first below it raises its ValueError, in place of "
    f"the F-298 TimelogError ({_F298R})")
mut("F-338-walk-error", "py", "killed",
    (PYT, "        if (back == NULL && PyErr_Occurred()) {\n",
     "        if (0) {   /* MUTANT: the walk goes on with its MemoryError set */\n"),
    why="one failed allocation in the delete hint's frame walk leaves a MemoryError set under the warning: SystemError "
        "on 3.13, a fatal error on a debug build (test_f338_the_hints_frame_walk_keeps_a_failed_allocation_a_memory_error)")


def failures(out: str, rc: int) -> list[str]:
    """Every failure a run names, in this order: pytest FAILED, ERROR and SUBFAILED ids (-rfE; an oracle run writes its
    own FAILED line), the C runner's tests that printed no PASSED (they failed or died), the binding C tests' FAIL and
    the name with no result, ctest failures, the test frames of a crash or a pytest-timeout dump. With none of them: a C
    or CPython assertion or a sanitizer error (a crash in a dealloc after the test frame is gone), else the exit status
    and the last line. A name that a timeout ended ends with TIMED_OUT."""
    found = [n + why * n.startswith("durability:")   # the harness names a check by its words: the line stays whole
             + TIMED_OUT * bool(re.search("TimeoutExpired|hung|outlived its own", why))
             for n, why in re.findall(r"^(?:FAILED|ERROR) (\S+)(.*)", out, re.M)]
    found += re.findall(r"^SUBFAILED.*? (\S+::\S+)", out, re.M)
    found += [n + TIMED_OUT * ("TIMEOUT" in body)
              for n, body in re.findall(r"Running: (\S+) \.\.\. (.*?)(?=  Running: |\Z)", out, re.S) if "PASSED" not in body]
    found += [n for n, word in re.findall(r"^ +(\w+)\.\.\.(?:(?!\.\.\. ).)*?(PASS|FAIL|\Z|(?=\.\.\. ))", out, re.M | re.S)
              if word != "PASS"]  # a name that reaches the next "... " (a test's, a ctest line's) unanswered died
    found += [n + TIMED_OUT * (how == "Timeout") for n, how in re.findall(r"^\s*\d+ - (\S+) \(([^)]*)\)", out, re.M)]
    hang = bool(re.search(r"^\+{3,} Timeout \+{3,}", out, re.M))
    found += ["::".join(m) + TIMED_OUT * hang
              for m in re.findall(r'File "[^"]*/(test_\w+\.py)", line \d+,? in (test_\w+)', out)]
    if not found:
        m = re.search(r"^(.*(?:ASSERT FAILED|: Assertion .* failed|ERROR: \w+Sanitizer).*)$", out, re.M)
        lines = [ln.strip() for ln in out.splitlines() if ln.strip() and not ln.startswith("$ ")]
        found = [(m.group(1) if m else f"rc={rc}" + (f": {lines[-1]}" if lines else "")) + TIMED_OUT * (rc == 124)]
    return found


def row_ok(r: dict) -> bool:
    """A row met its expectation (F-227)."""
    if r["result"] in ("SKIP", "NOANCHOR"):
        return True
    if r["expect"] != "killed":
        return r["result"] == "SURVIVED"
    # accept: a named test's hang, or any failure of a row with no killer (a control); never another test's failure
    return r["result"] == "KILLED" or (bool(r["accept"]) and (r["result"] == "TIMEOUT" or not r.get("kills")))


class Suite:
    def __init__(self, name: str, a: argparse.Namespace):
        key, self.env = SUITES[name]
        self.name, self.a = name, a
        self.py = (os.environ.get("TL_PY_" + key) or (sys.executable if key == "313" else "")) if key else None
        self.dir = a.work / name
        self.tree, self.bd = self.dir / "tree", self.dir / "build"
        self.timeout = PRISTINE_TIMEOUT

    def setup(self, files: list[str]) -> None:
        shutil.rmtree(self.dir, ignore_errors=True)
        for log in ("configure", "pristine"):  # fresh logs: they were appended across runs of one --work dir
            (self.a.work / "logs" / f"{self.name}-{log}.log").write_text("")
        for rel in files:
            src = self.a.src / rel
            if src.is_file():
                (self.tree / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, self.tree / rel, follow_symlinks=False)
        if self.name == "ci":  # the CI gates scan what git tracks: the copy becomes a git tree, nothing to configure
            for cmd in (["git", "init", "-q"], ["git", "add", "-A", "-f"]):
                if run(cmd, self.a.work / "logs" / f"{self.name}-configure.log", cwd=self.tree)[0]:
                    raise RuntimeError("ci: git init of the private tree failed")
            return
        on = lambda b: "ON" if b else "OFF"  # noqa: E731
        core = self.name in ("core", "core-san", "core-tsan", "oracle", "enum", "lf")
        python = not core and self.name != "consumer"
        san = {"core-san": "address-undefined", "core-tsan": "thread", "py-tsanft": "thread",
               "py-san": "address-undefined"}.get(self.name, "none")
        debug = core or self.name == "py-san"
        btype = "RelWithDebInfo" if san == "thread" else "Debug" if debug else "Release"  # TSan skips Release builds
        cfg = ["cmake", "-S", self.tree, "-B", self.bd, f"-DCMAKE_BUILD_TYPE={btype}",
               f"-DTIMELOG_SANITIZER={san}", "-DTIMELOG_BUILD_DEMOS=OFF",
               f"-DTIMELOG_BUILD_CORE_TESTS={on(self.name in ('core', 'core-san', 'core-tsan'))}",
               f"-DTIMELOG_BUILD_PYTHON={on(python)}", f"-DTIMELOG_BUILD_PY_TESTS={on(self.name in ('py', 'py-san'))}",
               f"-DTIMELOG_STAGE_PYTHON_MODULE={on(python)}"]  # the private tree's python/ is the package
        if self.py:
            cfg.append(f"-DPython3_EXECUTABLE={self.py}")
        if self.name in ("py-ft-hooks", "py-hooks", *DURABILITY):  # the test seams; wheels never define them
            cfg.append("-DCMAKE_C_FLAGS=-DTL_PY_MODULE_TEST_HOOKS")
        if self.name in DURABILITY:  # a reused row's mutant can draw a Release-only warning: it must still build
            cfg.append("-DTIMELOG_STRICT_WARNINGS=OFF")
        if self.name == "oracle":  # F-102, F-049: compile-time values within reach of a log, as in the oracle leg
            cfg.append(f"-DCMAKE_C_FLAGS={ORACLE_CFLAGS}")
        if self.name == "enum":  # F-261: the small build
            cfg.append(f"-DCMAKE_C_FLAGS={ENUM_CFLAGS}")
        if self.name == "lf":  # F-261: as the fuzz leg builds lf_ops, which found its seeds
            cfg += [f"-DCMAKE_C_COMPILER={shutil.which('clang-18') or shutil.which('clang') or 'clang'}",
                    f"-DCMAKE_C_FLAGS=-fsanitize=fuzzer-no-link {ORACLE_CFLAGS}"]
        if run(self.wrap(cfg), self.a.work / "logs" / f"{self.name}-configure.log", timeout=1800)[0]:
            raise RuntimeError(f"{self.name}: cmake configure failed")

    def wrap(self, cmd: list) -> list:
        """The TSan interpreter needs ASLR off (setarch -R) and no ld.so.preload; cmake runs it too."""
        if self.name != "py-tsanft":
            return cmd
        from validate_matrix import nopreload  # same directory
        return nopreload(["setarch", "-R", *cmd])

    def build(self, log: Path) -> int:
        if self.name == "ci":
            return 0
        target = {"core": ["--target", "test_timelog"], "core-san": ["--target", "test_timelog"],
                  "core-tsan": ["--target", "test_timelog"],
                  "oracle": ["--target", "oracle_diff_model", "oracle_fuzz_ops"], "consumer": ["--target", "timelog"],
                  "enum": ["--target", "oracle_enum_ops"], "lf": ["--target", "oracle_lf_ops"],
                  "py-san": ["--target", "test_py_handle"]}
        return run(self.wrap(["cmake", "--build", self.bd, "-j", self.a.jobs, *target.get(self.name, [])]), log,
                   timeout=1800)[0]

    def test(self, log: Path, stop: bool = True) -> int:
        """Run the suite, up to its first failure when stop (pytest -x, ctest before pytest, the oracle's runs)."""
        to = self.timeout
        if self.name == "core":
            return run([self.bd / "test_timelog"], log, timeout=to)[0]
        if self.name in ("core-san", "core-tsan"):  # bare ctest: the entries' own environment is under test
            aslr_off = ["setarch", "-R"] if self.name == "core-tsan" else []
            return run(nopreload([*aslr_off, "ctest", "--test-dir", self.bd, "-L", "core_group", "-j", self.a.jobs,
                                  "--output-on-failure", "--no-tests=error"]), log, env=self.env, timeout=to)[0]
        if self.name == "py-san":
            return run(nopreload(["ctest", "--test-dir", self.bd, "-R", "^py_handle_tests$", "--output-on-failure",
                                  "--no-tests=error", "--timeout", "300"]), log, env=self.env, timeout=to)[0]
        failed = 0
        if self.name in ("oracle", "enum", "lf"):
            for c in {"oracle": ORACLE_RUNS, "enum": ENUM_RUNS, "lf": LF_RUNS}[self.name]:
                seeds = self.tree / "core" / "tests" / "oracle" / "lf_seeds"
                args = sorted(seeds.iterdir()) if c[1:] == ["lf_seeds"] else c[1:]
                rc = run([self.bd / c[0], *args], log, timeout=to)[0]
                if rc:
                    with open(log, "a") as f:
                        f.write(f"\nFAILED {':'.join(map(str, c))}{' - hung' if rc in (124, -9) else ''}\n")
                    failed = failed or rc
                    if stop:
                        break
            return failed
        pytest = [self.py, "-m", "pytest", "-q", "-rfE", "--capture=sys", "-p", "no:cacheprovider"]
        if self.name == "ci":
            return run([*pytest, "demo/tests/test_ci_harnesses.py"], log, env={"PYTHONDONTWRITEBYTECODE": "1"},
                       cwd=self.tree, timeout=to)[0]
        if self.name == "consumer":  # the tests-pr step's script
            smoke = self.tree / "core" / "tests" / "consumer" / "smoke.py"
            return run([sys.executable, smoke, self.bd, self.dir / "smoke"], log, timeout=to)[0]
        if self.name == "py":
            failed = run(["ctest", "--test-dir", self.bd, "--output-on-failure", "--timeout", 300], log, timeout=to)[0]
            if failed and stop:
                return failed
        env = {**self.env, "PYTHONPATH": str(self.tree / "python"), "PYTHONDONTWRITEBYTECODE": "1",
               "COLUMNS": "300"}  # -rfE keeps a failure's reason: TimeoutExpired
        if self.name in DURABILITY:  # the harness's programs by seed, up to the first that fails; then its floors
            modes, n = DURABILITY[self.name]
            return run([self.py, "demo/ci/durability.py", "--first", "1", "--count", n, "--modes", modes, "--floors",
                        *["--stop"] * stop], log, env=env, cwd=self.tree, timeout=to)[0]
        if self.name == "py-tsanft":  # exitcode=0: a counted report (below) fails the run even when pytest passes
            env["TSAN_OPTIONS"] = "halt_on_error=0:exitcode=0:second_deadlock_stack=1:report_signal_unsafe=0"
        runs = {"py": [["python/tests"], ["demo/tests", "--ignore=demo/tests/test_correctness_ci.py"]],  # e2e runs it
                "e2e": [["demo/tests/test_correctness_ci.py"]],
                "py-ft-hooks": [["python/tests/test_ft_deadlocks.py", "python/tests/test_concurrency_stalls.py", F211_RACE]],
                "py-hooks": [["python/tests/test_ft_deadlocks.py", "python/tests/test_concurrency_stalls.py", F211_RACE]],
                "py-tsanft": [["python/tests/test_freethreaded_stress.py", "-k", "f177"]]}
        for tests in runs.get(self.name, [["python/tests"]]):
            rc, out = run(self.wrap([*pytest, *["-x"] * stop, "--timeout=120", "--timeout-method=thread", *tests]), log,
                          env=env, cwd=self.tree, timeout=to)
            failed = failed or rc
            if rc and stop:  # --timeout-method=thread: ends C deadlocks
                return rc
            if self.name == "py-tsanft" and tsan_findings([out], stock=False)[0]:  # --capture=sys: reports in out
                return 66
        return failed

    def attempt(self, log: Path, kills: str = ".") -> tuple[str, str]:
        """One run of the suite: its status ('' when nothing failed) and the failure that gives it. A suite that stopped
        at another test's failure runs again to the end: the named test may fail too."""
        def named() -> tuple[str, str]:  # (the first failure, the first that kills names) in what the run logged
            names = failures(log.read_bytes()[start:].decode(errors="replace"), rc)
            return names[0], next((n for n in names if kills and re.search(kills, n)), "")

        start = log.stat().st_size
        rc = self.test(log)
        if not rc:
            return "", ""
        first, hit = named()
        if kills and not hit and rc != 124 and self.name in STOPS:
            start = log.stat().st_size
            rc = self.test(log, stop=False)
            hit = named()[1] if rc else ""
        name = hit or first
        if kills and not hit and rc != 124:  # another test's failure, timed out or not, says nothing about this row
            return "KILLED-OTHER", name
        cut = not hit and rc == 124  # the driver cut the run off, the first or the one run again, and no named test spoke
        return "TIMEOUT" if cut or name.endswith(TIMED_OUT) else "KILLED" if hit else "KILLED-OTHER", name

    def run(self, rows: list[dict], files: list[str]) -> None:
        logs = self.a.work / "logs"
        if self.py == "" or (self.py and not Path(self.py).exists()):
            for r in rows:
                r["result"] = "SKIP"
            print(f"[{self.name}] SKIP: interpreter TL_PY_{SUITES[self.name][0]} not set", flush=True)
            return
        try:
            self.setup(files)
        except RuntimeError as e:
            for r in rows:
                r["result"] = "ERROR"
            print(f"[{self.name}] {e}", flush=True)
            return
        base = logs / f"{self.name}-pristine.log"
        if self.build(base):
            why = "the build"
        else:
            t0, why = time.monotonic(), self.attempt(base)[1]
            if why:  # one flaky test must not turn every row of the suite into an ERROR
                print(f"[{self.name}] pristine run failed ({why}), retrying once", flush=True)
                t0, why = time.monotonic(), self.attempt(base)[1]
        if why:
            for r in rows:
                r["result"] = "ERROR"
            print(f"[{self.name}] pristine suite fails ({why}), see {base}", flush=True)
            return
        self.timeout = max(600, 3 * round(time.monotonic() - t0))
        for r in rows:
            r["log"] = str(logs / f"{self.name}-{r['name']}.log")
            log, orig, t = Path(r["log"]), {}, time.monotonic()
            log.write_text(f"{r['name']} [{self.name}] {r['why']}\n")
            try:
                for rel, old, new in r["edits"]:
                    p = self.tree / rel
                    orig.setdefault(rel, p.read_text())
                    p.write_text(p.read_text().replace(old, new))
                if self.build(log):
                    # the compiler's own errors: not the row's why= above them, nor the source lines they echo
                    text = unquote("\n".join(re.findall(r"^(?:\S+:\d+:\d+: )?(?:fatal )?error: .*", log.read_text(errors="replace"), re.M)))
                    expected = r["build_kills"] and unquote(r["build_kills"]) in text
                    r["result"], r["killer"] = ("KILLED", f"build: {r['build_kills']}") if expected else ("ERROR", "")
                else:
                    n = max(self.a.repeat, 3 if r["threaded"] and r["expect"] == "killed" else 1)
                    named = r["kills"] if r["expect"] == "killed" else "."  # any kill surprises a row expected to survive
                    runs = [self.attempt(log, named) for _ in range(n)]
                    if n == 1 and runs[0][0] and r["expect"] != "killed":
                        runs.append(self.attempt(log, "."))  # a surprising kill must reproduce
                    kills = [k for k, _ in runs]
                    r["runs"] = f"{sum(map(bool, kills))}/{len(runs)}"
                    r["result"] = next((s for s in ("TIMEOUT", "KILLED-OTHER") if s in kills), "KILLED") if all(kills) else "SURVIVED"
                    r["killer"] = (dict(runs).get(r["result"]) or next((w for k, w in runs if k), ""))[:160]
            finally:
                for rel, text in orig.items():  # rewrite, never copy back: a fresh mtime forces the rebuild
                    (self.tree / rel).write_text(text)
            r["seconds"] = round(time.monotonic() - t, 1)
            print(f"[{self.name}] {r['name']}: {r['result']} {r.get('runs', '')} (expect {r['expect']}, "
                  f"{r['seconds']} s){', first kill: ' + r['killer'] if r.get('killer') else ''}", flush=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--work", type=Path, required=True, help="scratch dir: private trees, builds, logs, results")
    ap.add_argument("--src", type=Path, default=SRC, help="git checkout under test (default: this one)")
    ap.add_argument("--only", default="", help="comma list of row names")
    ap.add_argument("--suites", default="", help="comma list of suites (a power run of one layer); default every suite")
    ap.add_argument("--skip-unanchored", action="store_true",
                    help="report rows whose anchor is not found once as NOANCHOR instead of failing (older trees)")
    ap.add_argument("--jobs", default=JOBS, help="build jobs per suite")
    ap.add_argument("--parallel", type=int, default=min(4, max(1, len(os.sched_getaffinity(0)) // 4)),
                    help="suites at once (default: a quarter of the CPUs, at most 4)")
    ap.add_argument("--repeat", type=int, default=1, help="run each row N times; KILLED only if every run kills it")
    a = ap.parse_args()
    kill_live_on_signals()  # a matrix timeout must reach the suites, each in a session of its own
    a.work, a.src = a.work.resolve(), a.src.resolve()
    (a.work / "logs").mkdir(parents=True, exist_ok=True)
    only, suites = [n for n in a.only.split(",") if n], [n for n in a.suites.split(",") if n]
    if set(only) - {r["name"] for r in ROWS} or set(suites) - set(SUITES):
        ap.error(f"unknown rows or suites: {sorted(set(only) - {r['name'] for r in ROWS})} {sorted(set(suites) - set(SUITES))}")
    rows = [dict(r) for r in ROWS if (not only or r["name"] in only) and (not suites or r["suite"] in suites)]
    only = only or [r["name"] for r in rows if suites]   # a --suites run is a selection too (revert_check refuses it)
    files = subprocess.run(["git", "-C", a.src, "ls-files", "-z"], capture_output=True, text=True,
                           check=True).stdout.split("\0")
    if not any(f.startswith("lab/") for f in files):  # the private lab is not in this tree (strip_lab.py): nothing to plant
        kept = [r for r in rows if not any(rel.startswith("lab/") for rel, _, _ in r["edits"])]
        print(f"no lab/ in this tree: {len(rows) - len(kept)} rows that plant there dropped", flush=True)
        rows = kept
    bad = []
    for r in rows:  # every anchor exactly once, checked on the pristine tree before anything is built
        counts = [(a.src / rel).read_text().count(old) if (a.src / rel).is_file() else 0 for rel, old, _ in r["edits"]]
        if counts != [1] * len(counts):
            r["result"], r["why"] = "NOANCHOR", f"{r['why']} (anchor counts {counts})"
            bad.append(f"{r['name']} [{r['suite']}]: anchor counts {counts}")
    if bad and not a.skip_unanchored:
        print("anchors not found exactly once:\n  " + "\n  ".join(bad), file=sys.stderr)
        return 2
    slot = heavy_slot(a.work)  # noqa: F841 (held until exit)
    t0 = time.monotonic()
    by_suite: dict[str, list[dict]] = {}
    for r in rows:
        if "result" not in r:
            by_suite.setdefault(r["suite"], []).append(r)
    with cf.ThreadPoolExecutor(a.parallel) as ex:
        for f in [ex.submit(Suite(s, a).run, rs, files) for s, rs in by_suite.items()]:
            f.result()
    for r in rows:
        r["ok"] = row_ok(r)
        r.pop("edits")
    n = lambda *res: sum(r["result"] in res for r in rows)  # noqa: E731
    differ = [r for r in rows if r["result"] in ("KILLED", "KILLED-OTHER", "TIMEOUT", "SURVIVED") and not r["ok"]]
    line = (f"mutants: {len(rows)} rows, {n('KILLED')} killed + {n('KILLED-OTHER')} killed by another test + "
            f"{n('TIMEOUT')} timed out + {n('SURVIVED')} survived, "
            f"{len(rows) - len(differ) - n('ERROR', 'SKIP', 'NOANCHOR')} as expected, {len(differ)} differ, "
            f"{n('ERROR')} errors, {n('SKIP')} skipped, {n('NOANCHOR')} unanchored, {round(time.monotonic() - t0)} s")
    head = subprocess.run(["git", "-C", a.src, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "-C", a.src, "status", "--porcelain", "--untracked-files=no"], capture_output=True,
                           text=True).stdout.strip()
    (a.work / "mutants.json").write_text(json.dumps({"src": str(a.src), "head": head + ("+dirty" if dirty else ""),
                                                     "repeat": a.repeat, "only": only, "summary": line, "rows": rows},
                                                    indent=1))  # revert_check.py refuses a summary of --only rows
    md = [f"# Mutation ratchet: {a.src} at {head[:9]}{'+dirty' if dirty else ''}", "", line, "",
          "| Row | Suite | Expect | Result | Kills | OK | s | First kill | Mutant |", "|" + "---|" * 9]
    md += [f"| {r['name']} | {r['suite']} | {r['expect']} | {r['result']} | {r.get('runs', '')} | "
           f"{('yes, accepted: ' + r['accept'] if r['accept'] and r['result'] != 'KILLED' else 'yes') if r['ok'] else '**NO**'} | "
           f"{r.get('seconds', '')} | {r.get('killer', '').replace('|', '/')} | {r['why']} |"
           for r in rows]
    (a.work / "mutants.md").write_text("\n".join(md) + "\n")
    for r in differ:
        print(f"DIFFERS: {r['name']} [{r['suite']}] expected {r['expect']}, got {r['result']} {r.get('runs', '')}"
              f"{', first kill: ' + r['killer'] if r.get('killer') else ''} ({r['log']})")
    print(line)
    return 2 if n("ERROR") else (1 if differ else 0)


if __name__ == "__main__":
    sys.exit(main())
