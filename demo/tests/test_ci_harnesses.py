#!/usr/bin/env python3
"""Tests for the CI gate scripts in demo/ci. They need no built extension."""

from __future__ import annotations

import argparse
import contextlib
import io
import itertools
import json
import math
import os
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import time
import tomllib
import types
import unittest
import zipfile
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[2]
CI = REPO_ROOT / "demo" / "ci"
sys.path.insert(0, str(CI))
sys.path.insert(1, str(REPO_ROOT / "demo"))

import check_docs_consistency as docs_check  # noqa: E402
import check_layer_a_static as layer_a  # noqa: E402
import run_compat_baseline as compat  # noqa: E402

LINUX = sys.platform == "linux"
if LINUX:  # the matrix machinery uses fcntl, sched_getaffinity and process groups; CI also runs this file on Windows
    import validate_matrix as vm  # noqa: E402

# The eight lines v1.4.0's rules did not flag (F-145, review verifier verify-drift).
F145_SAMPLES = (
    "static PyObject* g_cached_empty_tuple = NULL;",
    "static PyObject *TimelogError;",  # a static exception object
    "    PyGILState_STATE gil = PyGILState_Ensure();",
    "    PyObject* mod = PyState_FindModule(&timelog_module);",
    "    return PyModule_Create(&timelog_module);",
    "static Py_ssize_t g_live_timelogs = 0;",  # a static mutable counter
    "static PyTypeObject TimelogType = {",
    "    {Py_mod_gil, Py_MOD_GIL_USED},",
)

# Lines of the same shape that the binding legitimately has.
F145_ALLOWED = (
    "static PyObject*",  # a function returning PyObject*, its name on the next line
    "static PyObject* tl_py_call(PyObject* self, PyObject* args)",
    "static int PyTimelog_init(PyObject* self, PyObject* args, PyObject* kwds)",
    "    return PyGILState_Check() ? PyInterpreterState_Get() : NULL;",  # py_handle.c
    "    PyTypeObject* tp = Py_TYPE(self);",
    '    static char* kwlist[] = {"iterable", "mostly_ordered", NULL};',
    'static const char* PAGESPAN_TS_FORMAT = "q";',
    "static struct PyModuleDef timelog_module = {",
    "    {Py_mod_gil, Py_MOD_GIL_NOT_USED},",
    "    PyObject* result = NULL;",  # a local: only a column-0 declaration is at file scope
    "PyObject* tl_py_dict_copy(PyObject* dict);",  # a prototype
)


def _git(root: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True)


class LayerAStaticCheckTests(unittest.TestCase):
    def test_f145_flags_each_review_sample(self) -> None:
        for line in F145_SAMPLES:
            with self.subTest(line=line):
                self.assertTrue(layer_a.scan_c_text("m.c", line + "\n"), "not flagged")

    def test_f145_flags_file_scope_and_static_pointers(self) -> None:
        # cp2b-a-1: the generic rules matched only lines that start with static
        for line in ("PyObject *g_cache = NULL;", "static tl_py_module_state_t *g_state = NULL;"):
            with self.subTest(line=line):
                self.assertTrue(layer_a.scan_c_text("m.c", line + "\n"), "not flagged")

    def test_f145_flags_column_0_typedef_and_thread_local_globals(self) -> None:
        # cp2b-v-2: the verifier's four lines passed (only Python object pointers were caught at column 0)
        for line in ("tl_py_module_state_t *g = NULL;", "int g = 0;", "static PyThread_type_lock g = NULL;",
                     "static _Thread_local PyObject *g;",
                     "static _Atomic(PyObject *) g;", "static _Atomic(tl_py_module_state_t *) g;"):  # bl-build-3
            with self.subTest(line=line):
                self.assertTrue(layer_a.scan_c_text("m.c", line + "\n"), "not flagged")
        # allowed: py_iter.c's two test failpoints (TL_PY_ITER_TEST_HOOKS only) and a column-0 prototype
        for line in ("volatile int tl_py_iter_fail_after_fetch_iternext = 0;",
                     "volatile int tl_py_iter_fail_after_fetch_next_batch = 0;", "int tl_py_count(PyObject* x);"):
            with self.subTest(line=line):
                self.assertEqual(layer_a.scan_c_text("bindings/cpython/src/py_iter.c", line + "\n"), [])

    def test_f145_allowed_lines_are_not_flagged(self) -> None:
        for line in F145_ALLOWED:
            with self.subTest(line=line):
                self.assertEqual(layer_a.scan_c_text("m.c", line + "\n"), [])

    def test_f145_reports_the_true_line_after_comments(self) -> None:
        text = (
            "/* A rationale comment may name PyTimelogError\n"
            " * over several lines.\n"
            " */\n"
            "    int ok; // PyTimelogError in a line comment\n"
            "    PyObject* e = PyTimelogError;\n"
        )
        lines = [v.split(":")[1] for v in layer_a.scan_c_text("m.c", text)]
        self.assertEqual(lines, ["5"])

    def test_f145_scans_tracked_files_only(self) -> None:
        tracked = ["README.md", "bindings/cpython/src/m.c", "benchmarks/notes.md", "docs/guide.md",
                   "docs/superpowers/plan.md", "python/timelog/__init__.py"]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for rel in [*tracked, "NOTES.md", "ideas-lab/idea.md"]:  # the last two stay untracked
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text("x\n", encoding="utf-8")
            _git(root, "init", "-q")
            _git(root, "add", *tracked)
            with mock.patch.object(layer_a, "ROOT", root):
                got = sorted(str(p).replace("\\", "/").removeprefix(root.as_posix() + "/")
                             for p in layer_a.iter_text_files())
        self.assertEqual(got, ["README.md", "bindings/cpython/src/m.c", "docs/guide.md",
                               "python/timelog/__init__.py"])

    def test_f001_core_lock_is_taken_only_by_the_macros(self) -> None:
        line = "    PyThread_acquire_lock(self->core_lock, 1);\n"  # an attached wait: F-001's deadlock
        self.assertTrue(layer_a.scan_c_text("bindings/cpython/src/py_timelog.c", line), "bypass not flagged")
        self.assertEqual(layer_a.scan_c_text("bindings/cpython/include/timelogpy/py_timelog.h", line), [])

    def test_f002_op_lock_is_taken_only_by_the_op_token_helpers(self) -> None:
        begin = "    PyThread_acquire_lock(self->op_lock, 1);\n"   # tl_py_begin_long_op_locked's one acquisition
        src = "bindings/cpython/src/py_timelog.c"
        self.assertEqual(layer_a.scan_c_text(src, begin), [])
        self.assertTrue(layer_a.scan_c_text(src, begin + begin), "a second attached op_lock wait not flagged")
        self.assertTrue(layer_a.scan_c_text("bindings/cpython/src/py_iter.c", begin), "an op_lock wait elsewhere passed")
        self.assertTrue(layer_a.scan_c_text(src, "    PyThread_acquire_lock(self->op_lock, 0);\n"), "try-lock passed")
        self.assertEqual(layer_a.scan_c_text("bindings/cpython/include/timelogpy/py_timelog.h", begin + begin), [])

    def test_f295_a_list_built_with_its_items_is_flagged(self) -> None:
        new = "    PyObject* list = PyList_New({});\n"   # free-threaded CPython crashes when a sized one cannot get its items
        helper = "#ifdef Py_GIL_DISABLED\n    n = 0;\n#endif\n    *cap = n;\n    return PyList_New(n);\n"   # tl_py_list_new's
        for bad in (new.format("1"), new.format("cap"), helper.replace("    n = 0;\n", ""), helper + new.format("n"),
                    '    notes = own != NULL ? Py_BuildValue("[O]", own) : NULL;\n',   # FO-2's first patch: PyList_New(1)
                    '    r = PyObject_CallFunction(f, "[i]", 4);\n', '    r = PyObject_CallMethod(o, "get", "O[O]", a, b);\n',
                    '    return Py_BuildValue(\n        "{s:K,"\n        "s:[KK]}",\n        "a", x, "b", y, z);\n'):
            with self.subTest(bad=bad):
                self.assertTrue(layer_a.scan_c_text("bindings/cpython/src/py_timelog.c", bad), "not flagged")
        for ok in (new.format("0"), helper, '    return Py_BuildValue("{s:(KK),s:K}", "pin_lock", v[0], v[1], "n", w[2]);\n',
                   '    f = PyObject_CallMethod(table, "get", "O", cls);\n    PyErr_Format(exc, "row [%zd]", i);\n'):
            with self.subTest(ok=ok):
                self.assertEqual(layer_a.scan_c_text("bindings/cpython/include/timelogpy/py_compat.h", ok), [])

    def test_f314_a_dict_s_items_view_in_the_package_is_flagged(self) -> None:
        rel = "python/timelog/__init__.py"   # CPython with a GIL crashes when the view's iterator cannot get its tuple
        for bad in ("    out = {k: v for k, v in options.items() if k not in _FLAT}\n",
                    "        for name, value in self._options.items ():\n", "    rows = list(d.items())\n"):
            with self.subTest(bad=bad):
                self.assertTrue(layer_a.check_dict_items(rel, bad), "not flagged")
        for ok in ("    out = {k: options[k] for k in options if k not in _FLAT}\n", "    n = len(items)\n",
                   "    for key in group.keys():\n"):
            with self.subTest(ok=ok):
                self.assertEqual(layer_a.check_dict_items(rel, ok), [])
        self.assertEqual(layer_a.check_dict_items(rel, "x = 1\n\nfor k, v in d.items():\n")[0].split(":")[1], "3")

    def test_f314_the_gate_reads_the_package_s_python_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for rel, text in (("bindings/cpython/src/m.c", "int x(void);\n"),
                              ("python/timelog/_api.py", "for k, v in d.items():\n    pass\n")):
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text(text, encoding="utf-8")
            _git(root, "init", "-q")
            _git(root, "add", ".")
            err = io.StringIO()
            with mock.patch.object(layer_a, "ROOT", root), contextlib.redirect_stderr(err), \
                    contextlib.redirect_stdout(io.StringIO()):
                rc = layer_a.main()
        self.assertEqual(rc, 1)
        self.assertIn("python/timelog/_api.py:1: a dict's items view", err.getvalue())

    def test_f145_live_tree_is_clean(self) -> None:
        if not (layer_a.ROOT / ".git").exists():
            self.skipTest("not a git checkout (the matrix runs demo/tests in a copy without the binding "
                          "sources, so nothing here can be flagged); the static leg scans the live tree")
        err = io.StringIO()
        with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
            rc = layer_a.main()
        self.assertEqual(rc, 0, err.getvalue())


def _docs_tree(root: Path) -> Path:
    """The files the F-144 checks read, written here, every one clean: no test of them reads the repository."""
    (root / ".github" / "workflows").mkdir(parents=True)
    (root / "docs").mkdir()
    (root / ".github" / "workflows" / "tests-pr.yml").write_text("name: t\n")
    (root / "pyproject.toml").write_text('[project]\nversion = "1.5.0"\n')
    for name in ("README.md", "CLAUDE.md", "ONE_PAGER.md", "SECURITY.md"):
        (root / name).write_text("# Guide\n")
    (root / "docs" / "testing-and-ci.md").write_text("`.github/workflows/tests-pr.yml`\n")
    return root


class DocsConsistencyTests(unittest.TestCase):
    def test_f144_the_self_check_passes_and_fails_on_a_planted_break(self) -> None:
        self.assertEqual(docs_check._run_self_check(), 0)
        for name, broken in (("_strip_c_comments", lambda text: text),
                             ("_strip_inactive_preprocessor_blocks", lambda text: text),
                             ("_python_method_errors", lambda text: []),
                             ("CURRENT_VERSION_RE", re.compile("no such sentence")),
                             ("PATH_SPAN_RE", re.compile("no such span"))):
            with self.subTest(name), mock.patch.object(docs_check, name, broken), contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(docs_check._run_self_check(), 1)

    def test_f144_a_new_required_method_fails_the_check_and_not_the_self_check(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            api = Path(td) / "python" / "timelog" / "__init__.py"
            api.parent.mkdir(parents=True)
            api.write_text("class Timelog:\n" + "".join(f"    def {m}(self): pass\n" for m in docs_check.REQUIRED_PY_METHODS))
            self.assertEqual(docs_check._check_python_symbols(Path(td)), [])
            with mock.patch.object(docs_check, "REQUIRED_PY_METHODS", [*docs_check.REQUIRED_PY_METHODS, "to_arrow"]):
                self.assertEqual(docs_check._run_self_check(), 0)
                self.assertEqual(docs_check._check_python_symbols(Path(td)), ["Missing Python API method: Timelog.to_arrow"])

    def test_f144_main_runs_the_self_check_first(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            argv = ["check_docs_consistency.py", "--repo-root", str(_docs_tree(Path(td)))]
            out = io.StringIO()
            with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out), \
                    mock.patch.object(docs_check, "_run_self_check", return_value=1) as self_check:
                self.assertEqual(docs_check.main(), 1)
            self_check.assert_called_once()
            self.assertNotIn("check failed", out.getvalue(), "the checks ran after a failed self-check")
            with mock.patch.object(sys, "argv", [*argv, "--self-check"]), contextlib.redirect_stdout(out):  # standalone: no tree read
                self.assertEqual(docs_check.main(), 0)
            (Path(td) / "README.md").unlink()
            with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):  # a line in the list, not a traceback
                self.assertEqual(docs_check.main(), 1)
            self.assertIn("Missing required file: " + str((Path(td) / "README.md").resolve()), out.getvalue())

    def test_f144_a_broken_link_in_a_root_guide_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _docs_tree(Path(td))
            self.assertEqual(docs_check._check_links(root), [])
            for rel in ("README.md", "CLAUDE.md", "ONE_PAGER.md", "SECURITY.md", "docs/index.md"):
                with self.subTest(rel):
                    (root / rel).write_text("[gone](no_such_file.md)\n")
                    self.assertEqual(docs_check._check_links(root), [f"Broken link: {rel} -> no_such_file.md"])
                    (root / rel).write_text("[here](#top) [web](https://example.com/x.md)\n")
                    self.assertEqual(docs_check._check_links(root), [])

    def test_f144_a_stale_current_version_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _docs_tree(Path(td))
            self.assertEqual(docs_check._check_stated_versions(root), [])
            for rel, sentence in (("README.md", "Current package version: **1.3.0**"),  # F-054's sentences, where they stood
                                  ("docs/index.md", "## Current Release (1.3.0)"),
                                  ("docs/performance.md", "## Current Release Snapshot (v1.3.0)"),
                                  ("CLAUDE.md", "the current version is 1.3.0"),
                                  ("ONE_PAGER.md", "| Latest release | 1.3.0 |")):
                with self.subTest(sentence):
                    (root / rel).write_text(sentence + "\n")
                    self.assertEqual(docs_check._check_stated_versions(root),
                                     [f"{rel} states current version 1.3.0; pyproject.toml says 1.5.0"])
                    (root / rel).write_text(sentence.replace("1.3.0", "1.5.0") + "\n")  # a bump edits pyproject, no list here
                    self.assertEqual(docs_check._check_stated_versions(root), [])
            (root / "README.md").write_text("Measured on 1.3.0. Added in 1.2.0, since 1.5, 2.0 removes it. 1.4.0 threw it away.\n"
                                            "Current release support gates: CPython 3.13.12.\n")
            self.assertEqual(docs_check._check_stated_versions(root), [], "provenance and history are not a current version")

    def test_f144_a_backtick_path_that_does_not_exist_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _docs_tree(Path(td))
            self.assertEqual(docs_check._check_backtick_paths(root), [])
            (root / "docs" / "index.md").write_text(  # F-142's lines, and a stale glob
                "`docs/archive/` `docs/archive/v1/` `.github/workflows/nightly-*.yml`\n")
            self.assertEqual(docs_check._check_backtick_paths(root),
                             [f"docs/index.md names a path that does not exist: {path}"
                              for path in ("docs/archive/", "docs/archive/v1/", ".github/workflows/nightly-*.yml")])
            (root / "CLAUDE.md").write_text("`core/src/tl_gone.c:12`\n")
            self.assertIn("CLAUDE.md names a path that does not exist: core/src/tl_gone.c",
                          docs_check._check_backtick_paths(root))
            (root / "docs" / "index.md").unlink()
            (root / "CLAUDE.md").write_text(
                "`docs/` `docs/testing-and-ci.md` `docs/testing-and-ci.md:12` `docs/testing-and-ci.md#top` "
                "`.github/workflows/*.yml` `python foo/bar.py` `<docs/x>` `lab/run_lab.py` `build/x`\n")
            self.assertEqual(docs_check._check_backtick_paths(root), [])

    def test_f144_build_outputs_and_generated_data_are_not_paths(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _docs_tree(Path(td))
            for span in ("python/timelog/_timelog.cpython-313-x86_64-linux-gnu.so", "demo/generated_5pct.csv",
                         "demo/benchmark_runs/x.json", "demo/benchmark_runs/x.out"):
                with self.subTest(span):
                    (root / "README.md").write_text(f"`{span}`\n")
                    self.assertEqual(docs_check._check_backtick_paths(root), [])

    def test_f144_release_notes_and_specs_are_history(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _docs_tree(Path(td))
            (root / "docs" / "superpowers").mkdir()
            for rel in ("docs/release-notes.md", "docs/superpowers/spec.md"):
                (root / rel).write_text("The current release 1.3.0 had `demo/ci/gone.py`.\n")
            self.assertEqual(docs_check._check_stated_versions(root), [])
            self.assertEqual(docs_check._check_backtick_paths(root), [])
            (root / "docs" / "index.md").write_text("The current release 1.3.0 had `demo/ci/gone.py`.\n")  # the same text
            self.assertEqual(len(docs_check._check_stated_versions(root)), 1)
            self.assertEqual(len(docs_check._check_backtick_paths(root)), 1)

    def test_f144_testing_and_ci_names_every_workflow(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _docs_tree(Path(td))
            self.assertEqual(docs_check._check_workflows_named(root), [])
            (root / ".github" / "workflows" / "sanitizers.yml").write_text("name: s\n")  # F-142: the page left it out
            self.assertEqual(docs_check._check_workflows_named(root),
                             ["docs/testing-and-ci.md does not name workflow sanitizers.yml"])
            page = root / "docs" / "testing-and-ci.md"
            for span in ("`.github/workflows/sanitizers.yml`", "`.github/workflows/san*.yml`"):
                with self.subTest(span):
                    page.write_text("`.github/workflows/tests-pr.yml`\n" + span + "\n")
                    self.assertEqual(docs_check._check_workflows_named(root), [])

    def test_f151_the_docs_check_holds_the_section_to_the_harness(self) -> None:
        self.assertEqual(docs_check._check_comparison(REPO_ROOT), [])
        harness = (REPO_ROOT / docs_check.COMPARISON_HARNESS).read_text(encoding="utf-8")
        page = (REPO_ROOT / docs_check.COMPARISON_PAGE).read_text(encoding="utf-8")
        readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
        row = next(ln for ln in page.splitlines() if ln.startswith("| `late` |"))
        bullet = next(ln for ln in page.splitlines() if ln.startswith("- `deque`: "))
        heading = docs_check.COMPARISON_HEADING
        for what, h, p, r, message in (
                ("no section", harness, page.replace(heading, "## Elsewhere"), readme, "has no section"),
                ("a row gone", harness, page.replace(row + "\n", ""), readme, "lacks workload late"),
                ("a row too many", harness, page.replace(row, row + "\n" + row.replace("late", "extra")), readme,
                 "names workload extra"),
                ("a bullet gone", harness, page.replace(bullet + "\n", ""), readme, "lacks structure deque"),
                ("a workload too many", harness.replace('    "late": (', '    "newer": ("ns", ("lists",)),\n    "late": ('),
                 page, readme, "lacks workload newer"),
                ("a structure gone", harness.replace('"deque", ', ""), page, readme, "names structure deque"),
                ("no link", harness, page, readme.replace(docs_check.COMPARISON_LINK, "docs/performance.md"),
                 "does not link"),
                ("no table", harness.replace("WORKLOADS = {", "OTHER = {"), page, readme, "No WORKLOADS table")):
            with self.subTest(what=what), tempfile.TemporaryDirectory() as td:
                root = Path(td)
                for rel, text in ((docs_check.COMPARISON_HARNESS, h), (docs_check.COMPARISON_PAGE, p), ("README.md", r)):
                    (root / rel).parent.mkdir(parents=True, exist_ok=True)
                    (root / rel).write_text(text, encoding="utf-8")
                self.assertIn(message, " ".join(docs_check._check_comparison(root)))
        with tempfile.TemporaryDirectory() as td:  # the check runs in the gate: a tree without the harness fails it
            out = subprocess.run([sys.executable, CI / "check_docs_consistency.py", "--repo-root", td],
                                 capture_output=True, text=True).stdout
            self.assertIn(f"Missing required file: {docs_check.COMPARISON_HARNESS}", out)

    def test_f151_the_check_refuses_a_file_that_lost_a_cell_or_a_number(self) -> None:
        import compare_baselines as compare

        def results() -> dict:
            cells = [{"workload": w, "structure": s, "unit": unit, "status": "ok", "runs": [2.0, 1.0], "value": 1.0}
                     for w, (unit, structures) in compare.WORKLOADS.items() for s in structures]
            return {"schema": compare.SCHEMA, "records": 2000, "repeat": 2, "payload": "distinct", "python": "3",
                    "platform": "x", "timelog": "1", "provenance": "x", "cells": cells}

        def where(doc: dict, workload: str, structure: str) -> dict:
            return next(c for c in doc["cells"] if (c["workload"], c["structure"]) == (workload, structure))

        self.assertEqual(compare.check(results()), [])
        allowed = results()
        where(allowed, "append", "sortedkeylist").update(status="skipped", reason="not installed", runs=[])
        where(allowed, "memory", "timelog").update(status="skipped", reason="no /proc", runs=[])
        where(allowed, "memory", "lists").update(value=0.0, runs=[0.0])  # a small delta at smoke size
        self.assertEqual(compare.check(allowed), [])
        for what, spoil, message in (
                ("a cell lost", lambda d: d["cells"].remove(where(d, "range", "timelog")), "range/timelog: missing"),
                ("a cell failed", lambda d: where(d, "tail", "lists").update(status="failed", reason="boom"), "boom"),
                ("timelog skipped", lambda d: where(d, "point", "timelog").update(status="skipped", reason="why"),
                 "point/timelog: skipped"),
                ("a skip with no reason", lambda d: where(d, "append", "sortedkeylist").update(status="skipped"),
                 "append/sortedkeylist: skipped"),
                ("no time", lambda d: where(d, "append", "lists").update(value=0.0, runs=[0.0]), "append/lists: value"),
                ("no runs", lambda d: where(d, "scan", "lists").update(runs=[]), "scan/lists"),
                ("not the minimum", lambda d: where(d, "scan", "array").update(value=2.0), "scan/array"),
                ("a unit changed", lambda d: where(d, "bulk", "lists").update(unit="us"), "bulk/lists"),
                ("a cell too many", lambda d: d["cells"].append({"workload": "new", "structure": "lists"}),
                 "new/lists: not a cell"),
                ("an old schema", lambda d: d.update(schema=0), "schema is 0"),
                ("no version", lambda d: d.update(timelog=""), "no timelog")):
            with self.subTest(what=what):
                doc = results()
                spoil(doc)
                self.assertIn(message, " ".join(compare.check(doc)))

    def test_f151_a_failed_cell_fails_the_run_and_stays_in_the_file(self) -> None:
        import compare_baselines as compare

        def cell(workload: str, structure: str, records: int, payload: str) -> dict:
            self.assertEqual((records, payload), (compare.SMOKE_RECORDS, "distinct"))
            if (workload, structure) == ("range", "timelog"):
                return {"failed": "range/timelog: counted 0, expected 4000"}
            return {"skipped": "not installed"} if structure == "sortedkeylist" else {"value": 1.5, "extra": {}}

        with tempfile.TemporaryDirectory() as td, mock.patch.object(compare, "run_cell", cell), \
                mock.patch.object(compare, "version", lambda: "1"), mock.patch.object(compare, "provenance", lambda r, n: "x"), \
                contextlib.redirect_stdout(io.StringIO()) as out, \
                contextlib.redirect_stderr(io.StringIO()) as err:
            path = Path(td) / "r.json"
            self.assertEqual(compare.main(["--smoke", "--json", str(path)]), 1)
            doc = json.loads(path.read_text(encoding="utf-8"))
        self.assertIn("counted 0, expected 4000", err.getvalue())
        self.assertIn("| `range` | ns per range | 1.5 | 1.5 | skipped | failed | 1.5 |", out.getvalue())
        self.assertEqual([c["reason"] for c in doc["cells"] if c["status"] == "failed"],
                         ["range/timelog: counted 0, expected 4000"])
        self.assertEqual(compare.check(doc), ["range/timelog: failed: range/timelog: counted 0, expected 4000"])

    def test_f151_a_cell_that_counted_wrong_has_no_number(self) -> None:
        import compare_baselines as compare

        kept = compare.measured("range", "timelog", compare.done(2.0, 4, 400, 400))
        self.assertEqual(kept, {"value": 0.5e9, "extra": {}})
        self.assertEqual(compare.measured("retention", "lists", compare.done(2.0, 4, 1, 1))["value"], 0.5e6)
        with self.assertRaisesRegex(SystemExit, "range/timelog: counted 0, expected 400"):
            compare.measured("range", "timelog", compare.done(2.0, 4, 0, 400))

    def test_f100_every_binding_lock_is_named_where_the_locks_are_described(self) -> None:
        if not (REPO_ROOT / "bindings").is_dir():
            self.skipTest("no binding sources (the matrix runs demo/tests in a copy without them); the static leg "
                          "runs the check on the live tree")
        self.assertEqual(docs_check._check_binding_locks(REPO_ROOT), [])
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for rel in ("bindings/cpython/include", "bindings/cpython/src"):
                shutil.copytree(REPO_ROOT / rel, root / rel)
            for rel, _, _ in docs_check.LOCK_DOCS:
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(REPO_ROOT / rel, root / rel)
            self.assertEqual(docs_check._check_binding_locks(root), [])
            header = root / "bindings/cpython/include/timelogpy/py_timelog.h"
            pristine = header.read_text()
            header.write_text(pristine.replace("    PyThread_type_lock core_lock;\n",
                                               "    PyThread_type_lock core_lock;\n    PyMutex x_lock;\n"))
            self.assertIn("Binding lock x_lock is not named", " ".join(docs_check._check_binding_locks(root)))
            header.write_text(pristine)
            lld = root / "docs/timelog_lld_gil_free_subinterpreters.md"
            lld.write_text(lld.read_text(encoding="utf-8").replace("\n## 5.5 ", "\n## 5.5.0 "), encoding="utf-8")
            self.assertIn("Lock description has no end", " ".join(docs_check._check_binding_locks(root)))


@contextlib.contextmanager
def _fd2_into(path: Path):
    """Point file descriptor 2 at path, as the job log is for the CI runner: a leg's process inherits it."""
    saved = os.dup(2)
    with open(path, "wb") as f:
        os.dup2(f.fileno(), 2)
    try:
        yield
    finally:
        os.dup2(saved, 2)
        os.close(saved)


class CompatRunnerTests(unittest.TestCase):
    """run_compat_baseline.py on temporary legs (F-058, F-146)."""

    # The test passes and pytest prints its counts; then the interpreter dies at teardown, the way a crash in a
    # finalizer or a sanitizer report at exit ends it.
    CRASH = ("import atexit, os, sys\n\n"
             "def _die():\n"
             "    sys.stdout.flush()\n"
             "    os.write(2, b'TEARDOWN-REPORT-146\\n')\n"
             "    os._exit(134)\n\n"
             "atexit.register(_die)\n")

    def run_leg(self, test_body: str, conftest: str = "") -> tuple[compat.LegResult, str, str]:
        """Run test_body as a compat leg; return the result and what reached the runner's stdout and stderr."""
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            (d / "test_leg.py").write_text("import pytest\npytestmark = pytest.mark.leg\n" + test_body,
                                           encoding="utf-8")
            (d / "conftest.py").write_text(conftest, encoding="utf-8")
            out = io.StringIO()
            with mock.patch.dict(compat.LEG_CONFIG, {"tmp": {"paths": [str(d)], "marker": "leg"}}), \
                    contextlib.redirect_stdout(out), _fd2_into(d / "stderr.txt"):
                result = compat._run_leg("tmp")
            return result, out.getvalue(), (d / "stderr.txt").read_text(encoding="utf-8", errors="replace")

    def test_f058_exit_status_decides_the_leg(self) -> None:
        counts = "COMPAT_BASELINE_COUNTS " + json.dumps(dict(compat.SUMMARY_SCHEMA, collected=12, passed=12))
        self.assertEqual(compat._classify_leg(compat._summary_from_stdout(counts, 0)), "pass")
        for rc in (-11, 66, 134):  # SIGSEGV at teardown, TSan's exit status, abort()
            with self.subTest(rc=rc):
                self.assertEqual(compat._classify_leg(compat._summary_from_stdout(counts, rc)), "fail")

    def test_f058_leg_that_crashes_after_its_tests_fails(self) -> None:
        r, _, _ = self.run_leg("def test_ok():\n    pass\n", self.CRASH)
        self.assertEqual(r.summary["passed"], 1, "trigger not reached: pytest reported no passing test")
        self.assertEqual((r.status, r.summary["exit_code"]), ("fail", 134))

    def test_f058_hung_leg_is_stopped_with_its_stacks(self) -> None:
        with mock.patch.object(compat, "LEG_TIMEOUT_SECONDS", 3):
            r, _, err = self.run_leg("import time\n\ndef test_hang():\n    time.sleep(30)\n")
        self.assertIn("Timeout (0:00:03)!", err, "the watchdog did not stop the leg")
        self.assertIn("most recent call first", err)
        self.assertEqual((r.status, r.summary["exit_code"]), ("fail", 1))

    def test_f146_failing_test_output_reaches_the_log(self) -> None:
        r, out, _ = self.run_leg("def test_bad():\n    assert 'UNIQUE-MARKER-146' == 'x'\n")
        self.assertEqual(r.summary["failed"], 1, "trigger not reached: the test did not fail")
        self.assertIn("UNIQUE-MARKER-146", out)

    def test_f146_crash_report_reaches_the_log(self) -> None:
        r, _, err = self.run_leg("def test_ok():\n    pass\n", self.CRASH)
        self.assertEqual(r.summary["passed"], 1, "trigger not reached: the leg did not run to its teardown")
        self.assertIn("TEARDOWN-REPORT-146", err)


WORKFLOWS = REPO_ROOT / ".github" / "workflows"


def _jobs(workflow: str) -> dict[str, str]:
    """A workflow's jobs, name -> text: a job starts at a key indented two spaces under jobs:."""
    text = (WORKFLOWS / workflow).read_text(encoding="utf-8").split("\njobs:\n", 1)[1]
    return {m.group(1): m.group(2) for m in re.finditer(r"^  ([\w-]+):\n((?:(?:   .*)?\n)*)", text, re.M)}


def _steps(job: str) -> dict[str, str]:
    """A job's steps, name -> text."""
    return {m.group(1): m.group(0) for m in re.finditer(r"^      - name: (.*)\n(?:(?:       .*)?\n)*", job, re.M)}


def _on(workflow: str) -> str:
    """A workflow's triggers: the lines under its top-level on: key."""
    m = re.search(r"^on:\n((?:(?: .*)?\n)*)", (WORKFLOWS / workflow).read_text(encoding="utf-8"), re.M)
    return m.group(1) if m else ""


def _parsed(path: Path) -> dict:
    """A workflow file as GitHub reads it, each scalar a string, a duplicate key an error. PyYAML is in
    requirements-test.txt: where it is missing these tests error, they never skip."""
    import yaml

    class Loader(yaml.BaseLoader):
        def construct_mapping(self, node, deep=False):
            keys = [self.construct_object(k, deep=True) for k, _ in node.value]
            if len(keys) != len(set(keys)):
                raise yaml.YAMLError(f"{path.name}: a duplicate key among {keys}")
            return super().construct_mapping(node, deep)

    return yaml.load(path.read_text(encoding="utf-8"), Loader=Loader)


def _github_glob(pattern: str, path: str) -> bool:
    """GitHub's path filter: * stops at a slash, ** does not."""
    return re.fullmatch("".join({"**": ".*", "*": "[^/]*"}.get(t, re.escape(t)) for t in re.findall(r"\*\*|\*|[^*]+", pattern)),
                        path) is not None


def _steps_of(wf: dict):
    """Each (job key, job, step) of a parsed workflow."""
    return [(key, job, step) for key, job in wf["jobs"].items() for step in job.get("steps", [])]


def _check_names(workflow: str) -> list[str]:
    """The check names a workflow's jobs report: each job's name, its matrix expanded; a job with no name reports its
    key, followed by its matrix values."""
    names = []
    for key, job in _jobs(workflow).items():
        name = re.search(r"^    name: (.*)$", job, re.M)
        matrix = re.search(r"^      matrix:\n((?:(?:        .*)?\n)*)", job, re.M)
        legs = [{}]
        if matrix:
            lists = re.findall(r"^        ([\w-]+): \[(.*)\]$", matrix.group(1), re.M)
            values = [[v.strip(' "') for v in vals.split(",")] for _, vals in lists]
            legs = [dict(zip([k for k, _ in lists], leg)) for leg in itertools.product(*values)] if lists else []
            # ponytail: each include entry is one more leg, as every include here is; one that extends a leg would not
            for entry in re.findall(r"^          - (.*\n(?:            .*\n)*)", matrix.group(1), re.M):
                legs.append({k: v.strip('"') for k, v in re.findall(r"^\s*([\w-]+): (.*)$", entry, re.M)})
        for leg in legs:
            if name:
                names.append(re.sub(r"\$\{\{ matrix\.([\w-]+) \}\}", lambda m: leg[m.group(1)], name.group(1)))
            else:
                names.append(f"{key} ({', '.join(leg.values())})" if leg else key)
    return names


class WorkflowTests(unittest.TestCase):
    """The TSan gates of .github/workflows: GitHub runs them, these tests check what they run."""

    def test_f059_ci_runs_the_core_suite_under_tsan_and_every_tsan_job_gates(self) -> None:
        jobs = _jobs("sanitizers.yml")
        core = jobs.get("thread-sanitizer-core", "")
        for part in ("-DCMAKE_BUILD_TYPE=RelWithDebInfo", "-DTIMELOG_SANITIZER=thread", "--target test_timelog",
                     "setarch -R ctest", "-L core_group", "--no-tests=error", "TSAN_OPTIONS: halt_on_error=1"):
            with self.subTest(part=part):
                self.assertIn(part, core, "thread-sanitizer-core does not run the core groups under TSan")
        # cp2b-a-5: ctest's status, not tee's, whatever shell options the runner uses
        self.assertIn('exit "${PIPESTATUS[0]}"', _steps(core)["Run core groups under ThreadSanitizer"])
        tsan = [n for n in jobs if n.startswith("thread-sanitizer-")]
        self.assertEqual(sorted(tsan), ["thread-sanitizer-core", "thread-sanitizer-freethreaded",
                                        "thread-sanitizer-subinterpreters"])
        for name in tsan:
            with self.subTest(job=name):
                self.assertNotIn("continue-on-error", jobs[name], "an advisory TSan job gates nothing")

    def test_f059_ci_docs_make_every_tsan_job_a_required_check(self) -> None:
        # cp2b-b-2: the list the owner follows (F-063) named no TSan job and called one advisory
        doc = REPO_ROOT / "docs" / "CI_TESTS.md"
        if not doc.is_file():
            self.skipTest("no docs/ in this copy")
        required = doc.read_text(encoding="utf-8").split("## Required Branch Protection Checks", 1)[1]
        required = required.split("\n## ", 1)[0]
        self.assertNotIn("advisory", required)
        for key, job in _jobs("sanitizers.yml").items():
            if key.startswith("thread-sanitizer-"):
                with self.subTest(job=key):
                    self.assertIn(f"`Sanitizers / {re.search(r'^    name: (.*)$', job, re.M).group(1)}`", required)

    def test_f084_no_tsan_run_takes_a_suppressions_file_and_ci_uploads_the_reports(self) -> None:
        self.assertFalse((REPO_ROOT / ".tsan-suppressions").exists(), "name-based TSan suppressions are back")
        for path in [*sorted(WORKFLOWS.glob("*.yml")), *sorted(CI.glob("*.py"))]:
            text = path.read_text(encoding="utf-8")
            text = text[text.find("\nclass Suite"):] if path.name == "mutants.py" else text  # its rows plant mutants
            bad = [ln.strip() for ln in text.splitlines() if "suppressions=" in ln and "lsan" not in ln.lower()]
            self.assertEqual(bad, [], f"{path.name}: a TSan run takes a suppressions file")
        jobs = _jobs("sanitizers.yml")
        for name, leg in (("thread-sanitizer-freethreaded", "freethreading"),
                          ("thread-sanitizer-subinterpreters", "subinterpreters")):
            with self.subTest(job=name):
                steps = _steps(jobs[name])
                run = next(s for s in steps.values() if f"--legs {leg}" in s)
                self.assertIn("log_path=${{ runner.temp }}/tsan/report", run)
                self.assertIn("demo/ci/validate_matrix.py tsan-gate", run)
                # cp2b-a-12: only the stock free-threaded interpreter needs the gate's exemptions; TSan sees the GIL
                self.assertEqual('"${RUNNER_TEMP}/tsan" --gil-build || exit 1' in run, leg == "subinterpreters")
                self.assertIn("${{ runner.temp }}/tsan/", steps["Upload ThreadSanitizer artifacts"])
        self.assertIn("tsan-core.log", _steps(jobs["thread-sanitizer-core"])["Upload ThreadSanitizer artifacts"])

    def test_f083_ci_runs_the_stress_tests_at_full_depth_and_claims_no_soak(self) -> None:
        steps = _steps(_jobs("sanitizers.yml")["thread-sanitizer-freethreaded"])
        run = [s for s in steps.values() if "--legs freethreading" in s]
        self.assertEqual(len(run), 1, "trigger not reached: no step runs the freethreading leg")
        self.assertNotIn("TIMELOG_SHORT_STRESS", run[0])
        for workflow in ("compatibility-baseline-pr.yml", "compatibility-baseline-main.yml"):
            with self.subTest(workflow=workflow):  # cp2b-b-1: every compat leg, the subinterpreter stress leg too
                text = (WORKFLOWS / workflow).read_text(encoding="utf-8")
                self.assertIn('compat-legs: "subinterpreters,stress"\n            stress-tests: "1"', text,
                              "trigger not reached: no compat leg runs the stress tests")
                self.assertNotRegex(text, r"(?i)short[-_]stress")
        for path in (REPO_ROOT / "pyproject.toml", WORKFLOWS / "packaging-pr.yml"):
            with self.subTest(path=path.name):
                self.assertNotIn("full-depth soak", path.read_text(encoding="utf-8").lower())

    def test_f059_main_runs_the_c_stress_group_at_full_depth(self) -> None:
        # cp2b-c-10: CTest pins the stress group to its short mode, so only a direct run reaches full depth
        steps = _steps(_jobs("compatibility-baseline-main.yml")["compatibility-baseline"])
        self.assertIn("run: TL_TEST_GROUPS=stress TIMELOG_STRESS_TESTS=1 build/test_timelog\n",
                      steps.get("C stress group at full depth", ""))

    def test_ci26_a_binding_build_names_its_python_and_a_free_threaded_job_imports_the_build(self) -> None:
        # CI26-314T-WRONG-PYTHON: on ubuntu-latest FindPython3 took /usr/bin/python3.14, a GIL build, over the job's
        # 3.14t, so the free-threaded jobs built an extension their interpreter could not import and ran no timelog
        # test. Each configure that builds the binding names its job's interpreter: setup-python's, else the shell's.
        builds = ft = 0
        for path in sorted([*WORKFLOWS.glob("*.yml"), *WORKFLOWS.glob("*.yaml")]):
            for key, job in _parsed(path)["jobs"].items():
                runs = [s.get("run", "") for s in job.get("steps", [])]
                setup = [s.get("id") for s in job.get("steps", []) if "actions/setup-python@" in s.get("uses", "")]
                want = [f'-DPython3_EXECUTABLE="${{{{ steps.{i}.outputs.python-path }}}}"' for i in setup] or [
                    '-DPython3_EXECUTABLE="$(command -v python)"']
                cfgs = [(i, c) for i, r in enumerate(runs) for c in re.findall(r"cmake -S (?:[^\n\\]|\\\n)*", r)
                        if "-DTIMELOG_BUILD_PYTHON=OFF" not in c]
                for _, cfg in cfgs:
                    builds += 1
                    with self.subTest(workflow=path.name, job=key):
                        self.assertTrue(any(w in cfg for w in want), f"the binding's configure names no interpreter "
                                                                     f"of its job: {cfg}")
                if cfgs and re.search(r"\b3\.\d+t\b", json.dumps(job)):   # a free-threaded interpreter
                    ft += 1
                    with self.subTest(workflow=path.name, job=key):
                        self.assertTrue(any("import timelog._timelog" in r for r in runs[cfgs[0][0] + 1:]),
                                        "a free-threaded job does not import its build before its tests")
        self.assertEqual((builds, ft), (15, 4), "trigger not reached: the binding builds or free-threaded jobs moved")

    def test_f120_the_typing_job_runs_every_check_at_the_baseline_versions(self) -> None:
        job = _jobs("tests-pr.yml").get("typing", "")
        self.assertTrue(job, "tests-pr.yml has no typing job: no CI run type-checks the package")
        pins = re.findall(r"^version (\S+) (\S+)$", (CI / "typing_baseline.txt").read_text(encoding="utf-8"), re.M)
        self.assertEqual(len(pins), 3, "trigger not reached: the typing baseline names no tool version")
        for tool, version in pins:  # the typing leg fails on another version: CI must check with the same ones
            with self.subTest(tool=tool):
                self.assertIn(f"{tool}=={version}", job)
        for part in ("ruff check python/timelog", "mypy --strict timelog", "pyright timelog",
                     "pytest python/tests/test_facade.py -k f120", "mypy.stubtest timelog._timelog"):
            with self.subTest(part=part):
                self.assertIn(part, job)
        # cp9b-a-2: nothing installs the package in this job, so a step that imports it needs the path
        for name in ("The typing clients (client_ok.py passes, each line of client_bad.py fails)", "stubtest"):
            with self.subTest(step=name):
                self.assertIn("        env:\n          PYTHONPATH: python\n", _steps(job)[name])

    def test_f085_every_linux_wheel_ci_builds_is_checked_for_hardening(self) -> None:
        # cp2b-c-8: only packaging-pr's two x86_64 wheels were checked, never a wheel the release publishes
        for workflow, job, out in (("packaging-pr.yml", "packaging-pr", "dist"),
                                   ("release-pypi.yml", "build-wheels", "wheelhouse"),
                                   ("release-testpypi.yml", "build-wheels", "wheelhouse")):
            with self.subTest(workflow=workflow):
                check = [s for s in _steps(_jobs(workflow)[job]).values() if "demo/ci/wheel_hardening.py" in s]
                self.assertEqual(len(check), 1, "no step checks the built wheels")
                self.assertIn(f"python demo/ci/wheel_hardening.py {out}\n", check[0])
                self.assertNotIn("matrix.arch", check[0], "readelf reads every Linux wheel, aarch64 too")
                if job == "build-wheels":  # readelf exists on the Linux runner only
                    self.assertIn("if: runner.os == 'Linux'", check[0])

    def test_f072_f134_no_workflow_runs_claude_code(self) -> None:
        # The two Claude Code workflows took an App token with write access, cloned a plugin marketplace at run time
        # and did nothing (54 runs skipped, 34 reviews that posted no comment): no workflow runs its action, its CLI
        # or its token again.
        files = sorted([*WORKFLOWS.glob("*.yml"), *WORKFLOWS.glob("*.yaml")])
        self.assertTrue(files, "trigger not reached: no workflow to scan")
        claude = [p.name for p in files if re.search(r"(?i)claude[-_]code", p.read_text(encoding="utf-8"))]
        self.assertEqual(claude, [], "a workflow runs Claude Code again (F-072, F-134: delete it)")

    def test_f081_packaging_pr_checks_the_sdist_and_runs_the_suite_on_its_install(self) -> None:
        steps = _steps(_jobs("packaging-pr.yml")["packaging-pr"])
        check, install = steps.get("Verify sdist contents", ""), steps.get("Sdist install + tests", "")
        self.assertIn("run: python demo/ci/validate_matrix.py sdist-check dist/timelog_lib-*.tar.gz\n", check)
        for part in ('python -m pip install "${sdist_path}[test]"', "python -m pytest python/tests -q\n"):
            with self.subTest(part=part):
                self.assertIn(part, install, "no step installs the sdist and runs the suite on it")
        for step in (check, install):  # only the cp313 leg builds the sdist
            self.assertIn("if: matrix.wheel_tag == 'cp313'\n", step)

    def test_f081_each_release_checks_the_sdist_it_publishes(self) -> None:
        # cp9b-b-4: the published sdist was the one no check read: publish needs no job of packaging-pr
        for workflow in ("release-pypi.yml", "release-testpypi.yml"):
            with self.subTest(workflow=workflow):
                self.assertIn("run: python demo/ci/validate_matrix.py sdist-check dist/timelog_lib-*.tar.gz\n",
                              _steps(_jobs(workflow)["build-sdist"]).get("Verify sdist contents", ""))

    def test_f237_two_test_legs_run_on_native_arm(self) -> None:
        # cp9b-b-9: x86 hosts run QEMU's guest with x86's strong ordering, so no Linux job could show a missing barrier.
        # Two legs of one OS and one Python: an artifact named by runner.os alone fails the second upload.
        job = _parsed(WORKFLOWS / "tests-pr.yml")["jobs"]["test"]
        for python in ("3.13", "3.14t"):
            self.assertIn({"os": "ubuntu-24.04-arm", "python-version": python}, job["strategy"]["matrix"]["include"])
        upload = next(s for s in job["steps"] if s["name"] == "Upload PR test artifacts")
        self.assertEqual(upload["with"]["name"], "tests-pr-${{ matrix.os }}-${{ matrix.python-version }}")

    def test_f368_each_linux_wheel_builds_on_a_runner_of_its_arch_and_nothing_emulates(self) -> None:
        # F-368: under QEMU on an x86 runner, packaging-pr's aarch64 leg reached its 30 minutes inside 1.5.0's suite,
        # and the release's one Linux job built every aarch64 wheel so. Each leg that runs cibuildwheel on Linux
        # builds its runner's arch alone, read as cibuildwheel reads it: CIBW_ARCHS_LINUX, CIBW_ARCHS, then
        # pyproject.toml, with auto, auto64 and native the runner's own. Each release builds x86_64 and aarch64 once.
        # No workflow uses setup-qemu-action, the action that ran cp9b-a-5's privileged binfmt image.
        # ponytail: --archs or --only on the command line and a matrix's exclude are not read; no workflow uses them
        cfg = tomllib.loads((REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8"))["tool"]["cibuildwheel"]
        default = cfg.get("linux", {}).get("archs", cfg.get("archs", "auto"))
        linux, release = 0, {}
        for path in sorted(WORKFLOWS.glob("*.yml")):
            wf = _parsed(path)
            qemu = [s["name"] for _, _, s in _steps_of(wf) if "setup-qemu-action" in s.get("uses", "")]
            self.assertEqual(qemu, [], f"{path.name} sets up QEMU")
            for key, job in wf["jobs"].items():
                matrix = job.get("strategy", {}).get("matrix", {})
                lists = {k: v for k, v in matrix.items() if k != "include"}
                combos = [dict(zip(lists, c)) for c in itertools.product(*lists.values())] if lists else []
                for leg in combos + matrix.get("include", []) or [{}]:  # an include entry is one more leg here
                    def render(text: str) -> str:
                        return re.sub(r"\$\{\{ matrix\.([\w-]+) \}\}", lambda x: leg.get(x.group(1), x.group(0)), text)

                    runner = render(job.get("runs-on", ""))
                    for step in job.get("steps", []):
                        wheels = "cibuildwheel" in step.get("uses", "") or re.search(
                            r"(?m)^(?!.*pip install).*\bcibuildwheel\b", step.get("run", ""))
                        if not wheels or not runner.startswith("ubuntu"):
                            continue
                        env = {**wf.get("env", {}), **job.get("env", {}), **step.get("env", {})}
                        archs = render(env.get("CIBW_ARCHS_LINUX") or env.get("CIBW_ARCHS") or
                                       (default if isinstance(default, str) else " ".join(default)))
                        own = "aarch64" if runner.endswith("-arm") else "x86_64"
                        built = sorted({own if a in ("auto", "auto64", "native") else a
                                        for a in re.split(r"[\s,]+", archs.strip())})
                        with self.subTest(workflow=path.name, job=key, leg=leg):
                            self.assertNotIn("${{", runner + archs, "an expression this test cannot render")
                            self.assertEqual(built, [own], f"{runner} builds a Linux wheel of another arch")
                        linux += 1
                        if path.name.startswith("release-"):
                            release.setdefault(path.name, []).extend(built)
        self.assertEqual(linux, 7, "trigger not reached: packaging-pr's three Linux legs and two in each release")
        self.assertEqual({w: sorted(a) for w, a in release.items()},
                         dict.fromkeys(("release-pypi.yml", "release-testpypi.yml"), ["aarch64", "x86_64"]),
                         "a release that does not build each Linux arch once")

    def test_f071_every_os_runs_every_python_and_every_suite(self) -> None:
        # CODEX-CI-14, CI-3: macOS built no core or binding test, 3.14t never ran the binding tests, regular 3.14 ran
        # the facade suite only in the release's wheel jobs, after the tag, and no Windows job ran a Debug build
        jobs = _jobs("tests-pr.yml")
        test = jobs.get("test", "")
        for part in ("        os: [ubuntu-latest, windows-latest, macos-latest]\n",
                     '        python-version: ["3.12", "3.13", "3.14", "3.15"]\n',
                     '          - os: ubuntu-latest\n            python-version: "3.14t"\n'):
            with self.subTest(part=part):
                self.assertIn(part, test)
        gil = [ln.strip() for ln in test.splitlines() if "PYTHON_GIL" in ln and not ln.lstrip().startswith("#")]
        self.assertEqual(gil, [], "3.14t runs as users run it; the compat freethreading leg sets PYTHON_GIL=0")
        steps = _steps(test)
        self.assertIn("sysconfig.get_config_var('Py_GIL_DISABLED') == 1",
                      steps.get("Verify the free-threaded build (3.14t only)", ""))
        self.assertIn("if: matrix.python-version == '3.14t'\n", steps.get("Verify the free-threaded build (3.14t only)", ""))
        for name, part in (("Run pure C tests by group", "ctest --test-dir build -C Release -L core_group"),
                           ("Run C-level CPython binding tests", "-R '^py_.*_tests$'"),
                           ("Run Python facade tests", "python -m pytest python/tests"),
                           ("Run demo unit tests", "unittest discover -s demo/tests")):
            with self.subTest(step=name):
                step = steps.get(name, "")
                self.assertIn(part, step)
                self.assertIn(re.findall(r"^        if: (.*)$", step, re.M), ([], ["success() || failure()"]),
                              "a suite that some legs skip")
        sub = steps.get("Run required subinterpreter tests", "")  # the separate 3.14 job's leg, now on the 3.14 leg
        self.assertIn("run_compat_baseline.py \\\n              --legs subinterpreters", sub)
        self.assertIn("matrix.python-version == '3.14'", sub)
        windows = jobs.get("core-debug-windows", "")  # Windows runs the TL_DEBUG code (F-035, F-036) nowhere else
        for part in ("runs-on: windows-latest", "-DCMAKE_BUILD_TYPE=Debug\n          -DTIMELOG_BUILD_PYTHON=OFF",
                     "ctest --test-dir build -C Debug -L core_group"):
            with self.subTest(part=part):
                self.assertIn(part, windows)

    def test_f071_a_debug_cpython_runs_the_facade_suite(self) -> None:
        # F-093: every deallocation aborted on a Py_DEBUG CPython 3.14, and no CI job used a debug interpreter
        job = _jobs("tests-pr.yml").get("py-debug", "")
        self.assertRegex(job, r"uses: deadsnakes/action@[0-9a-f]{40} ", "no debug interpreter, or a mutable ref")
        for part in ("          debug: true\n", "assert hasattr(sys, 'gettotalrefcount'), ",
                     "-DCMAKE_BUILD_TYPE=Debug -DTIMELOG_SANITIZER=none", "python -m pytest python/tests"):
            with self.subTest(part=part):
                self.assertIn(part, job)

    def test_f071_the_free_threaded_compat_legs_build_and_run_the_test_seams(self) -> None:
        # No GitHub job built the binding's test seams, so the tests they drive (deadlocks, stalls and lifecycle races
        # of a dozen findings) ran only in the local hooks legs
        for workflow in ("compatibility-baseline-pr.yml", "compatibility-baseline-main.yml"):
            with self.subTest(workflow=workflow):
                job = _jobs(workflow)["compatibility-baseline"]
                ft = re.search(r"^          - leg-label: freethreading-3\.14t-ubuntu\n((?:            .*\n)*)", job, re.M)
                self.assertTrue(ft, "trigger not reached: no freethreading leg")
                self.assertIn('            cmake-args: "-DCMAKE_C_FLAGS=-DTL_PY_MODULE_TEST_HOOKS"\n', ft.group(1))
                steps = _steps(job)
                self.assertIn("${{ matrix.cmake-args }}", steps.get("Configure", ""))
                seams = steps.get("Seam tests (freethreading leg only)", "")
                for part in ("matrix.leg-label == 'freethreading-3.14t-ubuntu'", 'TL_REQUIRE_TEST_HOOKS: "1"',
                             "python -m pytest python/tests/test_ft_deadlocks.py python/tests/test_concurrency_stalls.py"):
                    with self.subTest(part=part):
                        self.assertIn(part, seams)

    def test_f148_main_runs_the_pr_workflows_and_the_release_can_call_them(self) -> None:
        # CI-8: pushes to main ran neither the Release-mode nor the Windows suites, nor the packaging and docs checks
        def group(workflow: str) -> str:
            m = re.search(r"^concurrency:\n(?:  #.*\n)*  group: (.*)\n", (WORKFLOWS / workflow).read_text("utf-8"), re.M)
            return m.group(1) if m else ""

        for workflow in ("tests-pr.yml", "packaging-pr.yml", "docs-check.yml"):
            with self.subTest(workflow=workflow):
                on = _on(workflow)
                self.assertIn("  pull_request:\n", on, "trigger not reached: not a pull request workflow")
                self.assertIn("  push:\n    branches: [main]\n", on)
                # one group per ref, so a run on main never cancels a pull request's run
                self.assertTrue(group(workflow).endswith("${{ github.ref }}"), group(workflow))
        for workflow in ("tests-pr.yml", "sanitizers.yml"):  # F-061: the release workflow can need them
            with self.subTest(workflow=workflow):
                self.assertIn("  workflow_call:\n", _on(workflow))
                # a called run takes its caller's ref: from main, it must not cancel main's push run, nor die by it
                self.assertIn("${{ github.event_name }}", group(workflow))

    def test_f148_the_tests_and_packaging_badges_show_main(self) -> None:
        # CI-8: the badges showed the last run of any branch, a pull request's included
        readme = REPO_ROOT / "README.md"
        if not readme.is_file():
            self.skipTest("no README.md in this copy: no badge to check")
        text = readme.read_text(encoding="utf-8")
        for workflow in ("tests-pr.yml", "packaging-pr.yml"):
            with self.subTest(workflow=workflow):
                self.assertIn(f"/VldChk/timelog/actions/workflows/{workflow}/badge.svg?branch=main&event=push)", text)

    def test_f054_a_tag_needs_its_release_notes(self) -> None:
        step = _steps(_jobs("release-pypi.yml")["verify-tag-version"])["Verify tag matches pyproject version"]
        script = textwrap.dedent(step.split("<<'PY'\n")[1].split("PY\n")[0])
        with tempfile.TemporaryDirectory() as td:
            (Path(td) / "docs").mkdir()
            (Path(td) / "pyproject.toml").write_text('[project]\nversion = "1.6.0"\n', encoding="utf-8")
            for heading, body, ok in (("1.6.0", "done", True), ("1.5.0", "done", False),
                                      ("1.6.0 (unreleased)", "done", False), ("1.6.0", "`TBD at CP11`", False)):
                with self.subTest(heading=heading, body=body):
                    (Path(td) / "docs/release-notes.md").write_text(f"# Notes\n\n## {heading}\n\n{body}\n\n## 1.0.0\n\nTBD\n",
                                                                    encoding="utf-8")
                    p = subprocess.run([sys.executable, "-c", script], cwd=td, capture_output=True, text=True,
                                       env={**os.environ, "GITHUB_REF_NAME": "v1.6.0"})
                    self.assertEqual(p.returncode == 0, ok, p.stderr)

    def test_f061_a_tag_publishes_only_from_main(self) -> None:
        # COORD-4, SEC-2: a v* tag on any commit published; the run compared the tag with the version and nothing else.
        # The step's own script runs here on a main of two commits and on a commit off main.
        steps = _steps(_jobs("release-pypi.yml")["verify-tag-version"])
        self.assertIn("          fetch-depth: 0\n", steps.get("Checkout", ""), "the checkout fetches no origin/main")
        step = steps.get("Verify the tag is on main", "")
        self.assertIn("        run: |\n", step, "no step checks that the tag's commit is on main")
        script = textwrap.dedent(step.split("        run: |\n", 1)[1])
        bash = shutil.which("bash")
        if not bash:
            self.skipTest("no bash on this host: the step's script cannot run")
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)

            def commit(msg: str) -> str:  # each its own message: the same parent, tree and second give one SHA
                _git(root, "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false",
                     "commit", "-q", "--allow-empty", "-m", msg)
                return subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], check=True, capture_output=True,
                                      text=True).stdout.strip()

            _git(root, "init", "-q")
            old, tip = commit("old"), commit("tip")
            _git(root, "update-ref", "refs/remotes/origin/main", tip)  # what the checkout's fetch-depth 0 fetches
            _git(root, "checkout", "-q", "--detach", old)
            off = commit("off")  # a commit of a feature branch, or of no branch at all
            _git(root, "update-ref", "refs/tags/origin/main", off)  # cp9b-a-7: a tag of that name must not shadow main
            for where, sha, on_main in (("main", old, True), ("main's tip", tip, True), ("off main", off, False)):
                with self.subTest(tag_on=where):  # as GitHub runs a step with shell: bash
                    r = subprocess.run([bash, "--noprofile", "--norc", "-eo", "pipefail", "-c", script], cwd=root,
                                       capture_output=True, text=True,
                                       env={**os.environ, "GITHUB_SHA": sha, "GITHUB_REF_NAME": "v9.9.9"})
                    self.assertEqual(r.returncode == 0, on_main, r.stdout + r.stderr)

    def test_f061_publishing_needs_the_tests_the_sanitizers_and_both_builds(self) -> None:
        # CODEX-CI-15, REL141-R-6: publishing needed the two build jobs only, so no native test ever ran on the released
        # tree. A called workflow runs with its caller's token, so only the publish job may ask for an OIDC token.
        for workflow, publish in (("release-pypi.yml", "publish-pypi"), ("release-testpypi.yml", "publish-testpypi")):
            with self.subTest(workflow=workflow):
                text = (WORKFLOWS / workflow).read_text(encoding="utf-8")
                header, jobs = text.split("\njobs:\n", 1)[0], _jobs(workflow)
                for job, called in (("tests", "tests-pr.yml"), ("sanitizers", "sanitizers.yml")):
                    self.assertIn(f"    uses: ./.github/workflows/{called}\n", jobs.get(job, ""))
                needs = re.search(r"^    needs: \[(.*)\]$", jobs[publish], re.M)
                self.assertLessEqual({"tests", "sanitizers", "build-sdist", "build-wheels"},
                                     set(needs.group(1).split(", ") if needs else ()))
                self.assertRegex(header, r"\npermissions:\n  contents: read\n")
                self.assertNotRegex(header, r"(?m)^\s+id-token:")
                self.assertEqual([k for k, j in jobs.items() if re.search(r"(?m)^\s+id-token:", j)], [publish])
                self.assertNotIn("secrets: inherit", text)
        jobs = _jobs("release-pypi.yml")
        for job in ("tests", "sanitizers", "build-sdist", "build-wheels"):  # each waits for the tag's checks
            with self.subTest(job=job):
                self.assertIn("    needs: verify-tag-version\n", jobs[job])

    def test_f061_the_release_installs_its_sdist_and_runs_the_suite_before_publishing(self) -> None:
        # CODEX-CI-15: the sdist was never installed, only twine-checked, in the job that holds the publish token
        for workflow, publish in (("release-pypi.yml", "publish-pypi"), ("release-testpypi.yml", "publish-testpypi")):
            with self.subTest(workflow=workflow):
                jobs = _jobs(workflow)
                steps = _steps(jobs["build-sdist"])
                self.assertIn("run: python -m twine check dist/*\n", steps.get("Verify sdist metadata", ""))
                install = steps.get("Sdist install + tests", "")
                for part in ("python -m venv .venv-sdist\n", 'python -m pip install "${sdist_path}[test]"\n',
                             'python -m pytest python/tests -q -m "not stress"\n'):
                    self.assertIn(part, install, "the sdist is published without an install and a test run")
                self.assertNotIn("run:", jobs[publish], "the job that holds the publish token runs commands")

    def test_f063_ci_docs_require_every_job_that_runs_on_each_pull_request(self) -> None:
        # COORD-3, V-CODEX-CI-8: no check was required, and the owner's list lacked the ASan job and CodeQL. A
        # path-filtered workflow reports nothing on a pull request outside its paths: as a required check it blocks it.
        doc = REPO_ROOT / "docs" / "CI_TESTS.md"
        if not doc.is_file():
            self.skipTest("no docs/ in this copy")
        section = doc.read_text(encoding="utf-8").split("## Required Branch Protection Checks", 1)[1]
        section = section.split("\n## ", 1)[0]
        listed = sorted(re.findall(r"^\d+\. `(.+?) / (.+?)`", section, re.M))
        want = []
        for path in sorted(WORKFLOWS.glob("*.yml")):
            title = re.search(r"^name: (.*)$", path.read_text(encoding="utf-8"), re.M).group(1)
            pr = re.search(r"^  pull_request:\n((?:    .*\n)*)", _on(path.name), re.M)
            if not pr or "paths" in pr.group(1):
                self.assertNotIn(title, {w for w, _ in listed}, "it does not run on every pull request")
            elif path.name != "coverage.yml":  # its upload depends on Codecov (CI_TESTS.md)
                want += [(title, check) for check in _check_names(path.name)]
        self.assertTrue(want, "trigger not reached: no workflow runs on every pull request")
        self.assertEqual(listed, sorted(want))
        for setting in ('"pull requests only"', "no bypass actor"):  # the admin merges by pull request only
            self.assertIn(setting, section.lower())

    def test_f062_every_action_is_pinned_to_a_commit_with_its_version(self) -> None:
        # CODEX-CI-3, CODEX-CI-18: 72 of 77 uses: named a tag or a branch, which resolve when the job runs; the publish
        # job ran pypa/gh-action-pypi-publish@release/v1. A workflow of this repository (./) runs at the caller's commit.
        bad, pins = [], {}
        for path in sorted(WORKFLOWS.glob("*.yml")):
            wf, text = _parsed(path), path.read_text(encoding="utf-8")
            uses = [j["uses"] for j in wf["jobs"].values() if "uses" in j] + [s["uses"] for _, _, s in _steps_of(wf) if "uses" in s]
            lines = re.findall(r"^\s*(?:- )?uses: (\S+)(.*)$", text, re.M)
            self.assertEqual(sorted(uses), sorted(r for r, _ in lines), f"{path.name}: a uses: in another spelling")
            for ref, comment in lines:
                pin = re.fullmatch(r"([\w.-]+/[\w.-]+)(?:/[\w./-]+)?@([0-9a-f]{40})", ref)
                version = re.fullmatch(r" # (v\d+\.\d+\.\d+)", comment)
                if pin and version:
                    pins.setdefault(pin.group(1), set()).add((pin.group(2), version.group(1)))
                elif not ref.startswith("./"):
                    bad.append(f"{path.name}: {ref}{comment}")
        self.assertTrue(pins or bad, "trigger not reached: no action to check")
        self.assertEqual(bad, [], "a tag or a branch resolves when the job runs; a pin needs its # vX.Y.Z")
        self.assertEqual({a: sorted(p) for a, p in pins.items() if len(p) > 1}, {}, "one action at two versions")

    def test_f062_the_published_files_are_built_with_pinned_tools(self) -> None:
        # CODEX-CI-3: the jobs that build the published files installed cibuildwheel, build and twine at their latest
        # versions, and every isolated build took the latest scikit-build-core (1.4.0's wheels: 1.0.3). The backend's
        # pins have a file of their own: on macOS and Windows cibuildwheel installs build itself, with its own pins,
        # under the same PIP_CONSTRAINT.
        tools, backend = REPO_ROOT / ".github" / "release-requirements.txt", REPO_ROOT / ".github" / "build-requirements.txt"
        pins = {p.name: set(re.findall(r"^([\w-]+)==\S+$", p.read_text(encoding="utf-8"), re.M)) if p.is_file() else set()
                for p in (tools, backend)}
        self.assertEqual(sorted(pins[tools.name]), ["build", "cibuildwheel", "twine"])
        self.assertEqual(sorted(pins[backend.name]), ["cmake", "ninja", "pathspec", "scikit-build-core"])
        builds = 0
        for workflow in ("packaging-pr.yml", "release-pypi.yml", "release-testpypi.yml"):
            for _, _, step in _steps_of(_parsed(WORKFLOWS / workflow)):
                with self.subTest(workflow=workflow, step=step.get("name")):
                    run, env = re.sub(r"\\\n\s*", " ", step.get("run", "")), step.get("env", {})
                    for line in run.splitlines():
                        if re.search(r"\b(?:pip|pipx|uv|uvx)\b", line) and re.search(r"\b(?:build|twine|cibuildwheel)\b", line):
                            self.assertIn("-c .github/release-requirements.txt", line, "a tool at its latest")
                    if "python -m build" in run:
                        builds += 1
                        self.assertEqual(env.get("PIP_CONSTRAINT"), ".github/build-requirements.txt")
                    if "python -m cibuildwheel" in run:
                        builds += 1
                        self.assertEqual(env.get("CIBW_ENVIRONMENT"), "PIP_CONSTRAINT=.github/build-requirements.txt")
        self.assertEqual(builds, 6, "trigger not reached: an sdist and a wheel step in each of the three workflows")

    def test_f073_every_token_reads_only_but_where_a_job_needs_more(self) -> None:
        # CODEX-CI-17: nine workflows took the repository's default token permissions, and benchmark-methodology-main's
        # job held contents and pull-requests write. A called workflow (tests-pr, sanitizers) gets no more than its
        # caller gives, contents: read.
        more = {("codeql.yml", "analyze"): {"actions": "read", "contents": "read", "security-events": "write"},
                ("coverage.yml", "coverage"): {"contents": "read", "id-token": "write"},
                ("coverage.yml", "native"): {"contents": "read", "id-token": "write"},
                ("release-pypi.yml", "publish-pypi"): {"contents": "read", "id-token": "write"},
                ("release-testpypi.yml", "publish-testpypi"): {"contents": "read", "id-token": "write"}}
        for path in sorted(WORKFLOWS.glob("*.yml")):
            wf = _parsed(path)
            with self.subTest(workflow=path.name):
                self.assertEqual(wf.get("permissions"), {"contents": "read"})
                for key, job in wf["jobs"].items():  # a string is read-all or write-all
                    self.assertEqual(job.get("permissions", {}), more.get((path.name, key), job.get("permissions", {})), key)
                    if (path.name, key) not in more:
                        self.assertIn(job.get("permissions", {}), ({}, {"contents": "read"}), key)

    def test_f075_native_coverage_runs_every_suite_and_fails_under_its_ratchet(self) -> None:
        # CODEX-CI-20, COORD-19: coverage.yml measured 2 Python files and none of the C. The native job builds with gcov,
        # runs the core groups, the binding ctests and pytest, and fails under the ratchet, which only rises.
        jobs = _jobs("coverage.yml")
        self.assertIn("flags: python-facade", jobs["coverage"])
        job = jobs.get("native", "")
        self.assertTrue(job, "no native coverage job")
        for want in ("-DCMAKE_BUILD_TYPE=Debug", "-DTIMELOG_SANITIZER=none", "--coverage -fprofile-update=atomic",
                     "-L core_group", "'^py_.*_tests$'", "pytest python/tests", "--filter core/src",
                     "--filter bindings/cpython/src", "--merge-mode-functions=separate", "GITHUB_STEP_SUMMARY",
                     "flags: native"):
            with self.subTest(want=want):
                self.assertIn(want, job)
        self.assertRegex(job, r"\bgcovr==\d", "a tool at its latest")
        ratchet = re.search(r"--fail-under-line (\d+)", job)
        self.assertTrue(ratchet, "no ratchet")
        self.assertGreaterEqual(int(ratchet.group(1)), 92, "the ratchet only rises (92 at CP9a)")
        step = next(s for s in _parsed(WORKFLOWS / "coverage.yml")["jobs"]["native"]["steps"] if "--fail-under-line" in s.get("run", ""))
        self.assertEqual(step.get("shell"), "bash", "without pipefail tee swallows gcovr's failure: the ratchet cannot fail")

    def test_f064_no_workflow_has_a_schedule(self) -> None:
        # COORD-2: GitHub disables a workflow that has a schedule after 60 days without repository activity, and a
        # disabled workflow runs on no trigger: CodeQL, Correctness E2E (Main) and Benchmark Methodology (Main) stopped
        self.assertEqual([p.name for p in sorted(WORKFLOWS.glob("*.yml")) if "schedule" in _parsed(p)["on"]], [])
        for workflow in ("codeql.yml", "correctness-e2e-main.yml", "benchmark-methodology-main.yml"):
            with self.subTest(workflow=workflow):  # what still starts them
                on = _parsed(WORKFLOWS / workflow)["on"]
                self.assertEqual(on["push"]["branches"], ["main"])
                self.assertIn("workflow_dispatch", on)

    def test_f147_every_job_stops_before_githubs_six_hours(self) -> None:
        # CI-7: no job had timeout-minutes, so a hang held a runner for six hours. A job that calls a workflow takes
        # none (GitHub refuses it there): the called workflow's jobs carry their own.
        longer = {("benchmark-methodology-main.yml", "methodology-main"): 90,  # 41 min, the last green runs
                  ("release-pypi.yml", "build-wheels"): 60, ("release-testpypi.yml", "build-wheels"): 60}  # 19 min
        for path in sorted(WORKFLOWS.glob("*.yml")):
            for key, job in _parsed(path)["jobs"].items():
                with self.subTest(workflow=path.name, job=key):
                    if "uses" in job:
                        self.assertNotIn("timeout-minutes", job)
                    else:
                        self.assertLessEqual(int(job.get("timeout-minutes", 10**6)), longer.get((path.name, key), 30))

    def test_f147_every_binding_ctest_has_a_timeout(self) -> None:
        # CI-7: the py_* CTest entries had no TIMEOUT, so a hung binding test held its CI job; the core groups have 600 s
        cmake = REPO_ROOT / "bindings" / "cpython" / "CMakeLists.txt"
        if not cmake.is_file():  # the py-313 leg's demo home copies demo/, .github and pyproject.toml only
            self.skipTest("no bindings/ in this copy: no binding ctest to time out")
        text = cmake.read_text(encoding="utf-8")
        tests = set(re.findall(r"add_test\(NAME (py_\w+_tests)\b", text))
        self.assertTrue(tests, "trigger not reached: no binding ctest")
        timed = set()
        for call in re.findall(r"(?ms)^\s*set_tests_properties\((.*?)\)$", text):  # its ) ends a line
            names, _, props = call.partition("PROPERTIES")
            m = re.search(r"\bTIMEOUT (\d+)", props)
            if m and 0 < int(m.group(1)) <= 300:  # CTest reads 0 as no limit
                timed.update(names.split())
        self.assertEqual(sorted(tests - timed), [], "a hung binding test runs until the job's own limit")

    def test_f074_path_filters_name_every_input_of_their_workflow(self) -> None:
        # CODEX-CI-19: the release commit changed only CMakeLists.txt and pyproject.toml (the version CMake reads), and
        # neither Benchmark Methodology (Main) nor Correctness E2E (Main) started on it. A filtered workflow's inputs:
        # the build files, the engine it builds, its own file, the requirement files it installs and the scripts it runs.
        filtered = 0
        for path in sorted(WORKFLOWS.glob("*.yml")):
            text = path.read_text(encoding="utf-8")
            inputs = {"CMakeLists.txt", "pyproject.toml", "core/src/tl_timelog.c", "bindings/cpython/src/module.c",
                      "python/timelog/__init__.py", f".github/workflows/{path.name}", *re.findall(r"-r (\S+)", text),
                      *re.findall(r"\bpython3? (?:-m pytest )?((?:[\w-]+/)+[\w-]+\.py)\b", text)}
            for trigger in _parsed(path)["on"].values():
                if isinstance(trigger, dict):
                    self.assertNotIn("paths-ignore", trigger, path.name)
                    globs = trigger.get("paths", ())
                    filtered += bool(globs)
                    self.assertEqual([g for g in globs if g.startswith("!")], [], f"{path.name}: a negation")
                    for name in sorted(inputs) if globs else ():
                        with self.subTest(workflow=path.name, input=name):
                            self.assertTrue(any(_github_glob(g, name) for g in globs), "a change to it starts no run")
        self.assertTrue(filtered, "trigger not reached: no path filter to check")

    def test_every_workflow_parses_and_no_job_or_step_can_stop_gating(self) -> None:
        # cp9b-c-3 to -9: these tests read one spelling of each file. Here: GitHub's reading. A .yaml file also runs, and
        # a composite action holds uses: of its own. A job with an if: can skip, and a required check that skips passes.
        self.assertFalse((REPO_ROOT / ".github" / "actions").exists(), "a composite action no test here reads")
        lint = [s["run"] for _, _, s in _steps_of(_parsed(WORKFLOWS / "docs-check.yml")) if s["name"] == "Run actionlint"]
        self.assertEqual(lint, ["python -m pip install actionlint-py==1.7.12.25\nactionlint -shellcheck= -pyflakes=\n"])
        files = sorted(WORKFLOWS.iterdir())
        self.assertTrue(files, "trigger not reached: no workflow to read")
        for path in files:
            with self.subTest(workflow=path.name):
                self.assertEqual(path.suffix, ".yml", "GitHub runs it, and these tests read .yml")
                wf = _parsed(path)
                for key, job in wf["jobs"].items():
                    self.assertFalse({"if", "continue-on-error"} & set(job), key)
                    needs = job.get("needs", [])
                    self.assertLessEqual(set([needs] if isinstance(needs, str) else needs), set(wf["jobs"]), key)
                for key, _, step in _steps_of(wf):
                    self.assertIn("name", step, f"{key}: a nameless step, in a log and to these tests")
                    self.assertNotIn("continue-on-error", step, key)
                    run = step.get("run", "")
                    if "set +e" in run:  # the suite's status, not tee's, nor a fixed one
                        self.assertRegex(run, r'exit_code=\$\{PIPESTATUS\[0\]\}[\s\S]*\bexit "?\$exit_code"?\s*$|exit "\$\{PIPESTATUS\[0\]\}"\s*$', step["name"])
                    if re.search(r"(?m)^\s*(?:setarch -R )?ctest\b", run):
                        self.assertIn("--no-tests=error", run, step["name"])
                        self.assertNotRegex(run, r"\s-E\s", step["name"])

    def test_f148_a_push_to_main_starts_every_check_in_full(self) -> None:
        for workflow in ("tests-pr.yml", "packaging-pr.yml", "docs-check.yml", "sanitizers.yml", "coverage.yml"):
            with self.subTest(workflow=workflow):
                self.assertEqual(_parsed(WORKFLOWS / workflow)["on"]["push"], {"branches": ["main"]})

    def test_f061_nothing_opens_the_release_gate(self) -> None:
        # cp9b-a-4, cp9b-c-7: the other F-061 tests guard the lines, this one the gate: only the publish job uploads, it
        # needs every check, it holds its environment (the reviewer), and no job or ancestry step can be switched off.
        for workflow, publish, env, on in (("release-pypi.yml", "publish-pypi", "pypi", {"push": {"tags": ["v*"]}}),
                                           ("release-testpypi.yml", "publish-testpypi", "testpypi", {"workflow_dispatch": ""})):
            with self.subTest(workflow=workflow):
                wf = _parsed(WORKFLOWS / workflow)
                self.assertEqual(wf["on"], on)
                job = wf["jobs"][publish]
                self.assertEqual(job.get("environment", {}).get("name"), env)
                uploads = [k for k, _, s in _steps_of(wf)
                           if "pypi-publish" in s.get("uses", "") or re.search(r"twine\s+upload", s.get("run", ""))]
                self.assertEqual(uploads, [publish])
        steps = {s["name"]: s for _, _, s in _steps_of(_parsed(WORKFLOWS / "release-pypi.yml"))}
        self.assertNotIn("if", steps["Verify the tag is on main"])

    def test_f076_f077_the_benchmark_workflows_measure_with_numpy_and_open_no_pull_request(self) -> None:
        # cp9b-b-2: neither installed numpy, so F4 and F5 read nothing in CI and passed with 0 records
        for workflow in ("benchmark-methodology-pr.yml", "benchmark-methodology-main.yml"):
            with self.subTest(workflow=workflow):
                wf = _parsed(WORKFLOWS / workflow)
                runs = "\n".join(s.get("run", "") for _, _, s in _steps_of(wf))
                self.assertIn("python -m pip install numpy==2.5.3\n", runs + "\n")
                self.assertIn("--no-tracemalloc", runs)
                self.assertEqual([s["uses"] for _, _, s in _steps_of(wf) if "create-pull-request" in s.get("uses", "")], [])

    def test_f151_the_methodology_pr_measures_the_comparison_and_checks_its_file(self) -> None:
        steps = _parsed(WORKFLOWS / "benchmark-methodology-pr.yml")["jobs"]["methodology-pr"]["steps"]
        names = [s.get("name") for s in steps]
        step = steps[names.index("Run the comparison with plain Python structures")]
        result = "demo/benchmark_runs/compare_baselines_${{ runner.os }}.json"
        self.assertEqual(step["run"], f"python demo/compare_baselines.py --smoke --json {result}\n"
                                      f"python demo/compare_baselines.py --check {result}\n")
        self.assertEqual(step["env"]["PYTHONPATH"], "${{ github.workspace }}/python")  # the staged build
        self.assertEqual(step["shell"], "bash")  # -eo pipefail: the smoke's status counts, not only the check's
        self.assertLess(names.index("Build e2e targets"), names.index(step["name"]))
        self.assertIn("python -m pip install sortedcontainers==2.4.0",
                      [s.get("run", "").strip() for s in steps], "without it the SortedKeyList cells only skip")
        upload = next(s for s in steps if s.get("name") == "Upload benchmark artifacts")
        self.assertIn(result, upload["with"]["path"])

    def test_f086_f065_the_repository_files_stay(self) -> None:
        for name, there in (("SECURITY.md", True), ("clang_tidy_wrapper", False)):
            if (REPO_ROOT / "CMakeLists.txt").is_file():  # the py-313 leg's demo home holds neither
                self.assertEqual((REPO_ROOT / name).exists(), there, name)
        cfg = _parsed(REPO_ROOT / ".github" / "dependabot.yml")
        self.assertEqual([u["package-ecosystem"] for u in cfg["updates"] if u.get("open-pull-requests-limit") == "0"], [])

    def test_f065_dependabot_proposes_updates_for_every_pin(self) -> None:
        # COORD-5, CODEX-CI-18: no update automation, so the pins of F-062 could only age. Weekly, grouped: the actions,
        # and pip for every requirements file a workflow installs from and for pyproject.toml.
        cfg = REPO_ROOT / ".github" / "dependabot.yml"
        self.assertTrue(cfg.is_file(), "no .github/dependabot.yml: nothing proposes an update")
        entries = {re.search(r"package-ecosystem: (\S+)", e).group(1): e
                   for e in re.split(r"(?m)^  - (?=package-ecosystem:)", cfg.read_text(encoding="utf-8"))[1:]}
        self.assertEqual(sorted(entries), ["github-actions", "pip"])
        for eco, entry in entries.items():
            with self.subTest(ecosystem=eco):
                self.assertIn("      interval: weekly\n", entry)
                self.assertIn("    groups:\n", entry)
        dirs = set(re.findall(r'^\s+- "(/[^"]*)"$', entries["pip"], re.M))
        files = {"pyproject.toml"}
        for path in WORKFLOWS.glob("*.yml"):
            files |= set(re.findall(r"(?:-[rc] |PIP_CONSTRAINT[:=] ?)(\S*requirements\S*\.txt)", path.read_text("utf-8")))
        self.assertGreater(len(files), 1, "trigger not reached: no workflow installs from a requirements file")
        for name in sorted(files):
            with self.subTest(file=name):
                parent = Path(name).parent.as_posix()
                self.assertIn("/" if parent == "." else f"/{parent}", dirs)

    def test_f313_claim8_the_asan_job_deselects_the_timing_tests(self) -> None:
        # F-313, claim 8: pyproject.toml says the sanitizer legs deselect `timing`, and the ASan job ran python/tests with
        # no filter, so three tests that compare the cost of one operation at two sizes ran under ASan
        self.assertIn("sanitizer legs deselect it", (REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8"))
        runs = [s.get("run", "") for _, _, s in _steps_of(_parsed(WORKFLOWS / "sanitizers.yml"))]
        facade = [r for r in runs if re.search(r"pytest python/tests\b", r)]
        self.assertTrue(facade, "trigger not reached: no step runs the facade suite under a sanitizer")
        for run in facade:
            self.assertIn('-m "not timing"', run)

    def test_f313_claim8_the_ci_docs_name_each_test_with_its_own_time_limit(self) -> None:
        # F-313, claim 8: CI_TESTS.md said a test still running after 120 s ends the run, and named no test that sets its
        # own bound: the durability slice has 3,600 s, which its job's 30 minutes cut first
        doc = REPO_ROOT / "docs" / "CI_TESTS.md"
        if not doc.is_file() or not (REPO_ROOT / "python" / "tests").is_dir():
            self.skipTest("no docs/ or python/tests in this copy")
        rules = doc.read_text(encoding="utf-8").split("## Workflow Rules", 1)[1].split("\n## ", 1)[0]
        marks = [(f"{d}/{p.name}", int(s)) for d in ("python/tests", "demo/tests")
                 for p in sorted((REPO_ROOT / d).glob("*.py"))
                 for s in re.findall(r"pytest\.mark\.timeout\((\d+)\)", p.read_text(encoding="utf-8"))]
        self.assertTrue(marks, "trigger not reached: no test sets its own time limit")
        for path, secs in marks:
            with self.subTest(test=path):
                self.assertIn(f"`{path}` has {secs:,} s", rules)

    def test_f313_claim10_a_called_workflow_never_shares_a_group_with_its_own_run(self) -> None:
        # F-313, claim 10: a called workflow runs with its caller's github context, name, event and ref. A TestPyPI
        # rehearsal of a branch and a Sanitizers run started by hand on it had one group, so each cancelled the other.
        # The refs are taken equal: a group must not lean on a trigger's branch or tag filter.
        wfs = {p.name: _parsed(p) for p in sorted(WORKFLOWS.glob("*.yml"))}
        calls = sorted({(job["uses"].rsplit("/", 1)[1], wf["name"], event) for wf in wfs.values()
                        for job in wf["jobs"].values() if job.get("uses", "").startswith("./.github/workflows/")
                        for event in wf["on"]})
        self.assertTrue(calls, "trigger not reached: no workflow calls another")

        def group(wf: dict, workflow: str, event: str) -> str:
            g = wf["concurrency"]["group"]
            for key, value in (("workflow", workflow), ("event_name", event), ("ref", "refs/heads/r")):
                g = g.replace("${{ github." + key + " }}", value)
            self.assertNotIn("${{", g, "an expression this test cannot render")
            return g

        for called, caller, event in calls:
            wf = wfs[called]
            own = {group(wf, wf["name"], e) for e in wf["on"] if e != "workflow_call"}
            with self.subTest(called=called, caller=caller, event=event):
                self.assertNotIn(group(wf, caller, event), own)

    def test_f313_claim3_each_cmake_file_declares_the_floor_its_features_need(self) -> None:
        # F-313, claim 3: both files declared CMake 3.15. CMake 4.2.3's own help dates C_STANDARD 17 to 3.21
        # (--help-property C_STANDARD), Development.Module and Development.Embed to 3.18 and WITH_SOABI to 3.17
        # (--help-module FindPython3). The floors are read from that help, not run: no older CMake is at hand.
        if not (REPO_ROOT / "bindings" / "cpython" / "CMakeLists.txt").is_file():
            self.skipTest("no CMake files in this copy")
        needs = {"CMakeLists.txt": {r"set\(CMAKE_C_STANDARD 17\)": (3, 21)},
                 "bindings/cpython/CMakeLists.txt": {r"\bDevelopment\.(Module|Embed)\b": (3, 18),
                                                     r"\bWITH_SOABI\b": (3, 17)}}
        floors = {}
        for name, features in needs.items():
            text = (REPO_ROOT / name).read_text(encoding="utf-8")
            floor = re.search(r"(?m)^cmake_minimum_required\(VERSION (\d+)\.(\d+)\)$", text)
            floors[name] = tuple(map(int, floor.groups()))
            for feature, version in features.items():
                with self.subTest(file=name, feature=feature):
                    self.assertRegex(text, feature, "trigger not reached: the feature left the file")
                    self.assertGreaterEqual(floors[name], version)
        top = "%d.%d" % floors["CMakeLists.txt"]
        # cmake.version unset: scikit-build-core 0.10+ reads cmake_minimum_required from CMakeLists.txt, and fetches a
        # CMake that meets it when the host's is older
        skb = tomllib.loads((REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8"))["tool"]["scikit-build"]
        self.assertNotIn("version", skb.get("cmake", {}))
        self.assertNotIn("minimum-version", skb)
        named = [(p.name, v) for p in [REPO_ROOT / "README.md", *sorted((REPO_ROOT / "docs").glob("*.md"))]
                 for v in re.findall(r"CMake (\d+\.\d+) or later", p.read_text(encoding="utf-8"))]
        self.assertTrue(named, "no doc names the CMake a build needs")
        for doc, version in named:
            with self.subTest(doc=doc):
                self.assertEqual(version, top)

    def test_f313_coord34_a_doc_that_runs_demo_tests_installs_pyyaml_first(self) -> None:
        # F-313, COORD-34: without PyYAML the WorkflowTests error at `import yaml`, by design, so they never pass
        # vacuously. requirements-test.txt names PyYAML, but CI_TESTS.md's dry run ran demo/tests without installing it.
        reqs = REPO_ROOT / "requirements-test.txt"
        if reqs.is_file():  # the py-313 leg's demo home holds none
            self.assertRegex(reqs.read_text(encoding="utf-8"), r"(?m)^pyyaml>=")
        runs = [(p.name, block) for p in [REPO_ROOT / "README.md", *sorted((REPO_ROOT / "docs").rglob("*.md"))]
                for block in re.findall(r"```[a-z]*\n(.*?)```", p.read_text(encoding="utf-8"), re.S)
                if "demo/tests" in block]
        self.assertTrue(runs, "trigger not reached: no doc runs demo/tests")
        for doc, block in runs:
            with self.subTest(doc=doc):
                self.assertIn("pip install -r requirements-test.txt", block.split("demo/tests")[0])


def _race(cur: str, prev: str, prev_state: str, lib: str = "_timelog.cpython-314t-x86_64-linux-gnu.so",
          alloc_by_finished: bool = False) -> str:
    """A TSan data-race report shaped like the ft-tsan ones (thread T8 runs, T7's state is prev_state)."""
    thread = "  Thread {} 'Thread-{} (work' (tid={}, {}) created by main thread at:\n    #0 pthread_create x.cpp:1 " \
             "(libtsan.so+0x5ac1a)\n\n"
    alloc = ("  Location is heap block of size 32 at 0x7208 allocated by thread T5:\n    #0 malloc x.cpp:2 "
             "(libtsan.so+0x54b3f)\n\n") if alloc_by_finished else ""
    return ("==================\nWARNING: ThreadSanitizer: data race (pid=7)\n"
            f"  Write of size 8 at 0x7208 by thread T8:\n    #0 {cur} src.c:10 ({lib}+0x14c95)\n\n"
            f"  Previous write of size 8 at 0x7208 by thread T7:\n    #0 {prev} src.c:20 ({lib}+0x14e61)\n\n"
            + alloc + thread.format("T8", 8, 11, "running") + thread.format("T7", 7, 10, prev_state)
            + ("" if not alloc else thread.format("T5", 5, 9, "finished"))
            + f"SUMMARY: ThreadSanitizer: data race src.c:10 in {cur}\n==================\n")


# ft-tsan-full with no suppressions, test_f004_config_dict_mutated_during_construction (abridged): both accesses are
# CPython's own (its PyObject_Realloc race #132070, in CPython's suppression list); timelog is only the caller.
F084_CPYTHON_RACE_UNDER_TIMELOG = """==================
WARNING: ThreadSanitizer: data race (pid=4117467)
  Write of size 8 at 0x7fffb6060fa0 by thread T2:
    #0 memcpy sanitizer_common_interceptors_memintrinsics.inc:115 (libtsan.so.2+0x8bd30)
    #1 memcpy sanitizer_common_interceptors_memintrinsics.inc:107 (libtsan.so.2+0x8bd30)
    #2 _mi_memcpy Include/internal/mimalloc/mimalloc/internal.h:929 (python3.14t+0x25214a)
    #3 PyObject_Realloc Objects/obmalloc.c:1500 (python3.14t+0x25b0eb)

  Previous atomic read of size 8 at 0x7fffb6060fa0 by thread T4:
    #0 _Py_atomic_load_uintptr_relaxed Include/cpython/pyatomic_gcc.h:375 (python3.14t+0x8dd36)
    #1 PyDict_GetItemStringRef Objects/dictobject.c:4994 (python3.14t+0x1f99c7)
    #2 tl_py_dict_get_string_ref py_compat.h:20 (_timelog.cpython-314t-x86_64-linux-gnu.so+0xb132)
    #3 pytimelog_init_impl py_timelog.c:1107 (_timelog.cpython-314t-x86_64-linux-gnu.so+0xbe02)

  Thread T2 'Thread-2 (mutat' (tid=4117669, running) created by main thread at:
    #0 pthread_create tsan_interceptors_posix.cpp:1022 (libtsan.so.2+0x5ac1a)
    #1 do_start_joinable_thread Python/thread_pthread.h:289 (python3.14t+0x49f2de)

  Thread T4 'Thread-4 (build' (tid=4117671, running) created by main thread at:
    #0 pthread_create tsan_interceptors_posix.cpp:1022 (libtsan.so.2+0x5ac1a)
    #1 do_start_joinable_thread Python/thread_pthread.h:289 (python3.14t+0x49f2de)

SUMMARY: ThreadSanitizer: data race sanitizer_common_interceptors_memintrinsics.inc:115 in memcpy
==================
"""

# ft-tsan-full with F-004 reverted (dict_validate_keys walks the caller's dict with no critical section) while two
# threads reassign one of its values (abridged, review cp2b-a's probe, e2e/review-cp2b-a/f004rev/rep-mutant): both
# accesses run in CPython, timelog is frame #3 of the walking stack, and CPython's own list does not name the race.
_F084_WRITE = """  {} of size 8 at 0x7fffb2ca5e30 by thread T1:
    #0 _Py_atomic_store_ptr_release Include/cpython/pyatomic_gcc.h:565 (python3.14t+0x1fec3e)
    #1 insertdict Objects/dictobject.c:1877 (python3.14t+0x1fec3e)
    #2 setitem_take2_lock_held Objects/dictobject.c:2636 (python3.14t+0x200dc4)
    #3 _PyEval_EvalFrameDefault Python/generated_cases.c.h:11561 (python3.14t+0xa6cd6)

"""
_F084_WALK = """  {} of size 8 at 0x7fffb2ca5e30 by thread T3:
    #0 _PyDict_Next Objects/dictobject.c:2976 (python3.14t+0x1eef32)
    #1 _PyDict_Next Objects/dictobject.c:2955 (python3.14t+0x1f8939)
    #2 PyDict_Next Objects/dictobject.c:3030 (python3.14t+0x1f8939)
    #3 dict_validate_keys py_timelog.c:822 (_timelog.cpython-314t-x86_64-linux-gnu.so+0xb073)
    #4 pytimelog_init_impl py_timelog.c:1057 (_timelog.cpython-314t-x86_64-linux-gnu.so+0xb8cf)

"""
_F084_THREADS = "".join(f"""  Thread T{n} 'Thread-{n} ({w}' (tid=22778{n}0, running) created by main thread at:
    #0 pthread_create tsan_interceptors_posix.cpp:1022 (libtsan.so.2+0x5ac1a)
    #1 do_start_joinable_thread Python/thread_pthread.h:289 (python3.14t+0x49f2de)

""" for n, w in ((1, "mutat"), (3, "build")))
F084_CAPI_RACE_UNDER_TIMELOG = "".join(  # the report holds both orders of the race
    "==================\nWARNING: ThreadSanitizer: data race (pid=2277854)\n" + first + then + _F084_THREADS
    + f"SUMMARY: ThreadSanitizer: data race {where}\n==================\n" for first, then, where in (
        (_F084_WRITE.format("Atomic write"), _F084_WALK.format("Previous read"),
         "Include/cpython/pyatomic_gcc.h:565 in _Py_atomic_store_ptr_release"),
        (_F084_WALK.format("Read"), _F084_WRITE.format("Previous atomic write"),
         "Objects/dictobject.c:2976 in _PyDict_Next")))

# ft-tsan with the F-067 read stress's collector on (abridged, the first of 6):
# the collector traverses a new iterator under its stop-the-world, which TSan cannot see on a stock interpreter.
GC_TRAVERSE_RACE = """==================
WARNING: ThreadSanitizer: data race (pid=744846)
  Read of size 8 at 0x7fffb82327e8 by thread T4:
    #0 PyPageSpanIter_traverse py_span_iter.c:270 (_timelog.cpython-314t-x86_64-linux-gnu.so+0x15ef9)
    #1 gc_propagate_alive Python/gc_free_threading.c:1361 (libpython3.14t.so.1.0+0x2d3aec)
    #2 gc_mark_alive_from_roots Python/gc_free_threading.c:1433 (libpython3.14t.so.1.0+0x2d3aec)

  Previous write of size 8 at 0x7fffb82327e8 by thread T5:
    #0 PyPageSpanIter_Create py_span_iter.c:202 (_timelog.cpython-314t-x86_64-linux-gnu.so+0x16a13)
    #1 PyTimelog_page_spans py_timelog.c:3288 (_timelog.cpython-314t-x86_64-linux-gnu.so+0xda64)
    #2 method_vectorcall_VARARGS_KEYWORDS Objects/descrobject.c:359 (libpython3.14t.so.1.0+0x128d30)

  Thread T4 'Thread-2 (colle' (tid=745195, running) created by main thread at:
    #0 pthread_create tsan_interceptors_posix.cpp:1022 (libtsan.so+0x5ac1a)
    #1 do_start_joinable_thread Python/thread_pthread.h:289 (libpython3.14t.so.1.0+0x336a06)

  Thread T5 'Thread-3 (reade' (tid=745197, running) created by main thread at:
    #0 pthread_create tsan_interceptors_posix.cpp:1022 (libtsan.so+0x5ac1a)
    #1 do_start_joinable_thread Python/thread_pthread.h:289 (libpython3.14t.so.1.0+0x336a06)

SUMMARY: ThreadSanitizer: data race py_span_iter.c:270 in PyPageSpanIter_traverse
==================
"""


def _alive(pid: int) -> bool:
    try:
        return Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0] != "Z"
    except FileNotFoundError:
        return False


def _ab(test: unittest.TestCase):
    """benchmarks/ab.py (the A/B gate), or a skip: the matrix runs demo/tests in a copy of demo/ and lab/ only."""
    if not (REPO_ROOT / "benchmarks" / "ab.py").is_file():
        test.skipTest("no benchmarks/ in this copy")
    if str(REPO_ROOT / "benchmarks") not in sys.path:
        sys.path.insert(0, str(REPO_ROOT / "benchmarks"))
    import ab
    return ab


def _verdict(ab, text: str, ratio: float) -> str:
    """ab.judge on a py_append row `ratio` times slower in every rep (no spread: no slack), under an accepted.txt that
    holds text."""
    with tempfile.TemporaryDirectory() as td:
        acc = Path(td) / "accepted.txt"
        acc.write_text(text)
        row = {"name": "py_append", "a": [100.0] * 3, "b": [100.0 * ratio] * 3, "skip_a": "", "skip_b": ""}
        return ab.judge(row, ab.accepted(acc))


@unittest.skipUnless(LINUX, "the matrix machinery runs on Linux only")
class MatrixMachineryTests(unittest.TestCase):
    """demo/ci/validate_matrix.py, mutants.py, revert_check.py and benchmarks/ab.py on planted inputs."""

    def test_f192_a_timeout_reaches_the_grandchildren_of_a_nested_driver(self) -> None:
        # The matrix runs mutants.py, which runs each suite in a session of its own: the outer timeout must still end
        # the suite's processes (and a shell's background child).
        with tempfile.TemporaryDirectory() as td:
            pidfile, inner_log = Path(td) / "pid", Path(td) / "inner.log"
            inner = (f"import sys, pathlib; sys.path.insert(0, {str(CI)!r}); import validate_matrix as vm; "
                     f"vm.kill_live_on_signals(); vm.run(['sh', '-c', 'sleep 30 & echo $! > {pidfile}; wait'], "
                     f"pathlib.Path({str(inner_log)!r}))")
            rc, out = vm.run([sys.executable, "-c", inner], Path(td) / "outer.log", timeout=3)
            self.assertEqual(rc, 124, out)
            self.assertTrue(pidfile.exists(), "trigger not reached: the inner command never started")
            pid = int(pidfile.read_text())
        deadline = time.monotonic() + 5
        while _alive(pid) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertFalse(_alive(pid), "the inner suite's process outlived the outer timeout")

    def test_f193_a_heavy_slot_names_its_holder_to_a_waiting_run(self) -> None:
        with tempfile.TemporaryDirectory() as td, \
                mock.patch.dict(os.environ, {"TL_HEAVY_LOCK_DIR": td, "TL_HEAVY_SLOTS": "1"}):
            os.environ.pop("TL_HEAVY_SLOT_HELD", None)
            slot = vm.heavy_slot(Path("/runs/A"))
            holder = f"pid {os.getpid()}, root /runs/A, since "
            try:
                self.assertIn(holder, (Path(td) / "slot0").read_text())
                env = {k: v for k, v in os.environ.items() if k != "TL_HEAVY_SLOT_HELD"}
                code = (f"import sys, pathlib; sys.path.insert(0, {str(CI)!r}); import validate_matrix as vm; "
                        "vm.heavy_slot(pathlib.Path('/runs/B'))")
                waiter = subprocess.Popen([sys.executable, "-c", code], stderr=subprocess.PIPE, text=True, env=env)
                try:
                    line = waiter.stderr.readline()  # printed before its first 15 s sleep
                finally:
                    waiter.kill()
                    waiter.wait()
                    waiter.stderr.close()
                self.assertIn("waiting for one of 1 heavy-run slots", line)
                self.assertIn(holder, line)
            finally:
                slot.close()

    def test_f182_the_typing_gate_compares_errors_not_counts(self) -> None:
        pkg = Path("/pkg")
        mypy = "\n".join(json.dumps(d) for d in (
            {"file": "timelog/__init__.py", "line": 7, "message": "Function is missing a type annotation",
             "code": "no-untyped-def", "severity": "error"},
            {"file": "timelog/__init__.py", "line": 8, "message": "a note", "code": None, "severity": "note"}))
        pyright = "WARNING: a line before the report\n" + json.dumps({"generalDiagnostics": [
            {"file": "/pkg/timelog/_api.py", "severity": "error", "rule": "reportArgumentType",
             "message": "Argument of type \"str\"\n  more detail", "range": {}}], "summary": {"filesAnalyzed": 3}})
        ruff = json.dumps([{"filename": "/src/python/timelog/__init__.py", "code": "F841",
                            "message": "Local variable `x` is assigned to but never used", "location": {"row": 3}}])
        got = (vm.typing_errors("mypy", mypy, pkg, 1) + vm.typing_errors("pyright", pyright, pkg, 1)
               + vm.typing_errors("ruff", ruff, Path("/src/python"), 1))
        self.assertEqual(got, ["mypy timelog/__init__.py no-untyped-def Function is missing a type annotation",
                               "pyright timelog/_api.py reportArgumentType Argument of type \"str\"",
                               "ruff timelog/__init__.py F841 Local variable `x` is assigned to but never used"])
        versions = {"mypy": "2.4.0"}
        base = "# header\nversion mypy 2.4.0\n" + "".join(e + "\n" for e in got)
        self.assertEqual(vm.typing_gate(base, got, versions), [])
        # cp0-a-2's swap: one error fixed pays for a new one at the same count
        swapped = [got[0], got[1], "mypy timelog/__init__.py assignment Incompatible types in assignment"]
        self.assertEqual(vm.typing_gate(base, swapped, versions),
                         ["new: mypy timelog/__init__.py assignment Incompatible types in assignment",
                          "gone: ruff timelog/__init__.py F841 Local variable `x` is assigned to but never used"])
        self.assertEqual(vm.typing_gate(base, got, {"mypy": "2.5.0"}),
                         ["mypy 2.5.0 installed, the baseline is for 2.4.0"])
        with self.assertRaises(ValueError):
            vm.typing_errors("pyright", "pyright crashed before writing a report", pkg, 1)

    def test_f182_a_tool_that_crashed_or_analysed_nothing_fails(self) -> None:
        # cp0-v-7: once a tool's baseline is empty, a crash (exit status 2 or more, or a signal) or a pyright run over
        # no file gave no error, so the gate passed
        pkg = Path("/pkg")
        files = {n: json.dumps({"generalDiagnostics": [], "summary": {"filesAnalyzed": n}}) for n in (0, 3)}
        self.assertEqual(vm.typing_errors("pyright", files[3], pkg, 0) + vm.typing_errors("mypy", "", pkg, 0), [])
        for tool, out, rc in (("pyright", files[0], 0), ("mypy", "", 2), ("mypy", "", -11), ("ruff", "[]", 2),
                              ("pyright", files[3], 3)):
            with self.subTest(tool=tool, rc=rc), self.assertRaises(ValueError):
                vm.typing_errors(tool, out, pkg, rc)

    def test_f183_a_lab_leg_needs_every_scenario(self) -> None:
        total = "  TOTAL: {0} passed, 0 failed, 0 skipped (of {0}) | 2858 cases | 83.3s wall"
        self.assertEqual(vm.lab_count(total.format(112), 112), "")
        self.assertEqual(vm.lab_count(total.format(106), 112), "the lab ran 106 scenarios, not 112")  # cp0-a-5
        self.assertEqual(vm.lab_count("", 14), "the lab ran no scenarios, not 14")
        self.assertEqual(vm.lab_count("  TOTAL: 106 passed, 0 failed, 6 skipped (of 112) | 2858 cases", 112),
                         "the lab skipped 6 of its 112 scenarios")  # cp0-v-9: hypothesis or numpy missing
        self.assertEqual(vm.LAB_ALL, 126)
        self.assertEqual(sum(vm.LAB_CONCURRENT.values()), 14)

    def test_f087_the_lab_really_compacts_in_manual_mode(self) -> None:
        # CRITIC-1: compact() only arms a request in manual mode and the lab never called maint_step: 2,551 instances,
        # 0 compactions. Its compact() drains, and fails when L0 segments were not compacted or the drain does not settle.
        if not (REPO_ROOT / "lab" / "harness.py").is_file():
            self.skipTest("no lab/ in this copy")

        class Log:
            maintenance_mode = "disabled"

            def __init__(self, steps=2, l0=1, grows=1, l0_after=0):
                self.steps, self.l0, self.grows, self.l0_after, self.compactions = steps, l0, grows, l0_after, 0

            def compact(self):
                pass

            def maint_step(self):
                if self.steps == 0:
                    return False
                self.steps -= 1
                self.compactions += self.grows
                self.l0 = self.l0_after
                return True

            def stats(self):
                return {"storage": {"segments_l0": self.l0}, "operational": {"compactions_total": self.compactions}}

        stub = mock.Mock(Timelog=Log, TimelogBusyError=type("TimelogBusyError", (Exception,), {}))
        with mock.patch.dict(sys.modules, {"timelog": stub}), mock.patch.object(sys, "path",
                                                                                [str(REPO_ROOT / "lab"), *sys.path]):
            sys.modules.pop("harness", None)
            sys.modules.pop("oracle", None)
            import harness
            good = harness.Differential()
            good.compact()
            self.assertEqual((good.log.steps, good.log.compactions), (0, 2), "the drain ran to the end")
            for why, kw in [("compacted nothing", dict(grows=0)), ("left 1 L0", dict(l0_after=1)),
                            ("still has work", dict(steps=harness.MAX_MAINT_STEPS + 1))]:
                with self.subTest(why=why), self.assertRaisesRegex(harness.Divergence, why):
                    harness.Differential(**kw).compact()
            harness.Differential(l0=0, steps=0, grows=0).compact()  # nothing in L0: nothing to compact
            background = harness.Differential(steps=1)
            background.log.maintenance_mode = "background"
            background.compact()
            self.assertEqual(background.log.steps, 1, "the worker does the work there")

    def test_f150_no_workflow_names_the_lab(self) -> None:
        # Owner decision 1: lab/ stays private, so no workflow can run it, and none may promise it.
        files = sorted(WORKFLOWS.glob("*.yml"))
        self.assertTrue(files, "trigger not reached: no workflow to scan")
        self.assertEqual([p.name for p in files if re.search(r"\blab\b|run_lab", p.read_text(encoding="utf-8"))], [])

    def test_f150_the_lab_legs_say_why_without_a_lab(self) -> None:
        # What strip_lab.py makes must still run: the lab legs skip and ft-tsan-full's lab half is a note, with the reason.
        with mock.patch.object(vm, "tracked", return_value=[]):
            with self.assertRaisesRegex(vm.Skip, "no tracked lab/"):
                vm.leg_lab(mock.Mock(), "313")
            leg = mock.Mock(notes=[])
            self.assertEqual(vm.ft_tsan_lab(leg, "py", Path("pkg"), {}, Path("rep"), lambda c: c), (0, ""))
            leg.sh.assert_not_called()
            self.assertRegex(leg.notes[0], "no tracked lab/")

    def test_f150_the_pre_push_hook_refuses_what_holds_the_lab(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ident = {"GIT_AUTHOR_NAME": "a", "GIT_AUTHOR_EMAIL": "a@b", "GIT_COMMITTER_NAME": "a",
                     "GIT_COMMITTER_EMAIL": "a@b", "GIT_CONFIG_GLOBAL": os.devnull}

            def git(*args: str, check: bool = True) -> subprocess.CompletedProcess:
                return subprocess.run(["git", "-C", f"{td}/w", *args], check=check, capture_output=True, text=True,
                                      env={**os.environ, **ident})

            subprocess.run(["git", "init", "-q", "--bare", f"{td}/r.git"], check=True)
            subprocess.run(["git", "init", "-q", "-b", "main", f"{td}/w"], check=True)
            Path(td, "w", "a").write_text("1\n")
            git("add", "a")
            git("commit", "-q", "-m", "clean")
            git("branch", "clean")
            Path(td, "w", "lab").mkdir()
            Path(td, "w", "lab", "x").write_text("x\n")
            git("add", "-A")
            git("commit", "-q", "-m", "the lab")
            git("tag", "-a", "-m", "t", "cp-1", "HEAD")
            git("rm", "-q", "-r", "lab")
            git("commit", "-q", "-m", "gone again")
            git("remote", "add", "r", f"{td}/r.git")
            lab_tree = git("rev-parse", "HEAD~1:lab").stdout.strip()
            hooks = Path(td, "w", ".git", "hooks")
            shutil.copy(CI / "pre-push", hooks / "pre-push")
            for spec, ok in (("clean:refs/heads/fix", True), ("main:refs/heads/fix", False), ("cp-1", False),
                             (git("rev-parse", "HEAD").stdout.strip() + ":refs/heads/byid", False),
                             (lab_tree + ":refs/tags/tree", False), (":refs/heads/fix", True)):
                with self.subTest(spec=spec):
                    self.assertEqual(git("push", "r", spec, check=False).returncode == 0, ok)
            # The refusal names the newest commit that changes lab/; main's removes it and holds none.
            refused = git("push", "r", "main:refs/heads/fix", check=False).stderr
            self.assertIn(git("rev-parse", "HEAD").stdout.strip() + ", which adds, changes or removes lab/", refused)
            self.assertEqual(subprocess.run(["git", "-C", f"{td}/r.git", "for-each-ref"], capture_output=True, text=True).stdout, "")

    def test_f150_strip_lab_filters_the_history_and_the_maps(self) -> None:
        # Owner decision 1 promised this script. A history with lab/ from its second commit, a commit that changes lab/
        # alone, a side branch merged in, and maps that name the commits.
        map_file, deferred = "demo/ci/revert_map.txt", "demo/ci/revert_deferred.txt"
        with tempfile.TemporaryDirectory() as td:
            ident = {"GIT_AUTHOR_NAME": "a", "GIT_AUTHOR_EMAIL": "a@b", "GIT_COMMITTER_NAME": "a",
                     "GIT_COMMITTER_EMAIL": "a@b", "GIT_CONFIG_GLOBAL": os.devnull}

            def git(*args: str) -> str:
                return subprocess.run(["git", "-C", td, *args], check=True, capture_output=True, text=True,
                                      env={**os.environ, **ident}).stdout.strip()

            def commit(message: str, files: dict[str, str]) -> str:
                for name, body in files.items():
                    path = Path(td) / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(body)
                git("add", "-A")
                git("commit", "-q", "-m", message)
                return git("rev-parse", "HEAD")

            git("init", "-q", "-b", "main")
            old = commit("before the lab", {"a": "1\n", map_file: "", deferred: ""})
            with_lab = commit("the lab and a fix", {"a": "2\n", "lab/run.py": "x\n"})
            lab_only = commit("the lab alone", {"lab/run.py": "y\n"})
            git("switch", "-q", "-c", "side", old)
            side = commit("side", {"b": "1\n"})
            git("switch", "-q", "main")
            git("merge", "-q", "--no-ff", "-m", "merge side", "side")
            fixed = commit("a fix", {"a": "3\n"})
            tip = commit("the maps", {
                map_file: (f"# on {fixed[:7]}\n{old[:7]} F-1\n{with_lab[:9]} F-2  # and {fixed[:7]}\n{lab_only[:7]} none\n"
                           f"{side[:7]} F-3\n{fixed} F-4\n"),
                deferred: f"F-9 ci see {fixed[:7]}\n"})
            git("tag", "kept", tip)

            def strip() -> subprocess.CompletedProcess:
                return subprocess.run([sys.executable, str(CI / "strip_lab.py"), tip, "pushable", "--repo", td],
                                      capture_output=True, text=True, env={**os.environ, **ident})

            done = strip()
            self.assertEqual(done.returncode, 0, done.stderr)
            before = git("rev-parse", "pushable")
            self.assertEqual(strip().returncode, 2, "a branch that exists stays as it is")
            self.assertEqual(git("rev-parse", "pushable"), before)
            self.assertEqual((git("rev-parse", "main"), git("rev-parse", "kept")), (tip, tip), "no other ref moves")
            self.assertEqual(git("rev-list", "--full-history", "pushable", "--", "lab"), "")
            for c in git("rev-list", "pushable").split():
                self.assertEqual(git("ls-tree", c, "lab"), "", c)
            self.assertEqual(git("diff", "--name-only", tip, "pushable", "--", ":!lab", f":!{map_file}", f":!{deferred}"), "")
            subjects = git("log", "--format=%s", "pushable").splitlines()
            self.assertNotIn("the lab alone", subjects)
            self.assertIn("the lab and a fix", subjects)
            self.assertIn("merge side", subjects)
            for keeps in (old, side):  # older commits, and a side branch without lab/, keep their IDs
                git("merge-base", "--is-ancestor", keeps, "pushable")
            new = git("show", f"pushable:{map_file}")
            self.assertNotIn(lab_only[:7], new, "the line of a dropped commit goes")
            self.assertNotIn(with_lab[:9], new)
            self.assertNotIn(fixed[:7], new)
            self.assertNotIn(fixed[:7], git("show", f"pushable:{deferred}"))
            ids = [ln.split()[0] for ln in new.splitlines() if not ln.startswith("#")]
            self.assertEqual(len(ids), 4)
            for token in ids:
                git("merge-base", "--is-ancestor", token, "pushable")
            same = ("log", "-1", "--format=%an %ae %ad %cn %ce %cd %B", "--date=raw")
            self.assertEqual(git(*same, "pushable~1"), git(*same, tip), "a commit's bytes but its tree and parents")
            self.assertIn("revert map", git("log", "-1", "--format=%s", "pushable"))
            # A lab file under another name, which both path checks miss: no branch, exit 1.
            git("show", f"{with_lab}:lab/run.py")
            moved = commit("the lab moved", {"tools/run.py": "y\n"})
            refused = subprocess.run([sys.executable, str(CI / "strip_lab.py"), moved, "moved", "--repo", td],
                                     capture_output=True, text=True, env={**os.environ, **ident})
            self.assertEqual(refused.returncode, 1, refused.stderr)
            self.assertEqual(subprocess.run(["git", "-C", td, "rev-parse", "-q", "--verify", "refs/heads/moved"],
                                            capture_output=True).returncode, 1, "a failed check leaves no branch to push")

    def test_f311_the_hook_and_the_stripper_read_the_raw_history_and_refuse_what_they_cannot_read(self) -> None:
        # A push sends the raw history. The hook passed a tip whose scan failed, here on a tree the remote already has,
        # and a tip whose lab/ a replace ref hid; the stripper read through that ref and stripped a shallow clone.
        env = {**os.environ, "GIT_AUTHOR_NAME": "a", "GIT_AUTHOR_EMAIL": "a@b", "GIT_COMMITTER_NAME": "a",
               "GIT_COMMITTER_EMAIL": "a@b", "GIT_CONFIG_GLOBAL": os.devnull}
        with tempfile.TemporaryDirectory() as td:
            def git(repo: str, *args: str, raw: bool = True, check: bool = True) -> subprocess.CompletedProcess:
                return subprocess.run(["git", "-C", f"{td}/{repo}", *args], check=check, capture_output=True,
                                      text=True, env={**env, "GIT_NO_REPLACE_OBJECTS": "1"} if raw else env)

            def lab_on_top(name: str) -> str:  # a remote with two commits; the clone adds lab/ and a fix on top
                git(".", "init", "-q", "--bare", f"{name}.git")
                git(".", "init", "-q", "-b", "main", name)
                for message, files in (("root", {"a": "1\n", "demo/ci/revert_map.txt": "",
                                                 "demo/ci/revert_deferred.txt": ""}),
                                       ("a fix", {"a": "2\n"}), ("the lab and a fix", {"a": "3\n", "lab/x": "x\n"})):
                    for path, body in files.items():
                        Path(td, name, path).parent.mkdir(parents=True, exist_ok=True)
                        Path(td, name, path).write_text(body)
                    git(name, "add", "-A")
                    git(name, "commit", "-q", "-m", message)
                git(name, "push", "-q", f"{td}/{name}.git", "main~1:refs/heads/main")
                shutil.copy(CI / "pre-push", Path(td, name, ".git", "hooks", "pre-push"))
                return git(name, "rev-parse", "HEAD").stdout.strip()

            def push(name: str, spec: str) -> subprocess.CompletedProcess:  # as a user pushes: replace refs on
                return git(name, "push", f"{td}/{name}.git", spec, raw=False, check=False)

            lab_on_top("missing")
            tree = git("missing", "rev-parse", "main~1^{tree}").stdout.strip()
            Path(td, "missing", ".git", "objects", tree[:2], tree[2:]).unlink()
            refused = push("missing", "main:refs/heads/pub")
            self.assertNotEqual(refused.returncode, 0, "a scan that fails lets the push through")
            self.assertIn("cannot scan", refused.stderr)

            tip = lab_on_top("replace")
            clean = git("replace", "commit-tree", "-p", "main~1", "-m", "clean", "main~1^{tree}").stdout.strip()
            git("replace", "replace", tip, clean)
            self.assertEqual(git("replace", "rev-list", "--full-history", tip, "--", "lab", raw=False).stdout, "")
            refused = push("replace", "main:refs/heads/pub")
            self.assertNotEqual(refused.returncode, 0, "a replace ref hides lab/ from the hook")
            self.assertIn(f"reaches {tip}, which adds, changes or removes lab/", refused.stderr)
            strip = [sys.executable, str(CI / "strip_lab.py"), tip, "pushable", "--repo"]
            done = subprocess.run([*strip, f"{td}/replace"], capture_output=True, text=True, env=env)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertEqual(git("replace", "rev-list", "--full-history", "pushable", "--", "lab").stdout, "")
            self.assertEqual(git("replace", "show", "pushable:a").stdout, "3\n")
            self.assertEqual(push("replace", "pushable:refs/heads/pub").returncode, 0, "the stripped branch goes")
            for name in ("missing", "replace"):
                self.assertEqual(git(f"{name}.git", "rev-list", "--all", "--full-history", "--", "lab").stdout, "")

            git(".", "clone", "-q", "--depth", "2", f"file://{td}/replace", "shallow")  # its cut drops the root
            refused = subprocess.run([*strip, f"{td}/shallow"], capture_output=True, text=True, env=env)
            self.assertEqual((refused.returncode, "shallow" in refused.stderr), (2, True), refused.stderr)
            self.assertEqual(git("shallow", "branch", "--list", "pushable").stdout, "", "no branch from a shallow clone")

    def test_f183_the_lab_fails_on_a_broken_domain_or_an_empty_filter(self) -> None:
        run_lab = REPO_ROOT / "lab" / "run_lab.py"
        if not run_lab.is_file():
            self.skipTest("no lab/ in this copy")
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)  # a stub lab: the real run_lab.py, a two-scenario harness, a stub timelog package
            for d in ("lab/workflows", "python/timelog"):
                (root / d).mkdir(parents=True)
            (root / "lab" / "run_lab.py").write_bytes(run_lab.read_bytes())
            (root / "python" / "timelog" / "__init__.py").write_text("__version__ = 'stub'\n")
            (root / "lab" / "harness.py").write_text(
                "from types import SimpleNamespace as NS\nREGISTRY = []\n"
                "def run_one(s):\n    return NS(domain=s.domain, name=s.name, skipped=False, passed=True, cases=1, "
                "duration_s=0.0, detail='')\n")
            (root / "lab" / "workflows" / "domain_ok.py").write_text(
                "import harness\nharness.REGISTRY += [harness.NS(domain=d, name=d + '_1') for d in "
                "('concurrency', 'edge')]\n")

            def lab(*args: str) -> tuple[int, str]:
                p = subprocess.run([sys.executable, str(root / "lab" / "run_lab.py"), "--report", str(root / "r.md"),
                                    *args], capture_output=True, text=True, timeout=120)
                return p.returncode, p.stdout

            rc, out = lab()
            self.assertEqual(rc, 0, out)
            self.assertIn("(of 2)", out)
            self.assertEqual(lab("--domain", "edge")[0], 0)
            for args in (("--domain", "concurrencyy"), ("--quick", "--domain", "concurrency")):  # cp0-a-4, cp0-a-5
                with self.subTest(args=args):
                    rc, out = lab(*args)
                    self.assertEqual(rc, 2, out)
                    self.assertIn("FATAL", out)
            (root / "lab" / "workflows" / "domain_bad.py").write_text("from harness import compare_strict\n")
            rc, out = lab()
            self.assertEqual(rc, 2, out)
            self.assertIn("failed to import domain_bad", out)

    @staticmethod
    def _tsan(leg: str, report: str, log: str = "") -> int:
        with tempfile.TemporaryDirectory() as td:
            (Path(td) / "logs").mkdir()
            (Path(td) / "rep").mkdir()
            L = vm.Leg(leg, argparse.Namespace(root=Path(td)))
            L.log.write_text(log)
            (Path(td) / "rep" / "report.1").write_text(report)
            return vm.tsan_count(L, Path(td) / "rep", stock=leg == "ft-tsan")

    def test_f185_tsan_counting_on_the_stock_and_the_instrumented_interpreter(self) -> None:
        cases = {  # report: counted on ft-tsan (stock 3.14t), counted on ft-tsan-full (TSan-built 3.14t)
            "F-175: a new memoryview in memory a finished thread used":
                (_race("pagespan_getbuffer", "pagespan_getbuffer", "finished"), 0, 1),
            "cp0-a-3: two live threads race in pagespan_getbuffer":
                (_race("pagespan_getbuffer", "pagespan_getbuffer", "running"), 1, 1),
            "cp0-c-6: a new iterator in memory a finished thread's iterator used":
                (_race("pytimelog_make_iter", "pytimelogiter_detach_locked", "finished"), 0, 1),
            "F-168: a live race on a block that a finished thread allocated":
                (_race("tl_py_pins_exit_and_maybe_drain", "tl_py_pins_exit_and_maybe_drain", "running",
                       alloc_by_finished=True), 1, 1),
            "the interpreter's own race (F-084: counted on neither)":
                (_race("_Py_Dealloc", "_PyObject_Free", "running", lib="libpython3.14t.so"), 0, 0),
        }
        for name, (report, on_stock, on_full) in cases.items():
            for leg, want in (("ft-tsan", on_stock), ("ft-tsan-full", on_full)):
                with self.subTest(name, leg=leg):
                    self.assertEqual(self._tsan(leg, report + "ThreadSanitizer: reported 1 warnings\n"), want)
        for log, report in (("FATAL: ThreadSanitizer: unexpected memory mapping 0x6108\n", ""),  # cp0-a-14
                            ("", "ThreadSanitizer: CHECK failed: tsan_rtl.cpp:1 \"((x)) != (0)\" (0x0, 0x0)\n"),
                            ("ThreadSanitizer: main thread finished with ignores enabled\n", "")):
            with self.subTest(log=log, report=report):
                self.assertEqual(self._tsan("ft-tsan", report, log), 1)

    def test_f084_a_race_between_timelog_and_cpython_counts_where_a_suppression_hid_it(self) -> None:
        # cp0-a-9: race:memory_item hid this report (pagespan_close against memory_item), whichever access came first;
        # the counter needs no suppressions: it counts a report in which timelog made an access.
        mixed = _race("pagespan_close", "memory_item", "running").replace(
            "src.c:20 (_timelog.cpython-314t-x86_64-linux-gnu.so", "memoryobject.c:20 (libpython3.14t.so")
        self.assertIn("libpython3.14t.so", mixed, "trigger not reached: the fixture has no CPython frame")
        swapped = _race("memory_item", "pagespan_close", "running").replace(
            "src.c:10 (_timelog.cpython-314t-x86_64-linux-gnu.so", "memoryobject.c:10 (libpython3.14t.so")
        cases = (("timelog's access second", mixed, 1), ("timelog's access first", swapped, 1),
                 ("CPython raced inside a call from timelog", F084_CPYTHON_RACE_UNDER_TIMELOG, 0))
        for leg in ("ft-tsan", "ft-tsan-full"):
            for name, report, want in cases:
                with self.subTest(name, leg=leg):
                    self.assertEqual(self._tsan(leg, report), want)

    def test_f084_a_race_inside_a_c_api_call_from_timelog_counts(self) -> None:
        # cp2b-a-9: the counter filed this report as the interpreter's own (0 counted, both legs), so the misuse of
        # a C-API call without its critical section passed ft-tsan-full; only CPython's own list may drop such a race
        own = _race("pagespan_getbuffer", "PyObject_Realloc", "running").replace(
            "src.c:20 (_timelog.cpython-314t-x86_64-linux-gnu.so", "obmalloc.c:20 (libpython3.14t.so")
        cases = (("F-004 reverted: PyDict_Next against insertdict, both orders", F084_CAPI_RACE_UNDER_TIMELOG, 2),
                 ("CPython's PyObject_Realloc race #132070 under a timelog call", F084_CPYTHON_RACE_UNDER_TIMELOG, 0),
                 ("timelog's own access against a function CPython's list names", own, 1))
        for leg in ("ft-tsan", "ft-tsan-full"):
            for name, report, want in cases:
                with self.subTest(name, leg=leg):
                    self.assertEqual(self._tsan(leg, report), want)

    def test_f084_the_collectors_traversal_counts_where_tsan_sees_the_stop_the_world(self) -> None:
        # u-tests-can-fail (F-067): a collection that traversed a timelog object a reader had just written was a counted
        # race on the stock interpreter, though the stop-the-world orders the two; the TSan-built one sees it and counts
        freed = GC_TRAVERSE_RACE.replace(": data race (pid", ": heap-use-after-free (pid")
        walk = GC_TRAVERSE_RACE.replace(  # PyTimelog_traverse's lock-free live-table walk: writers need not be attached
            "    #0 PyPageSpanIter_traverse py_span_iter.c:270 (_timelog.cpython-314t-x86_64-linux-gnu.so+0x15ef9)\n"
            "    #1 gc_propagate_alive", "    #0 tl_py_handle_ctx_traverse py_handle.c:1210 (_timelog.cpython-314t-"
            "x86_64-linux-gnu.so+0x9a1c)\n    #1 PyTimelog_traverse py_timelog.c:1609 (_timelog.cpython-314t-x86_64-"
            "linux-gnu.so+0x9a1c)\n    #2 gc_propagate_alive")
        self.assertIn("tl_py_handle_ctx_traverse", walk, "trigger not reached: the fixture has no walker frame")
        cases = (("the collector's traversal against a reader's new iterator", GC_TRAVERSE_RACE, 0, 1),
                 ("the collector traverses freed memory", freed, 1, 1),
                 ("a race in the live-table walk a tp_traverse slot calls", walk, 1, 1))
        for name, report, on_stock, on_full in cases:
            for leg, want in (("ft-tsan", on_stock), ("ft-tsan-full", on_full)):
                with self.subTest(name, leg=leg):
                    self.assertEqual(self._tsan(leg, report), want)

    def test_f084_the_ci_gate_counts_like_the_local_legs(self) -> None:
        # The command sanitizers.yml runs after each Python TSan job: validate_matrix.py tsan-gate LOG REPORT_DIR.
        live = _race("tl_py_pins_exit_and_maybe_drain", "tl_py_pins_exit_and_maybe_drain", "running")  # F-168
        reuse = _race("pagespan_getbuffer", "pagespan_getbuffer", "finished")  # F-175
        cases = [("F-168 race with d074506 reverted", "", [live], [], 1),
                 ("F-175 reuse after a finished thread and the interpreter's own race", "",
                  [reuse, _race("_Py_Dealloc", "_PyObject_Free", "running", lib="libpython3.14t.so")], [], 0),
                 ("the GIL job counts a race after a finished thread (cp2b-a-12)", "", [reuse],
                  ["--gil-build"], 1),
                 ("a TSan death in the job log", "FATAL: ThreadSanitizer: unexpected memory mapping 0x6108\n", [], [],
                  1),
                 ("a clean run", "1 passed\n", [], [], 0)]
        for name, log, reports, args, want in cases:
            with self.subTest(name), tempfile.TemporaryDirectory() as td:
                (Path(td) / "tsan").mkdir()
                (Path(td) / "job.log").write_text(log)
                for i, rep in enumerate(reports):
                    (Path(td) / "tsan" / f"report.{100 + i}").write_text(rep)
                p = subprocess.run([sys.executable, str(CI / "validate_matrix.py"), "tsan-gate",
                                    str(Path(td) / "job.log"), str(Path(td) / "tsan"), *args],
                                   capture_output=True, text=True, timeout=60)
                self.assertEqual(p.returncode, want, p.stdout + p.stderr)
                self.assertIn("tsan: ", p.stdout)
                if want and reports:
                    self.assertIn("SUMMARY: ThreadSanitizer: data race src.c:10 in ", p.stdout)
        with tempfile.TemporaryDirectory() as td:
            (Path(td) / "job.log").write_text("1 passed\n")
            for name, args, want in (("cp2b-a-6: the reports went where the gate does not look", ["nodir"],
                                      "tsan: no report directory"),
                                     ("a mistyped flag keeps no exemption", [".", "--gil-buld"], "usage:")):
                with self.subTest(name):
                    p = subprocess.run([sys.executable, str(CI / "validate_matrix.py"), "tsan-gate",
                                        str(Path(td) / "job.log"), *[str(Path(td) / args[0]), *args[1:]]],
                                       capture_output=True, text=True, timeout=60)
                    self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
                    self.assertIn(want, p.stdout + p.stderr)

    def test_f081_the_sdist_check_takes_only_what_builds_and_tests_the_package(self) -> None:
        # The command packaging-pr runs and the pkg leg's check: 1.4.0's sdist shipped .github, CLAUDE.md, demo, docs,
        # the coverage files and any untracked file at the top of the tree
        cases = (("the allow-list", vm.SDIST_TOP, 0, "sdist top level: CMakeLists.txt"),
                 ("docs", [*vm.SDIST_TOP, "docs"], 1, "adds ['docs'], lacks []"),
                 ("an untracked file", [*vm.SDIST_TOP, "NOTES.md"], 1, "adds ['NOTES.md']"),
                 ("no core", [n for n in vm.SDIST_TOP if n != "core"], 1, "lacks ['core']"),
                 ("a source file and a seed", [*vm.SDIST_TOP, "core/src/a.c", "core/tests/lf_seeds/x/ko-1"], 0, "sdist top"),
                 *((f"below it: {n}", [*vm.SDIST_TOP, n], 1, f"below it ['timelog_lib-0/{n}']")
                   for n in ("core/NOTES_PRIVATE.md", "python/review_ledger.txt", "bindings/cpython/owner_todo.md",
                             "python/timelog/findings.md", "core/.env")))
        for name, top, want, says in cases:
            with self.subTest(name), tempfile.TemporaryDirectory() as td:
                sdist = Path(td) / "timelog_lib-0.tar.gz"
                with tarfile.open(sdist, "w:gz") as t:
                    for n in top:
                        t.addfile(tarfile.TarInfo(f"timelog_lib-0/{n}"))
                p = subprocess.run([sys.executable, str(CI / "validate_matrix.py"), "sdist-check", str(sdist)],
                                   capture_output=True, text=True, timeout=60, check=False)
                self.assertEqual(p.returncode, want, p.stdout + p.stderr)
                self.assertIn(says, p.stdout)

    def test_f081_the_pkg_leg_runs_plain_cmake_on_the_unpacked_sdist(self) -> None:
        # cp9b-b-3: TIMELOG_BUILD_DEMOS defaulted ON and demo/ does not ship, so the README's configure line failed
        for name, lists, says in (("configures", "project(x NONE)\n", ""),
                                  ("a target without its source", "project(x NONE)\nadd_executable(x demo/x.c)\n", "failed, rc=")):
            with self.subTest(name), tempfile.TemporaryDirectory() as td:
                root, sdist = Path(td), Path(td) / "timelog_lib-0.tar.gz"
                (root / "logs").mkdir()
                (root / "CMakeLists.txt").write_text(lists)
                with tarfile.open(sdist, "w:gz") as t:
                    t.add(root / "CMakeLists.txt", "timelog_lib-0/CMakeLists.txt")
                got = vm.sdist_configure_problem(vm.Leg("pkg", argparse.Namespace(root=root)), sdist, root / "unpacked")
                self.assertIn(says, got) if says else self.assertEqual(got, "")

    def test_f225_a_leg_fails_on_a_module_staged_in_its_checkout(self) -> None:
        # F-225: a dev build stages _timelog*.so in python/timelog (gitignored), and code that puts the checkout's
        # python/ on sys.path tested it instead of the leg's build: a false green, or a false red
        with tempfile.TemporaryDirectory() as td:
            src = Path(td)
            (src / "python" / "timelog").mkdir(parents=True)
            (src / "python" / "timelog" / "_timelog.cpython-313-x86_64-linux-gnu.so").write_text("")
            leg = vm.Leg("py-313", argparse.Namespace(root=src / "root"))
            with mock.patch.object(vm, "SRC", src), self.assertRaisesRegex(vm.Fail, "is not the leg's build"):
                leg.stage("313", src / "build")

    def test_f236_a_fuzz_run_that_only_replays_its_corpus_fails_the_leg(self) -> None:
        # F-236: the shape of a real log, u-core-u7-full's fuzz.log; a 120 s budget ended at INITED and the leg read PASS
        replay = "#4320\tINITED cov: 4166 ft: 30062 corp: 1955/989Kb exec/s: 12 rss: 120Mb\n" \
                 "#4320\tDONE   cov: 4166 ft: 30062 corp: 1955/989Kb lim: 2048 exec/s: 12 rss: 120Mb\n" \
                 "stat::number_of_executed_units: 4320\n"
        self.assertEqual(vm.fuzz_new_execs(replay), 0)
        self.assertEqual(vm.fuzz_new_execs(replay.replace("units: 4320", "units: 5320")), 1000)
        with tempfile.TemporaryDirectory() as td:
            (Path(td) / "root" / "logs").mkdir(parents=True)
            (Path(td) / "core" / "tests" / "oracle" / "lf_seeds").mkdir(parents=True)   # the matrix copy has no core/
            leg = vm.Leg("fuzz", argparse.Namespace(root=Path(td) / "root", fuzz_seconds=None, tier="full", jobs="1"))
            leg.log.write_text("")
            with mock.patch.object(vm, "SRC", Path(td)), mock.patch.object(vm, "run", return_value=(0, replay)), \
                    mock.patch.object(leg, "sh", return_value=0), mock.patch.object(leg, "build", return_value=Path(td)), \
                    mock.patch.object(vm.shutil, "which", return_value="clang"), \
                    self.assertRaisesRegex(vm.Fail, "replayed its corpus and ran no new input"):
                vm.leg_fuzz(leg)

    def test_f186_a_skip_is_not_green_in_the_full_tier(self) -> None:
        def legs(*pairs: str) -> list[dict]:
            return [{"leg": n, "status": s} for n, s in zip(pairs[::2], pairs[1::2])]
        self.assertEqual(vm.exit_code(legs("c-asan", "PASS", "perf", "SKIP"), "full", None), 0)  # no --perf-base
        self.assertEqual(vm.exit_code(legs("c-asan", "PASS", "perf", "SKIP"), "full", "v1.4.0"), 3)
        self.assertEqual(vm.exit_code(legs("py-313", "SKIP", "static", "PASS"), "rigor", None), 3)  # cp0-c-8
        self.assertEqual(vm.exit_code(legs("py-313", "SKIP", "static", "PASS"), "quick", None), 3)  # cp11-e-6
        self.assertEqual(vm.exit_code(legs("py-313", "SKIP", "static", "FAIL"), "full", None), 1)
        rows = [{"name": n, "suite": s, "result": r} for n, s, r in (
            ("F-093", "py-dbg", "SKIP"), ("F-092", "py-ft", "SKIP"), ("F-152", "py-ft", "SKIP"),
            ("F-094", "py", "KILLED"))]
        self.assertEqual(vm.mutation_skips({"rows": rows}), "rows skipped: py-dbg 1, py-ft 2")  # cp0-a-10
        self.assertEqual(vm.mutation_skips({"rows": rows[3:]}), "")

    def test_f187_a_kill_names_its_killer(self) -> None:
        import mutants
        outputs = {
            "FAILED python/tests/test_x.py::test_y - AssertionError: boom\n": "python/tests/test_x.py::test_y",
            "  Running: f022_failed_delete ... FAILED\n    x.c:12: Expected 4 != 1\n": "f022_failed_delete",
            "  Running: a ...  Got 8\nPASSED\n  Running: f028_b ... FAILED\n    t.c:9: no trigger\n\n"  # a prints
            "Test Results: 1 passed, 1 failed\n\nFailed tests:\n  - f028_b: no trigger\n": "f028_b",
            "  Running: f003_a ... PASSED\n  Running: f003_b ... ==9==ERROR: AddressSanitizer: SEGV\n": "f003_b",
            "The following tests FAILED:\n\t  3 - py_handle_tests (Failed)\n": "py_handle_tests",
            "  on_drop_enqueues... PASS\n  drain_reentrancy_guard... free(): double free detected in tcache 2\n\n"
            " 3/11 Test  #3: py_timelog_tests .................   Passed    0.12 sec\n":
                "drain_reentrancy_guard",  # a binding test that died, then ctest's next lines (cp11-c-1)
            'Fatal Python error: Aborted\n  File "/t/python/tests/test_fastcall_methods.py", line 33 in test_append\n':
                "test_fastcall_methods.py::test_append",  # a crash pytest could not report (--capture=sys shows it)
            "SUBFAILED[case a] (leg='x') demo/tests/test_ci_harnesses.py::T::test_z\n":
                "demo/tests/test_ci_harnesses.py::T::test_z",  # a unittest subTest under pytest
            "..\nObjects/object.c:609: PyObject_CallFinalizerFromDealloc: Assertion \"x\" failed\nFatal Python error: "
            "_PyObject_AssertFailed\n  File \"/v/_pytest/python.py\", line 167 in pytest_pyfunc_call\n":
                'Objects/object.c:609: PyObject_CallFinalizerFromDealloc: Assertion "x" failed',  # in a dealloc
            "$ /b/oracle_fuzz_ops 1 1 4000\nfuzz_ops cfg=1\nMISMATCH at op 77: engine 1194, model 1195\n":
                "rc=1: MISMATCH at op 77: engine 1194, model 1195",
        }
        for out, want in outputs.items():
            with self.subTest(want=want):
                self.assertEqual(mutants.failures(out, 1)[0], want)
        self.assertEqual(mutants.failures("  Running: f1_a ... FAILED\n    t.c:1: no\n  Running: f1_b ... PASSED\n"
                                          "  Running: f1_c ... ==9==ERROR: AddressSanitizer: SEGV\n", 1),
                         ["f1_a", "f1_c"])  # the first failed test, not a later crash (CP6A-C-6)
        self.assertEqual(mutants.failures("  f137_a... FAIL\n    Expected 0\nPASS\n  b... PASS\n  f095_c... ", 1),
                         ["f137_a", "f095_c"])  # a binding test run: the harness's stray PASS, then a death in f095_c

    def test_f187_kills_must_hold_up(self) -> None:
        import mutants

        class Fake(mutants.Suite):  # the row logic of Suite.run, with scripted test and build outcomes
            def __init__(self, a: argparse.Namespace, kills: list[bool], build_out: str = "") -> None:
                super().__init__("core", a)
                self.kills, self.build_out, self.builds = iter(kills), build_out, 0

            def setup(self, files: list[str]) -> None:
                pass

            def build(self, log: Path) -> int:
                self.builds += 1
                if self.builds > 1 and self.build_out:  # the pristine build passes, the mutant's fails
                    log.write_text(log.read_text() + self.build_out)
                    return 1
                return 0

            def attempt(self, log: Path, kills: str = ".") -> tuple[str, str]:
                k = next(self.kills)
                return "KILLED" if k else "", "test_x" if k else ""

        def row(expect: str, threaded: bool = False, build_kills: str = "") -> dict:
            return {"name": "r", "suite": "core", "expect": expect, "edits": (), "why": "", "threaded": threaded,
                    "build_kills": build_kills, "kills": ".", "accept": ""}

        cases = [  # row, pristine + row outcomes, (result, runs)
            (row("survives:F-1"), [False, True, False], ("SURVIVED", "1/2")),  # a flaky kill does not count (cp0-c-4)
            (row("survives:F-1"), [False, True, True], ("KILLED", "2/2")),
            (row("killed", threaded=True), [False, True, True, False], ("SURVIVED", "2/3")),  # decayed (cp0-c-3)
            (row("killed", threaded=True), [False, True, True, True], ("KILLED", "3/3")),
            (row("killed"), [True, False, True], ("KILLED", "1/1")),  # a pristine flake is retried once
            (row("killed"), [True, True], ("ERROR", None)),
        ]
        with tempfile.TemporaryDirectory() as td:
            a = argparse.Namespace(work=Path(td), src=Path(td), repeat=1, jobs="1")
            (Path(td) / "logs").mkdir()
            for r, kills, want in cases:
                with self.subTest(expect=r["expect"], threaded=r["threaded"], kills=kills):
                    Fake(a, kills).run([r], [])
                    self.assertEqual((r["result"], r.get("runs")), want)
            for out, want in (('error: "X" redefined [-Werror]\n', "KILLED"), ("error: \u2018X\u2019 redefined [-Werror]\n", "KILLED"),
                              ("a.c:1:2: error: \u2018X\u2019 redefined [-Werror]\n", "KILLED"),
                              ('   1 | int x; /* "X" redefined */\na.c:1:2: error: expected\n', "ERROR"),  # echoed source
                              ("error: unknown type name\n", "ERROR")):  # GCC 13's quotes, then GCC 15's (4 Nov)
                with self.subTest(build=out):  # cp0-a-13: a build_kills row needs its own compiler message
                    r = row("killed", build_kills='"X" redefined')
                    Fake(a, [False], build_out=out).run([r], [])
                    self.assertEqual(r["result"], want)

    def test_f227_a_row_counts_as_killed_only_by_the_test_it_names(self) -> None:
        import mutants

        class Scripted(mutants.Suite):  # Suite.attempt over scripted test runs
            def __init__(self, name: str, a: argparse.Namespace, runs: list[tuple[int, str]]) -> None:
                super().__init__(name, a)
                self.runs, self.stops = iter(runs), []

            def test(self, log: Path, stop: bool = True) -> int:
                self.stops.append(stop)
                rc, out = next(self.runs)
                with open(log, "a") as f:
                    f.write(out)
                return rc

        named, other = "FAILED python/tests/t.py::test_f227_x\n", "FAILED python/tests/t.py::test_f120_y[pyright]\n"
        hung = "FAILED python/tests/t.py::test_f227_x - subprocess.TimeoutExpired: Command 'c' timed out after 30 seconds\n"
        cases = [  # suite, test runs, (status, killer), the runs' stop flags
            ("py", [(1, named)], ("KILLED", "python/tests/t.py::test_f227_x"), [True]),
            ("py", [(1, other), (1, other + named)], ("KILLED", "python/tests/t.py::test_f227_x"), [True, False]),
            ("py", [(1, other), (1, other)], ("KILLED-OTHER", "python/tests/t.py::test_f120_y[pyright]"), [True, False]),
            ("py", [(0, "")], ("", ""), [True]),
            ("py", [(1, hung)], ("TIMEOUT", "python/tests/t.py::test_f227_x (timeout)"), [True]),  # the test's own wait
            ("py", [(1, named[:-1] + " - Failed: the child hung: still running after 300 s\n")],
             ("TIMEOUT", "python/tests/t.py::test_f227_x (timeout)"), [True]),
            ("py", [(1, named[:-1] + " - Failed: the child outlived its own faulthandler bound\n")],
             ("TIMEOUT", "python/tests/t.py::test_f227_x (timeout)"), [True]),
            ("py", [(124, "$ pytest\nTIMEOUT after 600s\n")],
             ("TIMEOUT", "rc=124: TIMEOUT after 600s (timeout)"), [True]),  # the driver cut the run off: no second one
            ("py", [(1, other), (124, "$ pytest\nTIMEOUT after 600s\n")],   # COORD-35: the driver cut the second run off
             ("TIMEOUT", "python/tests/t.py::test_f120_y[pyright]"), [True, False]),  # before the named test spoke
            ("core", [(124, "  Running: f120_y ... FAILED\n    t.c:1: no\n  Running: f121_z ... ")],
             ("TIMEOUT", "f120_y"), [True]),   # and a first run cut off after another test's failure
            ("core", [(1, "  Running: f120_y ... FAILED\n    t.c:1: no\n")], ("KILLED-OTHER", "f120_y"), [True]),  # no -x
            ("py", [(1, other[:-1] + " - subprocess.TimeoutExpired\n"), (0, "")],
             ("KILLED-OTHER", "python/tests/t.py::test_f120_y[pyright] (timeout)"), [True, False]),  # another test's timeout
            ("core", [(124, "  Running: f227_x ... TIMEOUT: the test ran past the per-test watchdog\n")],
             ("TIMEOUT", "f227_x (timeout)"), [True]),
            ("core", [(124, "  Running: f227_x ... FAILED\n  Running: f120_y ... TIMEOUT: the test ran past\n")],
             ("KILLED", "f227_x"), [True]),  # it asserted: a later test's hang does not change that
            ("oracle", [(1, "MISMATCH\nFAILED oracle_diff_model:1:40\n"),
                        (1, "FAILED oracle_diff_model:1:40\nFAILED oracle_fuzz_ops:9:1:4000\n")],
             ("KILLED", "oracle_fuzz_ops:9:1:4000"), [True, False]),  # a later run of the suite
        ]
        with tempfile.TemporaryDirectory() as td:
            a = argparse.Namespace(work=Path(td), src=Path(td), repeat=1, jobs="1")
            for suite, runs, want, stops in cases:
                with self.subTest(suite=suite, runs=runs):
                    log, s = Path(td) / "row.log", Scripted(suite, a, runs)
                    log.write_text("")
                    self.assertEqual(s.attempt(log, "test_f227|f227|oracle_fuzz_ops"), want)
                    self.assertEqual(s.stops, stops)

    def test_f227_an_oracle_run_cut_off_reads_as_a_timeout(self) -> None:
        import mutants

        with tempfile.TemporaryDirectory() as td, mock.patch.object(mutants, "run", lambda *a, **k: (-9, "")):
            a = argparse.Namespace(work=Path(td), src=Path(td), repeat=1, jobs="1")
            log = Path(td) / "row.log"
            log.write_text("")
            self.assertEqual(mutants.Suite("oracle", a).attempt(log, mutants.ORACLE_SEEDED),
                             ("TIMEOUT", "oracle_diff_model:1:40 (timeout)"))

    def test_f227_a_kill_by_another_test_or_a_timeout_fails_the_leg_unless_the_row_accepts_it(self) -> None:
        import mutants
        import revert_check as rc

        def row(result: str, accept: str = "", expect: str = "killed", threaded: bool = False, runs: str = "1/1",
                kills: str = "f001") -> dict:
            return {"name": "F-001", "suite": "core", "expect": expect, "result": result, "accept": accept,
                    "threaded": threaded, "runs": runs, "kills": kills}

        for r, ok, proven in ((row("KILLED"), True, True), (row("KILLED-OTHER"), False, False),
                              (row("TIMEOUT"), False, False), (row("SURVIVED"), False, False),
                              (row("KILLED-OTHER", "a control", kills=""), True, True), (row("TIMEOUT", "the hang"), True, True),
                              (row("KILLED-OTHER", "the hang"), False, False),  # another test's failure, accepted row
                              (row("SURVIVED", "a control"), False, False),
                              (row("TIMEOUT", "the hang", threaded=True), True, False),  # no 3 of 3
                              (row("SKIP"), True, False), (row("NOANCHOR"), True, False)):
            with self.subTest(r=r):
                self.assertEqual(mutants.row_ok(r), ok)
                self.assertEqual(rc.proven(r), proven)
        self.assertTrue(mutants.row_ok(row("SURVIVED", expect="survives:F-1")))
        self.assertFalse(mutants.row_ok(row("KILLED", expect="survives:F-1")))

        class Fake(mutants.Suite):  # the row logic of Suite.run, with scripted attempts
            def __init__(self, a: argparse.Namespace, kills: list[str]) -> None:
                super().__init__("core", a)
                self.kills = iter(["", *kills])

            def setup(self, files: list[str]) -> None:
                pass

            def build(self, log: Path) -> int:
                return 0

            def attempt(self, log: Path, kills: str = ".") -> tuple[str, str]:
                k = next(self.kills)
                return k, "test_x" if k else ""

        with tempfile.TemporaryDirectory() as td:
            a = argparse.Namespace(work=Path(td), src=Path(td), repeat=1, jobs="1")
            (Path(td) / "logs").mkdir()
            for kills, want in ((["KILLED"] * 3, ("KILLED", "3/3")), (["KILLED", "KILLED-OTHER", "KILLED"], ("KILLED-OTHER", "3/3")),
                                (["KILLED", "TIMEOUT", "KILLED-OTHER"], ("TIMEOUT", "3/3")),
                                (["KILLED", "", "KILLED"], ("SURVIVED", "2/3"))):
                with self.subTest(kills=kills):
                    r = {"name": "r", "suite": "core", "expect": "killed", "edits": (), "why": "", "threaded": True,
                         "build_kills": "", "kills": "x", "accept": ""}
                    Fake(a, kills).run([r], [])
                    self.assertEqual((r["result"], r["runs"]), want)

    def test_f227_every_row_names_its_killer(self) -> None:
        import mutants
        rows = [r for r in mutants.ROWS if r["expect"] == "killed" and not r["build_kills"]]
        self.assertEqual([r["name"] for r in rows if not r["kills"] and not r["accept"]], [])
        self.assertEqual(mutants.named_tests("F-123", (only_edit := mutants.only("f1_a", "f1_b"),), "test_f9_z"), "f1_a|f1_b")
        self.assertIn("f1_a,f1_b", only_edit[2])
        self.assertEqual(mutants.named_tests("F-123", (), "x (test_f9_z, f808_y's)"), "test_f9_z|f808_y")
        self.assertEqual(mutants.named_tests("F-123-more", (), "no test here"), "f123")
        self.assertEqual(mutants.named_tests("M01", (), "no test here"), "")

    def test_f227_the_leg_passes_a_rows_killer_through_and_its_exit_says_so(self) -> None:
        import mutants

        other, named = "FAILED t.py::test_other\n", "FAILED t.py::test_named\n"
        scripts = {"r-named": named, "r-other": other, "r-hung": "FAILED t.py::test_named - subprocess.TimeoutExpired\n"}

        class Scripted(mutants.Suite):  # the real run, attempt and main; only the build and the test command are scripted
            def setup(self, files: list[str]) -> None:
                (self.a.work / "logs" / "core-pristine.log").write_text("")

            def build(self, log: Path) -> int:
                return 0

            def test(self, log: Path, stop: bool = True) -> int:
                out = next((s for k, s in scripts.items() if log.name.endswith(f"{k}.log")), "")
                with open(log, "a") as f:
                    f.write(out)
                return 1 if out else 0

        def row(name: str) -> dict:
            return {"name": name, "suite": "core", "expect": "killed", "edits": (), "why": "", "threaded": False,
                    "build_kills": "", "kills": "test_named", "accept": ""}

        with tempfile.TemporaryDirectory() as td, mock.patch.object(mutants, "Suite", Scripted), \
                mock.patch.dict(os.environ, {"TL_HEAVY_LOCK_DIR": ""}):
            subprocess.run(["git", "init", "-q", td], check=True)  # main asks git what it tracks: nothing, as these rows edit nothing
            for names, code, want in ((["r-named"], 0, {"r-named": "KILLED"}),
                                      (["r-named", "r-other"], 1, {"r-named": "KILLED", "r-other": "KILLED-OTHER"}),
                                      (["r-hung"], 1, {"r-hung": "TIMEOUT"}), (["r-named", "r-pass"], 1, {"r-pass": "SURVIVED"})):
                with self.subTest(rows=names), mock.patch.object(mutants, "ROWS", [row(n) for n in names]), \
                        mock.patch.object(sys, "argv", ["mutants.py", "--work", td, "--src", td, "--parallel", "1"]), \
                        contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(mutants.main(), code)
                    got = {r["name"]: r["result"] for r in json.loads((Path(td) / "mutants.json").read_text())["rows"]}
                    self.assertEqual({k: got[k] for k in want}, want)

    def test_f227_a_second_pass_runs_to_the_end(self) -> None:
        import mutants

        calls: list[tuple[list[str], dict]] = []

        def failing(cmd: list, log: Path, env: dict | None = None, cwd: Path | None = None, timeout: int = 0) -> tuple[int, str]:
            calls.append(([str(c) for c in cmd], env or {}))
            return 1, ""

        with tempfile.TemporaryDirectory() as td, mock.patch.object(mutants, "run", failing):
            a = argparse.Namespace(work=Path(td), src=Path(td), repeat=1, jobs="1")
            log = Path(td) / "row.log"
            log.write_text("")
            for suite, stop, runs in (("py", True, 1), ("py", False, 3), ("oracle", True, 1),
                                      ("oracle", False, len(mutants.ORACLE_RUNS)), ("py-hooks", False, 1), ("py-hooks", True, 1)):
                with self.subTest(suite=suite, stop=stop):
                    calls.clear()
                    mutants.Suite(suite, a).test(log, stop=stop)
                    self.assertEqual(len(calls), runs)
                    pytests = [(c, e) for c, e in calls if "pytest" in c]
                    self.assertTrue(all(("-x" in c) == stop for c, _ in pytests), pytests)
                    self.assertTrue(all(int(e["COLUMNS"]) >= 200 for _, e in pytests), "-rfE cuts a timeout's reason")
            self.assertIn("FAILED " + ":".join(map(str, mutants.ORACLE_RUNS[-1])), log.read_text())

    def test_f227_every_killer_matches_a_test_in_the_tree(self) -> None:
        if not (REPO_ROOT / "CMakeLists.txt").is_file():
            self.skipTest("no CMakeLists.txt in this copy")  # py-313's demo home; suites ci and py and GitHub's job hold the tree
        import mutants
        tests = [REPO_ROOT / "CMakeLists.txt", REPO_ROOT / "bindings" / "cpython" / "CMakeLists.txt"]
        for where in ("python/tests", "demo/tests", "core/tests", "bindings/cpython/tests"):  # no git: suite py runs this in a plain copy
            tests += [*(REPO_ROOT / where).rglob("*.py"), *(REPO_ROOT / where).rglob("*.c")]
        text = "\n".join(t.read_text(errors="replace") for t in tests)
        names = set(re.findall(r"\bdef (test_\w+)|\bclass (Test\w+)|\bRUN_TEST(?:_OR_EXIT)?\((\w+)|^TEST\((\w+)|add_test\(NAME (\w+)", text, re.M))
        names = {n for tup in names for n in tup if n} | {f"core_group_{g}" for g in re.search(r"set\(TIMELOG_TEST_GROUPS([^)]*)\)", text).group(1).split()}
        names |= {f"{c[0]}:{':'.join(map(str, c[1:]))}" for c in mutants.ORACLE_RUNS + mutants.ENUM_RUNS + mutants.LF_RUNS}
        names |= {"oracle_fuzz_ops:14:"}
        # a message, not a test: the consumer script's checks, the durability harness's (F-261, below), a CPython
        # assertion, the TSan count line
        rows = [r for r in mutants.ROWS if r["kills"] and not r["build_kills"] and r["name"] not in ("F-093", "F-177")
                and r["suite"] not in ("consumer", *mutants.DURABILITY)]
        self.assertEqual([r["name"] for r in rows if not any(re.search(r["kills"], n) for n in names)], [])

    def test_f261_a_durability_row_dies_only_by_the_check_or_the_floor_it_names(self) -> None:
        import mutants

        class Scripted(mutants.Suite):  # Suite.attempt over the harness's scripted lines, in both of its runs
            def __init__(self, a: argparse.Namespace, out: str) -> None:
                super().__init__("durability", a)
                self.out = out

            def test(self, log: Path, stop: bool = True) -> int:
                with open(log, "a") as f:
                    f.write(self.out)
                return 1

        kills = {r["name"]: r["kills"] for r in mutants.ROWS if r["suite"] == "durability"}
        ledger = "FAILED durability:7:errors:delete#3 - the log differs from its ledger: 12 rows read, 13 in the ledger\n"
        floor = "durability: 300 programs passed, 0 failed\nFAILED durability:floors - reach below its floor: "
        cases = [  # PRD-41: the lines that say nothing about a row (retriage-check M10) read KILLED for each of 169
            ("PL-13", ledger, "KILLED"),
            ("PL-13", "FAILED durability:17:bulk:reopen#4 - reopen() or configure() of an open log returned\n", "KILLED-OTHER"),
            ("PL-13", "FAILED durability:33:spans:crash - the process died (rc -11)\n", "KILLED-OTHER"),
            ("PL-13", "FAILED durability:batch - 2 of 300 programs never finished: [5, 9]\n", "KILLED-OTHER"),
            ("PL-13", "FAILED durability:setup - modes ['faults'] need a hook build and 3.14+ for subinterp\n", "KILLED-OTHER"),
            ("PL-13", floor + "ki_wait 0 < 15\n", "KILLED-OTHER"),
            ("PL-13", "Traceback (most recent call last):\nModuleNotFoundError: No module named 'timelog'\n", "KILLED-OTHER"),
            ("PL-04", "FAILED durability:1:readers:crash - the process died (rc -11)\n", "KILLED"),
            ("PL-04", "FAILED durability:1:readers:crash - the process died (rc -9)\n", "KILLED-OTHER"),  # killed, not crashed
            ("PL-04", "FAILED durability:1:readers:crash - hung\n", "KILLED-OTHER"),
            ("c28-nosig", floor + "second_logs 2 < 3; ki_wait 0 < 15\n", "KILLED"),  # the floor it names, among others
            ("c28-nosig", floor + "second_logs 2 < 3\n", "KILLED-OTHER"),
            ("c28-nosig", ledger, "KILLED-OTHER"),
        ]
        with tempfile.TemporaryDirectory() as td:
            a = argparse.Namespace(work=Path(td), src=Path(td), repeat=1, jobs="1")
            for name, out, want in cases:
                with self.subTest(row=name, out=out):
                    log = Path(td) / "row.log"
                    log.write_text("")
                    self.assertEqual(Scripted(a, out).attempt(log, kills[name])[0], want)
            calls: list[list[str]] = []  # both suites run the harness with its floors, a first run up to a failure

            def failing(cmd: list, log: Path, env: dict | None = None, cwd: Path | None = None, timeout: int = 0) -> tuple[int, str]:
                calls.append([str(c) for c in cmd])
                return 1, ""

            with mock.patch.object(mutants, "run", failing):
                for suite, stop in itertools.product(mutants.DURABILITY, (True, False)):
                    mutants.Suite(suite, a).test(Path(td) / "row.log", stop=stop)
                    self.assertEqual(("--floors" in calls[-1], "--stop" in calls[-1]), (True, stop), calls[-1])
        # no row's words fit a line any failure prints: every one names a check, a crash by signal or a floor's counter
        loose = ("durability:17:bulk:reopen#4 - an unrelated check", "durability:batch - 2 of 300 programs never finished: [5, 9]",
                 "durability:setup - modes ['faults'] need a hook build", "durability:33:spans:crash - the process died (rc -9)",
                 "durability:33:spans:crash - hung", "durability:floors - reach below its floor: rows 9 < 10")
        self.assertEqual([r["name"] for r in mutants.ROWS if r["suite"] in mutants.DURABILITY
                          and (not r["kills"] or any(re.search(r["kills"], line) for line in loose))], [])

    def test_f038_is_open_stays_deleted(self) -> None:
        if (REPO_ROOT / "core" / "src").is_dir():  # is_open could only be read after free (61d0fcd)
            self.assertEqual(vm.f038_hits(REPO_ROOT), [])
        with tempfile.TemporaryDirectory() as td:  # the static leg's scan sees it come back
            (Path(td) / "core" / "src" / "q").mkdir(parents=True)
            (Path(td) / "core" / "src" / "q" / "a.h").write_text("int x;\nbool is_open;\nint is_opened;\n")
            self.assertEqual(vm.f038_hits(Path(td)), [f"{Path('core/src/q/a.h')}:2"])

    def test_f166_core_src_calls_no_qsort(self) -> None:
        if (REPO_ROOT / "core" / "src").is_dir():  # the in-tree sorts replaced it (CP5-A-3, CP5-A-4)
            self.assertEqual(vm.qsort_hits(REPO_ROOT), [])
        with tempfile.TemporaryDirectory() as td:  # the static leg's scan sees a call, not a comment or a longer name
            (Path(td) / "core" / "src" / "q").mkdir(parents=True)
            (Path(td) / "core" / "src" / "q" / "a.c").write_text(
                "/* qsort's worst case */\nqsort(a, n, 8, cmp);\nx = tl_qsort(a);\n    qsort (b, m, 8, cmp);\n")
            self.assertEqual(vm.qsort_hits(Path(td)), [f"{Path('core/src/q/a.c')}:{n}" for n in (2, 4)])

    def test_f181_deferrals_name_checks_a_leg_runs(self) -> None:
        import mutants
        import revert_check as rc
        rows = [{"name": n, "suite": "s", "expect": e, "result": r, "threaded": th, "runs": k} for n, e, r, th, k in (
            ("R1", "killed", "KILLED", False, "1/1"), ("R2", "killed", "KILLED", True, "3/3"),
            ("R3", "killed", "KILLED", True, "1/1"), ("R4", "survives:F-1", "SURVIVED", False, "0/1"))]
        cases = {("ft-tsan",): 0, ("R1", "R2"): 0, ("R3",): 1, ("R4",): 1, ("no-leg",): 1, (): 1, ("perf", "R9"): 1}
        for guards, n in cases.items():  # R3: a threaded row killed once is no proof (3 of 3)
            with self.subTest(guards=guards):
                self.assertEqual(len(rc.guard_problems(list(guards), rows)), n)
        killed = {r["name"] for r in mutants.ROWS if r["expect"] == "killed"}
        for line in (CI / "revert_deferred.txt").read_text().splitlines():  # the tracked list names real checks only
            w = line.split("#")[0].split()
            if w:
                with self.subTest(line=w[0]):
                    self.assertTrue(len(w) > 1 and all(g in vm.FULL or g in killed for g in w[1].split(",")), line)

    def test_f181_a_ratchet_must_be_whole_and_of_the_tip(self) -> None:
        import revert_check as rc
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "mutants.json"
            for data, ok in (({"head": "T", "only": [], "rows": []}, True),
                             ({"head": "T", "only": ["R1"], "rows": []}, False),  # an --only run
                             ({"head": "T", "rows": []}, False),  # from before --only was recorded
                             ({"head": "U", "only": [], "rows": []}, False)):
                with self.subTest(data=data), contextlib.redirect_stderr(io.StringIO()):
                    p.write_text(json.dumps(data))
                    self.assertEqual(rc.load_ratchet(p, "T") is not None, ok)

    def test_f181_every_product_commit_is_checked_and_its_tests_pass_first(self) -> None:
        import revert_check as rc
        mapped = {"aaa": ["021"], "bbb": []}
        self.assertEqual(rc.finding_ids("aaa", "test(F-001): x", mapped), ["021"])
        self.assertEqual(rc.finding_ids("bbb", "fix(F-002): x", mapped), [])  # the map wins: none
        self.assertEqual(rc.finding_ids("ccc", "fix(F-023, F-110): x", mapped), ["023", "110"])
        self.assertIsNone(rc.finding_ids("ccc", "test(F-001): x", mapped))
        for paths, ships in ((["core/src/tl_timelog.c"], True), (["CMakeLists.txt"], True), (["pyproject.toml"], True),
                             (["core/tests/test_x.c", "docs/a.md"], False), (["core/srcx/a.c"], False)):
            with self.subTest(paths=paths):  # a shipped file: UNCHECKED unless named fix(F-...) or mapped
                self.assertEqual(rc.ships(paths), ships)
        self.assertEqual(rc.verdict(["c passed"], ["c failed"])[0], "KILLED")
        self.assertEqual(rc.verdict(["c passed", "py0 passed"], ["c passed", "py0 passed"])[0], "SURVIVED")
        self.assertEqual(rc.verdict(["py0 failed"], ["py0 failed"])[0], "UNSTABLE")  # red with the fix proves nothing
        self.assertEqual(rc.verdict(["c not run"], ["c not run"])[0], "NOTEST")

    def test_f181_only_an_explicit_none_means_no_behaviour_change(self) -> None:
        import revert_check as rc
        # cp0-v-6: a malformed ID read as none, so the F-171 fix passed as NONE: a fix(F-...) subject without a valid
        # ID list is UNCHECKED, a map line with a word other than F-xxx (or one 'none') stops the run
        for subject in ("fix(F-28): planted", "fix(F-171,F-28): x", "fix(F-0281): x"):
            with self.subTest(subject=subject):
                self.assertIsNone(rc.finding_ids("ccc", subject, {}))
        self.assertEqual(rc.finding_ids("ccc", "fix(F-007,F-019,F-128,F-107): x", {}), ["007", "019", "128", "107"])
        for words in (["F-171,F-152"], ["F-28"], ["f-171"], ["F-171", "F-28"], ["none", "F-171"], ["None"], []):
            with self.subTest(words=words):
                self.assertIsNone(rc.map_ids(words))
        self.assertEqual((rc.map_ids(["none"]), rc.map_ids(["F-171", "F-152"])), ([], ["171", "152"]))
        for line in (CI / "revert_map.txt").read_text().splitlines():  # the tracked map parses
            w = line.split("#")[0].split()
            if w:
                with self.subTest(line=line):
                    self.assertIsNotNone(rc.map_ids(w[1:]))

    def test_f229_a_binding_test_is_read_by_its_own_result(self) -> None:
        import revert_check as rc
        # cp6c-fix-a's tests print a note before PASS; the old parser read that as a failure WITH the fix (UNSTABLE)
        out = ("1:   a_plain... PASS\n"
               "1:   b_note... (index 16384 -> 64 slots at the write) PASS\n"
               "1:   c_fails... \n1:     a drop rebuilt the table: 16384 -> 64 index slotsFAIL\n1:     Got 64 != 16384\n"
               "1: PASS\n"
               "1:   d_crashes... \n"
               "1:   e_after... PASS\n")
        for name, want in (("a_plain", "passed"), ("b_note", "passed"), ("c_fails", "failed"),
                           ("d_crashes", "not run"), ("e_after", "passed"), ("f_absent", "not run")):
            with self.subTest(name=name):
                self.assertEqual(rc.bind_status(out, name), want)

    def test_f203_revert_check_finds_tests_registered_with_run_test_or_exit(self) -> None:
        import revert_check as rc
        # cp2b-c-1: RUN_TEST\( missed every RUN_TEST_OR_EXIT test, so F-003's fixes read as NOTEST
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "core" / "tests").mkdir(parents=True)
            (root / "core" / "tests" / "t.c").write_text("    RUN_TEST(f003_a);\n    RUN_TEST_OR_EXIT(f003_b);\n"
                                                        "    RUN_TEST_OR_EXIT(f0031_c);\n")
            _git(root, "init", "-q")
            _git(root, "add", "-A")
            _git(root, "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "commit", "-qm", "t")
            real = rc.git
            with mock.patch.object(rc, "git", lambda *a, **k: real(*a, **{**k, "cwd": root})):
                self.assertEqual(rc.tests_for("HEAD", "003")["c"], ["f003_a", "f003_b"])
        tip = subprocess.run(["git", "-C", str(REPO_ROOT), "rev-parse", "-q", "--verify", "HEAD"], capture_output=True)
        if tip.returncode == 0 and (REPO_ROOT / "core" / "tests").is_dir():  # a checkout (the copies hold no commit)
            self.assertLessEqual({"f003_stop_ends_backpressure_wait", "f003_wait_backpressure_no_worker",
                                  "f003_wait_backpressure_relieved", "f003_wait_backpressure_timeout",
                                  "f003_zero_wait_write_counts_no_wait"}, set(rc.tests_for("HEAD", "003")["c"]))

    def test_f085_the_wheel_check_needs_full_relro_in_every_linux_wheel(self) -> None:
        # cp2b-b-12: full RELRO needs the GNU_RELRO segment as well as BIND_NOW; the check read BIND_NOW only
        cc, script = shutil.which("gcc"), CI / "wheel_hardening.py"
        if not (cc and shutil.which("readelf")):
            self.skipTest("needs gcc and readelf")
        src = "#include <stdio.h>\n#include <string.h>\nint f(const char *s, char *o, int n) {\n" \
              "    char b[64]; strcpy(b, s); return snprintf(o, n, \"%s\", b);\n}\n"
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "f.c").write_text(src)
            wheels = {}
            for name, relro in (("hardened", "relro"), ("norelro", "norelro")):
                so = root / f"{name}.so"
                subprocess.run([cc, "-O2", "-fPIC", "-shared", "-fstack-protector-strong", "-U_FORTIFY_SOURCE",
                                "-D_FORTIFY_SOURCE=2", f"-Wl,-z,{relro},-z,now", "-o", str(so), str(root / "f.c")],
                               check=True, capture_output=True)
                (root / name).mkdir()
                with zipfile.ZipFile(root / name / "timelog_lib-0-cp313-cp313-manylinux_x86_64.whl", "w") as z:
                    z.write(so, "timelog/_timelog.cpython-313-x86_64-linux-gnu.so")
                wheels[name] = root / name
            (root / "empty").mkdir()
            for name, want, says in (("hardened", 0, "ok: full RELRO (GNU_RELRO segment)"),
                                     ("norelro", 1, "no full RELRO (GNU_RELRO segment)"),
                                     ("empty", 1, "no Linux wheel")):
                with self.subTest(name):
                    p = subprocess.run([sys.executable, str(script), str(root / name)], capture_output=True,
                                       text=True, timeout=60)
                    self.assertEqual(p.returncode, want, p.stdout + p.stderr)
                    self.assertIn(says, p.stdout)

    def test_f191_a_source_tree_is_built_from_scratch(self) -> None:
        ab = _ab(self)
        # cp0-v-1: a tree unpacked again at one path keeps file times older than the objects of the side's kept build
        # dir, so nothing rebuilt: B's binding linked over A's core, measured under B's name
        with tempfile.TemporaryDirectory() as td:
            side = Path(td) / "a"
            (side / "build").mkdir(parents=True)
            (side / "build" / "kept.o").write_text("")  # what the tree at this path built before
            failed = subprocess.CompletedProcess([], 1, "", "the configure stops here")
            with mock.patch.object(ab, "run", return_value=failed), self.assertRaises(SystemExit):
                ab.prepare(REPO_ROOT, side, sys.executable, "1")
            self.assertFalse((side / "build" / "kept.o").exists(), "the kept build dir rebuilds nothing")

    def test_f184_a_second_accepted_line_for_a_benchmark_is_an_error(self) -> None:
        ab = _ab(self)
        # cp0-v-4: the later line replaced the earlier one unseen: a pending line, then a signed one with ceiling 9.0
        with tempfile.TemporaryDirectory() as td:
            acc = Path(td) / "accepted.txt"
            acc.write_text("py_append F-173 1.40 pending\npy_append F-173 9.0 owner-2026-10-11\n")
            with self.assertRaises(SystemExit):
                ab.accepted(acc)

    def test_f184_only_owner_and_a_date_sign_an_accepted_line(self) -> None:
        ab = _ab(self)
        # cp0-v-3, the owner's format (26 Oct): any word but "pending" signed a line, even TODO
        for sign in ("TODO", "owner", "owner 2026-10-26", "Owner-2026-10-26", "owner-26-10-2026", "pending"):
            self.assertIn("is pending", _verdict(ab, f"py_append F-173 1.40 {sign}\n", 1.30), sign)
        self.assertTrue(_verdict(ab, "py_append F-173 1.40 owner-2026-10-26\n", 1.30).startswith("accepted"))

    def test_f184_a_noisy_row_above_its_gate_is_a_regression(self) -> None:
        ab = _ab(self)
        # cp11-d-3: a spread of 0.10 or more left every ratio ungated, 8 times included; the gate here is 1.25
        a = [92.5, 100.0, 107.5]   # spread 0.15
        row = lambda k: {"name": "count_sealed_ooo", "a": a, "b": [x * k for x in a], "skip_a": "", "skip_b": ""}  # noqa: E731
        self.assertEqual(ab.judge(row(8.0), {}), "REGRESSION")
        self.assertEqual(ab.judge(row(1.2), {}), "NOISY (not gated)")

    def test_f173_py_append_is_held_to_the_owners_110_ceiling(self) -> None:
        ab = _ab(self)
        # D29 with CP4-C-8 (owner, 26 Oct): a signed 1.10 ceiling against v1.4.0
        text = (REPO_ROOT / "benchmarks" / "accepted.txt").read_text(encoding="utf-8")  # _ab's guard: it sits beside ab.py
        self.assertTrue(_verdict(ab, text, 1.05).startswith("accepted"))
        self.assertIn("above the accepted ceiling 1.1 ", _verdict(ab, text, 1.15))


@unittest.skipUnless(LINUX, "the matrix machinery runs on Linux only")  # import mutants needs fcntl and sched_getaffinity
class SeededOracleStepTests(unittest.TestCase):
    def test_f087_the_linux_test_job_runs_the_seeded_oracle(self) -> None:
        # cp9a-a-7: 41 of the ratchet's 44 oracle rows have no row in another suite. The targets are EXCLUDE_FROM_ALL, so
        # the step builds them, as the ratchet's oracle suite does, and runs that suite's seeded runs and no other.
        import mutants

        step = next((s for s in _parsed(WORKFLOWS / "tests-pr.yml")["jobs"]["test"]["steps"] if s["name"] == "Seeded oracle"), {})
        # both Linux 3.13 legs, x64 and arm64: these runs have no worker, so no timing can fail them on either
        self.assertEqual(step.get("if"), "(success() || failure()) && runner.os == 'Linux' && matrix.python-version == '3.13'")
        run = step.get("run", "")
        self.assertIn(mutants.ORACLE_CFLAGS, run)
        self.assertIn("--target oracle_diff_model oracle_fuzz_ops", run)
        self.assertEqual(sorted(re.findall(r'"\$d"/(oracle_\w+ [\d ]+)', run)),   # seeded: a run's whole name (F-261)
                         sorted(" ".join(map(str, c)) for c in mutants.ORACLE_RUNS
                                if re.match(mutants.ORACLE_SEEDED, ":".join(map(str, c)))))


def _durability():
    """demo/ci/durability.py as a module. It imports the package at its top: where none is built (the ratchet's suite
    ci), a stand-in gives it the names it reads there. No test here runs a program."""
    try:
        import timelog  # noqa: F401
    except ImportError:
        stub = type("Stub", (Exception,), {})
        fake = types.SimpleNamespace(TL_TS_MAX=2**63 - 1, TL_TS_MIN=-2**63, Timelog=stub, TimelogBusyError=stub,
                                     TimelogError=stub, _EXPORT_CHUNK=4096, _timelog=types.SimpleNamespace())
        with mock.patch.dict(sys.modules, {"timelog": fake}):
            import durability
            return durability
    import durability
    return durability


class DurabilityHarnessTests(unittest.TestCase):
    """demo/ci/durability.py's own verdicts (F-261), on every platform CI runs this file on."""

    def test_f261_a_run_that_stop_cut_short_judges_no_floor(self) -> None:
        dur = _durability()
        out = b"START 1\nDONE 1 {}\nSTART 2\nFAILED durability:2:ooo:append#2 - the log differs from its ledger\nreplay: x\n"
        for stop in (True, False):  # one program passed and one failed: every floor is missed, the ratchet names floors
            a, said = argparse.Namespace(first=1, count=2, jobs=1, stop=stop, floors=True, timeout=5), io.StringIO()
            with mock.patch.object(dur.subprocess, "run", lambda cmd, **kw: subprocess.CompletedProcess(cmd, 1, out)), \
                    contextlib.redirect_stdout(said):
                self.assertEqual(dur.batch(a, set()), 1)
            self.assertEqual("FAILED durability:floors - " in said.getvalue(), not stop, said.getvalue())
            self.assertIn("FAILED durability:2:ooo:append#2 - ", said.getvalue())

    def test_f261_check_refuses_a_hostile_action_that_a_phase_left_armed(self) -> None:
        dur = _durability()   # dur-q-7: check() cleared it first, so exact()'s guard fired only from settle()
        with mock.patch.object(dur, "ACT", [lambda k: None]):
            with self.assertRaisesRegex(RuntimeError, "a hostile __del__ action armed"):
                dur.Program.check(types.SimpleNamespace())

    def test_f261_a_floor_applies_where_its_draw_can_happen(self) -> None:
        # COORD-33: the slice runs with --floors on every platform, and Windows has no signal.setitimer. p_ki drew no
        # timer case there, and the floors of stream_ki and ki_timer still asked for them: "stream_ki 0 < 2; ki_timer
        # 0 < 2" in the coordinator's emulation. One flag, TIMERS, now decides the draw and the floors.
        dur = _durability()
        timed = {k for k, _, m in dur.FLOORS if "timers" in m.split("+")}
        self.assertEqual(timed, {"stream_ki", "ki_timer", "ki_long"})   # what runs on SIGALRM's timer
        self.assertEqual(dur.TIMERS, hasattr(signal, "setitimer"))
        reach = {k: math.ceil(rate * 40) for k, rate, _ in dur.FLOORS if k not in timed}   # each program: all but those

        def child(cmd: list, **kw) -> subprocess.CompletedProcess:
            done = "".join(f"START {seed}\nDONE {seed} {json.dumps(reach)}\n" for seed in cmd[5:])
            return subprocess.CompletedProcess(cmd, 0, done.encode())

        class Drawn(Exception):
            pass

        def choice(cases: list) -> None:
            raise Drawn(cases)

        for timers, low in ((False, []), (True, ["stream_ki 0 < 2; ki_timer 0 < 2"])):
            a, said = argparse.Namespace(first=1, count=40, jobs=1, stop=False, floors=True, timeout=5), io.StringIO()
            with self.subTest(timers=timers), mock.patch.object(dur, "TIMERS", timers), mock.patch.object(dur, "HOOKS", False):
                with mock.patch.object(dur.subprocess, "run", child), contextlib.redirect_stdout(said):
                    self.assertEqual(dur.batch(a, {"interrupts"}), len(low))
                self.assertEqual(re.findall(r"FAILED durability:floors - reach below its floor: (.*)", said.getvalue()), low)
                with self.assertRaises(Drawn) as drew:   # p_ki's first draw: the cases this build and platform can run
                    dur.Program.p_ki(types.SimpleNamespace(s=None, rng=types.SimpleNamespace(choice=choice)))
                self.assertEqual(drew.exception.args[0], [0, 2, 6] + [1, 5] * timers)


if __name__ == "__main__":
    unittest.main()
