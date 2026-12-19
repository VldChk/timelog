#!/usr/bin/env python3
"""Tests for the CI gate scripts in demo/ci. They need no built extension."""

from __future__ import annotations

import argparse
import contextlib
import importlib.util
import io
import itertools
import json
import linecache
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
import threading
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
try:  # the package, where one is built: the soak test runs a program on it (F-426)
    import timelog  # noqa: F401

    BUILT = True
except ImportError:
    BUILT = False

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
        helper = layer_a.FT_LIST_BLOCK + "PyList_New(n);\n"   # tl_py_list_new's, [None] grown in place on FT builds
        for bad in (new.format("1"), new.format("cap"), "    *cap = n;\n    return PyList_New(n);\n",
                    helper + new.format("n"), helper.replace("#ifdef", "#ifndef"), helper.replace("(n > 0)", "(n > 9)"),
                    helper.replace("(n == 1)", "(n == 2)"),   # a [None] handed out for two rows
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
    """demo/ci/validate_matrix.py and benchmarks/ab.py on planted inputs."""

    def test_f192_a_timeout_reaches_the_grandchildren_of_a_nested_driver(self) -> None:
        # The matrix's mutation leg runs a driver that runs each suite in a session of its own: the outer timeout must
        # still end the suite's processes (and a shell's background child).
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
        # A pushed tree must still run: the lab legs and the mutation leg skip and ft-tsan-full's lab half is a note,
        # with the reason.
        with mock.patch.object(vm, "tracked", return_value=[]):
            with self.assertRaisesRegex(vm.Skip, "no tracked lab/"):
                vm.leg_lab(mock.Mock(), "313")
            with self.assertRaisesRegex(vm.Skip, "no tracked lab/"):
                vm.leg_mutation(mock.Mock())
            leg = mock.Mock(notes=[])
            self.assertEqual(vm.ft_tsan_lab(leg, "py", Path("pkg"), {}, Path("rep"), lambda c: c), (0, ""))
            leg.sh.assert_not_called()
            self.assertRegex(leg.notes[0], "no tracked lab/")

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
        freed = F084_CPYTHON_RACE_UNDER_TIMELOG.replace(": data race (pid", ": heap-use-after-free (pid")
        self.assertIn("heap-use-after-free", freed, "trigger not reached: the fixture's header changed")
        cases = (("F-004 reverted: PyDict_Next against insertdict, both orders", F084_CAPI_RACE_UNDER_TIMELOG, 2),
                 ("CPython's PyObject_Realloc race #132070 under a timelog call", F084_CPYTHON_RACE_UNDER_TIMELOG, 0),
                 ("a use after free under the frames of that race: only a data race is exempt (Codex 111.7)",
                  freed, 1),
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

    def test_f455_every_free_threaded_durability_row_runs_without_the_gil(self) -> None:
        # Codex 116.16: the rigor campaign set PYTHON_GIL=0 for 314t and dbgft only, so its tsanft row took the
        # caller's PYTHON_GIL, and with PYTHON_GIL=1 ran its threads with the GIL and passed. Each row's interpreter,
        # with the PYTHON_GIL it runs with:
        gil = set()

        def run(cmd: list, log: object, env: dict, **kw) -> tuple:
            gil.add((next(str(c)[4:] for c in cmd if str(c).startswith("/py/")), env.get("PYTHON_GIL")))
            return 0, "durability: 1 programs passed\n"

        with tempfile.TemporaryDirectory() as td:
            leg = mock.Mock(notes=[], a=argparse.Namespace(tier="rigor", jobs="2", dur_scale=0.001, root=Path(td)))
            with (mock.patch.object(vm, "interp", lambda key: f"/py/{key}"), mock.patch.object(vm, "run", run),
                  mock.patch.object(vm, "gcc_lib", lambda name: name),
                  mock.patch.object(vm, "tsan_count", return_value=0),
                  mock.patch.object(vm.subprocess, "run", return_value=types.SimpleNamespace(stdout="abcdef0\n"))):
                vm.leg_durability(leg)
        ft = ("314t", "dbgft", "tsanft")
        self.assertEqual(gil, {(key, "0" if key in ft else None) for key, *_ in vm.DUR_CAMPAIGN})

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


@unittest.skipUnless(LINUX, "the matrix machinery runs on Linux only")  # vm needs fcntl and sched_getaffinity
class SeededOracleStepTests(unittest.TestCase):
    def test_f087_the_linux_test_job_runs_the_seeded_oracle(self) -> None:
        # cp9a-a-7: 41 of the ratchet's 44 oracle rows have no row in another suite. The targets are EXCLUDE_FROM_ALL, so
        # the step builds them, as the ratchet's oracle suite does, and runs that suite's seeded runs and no other: the
        # private ratchet's own test ties the runs to its rows.
        step = next((s for s in _parsed(WORKFLOWS / "tests-pr.yml")["jobs"]["test"]["steps"] if s["name"] == "Seeded oracle"), {})
        # both Linux 3.13 legs, x64 and arm64: these runs have no worker, so no timing can fail them on either
        self.assertEqual(step.get("if"), "(success() || failure()) && runner.os == 'Linux' && matrix.python-version == '3.13'")
        run = step.get("run", "")
        self.assertIn(vm.ORACLE_CFLAGS, run)
        self.assertIn("--target oracle_diff_model oracle_fuzz_ops", run)
        # the runs docs/CI_TESTS.md names: a dropped run fails here too, where no lab/ is (F-087-oracle-step)
        self.assertEqual(sorted(re.findall(r'"\$d"/(oracle_\w+ [\d ]+)', run)),
                         ["oracle_diff_model 1 40", "oracle_diff_model 41 10 1", "oracle_fuzz_ops 0 2 4000 30",
                          "oracle_fuzz_ops 1 1 4000", "oracle_fuzz_ops 9 1 4000", "oracle_fuzz_ops 9 3 4000 0 0 1"])


def _durability(platform: str | None = None):
    """demo/ci/durability.py as a module, or with a platform a copy of it loaded as there, with that platform's own
    SLICE_SKIP. It imports the package at its top: where none is built (the ratchet's suite ci), a stand-in gives it the
    names it reads there. One test runs a program, where the package is built (BUILT)."""
    stub = {}
    if not BUILT:
        cls = type("Stub", (Exception,), {})
        stub["timelog"] = types.SimpleNamespace(TL_TS_MAX=2**63 - 1, TL_TS_MIN=-2**63, Timelog=cls,
                                                TimelogBusyError=cls, TimelogError=cls, _EXPORT_CHUNK=4096,
                                                _timelog=types.SimpleNamespace())
    with mock.patch.dict(sys.modules, stub) if stub else contextlib.nullcontext():
        import durability
        if platform is None:
            return durability
        # durability's imports are loaded already, on the real platform; its dataclass looks its module up by name
        spec = importlib.util.spec_from_file_location(f"durability_{platform}", CI / "durability.py")
        copy = importlib.util.module_from_spec(spec)
        with mock.patch.object(sys, "platform", platform), mock.patch.dict(sys.modules, {spec.name: copy}):
            spec.loader.exec_module(copy)
        return copy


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
                # F-393 skips ki_timer's floor in a macOS slice of these builds; this test is about TIMERS alone
                with (mock.patch.dict(dur.SLICE_SKIP, {"ki_timer": set()}),
                      mock.patch.object(dur.subprocess, "run", child), contextlib.redirect_stdout(said)):
                    self.assertEqual(dur.batch(a, {"interrupts"}), len(low))
                self.assertEqual(re.findall(r"FAILED durability:floors - reach below its floor: (.*)", said.getvalue()), low)
                with self.assertRaises(Drawn) as drew:   # p_ki's first draw: the cases this build and platform can run
                    dur.Program.p_ki(types.SimpleNamespace(s=None, rng=types.SimpleNamespace(choice=choice)))
                self.assertEqual(drew.exception.args[0], [0, 2, 6] + [1, 5] * timers)

    def test_f431_the_macos_ki_timer_skip_ends_at_100_programs(self) -> None:
        # Codex 112.11: F-393 skips ki_timer's floor in a macOS run of fewer than 100 programs of the Release builds,
        # interrupts and interrupts+threads, which the test above patches away. Against each platform's own table, with
        # timers and no hooks and every floor met but ki_timer's: macOS passes 40 programs and fails 100, Linux fails
        # 40, and a program whose readback is wrong fails all three.
        wrong = ("FAILED durability:7:ooo:ki#3 - a KeyboardInterrupt left 1000 of 2048 rows stored, note 1024\n"
                 "replay: python3 demo/ci/durability.py --seed 7 --modes interrupts\n")
        for platform, count, low in (("darwin", 40, []), ("darwin", 100, ["ki_timer 0 < 5"]),
                                     ("linux", 40, ["ki_timer 0 < 2"])):
            dur = _durability(platform)
            reach = {k: math.ceil(rate * count) for k, rate, _ in dur.FLOORS if k != "ki_timer"}
            for modes, bad in itertools.product(({"interrupts"}, {"interrupts", "threads"}), (False, True)):

                def child(cmd: list, bad: bool = bad, reach: dict = reach, **kw) -> subprocess.CompletedProcess:
                    out = "".join(f"START {seed}\n" + (wrong if bad and seed == "7" else
                                                         f"DONE {seed} {json.dumps(reach)}\n") for seed in cmd[5:])
                    return subprocess.CompletedProcess(cmd, int(bad and "7" in cmd[5:]), out.encode())

                a = argparse.Namespace(first=1, count=count, jobs=1, stop=False, floors=True, timeout=5)
                said = io.StringIO()
                with self.subTest(platform=platform, count=count, modes=sorted(modes), bad=bad):
                    with (mock.patch.object(dur, "TIMERS", True), mock.patch.object(dur, "HOOKS", False),
                          mock.patch.object(dur.subprocess, "run", child), contextlib.redirect_stdout(said)):
                        rc = dur.batch(a, modes)
                    if bad:
                        self.assertEqual(rc, 1, said.getvalue())
                        self.assertIn(wrong.splitlines()[0], said.getvalue())
                    else:
                        self.assertEqual(rc, int(bool(low)), said.getvalue())
                        self.assertEqual(re.findall(r"FAILED durability:floors - reach below its floor: (.*)",
                                                    said.getvalue()), low)

    def test_f454_two_workers_lose_no_reach_count(self) -> None:
        # Codex 116.9: batch()'s --jobs workers summed their children's reach into one Counter, and Counter.update
        # reads a count, then writes it: a worker that read before the other wrote lost the other's count, and a
        # floor could fail on reach that ran. Here each update of a worker's reads, waits for the other worker's to
        # read, then writes; two children of ten programs, each program reaching k once, sum to 20.
        dur, both = _durability(), threading.Barrier(2, timeout=60)

        class Yielding(dur.Counter):
            def update(self, other=None, /, **kw) -> None:
                if other is None or threading.current_thread() is threading.main_thread():
                    return super().update(other, **kw)
                old = {k: self[k] for k in other}
                both.wait()
                for k, v in other.items():
                    self[k] = old[k] + v

        def child(cmd: list, **kw) -> subprocess.CompletedProcess:
            out = "".join(f"START {s}\nDONE {s} {{\"k\": 1}}\n" for s in cmd[5:])
            return subprocess.CompletedProcess(cmd, 0, out.encode())

        a, said = argparse.Namespace(first=1, count=20, jobs=2, stop=False, floors=False, timeout=5), io.StringIO()
        with (mock.patch.object(dur, "Counter", Yielding), mock.patch.object(dur.subprocess, "run", child),
              contextlib.redirect_stdout(said)):
            self.assertEqual(dur.batch(a, set()), 0, said.getvalue())
        self.assertIn("durability: 20 programs passed, 0 failed", said.getvalue())
        self.assertEqual(re.findall(r"^reach: (.*)$", said.getvalue(), re.MULTILINE), ["k 20"], said.getvalue())

    def test_f454_a_worker_ends_only_its_own_programs(self) -> None:
        # Codex 116.9: a worker of batch() put done[-1] (or failed[-1]) in its list of ended programs, the last seed
        # any worker had appended, so a program that printed DONE could read as the one its child was running when it
        # died: a false crash line. Here each worker waits before it appends to that list until the other has come
        # that far too; two children each print one program DONE and one FAILED, and exit 1.
        dur, both = _durability(), threading.Barrier(2, timeout=60)

        def local(frame: types.FrameType, event: str, arg: object) -> object:
            text = linecache.getline(frame.f_code.co_filename, frame.f_lineno).lstrip()
            if event == "line" and text.startswith("ended.append("):
                both.wait()
            return local

        def tracer(frame: types.FrameType, event: str, arg: object) -> object:
            return local if frame.f_code.co_name == "go" and frame.f_code.co_filename == dur.__file__ else None

        def child(cmd: list, **kw) -> subprocess.CompletedProcess:
            a, b = cmd[5:]
            out = f"START {a}\nDONE {a} {{}}\nSTART {b}\nFAILED durability:{b}:ooo:x#1 - boom\nreplay: x\n"
            return subprocess.CompletedProcess(cmd, 1, out.encode())

        a, said = argparse.Namespace(first=1, count=4, jobs=2, stop=False, floors=False, timeout=5), io.StringIO()
        threading.settrace(tracer)
        try:
            with mock.patch.object(dur.subprocess, "run", child), contextlib.redirect_stdout(said):
                rc = dur.batch(a, {"subinterp"})
        finally:
            threading.settrace(None)
        self.assertEqual(rc, 1, said.getvalue())
        self.assertNotIn(":crash - ", said.getvalue())
        self.assertIn("durability: 2 programs passed, 2 failed", said.getvalue())

    @unittest.skipUnless(BUILT, "runs a soak program: needs the built package")
    def test_f426_the_soak_fails_a_close_that_keeps_its_shared_payload(self) -> None:
        # Codex 112.6: the soak's shared payload was a P(0) put in p.pays itself, with no weak reference and no
        # refcount baseline, so a close that kept it passed. Made by pay("p") and dropped before the close, it is one
        # more payload after_close() finds alive. Here one extra reference to it outlives the last close, after the
        # last sample and fold. The plateau verdict, which a soak this short cannot judge fairly, is left out: the
        # next test judges it.
        dur = _durability()
        close, kept = dur.Program.close, []

        def keeping(p, s) -> None:   # the payload of the most live rows, a payload of the harness's: the shared one
            k = max((k for k in s.L.live if k not in p.imm_pids), key=s.L.live.__getitem__)
            kept.append(p.obj(k))
            close(p, s)

        with mock.patch.object(dur, "plateau", lambda c, samples: None):
            dur.soak(11, total=130_000)   # passes: the shared payload dies with the close
            with mock.patch.object(dur.Program, "close", keeping), self.assertRaises(dur.Loss) as e:
                dur.soak(11, total=130_000)
        self.assertEqual(str(e.exception),
                         f"payload {kept[0].k} outlived the close of the last log that held it (a leak)")

    def test_f433_the_soak_judges_only_the_measures_its_platform_provides(self) -> None:
        # Codex 112.13: c_heap() read 0 without mallinfo2, sys.getallocatedblocks() reads 0 under PYTHONMALLOC=malloc
        # (the matrix's ASan soak, where mallinfo2 reads 0 too: ASan's malloc stands in for glibc's), and a column of
        # zeros passed as a plateau. A measure the platform lacks now reads None, counts as unmeasured and is judged by
        # nothing; one it provides must read above 0.
        dur = _durability()
        for v in (dur.c_heap(), dur.blocks()):   # this platform's own, on every platform CI runs this file on
            self.assertTrue(v is None or v > 0, v)
        with mock.patch.object(dur.ctypes, "CDLL", lambda *a, **k: types.SimpleNamespace()):   # no mallinfo2
            self.assertIsNone(dur.c_heap())
        with mock.patch.object(sys, "getallocatedblocks", lambda: 0):
            with mock.patch.dict(os.environ, {"PYTHONMALLOC": "malloc"}):
                self.assertIsNone(dur.blocks())
            with mock.patch.dict(os.environ, {"PYTHONMALLOC": "pymalloc"}):
                self.assertEqual(dur.blocks(), 0)   # a count that does not work

        def judge(col: int, value: object, last: object = None) -> dict:
            """plateau() on six samples, flat but for column col: value, then last in the last third if given."""
            samples = [[1 << 30, 500, 0, 300_000, 1 << 26] for _ in range(6)]   # resident, pages, retired, blocks, heap
            for i, row in enumerate(samples):
                row[col] = last if last is not None and i >= 4 else value
            c = dur.Counter()
            dur.plateau(c, samples)
            return c

        c = judge(2, 0)   # retired nodes drain to 0
        self.assertEqual([k for k, v in c.items() if v],
                         ["plateau_resident_bytes", "plateau_pages", "plateau_retired_nodes",
                          "plateau_allocated_blocks", "plateau_C_heap_bytes", "plateau_checks"])
        for col, what in ((3, "allocated blocks"), (4, "C heap bytes")):
            key = what.replace(" ", "_")
            with self.subTest(what=what):
                c = judge(col, None)   # what the platform lacks: counted, judged by nothing
                self.assertEqual((c["unmeasured_" + key], c["plateau_" + key], c["plateau_checks"]), (1, 0, 1))
                with self.assertRaisesRegex(dur.Loss, f"{what} read 0 in the middle third"):
                    judge(col, 0)
                with self.assertRaisesRegex(dur.Loss, f"{what} 10000000 in the middle third, 20000000 in the last"):
                    judge(col, 10_000_000, 20_000_000)   # a measure that ran still fails a growth


if __name__ == "__main__":
    unittest.main()
