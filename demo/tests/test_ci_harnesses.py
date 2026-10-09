#!/usr/bin/env python3
"""Tests for the CI gate scripts in demo/ci. They need no built extension."""

from __future__ import annotations

import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "demo" / "ci"))

import check_layer_a_static as layer_a  # noqa: E402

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
)


def _git(root: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True)


class LayerAStaticCheckTests(unittest.TestCase):
    def test_f145_flags_each_review_sample(self) -> None:
        for line in F145_SAMPLES:
            with self.subTest(line=line):
                self.assertTrue(layer_a.scan_c_text("m.c", line + "\n"), "not flagged")

    def test_f145_allowed_lines_are_not_flagged(self) -> None:
        for line in F145_ALLOWED:
            with self.subTest(line=line):
                self.assertEqual(layer_a.scan_c_text("m.c", line + "\n"), [])

    def test_f145_reports_the_true_line_after_comments(self) -> None:
        text = (
            "/* A rationale comment may name PyTimelogError\n"
            " * over several lines.\n"
            " */\n"
            "int ok; // PyTimelogError in a line comment\n"
            "PyObject* e = PyTimelogError;\n"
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

    def test_f145_live_tree_is_clean(self) -> None:
        if not (layer_a.ROOT / ".git").exists():
            self.skipTest("not a git checkout (the matrix runs demo/tests in a copy without the binding "
                          "sources, so nothing here can be flagged); the static leg scans the live tree")
        err = io.StringIO()
        with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
            rc = layer_a.main()
        self.assertEqual(rc, 0, err.getvalue())


if __name__ == "__main__":
    unittest.main()
