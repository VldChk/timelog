#!/usr/bin/env python3
"""Tests of the A/B gate (benchmarks/ab.py) on deterministic inputs: no timing. The matrix perf leg runs them."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ab  # noqa: E402


def row(a=(100.0, 100.0, 100.0), b=(100.0, 100.0, 100.0), skip_a="", skip_b="", name="x"):
    return {"name": name, "findings": "F-000", "unit": "ns", "a": list(a), "b": list(b), "skip_a": skip_a,
            "skip_b": skip_b}


class SourceTests(unittest.TestCase):
    def test_f191_a_ref_is_exported_into_a_fresh_dir(self):
        with tempfile.TemporaryDirectory() as d:
            side = Path(d) / "a"
            (side / "build").mkdir(parents=True)
            (side / "build" / "kept.o").write_text("")  # what the previous ref built
            src, rev = ab.source("HEAD", side)
            head = subprocess.run(["git", "-C", ab.HERE.parent, "rev-parse", "HEAD"], capture_output=True,
                                  text=True).stdout.strip()
            self.assertFalse((side / "build").exists(), "a kept build dir rebuilds nothing for the next ref")
            self.assertTrue((src / "CMakeLists.txt").is_file())
            self.assertEqual(rev, head)


class GateTests(unittest.TestCase):
    def verdict(self, r, acc=None):
        with mock.patch.object(ab, "passed", lambda checkpoint, commit: checkpoint == "CP1"):  # cp-1 is in B
            return ab.judge(r, acc or {}, "b-commit")

    def test_f184_a_pending_sign_off_excuses_nothing(self):
        acc = {"x": [("F-173", "CP4", 9.0, "pending")]}
        self.assertIn("sign-off for F-173 is pending", self.verdict(row(b=(200, 200, 200)), acc))

    def test_f184_a_signed_line_holds_up_to_its_ceiling(self):
        acc = {"x": [("F-173", "CP4", 1.40, "owner-2026-10-11")]}
        self.assertTrue(self.verdict(row(b=(130, 130, 130)), acc).startswith("accepted"))
        self.assertIn("above the accepted ceiling", self.verdict(row(b=(150, 150, 150)), acc))

    def test_f184_a_line_whose_checkpoint_is_in_b_is_void(self):
        acc = {"x": [("F-173", "CP1", 1.40, "owner-2026-10-11")]}
        self.assertIn("CP1 in B's history", self.verdict(row(b=(130, 130, 130)), acc))

    def test_f184_a_row_without_noise_gets_no_slack(self):
        self.assertEqual(self.verdict(row(b=(105, 105, 105))), "REGRESSION")  # a count 5 % up
        self.assertEqual(self.verdict(row(b=(95, 95, 95))), "faster")
        self.assertEqual(self.verdict(row(a=(100, 104, 98), b=(105, 107, 103))), "same")  # a timing keeps its slack

    def test_f184_rows_with_a_spread_of_010_or_one_rep_are_not_gated(self):
        self.assertTrue(self.verdict(row(a=(100, 130, 90), b=(300, 310, 290))).startswith("NOISY"))
        self.assertTrue(self.verdict(row(a=(100,), b=(300,))).startswith("NOISY"))

    def test_f184_a_skip_on_one_side_is_an_error_unless_the_api_is_new(self):
        self.assertTrue(self.verdict(row(skip_b="SKIP")).startswith("ERROR"))
        self.assertTrue(self.verdict(row(skip_a="SKIP")).startswith("ERROR"))
        self.assertTrue(self.verdict(row(skip_b="SKIP absent")).startswith("ERROR"))  # B lost an API
        self.assertEqual(self.verdict(row(skip_a="SKIP absent")), "new (absent in A)")
        self.assertEqual(self.verdict(row(skip_a="SKIP", skip_b="SKIP")), "skipped")

    def test_f184_a_crash_after_the_number_is_an_error(self):
        done = subprocess.CompletedProcess([], 0, "12.5\n", "")
        crashed = subprocess.CompletedProcess([], 134, "2134.31\n", "Aborted (core dumped)")
        self.assertEqual(ab.outcome(done), 12.5)
        self.assertEqual(ab.outcome(crashed), "rc=134: Aborted (core dumped)")
        self.assertEqual(ab.outcome(subprocess.CompletedProcess([], 0, "SKIP absent\n", "")), "SKIP absent")

    def test_f184_accepted_lines_need_a_ceiling_and_a_sign_off(self):
        self.assertIn("py_append", ab.accepted())  # the tracked file parses
        with tempfile.TemporaryDirectory() as d:
            for line in ("py_append F-173 CP4 pending", "py_append F-173 CP4 1.4"):
                (Path(d) / "acc.txt").write_text(line + "\n")
                with self.assertRaises(SystemExit):
                    ab.accepted(Path(d) / "acc.txt")

    def test_f184_judge_exit_status_and_commits(self):
        with tempfile.TemporaryDirectory() as d:
            for rows, errors, rc in (([row()], [], 0), ([row(b=(105, 105, 105))], [], 1),
                                     ([row(a=(100,), b=(300,))], [], 3), ([row(skip_b="SKIP")], [], 2),
                                     ([row()], ["y [b] rc=134: Aborted"], 2)):
                res = {"a": "v1.4.0", "b": "cp-1", "commits": {"a": "e5797e6", "b": ""}, "cores": "0", "py": "py",
                       "reps": 3, "errors": errors, "rows": rows}
                (Path(d) / "ab.json").write_text(json.dumps(res))
                r = subprocess.run([sys.executable, ab.HERE / "ab.py", "--judge", Path(d) / "ab.json"],
                                   capture_output=True, text=True)
                self.assertEqual(r.returncode, rc, r.stdout + r.stderr)
                self.assertIn("(A, e5797e6) vs cp-1 (B, prebuilt)", (Path(d) / "ab.md").read_text())


if __name__ == "__main__":
    unittest.main()
