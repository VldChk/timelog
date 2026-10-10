#!/usr/bin/env python3
"""Tests of the A/B gate (benchmarks/ab.py) on deterministic inputs: no timing. The matrix perf leg runs them."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ab  # noqa: E402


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


if __name__ == "__main__":
    unittest.main()
