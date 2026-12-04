#!/usr/bin/env python3
"""demo/compare_baselines.py runs the way docs/performance.md says (F-151). It needs the built extension."""

from __future__ import annotations

import importlib.util
import json
import os
import shlex
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "demo"))

ENV = {**os.environ, "PYTHONPATH": str(REPO_ROOT / "python")}  # the harness imports what is on the path; so do its cells


def documented(flag: str) -> list[str]:
    """The command the performance page gives for flag, as this interpreter runs it."""
    page = (REPO_ROOT / "docs" / "performance.md").read_text(encoding="utf-8")
    section = page.split("## Compared with plain Python structures", 1)[1].split("\n## ", 1)[0]
    line = next(ln for ln in section.splitlines() if ln.startswith("python demo/compare_baselines.py") and flag in ln)
    return [sys.executable, *shlex.split(line)[1:]]


def run(cmd: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=REPO_ROOT, env=ENV, capture_output=True, text=True, timeout=600)


class CompareBaselinesTests(unittest.TestCase):
    def test_f151_the_documented_smoke_command_measures_every_cell(self) -> None:
        import compare_baselines as compare

        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "results.json"
            p = run([*documented("--smoke"), "--json", str(path)])
            self.assertEqual(p.returncode, 0, p.stderr[-2000:])
            doc = json.loads(path.read_text(encoding="utf-8"))
            self.assertEqual(compare.check(doc), [])
            checked = run([*documented("--check")[:-1], str(path)])  # the page's command, on this file
            self.assertEqual(checked.returncode, 0, checked.stdout)
        self.assertEqual((doc["records"], doc["repeat"], doc["payload"]), (compare.SMOKE_RECORDS, 1, "distinct"))
        for c in doc["cells"]:
            with self.subTest(cell=(c["workload"], c["structure"])):
                if c["structure"] == "sortedkeylist" and importlib.util.find_spec("sortedcontainers") is None:
                    self.assertEqual(c["status"], "skipped")
                elif c["workload"] == "memory" and not compare.STATM.exists():
                    self.assertEqual(c["status"], "skipped")
                else:
                    self.assertEqual(c["status"], "ok", c.get("reason"))
        for workload in compare.WORKLOADS:  # the table a reader gets on stdout
            self.assertIn(f"| `{workload}` | ", p.stdout)

    def test_f151_late_means_late(self) -> None:
        import compare_baselines as compare

        newest, below = -1, 0
        for t in compare.timestamps(20_000, "late"):
            below += t < newest
            newest = max(newest, t)
        self.assertLess(abs(below / 20_000 - 0.05), 0.01)  # a swap also makes a record early: 99 % then fall below it

    def test_f151_a_cell_runs_with_one_shared_payload(self) -> None:
        import compare_baselines as compare

        for workload in ("append", "bulk", "tail", "memory"):
            for structure in ("lists", "timelog"):
                with self.subTest(workload=workload, structure=structure):
                    if workload == "memory" and not compare.STATM.exists():
                        self.skipTest("memory is read from /proc/self/statm, which this platform does not have")
                    p = run([sys.executable, "demo/compare_baselines.py", "--cell", workload, structure,
                             "--smoke", "--payload", "shared"])
                    self.assertEqual(p.returncode, 0, p.stderr[-2000:])
                    self.assertIn("value", json.loads(p.stdout))


if __name__ == "__main__":
    unittest.main()
