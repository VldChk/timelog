#!/usr/bin/env python3
"""F-057: the harness behind docs/performance.md's tables runs, prints every row and says where its numbers come from."""
from __future__ import annotations

import os
import platform
import re
import subprocess
import sys
import unittest
from pathlib import Path

HARNESS = Path(__file__).resolve().parents[1] / "bench_api.py"
ROWS = [
    "`append(obj)`", "`append(ts, obj)`", "`append(obj, ts=...)`", "`bulk_append(array('q'), list)`",
    "`extend(zip(ts, objs))`", "`delete_before(ts)`",
    "`delete_range(t1, t2)`, first 1", "`delete_range(t1, t2)`, first 10", "`delete_range(t1, t2)`, first 100",
    *[f"`{op}`, {keys} keys" for op in ("point(ts)", "equal(ts)", "next_ts(ts)", "range(t1, t2)")
      for keys in ("sequential", "random")],
]


class BenchApiTests(unittest.TestCase):
    def test_f057_every_row_and_the_provenance_line(self) -> None:
        cmd = [sys.executable, str(HARNESS), "--n", "200", "--runs", "1", "--warmups", "0"]
        core = min(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None
        if core is not None:
            cmd += ["--cpu", str(core)]
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
        self.assertEqual(out.returncode, 0, out.stderr)
        table = dict(re.findall(r"^\| (`.+?) \| ns per [^|]+ \| ([\d.]+) \| [\d.]+ \|$", out.stdout, re.M))
        self.assertEqual(sorted(table), sorted(ROWS))
        self.assertTrue(all(float(ns) > 0 for ns in table.values()), table)
        line = next((s for s in out.stdout.splitlines() if s.startswith("Provenance: ")), "")
        for want in (r"harness commit \S+", r"extension sha256 [0-9a-f]{12}, asserts (on|off),",
                     rf"Python {re.escape(platform.python_version())}\b", r"CPU [^,]+,",
                     rf"pinned core {core if core is not None else 'none'},", r"date \d{4}-\d\d-\d\d",
                     r"command `.*bench_api\.py --n 200 ", r"N=200, median of 1 runs"):
            self.assertRegex(line, want)

    def test_f057_random_keys_are_not_the_sequential_ones(self) -> None:
        # Sequential keys are the best case (the finding): a row called random must not read them.
        sys.path.insert(0, str(HARNESS.parent))
        from bench_api import key_orders

        orders = key_orders(2000)
        self.assertEqual(orders["sequential"], sorted(orders["sequential"]))
        self.assertNotEqual(orders["random"], sorted(orders["random"]))
        self.assertEqual(len(orders["random"]), len(orders["sequential"]))


if __name__ == "__main__":
    unittest.main()
