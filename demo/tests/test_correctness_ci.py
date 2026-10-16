#!/usr/bin/env python3

from __future__ import annotations

import contextlib
import io
import json
import os
import shlex
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "demo"))

import correctness_ci as cci  # noqa: E402

# sitecustomize bodies: each acts in the checker process only, never in the driver.
CRASH_AT_EXIT = """import atexit, os, sys
if sys.argv[0].endswith("correctness_checker.py"):
    atexit.register(lambda: (sys.stdout.flush(), os._exit(134)))
"""
# close() of the checker's engine raises: the first log the process opens (the side probes' own logs close as usual)
CLOSE_RAISES = """import sys
if sys.argv[0].endswith("correctness_checker.py"):
    import timelog
    init, close, first = timelog.Timelog.__init__, timelog.Timelog.close, []
    def __init__(self, *args, **kwargs):
        init(self, *args, **kwargs)
        if not first:
            first.append(self)
    def close_raises(self):
        if self is not first[0]:
            return close(self)
        sys.stderr.write("[inject] close() raised\\n")
        raise RuntimeError("injected close() failure")
    timelog.Timelog.__init__, timelog.Timelog.close = __init__, close_raises
"""
# One wrong answer that a rerun does not repeat: the signature of a read-path or publication bug.
DROP_ONE_ROW = """import sys
if sys.argv[0].endswith("correctness_checker.py"):
    import timelog
    orig, fired = timelog.Timelog.__getitem__, []
    def getitem(self, key):
        res = orig(self, key)
        if fired or not isinstance(key, slice):
            return res
        rows = list(res)
        if not rows:
            return orig(self, key)
        fired.append(1)
        sys.stderr.write(f"[inject] dropped 1 of {len(rows)} rows\\n")
        return iter(rows[:-1])
    timelog.Timelog.__getitem__ = getitem
"""


def _site_env(root: Path, code: str) -> dict[str, str]:
    """An environment whose interpreters run code at startup, with the package importable."""
    site = root / "site"
    site.mkdir()
    (site / "sitecustomize.py").write_text(code, encoding="utf-8")
    return {**os.environ, "PYTHONPATH": os.pathsep.join([str(site), str(REPO_ROOT / "python")])}


def _run_driver(root: Path, env: dict[str, str], seconds: int) -> tuple[int, dict, dict, str]:
    """The pr profile for `seconds`: driver exit code, its leg record, the checker's summary, the leg log."""
    out = root / "out"
    proc = subprocess.run(
        [sys.executable, "demo/correctness_ci.py", "--profile", "pr", "--duration-override-seconds", str(seconds),
         "--out-dir", str(out), "--export-json", str(root / "ci.json"), "--export-md", str(root / "ci.md")],
        cwd=str(REPO_ROOT), env=env, capture_output=True, text=True, check=False, timeout=seconds + 120,
    )
    leg = json.loads((root / "ci.json").read_text(encoding="utf-8"))["legs"][0]
    summary = json.loads(Path(leg["summary_path"]).read_text(encoding="utf-8"))
    return proc.returncode, leg, summary, (out / f"{leg['leg_id']}.log").read_text(encoding="utf-8")


def _run_checker(root: Path, *args: str, env: dict[str, str] | None = None) -> tuple[subprocess.CompletedProcess, dict]:
    """correctness_checker.py with full artifacts; returns the process and its summary."""
    proc = subprocess.run(
        [sys.executable, "demo/correctness_checker.py", "--out-dir", str(root / "runs"), "--run-id", "t",
         "--artifact-mode", "full", "--summary-json-out", str(root / "s.json"), *args],
        cwd=str(REPO_ROOT), env=env, capture_output=True, text=True, check=False, timeout=120,
    )
    return proc, json.loads((root / "s.json").read_text(encoding="utf-8"))


def _jsonl(path: str) -> list[dict]:
    return [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines()]


class CorrectnessCIOrchestratorTests(unittest.TestCase):
    def test_nightly_profile_includes_mixed_leg_config(self) -> None:
        legs = cci._profile_legs("nightly", duration_override_seconds=1)
        mixed = [leg for leg in legs if leg.source_mode == "mixed"]
        self.assertEqual(len(mixed), 1)
        self.assertAlmostEqual(mixed[0].ooo_rate, 0.05)
        self.assertAlmostEqual(mixed[0].mixed_alt_ooo_rate or 0.0, 0.20)

    def test_pr_profile_smoke(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            out_dir = root / "out"
            export_json = root / "correctness_ci_pr.json"
            export_md = root / "correctness_ci_pr.md"
            cmd = [
                sys.executable,
                "demo/correctness_ci.py",
                "--profile",
                "pr",
                "--duration-override-seconds",
                "2",
                "--out-dir",
                str(out_dir),
                "--export-json",
                str(export_json),
                "--export-md",
                str(export_md),
            ]
            proc = subprocess.run(cmd, cwd=str(REPO_ROOT), check=False)
            self.assertTrue(export_json.exists())
            self.assertTrue(export_md.exists())
            payload = json.loads(export_json.read_text(encoding="utf-8"))
            self.assertEqual(payload.get("profile"), "pr")
            self.assertEqual(len(payload.get("legs", [])), 1)
            self.assertEqual(proc.returncode, int(payload.get("exit_code")))

    def test_nightly_profile_dry_run(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            out_dir = root / "out"
            export_json = root / "correctness_ci_nightly.json"
            export_md = root / "correctness_ci_nightly.md"
            cmd = [
                sys.executable,
                "demo/correctness_ci.py",
                "--profile",
                "nightly",
                "--duration-override-seconds",
                "1",
                "--out-dir",
                str(out_dir),
                "--export-json",
                str(export_json),
                "--export-md",
                str(export_md),
            ]
            proc = subprocess.run(cmd, cwd=str(REPO_ROOT), check=False)
            self.assertTrue(export_json.exists())
            self.assertTrue(export_md.exists())
            payload = json.loads(export_json.read_text(encoding="utf-8"))
            self.assertEqual(payload.get("profile"), "nightly")
            self.assertEqual(len(payload.get("legs", [])), 3)
            self.assertEqual(sum(1 for leg in payload.get("legs", []) if leg.get("source_mode") == "mixed"), 1)
            self.assertEqual(proc.returncode, int(payload.get("exit_code")))


class CorrectnessGateTests(unittest.TestCase):
    """The E2E gate fails on what it used to accept (F-138, F-139)."""

    def test_f138_checker_crash_after_a_passing_summary_fails_the_leg(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = root / "stub_checker.py"
            stub.write_text("import json, os, sys\n"
                            "with open(sys.argv[sys.argv.index('--summary-json-out') + 1], 'w') as f:\n"
                            "    json.dump({'result': 'pass'}, f)\n"
                            "os._exit(134)\n", encoding="utf-8")
            argv = ["correctness_ci.py", "--profile", "pr", "--duration-override-seconds", "1", "--out-dir",
                    str(root / "out"), "--export-json", str(root / "ci.json"), "--export-md", str(root / "ci.md")]
            with mock.patch.object(cci, "CHECKER", str(stub)), mock.patch.object(sys, "argv", argv), \
                    contextlib.redirect_stdout(io.StringIO()):
                rc = cci.main()
            leg = json.loads((root / "ci.json").read_text(encoding="utf-8"))["legs"][0]
        self.assertEqual(leg["return_code"], 134, "trigger not reached: the stub did not crash")
        self.assertEqual((leg["result"], rc), ("fail", 2))

    def test_f138_real_checker_crash_at_exit_fails_the_driver(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rc, leg, summary, _ = _run_driver(root, _site_env(root, CRASH_AT_EXIT), seconds=1)
        self.assertEqual((leg["return_code"], summary["result"]), (134, "pass"),
                         "trigger not reached: the checker did not crash after a passing summary")
        self.assertEqual((leg["result"], rc), ("fail", 2))

    def test_f138_close_failure_at_shutdown_is_an_issue(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proc, summary = _run_checker(root, "--duration-seconds", "1", "--seed", "1",
                                         env=_site_env(root, CLOSE_RAISES))
            issues = _jsonl(summary["artifact_paths"]["issues_jsonl"])
        self.assertIn("[inject] close() raised", proc.stderr, "trigger not reached: close() was not called")
        self.assertEqual([(i["kind"], i["status"], i["title"]) for i in issues],
                         [("LIFECYCLE_CONTRACT", "CONFIRMED_ENGINE_BUG", "close() raised at shutdown")])
        self.assertEqual((summary["result"], proc.returncode), ("fail", 2))

    def test_f139_wrong_rows_that_heal_on_rerun_fail_the_gate(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rc, _, summary, log = _run_driver(root, _site_env(root, DROP_ONE_ROW), seconds=5)
        self.assertIn("[inject] dropped 1 of", log, "trigger not reached: no slice query returned rows")
        self.assertEqual(summary["stats"]["issues_by_status"], {"UNCONFIRMED_TRANSIENT": 1})
        self.assertEqual(rc, 2)

    def test_f139_probes_run_by_operation_count(self) -> None:
        # Tiny batches make operations fast: a short run passes operation 200.
        with tempfile.TemporaryDirectory() as td:
            proc, summary = _run_checker(Path(td), "--duration-seconds", "3", "--max-batch", "4", "--seed", "7")
            ops = _jsonl(summary["artifact_paths"]["ops_jsonl"])
        self.assertGreaterEqual(summary["stats"]["ops"], 200, "trigger not reached: fewer than 200 operations")
        side = [o["op_index"] for o in ops if o["op"] == "side_probes_start"]
        boundary = [o["op_index"] for o in ops if o["op"] == "boundary_probe_start"]
        self.assertEqual((side[:1], boundary[:2]), ([200], [100, 200]))
        self.assertEqual((summary["stats"]["side_probes"], summary["stats"]["boundary_probes"]),
                         (len(side), len(boundary)))
        self.assertEqual((summary["result"], summary["stats"]["issues_total"], proc.returncode), ("pass", 0, 0),
                         proc.stdout[-2000:])

    def test_f139_a_leg_too_short_for_the_probes_runs_them_once_at_the_end(self) -> None:
        # cp2b-a-8: the PR leg reaches about 340 operations in 90 s here; a runner 1.7x slower ran no side probe
        with tempfile.TemporaryDirectory() as td:
            proc, summary = _run_checker(Path(td), "--duration-seconds", "1", "--min-batch", "5000", "--seed", "7")
            ops = _jsonl(summary["artifact_paths"]["ops_jsonl"])
        self.assertLess(summary["stats"]["ops"], 100, "trigger not reached: the loop ran a probe")
        probes = [o["op"] for o in ops if o["op"] in ("boundary_probe_start", "side_probes_start")]
        self.assertEqual(probes, ["boundary_probe_start", "side_probes_start"])
        self.assertEqual((summary["stats"]["boundary_probes"], summary["stats"]["side_probes"]), (1, 1))
        self.assertEqual((summary["result"], proc.returncode), ("pass", 0), proc.stdout[-2000:])

    def test_f139_the_published_repro_command_reproduces_the_failure(self) -> None:
        # cp2b-b-5: the failure bundle's command ran the checker with its own narrower fail set, which passed
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            env = _site_env(root, DROP_ONE_ROW)
            rc, leg, _, _ = _run_driver(root, env, seconds=5)
            self.assertEqual(rc, 2, "trigger not reached: the gate passed")
            with tarfile.open(leg["artifacts"]["failure_bundle"]) as tar:
                repro = json.load(tar.extractfile("issues/ISSUE_0001/evidence.json"))["repro_cmd"]
            cmd = shlex.split(repro)
            script = cmd.index("demo/correctness_checker.py")
            proc, again = _run_checker(root, *cmd[script + 1:], env=env)
        self.assertEqual((again["result"], proc.returncode), ("fail", 2), repro)
        self.assertEqual(cmd[:script], ["python"], repro)  # 1.4.0 named the Windows launcher, py -V:3.13
        for flag in ("--ci-profile=pr", "--fail-statuses=CHECKER_BUG,CONFIRMED_ENGINE_BUG,UNCONFIRMED_TRANSIENT"):
            self.assertIn(flag, repro)


if __name__ == "__main__":
    unittest.main()
