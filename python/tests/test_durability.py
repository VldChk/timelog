"""F-261: the durability slice, 40 programs of demo/ci/durability.py by fixed seeds on the package under test. A hook
build adds injected faults and backpressure interrupts, a free-threaded one multi-writer phases. validate_matrix.py's
durability leg runs the campaign; a failure here prints the program's replay line."""
import os
import subprocess
import sys
from pathlib import Path

import pytest

HARNESS = Path(__file__).resolve().parents[2] / "demo" / "ci" / "durability.py"


@pytest.mark.timeout(3600)
def test_durability_slice(compat_package_root):
    if not HARNESS.is_file():
        pytest.skip("no demo/ci/durability.py beside python/tests: an sdist ships the tests without it")
    from timelog import Timelog

    modes = ["interrupts"] + ["faults"] * hasattr(Timelog, "_test_alloc_faults")
    modes += ["threads"] * (not getattr(sys, "_is_gil_enabled", lambda: True)())
    env = {**os.environ,
           "PYTHONPATH": os.pathsep.join(filter(None, [compat_package_root, os.environ.get("PYTHONPATH")]))}
    # --floors: a mode whose seam never fires fails the slice (dur-a-4). --jobs 4 runs its four 10-program children at
    # once: one at a time, a TSan free-threaded build overran the budget (F-438)
    p = subprocess.run([sys.executable, str(HARNESS), "--first", "1", "--count", "40", "--modes", ",".join(modes),
                        "--floors", "--jobs", "4"], capture_output=True, text=True, env=env, timeout=3500, check=False)
    assert p.returncode == 0, p.stdout[-8000:] + p.stderr[-2000:]
