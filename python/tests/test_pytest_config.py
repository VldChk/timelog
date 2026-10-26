"""The suite's own pytest configuration (pyproject.toml's [tool.pytest.ini_options])."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys


def test_f066_thread_exception_fails_the_run(tmp_path, compat_repo_root):
    """F-066: an exception raised in a thread fails its test. By default pytest only warns
    (PytestUnhandledThreadExceptionWarning) and the run passes, so a failed assert in a reader thread could not fail
    test_compat_stress."""
    (tmp_path / "test_t.py").write_text(
        "import threading\n\n\n"
        "def test_thread_raises():\n"
        "    t = threading.Thread(target=lambda: 1 / 0)\n"
        "    t.start()\n"
        "    t.join()\n"
    )
    ini = Path(compat_repo_root) / "pyproject.toml"
    p = subprocess.run(
        [sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-c", str(ini), "--rootdir", str(tmp_path),
         "--confcutdir", str(tmp_path), str(tmp_path / "test_t.py")],  # F-217: never list tmp_path's parents
        capture_output=True, text=True, timeout=300, check=False,  # pytest starts in 41 s on ft-tsan-full's interpreter
    )
    assert p.returncode == 1 and "1 failed" in p.stdout and "ZeroDivisionError" in p.stdout, p.stdout[-3000:] + p.stderr
