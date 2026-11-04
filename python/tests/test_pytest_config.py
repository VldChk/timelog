"""The suite's own pytest configuration (pyproject.toml's [tool.pytest.ini_options]) and child runners."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys

import pytest


def test_f066_thread_and_unraisable_exceptions_fail_the_run(tmp_path, compat_repo_root):
    """F-066: an exception raised in a thread, or one Python ignores in a __del__ (CP3-C-4), fails its test. By
    default pytest only warns (PytestUnhandledThreadExceptionWarning, PytestUnraisableExceptionWarning) and the run
    passes, so a failed assert in a reader thread could not fail test_compat_stress."""
    (tmp_path / "test_t.py").write_text(
        "import gc\nimport threading\n\n\n"
        "def test_thread_raises():\n"
        "    t = threading.Thread(target=lambda: 1 / 0)\n"
        "    t.start()\n"
        "    t.join()\n\n\n"
        "class Raises:\n"
        "    def __del__(self):\n"
        "        1 / 0\n\n\n"
        "def test_del_raises():\n"
        "    Raises()\n"
        "    gc.collect()\n"
    )
    ini = Path(compat_repo_root) / "pyproject.toml"
    p = subprocess.run(
        [sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-c", str(ini), "--rootdir", str(tmp_path),
         "--confcutdir", str(tmp_path), str(tmp_path / "test_t.py")],  # F-217: never list tmp_path's parents
        capture_output=True, text=True, timeout=300, check=False,  # pytest starts in 41 s on ft-tsan-full's interpreter
    )
    assert p.returncode == 1 and "2 failed" in p.stdout and "ZeroDivisionError" in p.stdout, p.stdout[-3000:] + p.stderr


def test_f066_a_thread_exception_in_a_child_fails_its_test(run_isolated):
    """CP3-C-4: the rule above sees only the threads of the pytest process. A run_isolated child whose thread raised
    exited 0, so its test passed; now the child ends with rc 70."""
    code = "import threading\nt = threading.Thread(target=lambda: 1 / 0)\nt.start()\nt.join()\nprint('{}')\n"
    with pytest.raises(AssertionError, match=r"(?s)rc=70.*ZeroDivisionError"):
        run_isolated(code, timeout=60)
