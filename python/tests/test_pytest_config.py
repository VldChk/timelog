"""The suite's own pytest configuration (pyproject.toml's [tool.pytest.ini_options]) and child runners."""

from __future__ import annotations

from pathlib import Path
import re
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


def test_f147_a_hung_test_fails_at_its_time_limit(tmp_path, compat_repo_root):
    """F-147: no test had a time limit, so a hang held its CI runner for six hours. pyproject.toml gives every test 120
    s (pytest-timeout, in requirements-test.txt and the test extra). The child reads that bound from the project's
    configuration; --timeout=2 then stands in for it, and a test that sleeps ends the run with the plugin's banner."""
    pytest.importorskip("pytest_timeout", reason="pytest-timeout is not installed: no test has a time limit here")
    (tmp_path / "test_t.py").write_text(
        "import time\n\n\n"
        "def test_hangs(pytestconfig):\n"
        "    assert pytestconfig.getini('timeout') == '120', pytestconfig.getini('timeout')\n"
        "    time.sleep(10**6)\n"
    )
    ini = Path(compat_repo_root) / "pyproject.toml"
    p = subprocess.run(
        [sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-c", str(ini), "--rootdir", str(tmp_path),
         "--confcutdir", str(tmp_path), "--timeout=2", str(tmp_path / "test_t.py")],
        capture_output=True, text=True, timeout=300, check=False,  # pytest starts in 41 s on ft-tsan-full's interpreter
    )
    out = p.stdout + p.stderr
    assert p.returncode != 0 and re.search(r"\+ Timeout \+", out), out[-3000:]


@pytest.mark.skipif(sys.platform == "win32", reason="pthreads, through ctypes")
def test_f147_a_deadlock_in_c_ends_at_the_time_limit(tmp_path, compat_repo_root):
    """cp9b-c-1: the signal method needs the main thread back in bytecode, so a deadlock in C held its job to the job's
    limit, and no test was named. The thread method ends the run and names it. ctypes detaches around its call: a hang
    that holds its thread state attached ends only at the job limit, on any interpreter (docs/CI_TESTS.md)."""
    pytest.importorskip("pytest_timeout", reason="pytest-timeout is not installed: no test has a time limit here")
    (tmp_path / "test_t.py").write_text(
        "import ctypes\nimport threading\n\n\n"
        "def test_hangs(pytestconfig):\n"
        "    assert pytestconfig.getini('timeout_method') == 'thread', pytestconfig.getini('timeout_method')\n"
        "    libc, mutex = ctypes.CDLL(None), ctypes.create_string_buffer(128)\n"
        "    libc.pthread_mutex_init(mutex, None)\n"
        "    owner = threading.Thread(target=libc.pthread_mutex_lock, args=(mutex,))\n"
        "    owner.start()\n"
        "    owner.join()\n"
        "    libc.pthread_mutex_lock(mutex)\n"
    )
    ini = Path(compat_repo_root) / "pyproject.toml"
    p = subprocess.run(
        [sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-c", str(ini), "--rootdir", str(tmp_path),
         "--confcutdir", str(tmp_path), "--timeout=2", str(tmp_path / "test_t.py")],
        capture_output=True, text=True, timeout=110, check=False,  # under this test's own 120 s
    )
    out = p.stdout + p.stderr
    assert p.returncode != 0 and re.search(r"\+ Timeout \+", out) and "test_hangs" in out, out[-3000:]


def test_f066_a_thread_exception_in_a_child_fails_its_test(run_isolated):
    """CP3-C-4: the rule above sees only the threads of the pytest process. A run_isolated child whose thread raised
    exited 0, so its test passed; now the child ends with rc 70."""
    code = "import threading\nt = threading.Thread(target=lambda: 1 / 0)\nt.start()\nt.join()\nprint('{}')\n"
    with pytest.raises(AssertionError, match=r"(?s)rc=70.*ZeroDivisionError"):
        run_isolated(code, timeout=60)
