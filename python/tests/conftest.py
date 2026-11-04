"""Shared helpers for compatibility baseline tests."""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
import sysconfig
from types import ModuleType
from typing import Any

import pytest


def _env_flag(name: str) -> bool:
    value = os.environ.get(name, "")
    return value.strip().lower() in {"1", "true", "yes", "on"}


@dataclass(frozen=True)
class CompatRuntime:
    """Runtime capability probes shared by compatibility tests."""

    python_version: tuple[int, int, int]
    concurrent_interpreters: ModuleType | None
    free_threaded_build: bool
    has_gil_probe: bool
    stress_enabled: bool
    short_stress: bool

    @classmethod
    def detect(cls) -> "CompatRuntime":
        interpreters_mod: ModuleType | None
        try:
            import concurrent.interpreters as interpreters_mod
        except ImportError:
            interpreters_mod = None

        return cls(
            python_version=sys.version_info[:3],
            concurrent_interpreters=interpreters_mod,
            free_threaded_build=sysconfig.get_config_var("Py_GIL_DISABLED") == 1,
            has_gil_probe=hasattr(sys, "_is_gil_enabled"),
            stress_enabled=_env_flag("TIMELOG_STRESS_TESTS"),
            short_stress=_env_flag("TIMELOG_SHORT_STRESS"),
        )

    def require_subinterpreters(self) -> ModuleType:
        if self.python_version < (3, 14, 0):
            pytest.skip("requires Python 3.14+ for concurrent.interpreters")
        if self.concurrent_interpreters is None:
            pytest.skip("concurrent.interpreters is unavailable on this host")
        return self.concurrent_interpreters

    def require_free_threaded_build(self) -> None:
        if not self.free_threaded_build:
            pytest.skip("requires a free-threaded CPython build")
        if not self.has_gil_probe:
            pytest.skip("sys._is_gil_enabled() is unavailable on this host")

    def require_stress_enabled(self) -> bool:
        if not self.stress_enabled:
            pytest.skip("compatibility stress tests disabled (set TIMELOG_STRESS_TESTS=1)")
        return self.short_stress


_COMPAT_RUNTIME = CompatRuntime.detect()


@pytest.fixture(scope="session")
def compat_runtime() -> CompatRuntime:
    return _COMPAT_RUNTIME


@pytest.fixture(scope="session")
def compat_package_root() -> str:
    """The directory of the timelog package this run imported: child processes and subinterpreters put it first on
    sys.path, so they test the build the parent tests, never a module a dev build staged in the source tree (F-225)."""
    import timelog

    return str(Path(timelog.__file__).resolve().parents[1])


# F-066 (CP3-C-4): a child's thread that raises ends the child with rc 70, so its test fails; pytest's own rule
# (pyproject.toml) sees only the threads of the pytest process. A child that expects a thread to raise catches it there.
THREADS_FAIL = ("import os, sys, threading\n"
                "threading.excepthook = lambda a: (sys.__excepthook__(a.exc_type, a.exc_value, a.exc_traceback), "
                "sys.stderr.flush(), os._exit(70))\n")


@pytest.fixture(scope="session")
def run_isolated(compat_package_root):
    """run_isolated(code, *args, timeout=120): run `code` in a child interpreter on the package under test and return
    the JSON of its last stdout line. A hang, a crash or a thread that raised (THREADS_FAIL) fails the calling test
    instead of killing pytest.

    The child runs without PYTHON_GIL and with RuntimeWarning as an error (F-070): on a free-threaded build an
    extension that does not declare Py_mod_gil = Py_MOD_GIL_NOT_USED then fails its import, where PYTHON_GIL=0 would
    keep the GIL off whatever the module declares.

    On a sanitizer-built interpreter (ft-tsan-full's) a child gets 5x its timeout: pure Python runs several times
    slower there, and test_f092's child took 156-160 s against 120 s under the campaign's load (F-210). A hang
    still fails, only later."""
    slow = 5 if "sanitizer" in (sysconfig.get_config_var("CONFIG_ARGS") or "") else 1

    def run(code: str, *args: object, timeout: float = 120) -> Any:
        timeout *= slow
        env = {k: v for k, v in os.environ.items() if k != "PYTHON_GIL"}
        env["PYTHONPATH"] = os.pathsep.join(filter(None, [compat_package_root, env.get("PYTHONPATH")]))
        cmd = [sys.executable, "-W", "error::RuntimeWarning", "-c", THREADS_FAIL + code, *map(str, args)]
        try:
            p = subprocess.run(cmd, capture_output=True, env=env, text=True, timeout=timeout, check=False)
        except subprocess.TimeoutExpired as e:
            err = e.stderr.decode(errors="replace") if isinstance(e.stderr, bytes) else e.stderr or ""
            pytest.fail(f"the child hung: still running after {timeout} s; its stderr:\n{err[-4000:]}")
        assert p.returncode == 0, f"the child failed (rc={p.returncode}); its stderr:\n{p.stderr[-4000:]}"
        return json.loads(p.stdout.strip().splitlines()[-1])

    return run


@pytest.fixture(scope="session")
def compat_repo_root() -> str:
    return str(Path(__file__).resolve().parents[2])

