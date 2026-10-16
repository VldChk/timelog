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


def _source_package_root_if_staged() -> str:
    """Return the source package root only when its extension is staged.

    Wheel tests run the repository's pytest files against an installed wheel.
    In that mode, adding ``{project}/python`` to sys.path shadows the installed
    wheel with source files that do not contain the built extension module.
    """
    if _env_flag("CIBUILDWHEEL"):
        return ""

    ext_suffix = sysconfig.get_config_var("EXT_SUFFIX")
    if ext_suffix is None:
        return ""

    package_root = Path(__file__).resolve().parents[1]
    if (package_root / "timelog" / f"_timelog{ext_suffix}").is_file():
        return str(package_root)
    return ""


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
    return _source_package_root_if_staged()


@pytest.fixture(scope="session")
def run_isolated(compat_package_root):
    """run_isolated(code, *args, timeout=120): run `code` in a child interpreter on the package under test and return
    the JSON of its last stdout line. A hang or a crash fails the calling test instead of killing pytest.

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
        if compat_package_root:
            env["PYTHONPATH"] = os.pathsep.join(filter(None, [compat_package_root, env.get("PYTHONPATH")]))
        try:
            p = subprocess.run([sys.executable, "-W", "error::RuntimeWarning", "-c", code, *map(str, args)],
                               capture_output=True, env=env, text=True, timeout=timeout, check=False)
        except subprocess.TimeoutExpired as e:
            err = e.stderr.decode(errors="replace") if isinstance(e.stderr, bytes) else e.stderr or ""
            pytest.fail(f"the child hung: still running after {timeout} s; its stderr:\n{err[-4000:]}")
        assert p.returncode == 0, f"the child failed (rc={p.returncode}); its stderr:\n{p.stderr[-4000:]}"
        return json.loads(p.stdout.strip().splitlines()[-1])

    return run


@pytest.fixture(scope="session")
def compat_repo_root() -> str:
    return str(Path(__file__).resolve().parents[2])


@pytest.fixture(scope="session")
def compat_env() -> dict[str, Any]:
    runtime = _COMPAT_RUNTIME
    return {
        "package_root": _source_package_root_if_staged(),
        "repo_root": str(Path(__file__).resolve().parents[2]),
        "python_version": runtime.python_version,
        "free_threaded_build": runtime.free_threaded_build,
        "has_gil_probe": runtime.has_gil_probe,
        "stress_enabled": runtime.stress_enabled,
        "short_stress": runtime.short_stress,
        "has_subinterpreters": runtime.concurrent_interpreters is not None,
    }
