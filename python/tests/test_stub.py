"""The type stub timelog/_timelog.pyi against the runtime and the facade (F-012, F-119).

stubtest checks the stub against the imported extension; mypy and pyright check the clients in python/tests/typing
against the imported package. The tools are installed in the typing interpreter only (TL_PY_313 here: leg py-313 and
the ratchet's py suite; the typing job in CI); other interpreters skip those tests.
"""

from __future__ import annotations

import os
from pathlib import Path
import runpy
import subprocess
import sys

import pytest

import timelog

CLIENTS = Path(__file__).parent / "typing"
PKG = Path(timelog.__file__).resolve().parents[1]  # holds the imported package


def check(cwd: Path, tool: str, *args: object) -> None:
    """Run the tool on the imported package from cwd (its caches go there); it must exit 0: no error, every ignore
    used."""
    pytest.importorskip(tool.partition(".")[0], reason=f"no {tool} here; the typing interpreter runs it (TL_PY_313)")
    if tool == "pyright":  # else it analyses for whichever python is first on PATH
        args = ("--pythonpath", sys.executable, *args)
    p = subprocess.run([sys.executable, "-m", tool, *map(str, args)], cwd=cwd, capture_output=True, text=True,
                       env={**os.environ, "PYTHONPATH": str(PKG)}, timeout=600, check=False)
    assert p.returncode == 0, p.stdout + p.stderr


def test_f012_stub_matches_the_runtime(tmp_path):
    """F-012: every name in the stub exists at runtime with the signature the stub gives (where the C method has a
    text signature). 1.4.0's stub had PageSpanObjectsView.closed and a raw views(), which do not exist, and no '/'
    on positional-only parameters: 19 errors."""
    check(tmp_path, "mypy.stubtest", "timelog._timelog", "--ignore-disjoint-bases",
          "--allowlist", CLIENTS / "stubtest-allowlist.txt")


@pytest.mark.parametrize("tool", ["mypy", "pyright"])
def test_f012_stub_rejects_what_the_runtime_rejects(tool, tmp_path):
    """F-012: client_bad.py's calls fail at runtime, and its ignores must all be used: on 1.4.0 the stub accepted
    range(t1=1, t2=2) and objects().closed, so mypy and pyright reported the ignores as unused."""
    check(tmp_path, tool, CLIENTS / "client_bad.py")


@pytest.mark.parametrize("tool", ["mypy", "pyright"])
def test_f119_with_keeps_the_facade_type(tool, tmp_path):
    """F-119: `with Timelog() as log` types log as the facade (a subclass as itself), not the C base class, and a
    return inside the block needs no other return. On 1.4.0 mypy reported 17 errors and pyright 16 on such code."""
    check(tmp_path, tool, CLIENTS / "client_ok.py")


@pytest.mark.parametrize("tool", ["mypy", "pyright"])
def test_f363_the_stub_takes_every_append_form_the_runtime_takes(tool, tmp_path):
    """F-363: client_ok.py's append_forms() calls append() in the forms the C code takes, the keywords obj_or_ts and
    obj_or_none and ts=None with two arguments included. The stub before this fix made both parameters positional-only
    and gave the two-argument form no ts, so mypy and pyright rejected 6 of its 8 calls, though each runs."""
    check(tmp_path, tool, CLIENTS / "client_ok.py")


def test_client_ok_runs():
    """client_ok.py is valid code: it runs to the end. (No finding ID: it passes on 1.4.0 too.) It imports numpy,
    which this suite treats as optional (F-226: ft-tsan-full's interpreter has none)."""
    pytest.importorskip("numpy")
    runpy.run_path(str(CLIENTS / "client_ok.py"), run_name="__main__")
