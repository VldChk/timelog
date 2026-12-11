"""F-289, DUR-Q-10: no write imports. Cut off near the stack's end, an import can leave CPython's import lock held, and
the process then hangs at its exit; an import of a module the process already loaded passes every run of the
durability harness, warm there and cold in a user's process. So the package imports when it loads, and after that only
to_numpy()'s numpy, which the docs name: a rule over the sources, whatever a run draws."""
import ast
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
LATE_OK = {("__init__.py", "numpy")}   # to_numpy()'s first call (docs, "Memory exhaustion, CPython")
C_OK = {("module.c", 'PyImport_ImportModule("copy")'),            # the module's exec
        ("module.c", 'PyImport_ImportModule("importlib.util")')}   # a hook build's helper


def test_f289_the_package_imports_only_as_it_loads():
    py = sorted((ROOT / "python" / "timelog").glob("*.py"))
    c = sorted((ROOT / "bindings" / "cpython" / "src").glob("*.c")) + sorted(
        (ROOT / "bindings" / "cpython" / "include").rglob("*.h"))
    if not py or not c:
        pytest.skip("needs the source tree")
    late = []
    for p in py:
        tree = ast.parse(p.read_text(encoding="utf-8"))
        late += [(p.name, "importlib") for n in ast.walk(tree)   # import_module under any name
                 if isinstance(n, ast.Import) and any(a.name.split(".")[0] == "importlib" for a in n.names)
                 or isinstance(n, ast.ImportFrom) and (n.module or "").split(".")[0] == "importlib"]
        for f in ast.walk(tree):
            if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                for n in ast.walk(f):
                    if isinstance(n, (ast.Import, ast.ImportFrom)):
                        names = [n.module or ""] if isinstance(n, ast.ImportFrom) else [a.name for a in n.names]
                        late += [(p.name, m) for m in names if (p.name, m) not in LATE_OK]
                    elif isinstance(n, ast.Call) and ast.unparse(n.func).split(".")[-1] in ("import_module",
                                                                                          "__import__"):
                        late.append((p.name, ast.unparse(n)))
    for p in c:   # CPython's private _PyImport_ calls too, and builtins.__import__ looked up by name
        late += [(p.name, m) for m in re.findall(r'(?<![A-Za-z0-9])_?PyImport_\w+\([^)]*\)|"__import__"',
                                                 p.read_text(encoding="utf-8")) if (p.name, m) not in C_OK]
    assert not late, f"imports a write can run, past the package's load: {late}"
