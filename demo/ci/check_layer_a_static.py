#!/usr/bin/env python3
"""Production-source regression checks for per-interpreter isolation.

Scans the CPython binding sources for patterns that would break heap-type
isolation across subinterpreters or free-threaded safety (static type and
Python objects, single-phase init, PyGILState calls, unsynchronized globals,
GIL-only claims in docs, etc.). Only files that git tracks are scanned, so a
local run checks exactly what CI checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
SOURCE_DIRS = ("bindings/cpython/src/", "bindings/cpython/include/")
EXTRA_TEXT_FILES = ("python/timelog/__init__.py",)


@dataclass(frozen=True)
class Rule:
    name: str
    pattern: re.Pattern[str]
    allowed_in: tuple[str, ...] = ()  # files where the pattern is the sanctioned implementation


# Where a declaration is process-global (F-145): static anywhere, or at column 0 (file scope) with or without extern,
# thread-local included, as one OS thread runs several interpreters (cp2b-a-1, cp2b-v-2).
GLOBAL = r"^(?:\s*static\s+|(?:extern\s+)?)(?:(?:volatile|_Thread_local|thread_local|__thread|TL_THREAD_LOCAL)\s+)*"
GLOBAL += r"(?:_Atomic\s*\(\s*)?"  # _Atomic(T *) g, the binding's spelling of an atomic, closes with [\s*)]* below

RULES = (
    Rule(
        "static extension type address",
        re.compile(r"&Py[A-Za-z0-9_]+_Type\b"),
    ),
    Rule(
        "extern static extension type declaration",
        re.compile(r"\bextern\s+PyTypeObject\s+Py[A-Za-z0-9_]+_Type\b"),
    ),
    Rule(
        "production static extension type object",
        re.compile(r"^\s*(?:static\s+)?PyTypeObject\s+Py[A-Za-z0-9_]+_Type\b"),
    ),
    Rule(
        "static type ready path",
        re.compile(r"\bPyType_Ready\s*\(\s*&Py"),
    ),
    Rule(
        "Step 3 module binding scaffold",
        re.compile(r"\btl_py_timelog_bind_module_context\b"),
    ),
    Rule(
        "production sys.modules binding lookup",
        re.compile(r"\bsys\.modules\b|\"sys\.modules\""),
    ),
    Rule(
        "legacy sys.modules lookup primitive",
        re.compile(r"\bPyImport_GetModule(?:Dict)?\b"),
    ),
    Rule(
        "cached owning module field",
        re.compile(r"\bowning_module\b"),
    ),
    Rule(
        "cached exception context",
        re.compile(r"\b(?:exc_ctx|TlPy_ExcContext|tl_py_exc_ctx_t)\b"),
    ),
    Rule(
        "manual weakref list field",
        re.compile(r"\bweakreflist\b"),
    ),
    Rule(
        "old global exception object",
        re.compile(r"\bPyTimelog(?:Busy)?Error\b"),
    ),
    Rule(
        "false subinterpreter support declaration",
        re.compile(r"\bPy_MOD_MULTIPLE_INTERPRETERS_NOT_SUPPORTED\b"),
    ),
    Rule(
        "false no-subinterpreter wording",
        re.compile(r"\bdeclares no subinterpreters\b", re.IGNORECASE),
    ),
    # Generic rules (F-145): each flags a whole class of regression, not a historical name. A GLOBAL Python object
    # pointer, any other non-const pointer (the pointer typedef PyThread_type_lock too) and a non-atomic C scalar;
    # static char* kwlist[] is allowed.
    # ponytail: one line at a time; a declaration split over lines, wrapped in a struct or with an attribute passes, and
    # so does a by-value struct, enum or other typedef (static PyMutex g;, a function pointer typedef).
    Rule(
        "process-global Python object",
        re.compile(GLOBAL + r"(?:const\s+)?Py\w*Object\s*\*[\s*)]*(?:const\s+)?\w+\s*(?:=|;|\[|,)"),
    ),
    Rule(
        "process-global mutable pointer",
        re.compile(GLOBAL + r"(?!const\b|Py\w*Object\b)(?:(?:struct\s+)?\w+\s*\*[\s*)]*|PyThread_type_lock\s+)"
                   r"\w+\s*(?:=|;|,)"),
    ),
    Rule(
        "process-global non-atomic C scalar",
        re.compile(
            GLOBAL + r"(?:(?:unsigned|signed|short|long|char|int|bool|_Bool|float"
            r"|double|size_t|Py_ssize_t|u?int(?:8|16|32|64)_t)\s+)+"
            # allowed: py_iter.c:34-35, the py_iter C test's two failpoints, built only with TL_PY_ITER_TEST_HOOKS
            # into that test's executable, never into the extension
            r"(?!tl_py_iter_fail_after_fetch_)\w+\s*(?:=|;|\[|,)"
        ),
    ),
    Rule(
        "static type object",
        re.compile(r"^\s*(?:static\s+|extern\s+)?PyTypeObject\s+\w+\s*(?:=|;|\[)"),
    ),
    Rule(
        "PyGILState call",
        re.compile(r"\bPyGILState_(?:Ensure|Release|GetThisThreadState)\b"),
    ),
    Rule(
        "single-interpreter module lookup",
        re.compile(r"\bPyState_(?:FindModule|AddModule|RemoveModule)\b"),
    ),
    Rule(
        "single-phase module init",
        re.compile(r"\bPyModule_Create2?\b"),
    ),
    Rule(
        "module declares it needs the GIL",
        re.compile(r"\bPy_MOD_GIL_USED\b"),
    ),
    # F-001: on free-threaded builds a core_lock waiter must detach, which only the TL_PY_LOCK macro does.
    # ponytail: one line at a time; a call split over lines, or the lock reached through an alias, passes.
    Rule(
        "core_lock acquired outside the py_timelog.h lock macros",
        re.compile(r"\bPyThread_acquire_lock(?:_timed)?\s*\([^;]*\bcore_lock\b"),
        allowed_in=("bindings/cpython/include/timelogpy/py_timelog.h",),
    ),
)

TEXT_RULES = (
    Rule(
        "stale GIL-only claim",
        re.compile(
            r"(?:"
            r"\b(?:requires|needs|depends\s+on)\s+"
            r"(?:the\s+)?(?:CPython\s+)?GIL\b"
            r"|\bmust\s+(?:hold|be\s+held)\s+(?:the\s+)?(?:CPython\s+)?GIL\b"
            r"|\b(?:called|run|runs|running)\s+with\s+"
            r"(?:the\s+)?(?:CPython\s+)?GIL\s+held\b"
            r"|\bwith\s+(?:the\s+)?(?:CPython\s+)?GIL\s+held\b"
            r"|\b(?:currently|still)\s+(?:relies|rely|assumes|assume|depends)\s+"
            r"(?:on\s+)?(?:the\s+)?(?:CPython\s+)?GIL\b"
            r"|\bGIL[- ](?:only|based)\b"
            r")",
            re.IGNORECASE,
        ),
    ),
)


def tracked_files() -> list[str]:
    """Paths relative to ROOT of the files git tracks (untracked notes and ignored dirs never count)."""
    out = subprocess.run(
        ["git", "-C", str(ROOT), "ls-files", "-z"],
        capture_output=True, encoding="utf-8", check=True,
    ).stdout
    return [rel for rel in out.split("\0") if rel and (ROOT / rel).is_file()]


def is_source(rel: str) -> bool:
    return rel.startswith(SOURCE_DIRS) and rel.endswith((".c", ".h"))


def iter_source_files() -> list[str]:
    return [rel for rel in tracked_files() if is_source(rel)]


def iter_text_files() -> list[str]:
    # Root Markdown and user-facing docs only. Internal planning/acceptance
    # artifacts under docs/superpowers/ legitimately quote historical
    # "GIL-required" criterion names and migration-blocker descriptions, so
    # they would produce false positives against the stale-claim text rules.
    return [
        rel for rel in tracked_files()
        if is_source(rel)
        or rel in EXTRA_TEXT_FILES
        or (rel.endswith(".md") and ("/" not in rel or rel.startswith("docs/"))
            and not rel.startswith("docs/superpowers/"))
    ]


def strip_c_comments(text: str) -> str:
    """Blank out C comments so rationale comments can mention forbidden tokens.

    Each comment character becomes a space and newlines stay, so reported line
    numbers are the real ones.
    """
    # ponytail: string literals are not lexed; a "/*" inside one would blank code up to the next "*/".
    return re.sub(r"/\*.*?\*/|//[^\n]*", lambda m: re.sub(r"[^\n]", " ", m.group()), text, flags=re.DOTALL)


def scan_c_text(rel: str, text: str) -> list[str]:
    """Violations of RULES and of the heap-type traverse check in one C file."""
    text = strip_c_comments(text)
    violations = [
        f"{rel}:{lineno}: {rule.name}: {line.strip()}"
        for lineno, line in enumerate(text.splitlines(), 1)
        for rule in RULES
        if rule.pattern.search(line) and rel not in rule.allowed_in
    ]
    violations += check_sized_lists(rel, text)
    return violations + check_heap_traverse_invariants(rel, text) + check_op_lock_waits(rel, text)


# F-002 (CP4-A-8): an op_lock holder runs a long engine call detached, so a thread that waits for op_lock attached holds
# up every stop-the-world for the whole call on free-threaded builds (F-001's shape). TL_PY_WAIT_FREE (py_timelog.h)
# waits detached there; the one other acquisition is tl_py_begin_long_op_locked's, which can only meet a waiter's
# instant acquire and release. ponytail: one line at a time, as for core_lock.
OP_LOCK_WAIT = re.compile(r"\bPyThread_acquire_lock(?:_timed)?\s*\([^;]*\bop_lock\b")
OP_LOCK_HEADER = "bindings/cpython/include/timelogpy/py_timelog.h"
OP_LOCK_BEGIN = ("bindings/cpython/src/py_timelog.c", "PyThread_acquire_lock(self->op_lock, 1);")


def check_op_lock_waits(rel: str, text: str) -> list[str]:
    """op_lock acquisitions outside py_timelog.h and the first one of tl_py_begin_long_op_locked's line."""
    if rel == OP_LOCK_HEADER:
        return []
    out, spent = [], False
    for lineno, line in enumerate(text.splitlines(), 1):
        if OP_LOCK_WAIT.search(line):
            if (rel, line.strip()) == OP_LOCK_BEGIN and not spent:
                spent = True
                continue
            out.append(f"{rel}:{lineno}: op_lock acquired outside the op-token helpers: {line.strip()}")
    return out


# F-295: free-threaded CPython's PyList_New(n > 0), 3.13 to 3.15, can crash the process when the list's item array
# cannot be allocated (py_compat.h says how), and a "[" in a Py_BuildValue or call format is PyList_New(n) (do_mklist in
# modsupport.c). A list starts empty and takes appends, or is tl_py_list_new's: on those builds [None] grown in place,
# FT_LIST_BLOCK word for word, and on the others its one sized call, straight after that block (F-435). ponytail: any
# string literal up to the statement's ";" or "{" counts as the call's format, and character literals are not lexed; a
# format in a variable or a macro, or another API that builds a list, passes: lex the call's arguments if that comes up.
FT_LIST_BLOCK = ("#ifdef Py_GIL_DISABLED\n    if (n > 0) {\n        PyObject* list = PyList_New(0);\n"
                 "        if (list == NULL || PyList_Append(list, Py_None) < 0) {\n            Py_XDECREF(list);\n"
                 "            return NULL;\n        }\n        if (n == 1) {\n            return list;\n        }\n"
                 "        PyObject* grown = PySequence_InPlaceRepeat(list, n);\n"
                 "        Py_DECREF(list);\n        return grown;\n    }\n#endif\n    return ")
SIZED_LIST = re.compile(
    rf"(?<!{re.escape(FT_LIST_BLOCK)})\bPyList_New\s*\((?!\s*0\s*\))"
    r'|\b(?:Py_BuildValue|PyObject_Call(?:Function|Method))\s*\((?:[^;{"]|"(?:[^"\\]|\\.)*")*?"(?:[^"\\\[]|\\.)*\[')


def check_sized_lists(rel: str, text: str) -> list[str]:
    """Lists built with their items (F-295): a PyList_New that is not PyList_New(0), or a call format with a "["."""
    lines = text.splitlines()
    return [f"{rel}:{n}: a list built with its items, not empty and appended to (F-295): {lines[n - 1].strip()}"
            for n in (text.count("\n", 0, m.start()) + 1 for m in SIZED_LIST.finditer(text))]


# F-314: CPython 3.12 to 3.15 with a GIL crashes the process when the result tuple of a dict's items iterator cannot be
# allocated (dictiter_new releases an iterator it has not tracked yet), so the package walks a dict's keys.
# ponytail: any ".items(" in the file counts, a comment's or a docstring's too; an items view reached under another
# name, or built by code the package calls, passes: parse the file if that comes up.
PACKAGE_DIR = "python/timelog/"
DICT_ITEMS = re.compile(r"\.items\s*\(")


def check_dict_items(rel: str, text: str) -> list[str]:
    """Calls of .items() in a package file (F-314)."""
    return [f"{rel}:{n}: a dict's items view, not its keys (F-314): {line.strip()}"
            for n, line in enumerate(text.splitlines(), 1) if DICT_ITEMS.search(line)]


def check_heap_traverse_invariants(rel: str, text: str) -> list[str]:
    if "PyType_FromModuleAndSpec" not in text:
        return []

    violations: list[str] = []
    pattern = re.compile(
        r"static\s+int\s+([A-Za-z0-9_]*traverse)\s*\([^)]*\)\s*\{",
        re.MULTILINE,
    )

    for match in pattern.finditer(text):
        start = match.end()
        depth = 1
        pos = start
        while pos < len(text) and depth > 0:
            char = text[pos]
            if char == "{":
                depth += 1
            elif char == "}":
                depth -= 1
            pos += 1

        body = text[start:pos - 1]
        if "Py_VISIT(Py_TYPE(" not in body:
            lineno = text.count("\n", 0, match.start()) + 1
            violations.append(
                f"{rel}:{lineno}: heap-type traverse must visit Py_TYPE: "
                f"{match.group(1)}"
            )

    return violations


def main() -> int:
    sources = iter_source_files()
    if not sources:  # a moved tree must not pass by scanning nothing
        print(f"Layer A static regression check failed: no tracked binding sources under {ROOT}",
              file=sys.stderr)
        return 1

    violations: list[str] = []
    for rel in sources:
        violations.extend(scan_c_text(rel, (ROOT / rel).read_text(encoding="utf-8")))

    for rel in tracked_files():
        if rel.startswith(PACKAGE_DIR) and rel.endswith(".py"):
            violations.extend(check_dict_items(rel, (ROOT / rel).read_text(encoding="utf-8")))

    for rel in iter_text_files():
        for lineno, line in enumerate((ROOT / rel).read_text(encoding="utf-8").splitlines(), 1):
            for rule in TEXT_RULES:
                if rule.pattern.search(line):
                    violations.append(f"{rel}:{lineno}: {rule.name}: {line.strip()}")

    if violations:
        print("Layer A static regression check failed:", file=sys.stderr)
        for violation in violations:
            print(f"  {violation}", file=sys.stderr)
        return 1

    print("Layer A static regression check passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
