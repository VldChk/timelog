#!/usr/bin/env python3
"""Basic docs quality checks. Every run starts with the self-check of the parsers below (--self-check runs only that).

Checks:
1) Markdown links in the root guides and under docs/ resolve.
2) Core API symbols referenced by docs baseline exist in timelog.h.
3) Python facade symbols referenced by docs baseline exist in python/timelog/__init__.py.
4) Every lock the binding declares is named where its locks are described (F-100).
5) The comparison on the performance page names what demo/compare_baselines.py measures, and the README links it (F-151).
6) No sentence in those files states a current version other than pyproject.toml's (F-054).
7) A `backtick path` in those files exists (F-142: docs/archive/).
8) docs/testing-and-ci.md names every workflow (F-142: it left out sanitizers.yml and coverage.yml).
Release notes and design specs are history: 6 and 7 do not read them.
"""

from __future__ import annotations

import argparse
import ast
import fnmatch
import re
import tomllib
from pathlib import Path

LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
ROOT_GUIDES = ("README.md", "CLAUDE.md", "ONE_PAGER.md", "SECURITY.md")
HISTORY = ("docs/release-notes.md", "docs/superpowers/")
# F-054's sentences: "Current package version: **1.3.0**", "## Current Release Snapshot (v1.3.0)". A version given as
# provenance ("measured on 1.4.0", "since 1.5") says nothing about the current one and does not match.
CURRENT_VERSION_RE = re.compile(r"\b(?:current|latest)\s+(?:\w+\s+)?(?:version|release)\b\W*(?:\w+\W+)?v?(\d+\.\d+\.\d+)", re.I)
# A code span that is one path under a tracked top directory, with a glob, a :line or a #anchor at most. lab/ is private.
PATH_SPAN_RE = re.compile(r"`((?:\.github|benchmarks|bindings|core|demo|docs|python)/[\w./*-]*)(?:[:#][^`\s]*)?`")
NOT_IN_TREE = (".so", ".csv", ".json", ".out")  # what a build or a demo writes; docs name them, git does not hold them

REQUIRED_C_SYMBOLS = [
    "tl_open",
    "tl_close",
    "tl_append",
    "tl_append_batch",
    "tl_delete_range",
    "tl_delete_before",
    "tl_flush",
    "tl_compact",
    "tl_snapshot_acquire",
    "tl_iter_range",
    "tl_iter_point",
    "tl_maint_start",
    "tl_maint_stop",
    "tl_maint_step",
    "tl_stats",
]

REQUIRED_PY_CLASS = "Timelog"
REQUIRED_PY_METHODS = [
    "extend",
    "__setitem__",
    "__len__",
    "__iter__",
    "__getitem__",
    "at",
    "delete",
    "__delitem__",
    "cutoff",
    "views",
    "reopen",
    "configure",
    "for_streaming",
    "for_bulk_ingest",
    "for_low_latency",
    "to_dict",
    "to_numpy",
]

# Methods exposed through the C extension base class rather than as Python
# ``def`` statements. The docs intentionally present the public facade and
# inherited binding as one API, so guard the complete public method-table surface
# instead of only the newly folded append path.
REQUIRED_BINDING_METHODS = [
    "append",
    "bulk_append",
    "extend",
    "delete_range",
    "delete_before",
    "flush",
    "compact",
    "maint_step",
    "stats",
    "start_maintenance",
    "stop_maintenance",
    "close",
    "range",
    "since",
    "until",
    "all",
    "equal",
    "point",
    "min_ts",
    "max_ts",
    "next_ts",
    "prev_ts",
    "validate",
    "page_spans",
    "__enter__",
    "__exit__",
]

REQUIRED_BINDING_PATTERNS = {
    "append": re.compile(
        r'\{\s*"append"\s*,\s*\(PyCFunction\).*?PyTimelog_append\s*,\s*'
        r'METH_FASTCALL\s*\|\s*METH_KEYWORDS',
        re.DOTALL,
    ),
    "bulk_append": re.compile(
        r'\{\s*"bulk_append"\s*,\s*\(PyCFunction\).*?PyTimelog_bulk_append\s*,\s*'
        r'METH_VARARGS\s*\|\s*METH_KEYWORDS',
        re.DOTALL,
    ),
}

METHOD_TABLE_RE = re.compile(
    r"static\s+PyMethodDef\s+PyTimelog_methods\[\]\s*=\s*\{(?P<body>.*?)\n\s*\};",
    re.DOTALL,
)


def _strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", text)


def _strip_inactive_preprocessor_blocks(text: str) -> str:
    lines = text.splitlines()
    out: list[str] = []
    disabled_depth = 0
    for line in lines:
        stripped = line.strip()
        if re.match(r"#\s*if\s+0\b", stripped):
            disabled_depth += 1
            continue
        if disabled_depth:
            if re.match(r"#\s*if(?:def|ndef)?\b", stripped):
                disabled_depth += 1
            elif re.match(r"#\s*endif\b", stripped):
                disabled_depth -= 1
            continue
        out.append(line)
    return "\n".join(out)


def _active_c_text(text: str) -> str:
    return _strip_c_comments(_strip_inactive_preprocessor_blocks(text))


def _declares_tl_api(text: str, sym: str) -> bool:
    return re.search(rf"\bTL_API\b[^;{{}}]*\b{re.escape(sym)}\s*\(", text) is not None


def _doc_files(repo_root: Path) -> list[Path]:
    return [*(repo_root / name for name in ROOT_GUIDES), *sorted((repo_root / "docs").rglob("*.md"))]


def _current_docs(repo_root: Path) -> list[tuple[str, str]]:
    """(path, text) of the files that speak for the tree as it is today."""
    return [(rel, md.read_text(encoding="utf-8", errors="replace")) for md in _doc_files(repo_root)
            if not (rel := md.relative_to(repo_root).as_posix()).startswith(HISTORY)]


def _check_links(repo_root: Path) -> list[str]:
    errors: list[str] = []

    for md in _doc_files(repo_root):
        text = md.read_text(encoding="utf-8", errors="replace")
        for match in LINK_RE.finditer(text):
            target = match.group(1).strip()
            if not target or target.startswith("#"):
                continue
            if target.startswith("http://") or target.startswith("https://"):
                continue
            target = target.split("#", 1)[0].strip()
            if not target:
                continue
            resolved = (md.parent / target).resolve()
            if resolved.is_dir():
                continue
            if not resolved.is_file():
                errors.append(f"Broken link: {md.relative_to(repo_root).as_posix()} -> {target}")

    return errors


def _check_stated_versions(repo_root: Path) -> list[str]:
    version = tomllib.loads((repo_root / "pyproject.toml").read_text(encoding="utf-8"))["project"]["version"]
    return [f"{rel} states current version {stated}; pyproject.toml says {version}"
            for rel, text in _current_docs(repo_root) for stated in CURRENT_VERSION_RE.findall(text) if stated != version]


def _check_backtick_paths(repo_root: Path) -> list[str]:
    return [f"{rel} names a path that does not exist: {path}"
            for rel, text in _current_docs(repo_root) for path in PATH_SPAN_RE.findall(text)
            if not path.endswith(NOT_IN_TREE) and not any(repo_root.glob(path))]


def _check_workflows_named(repo_root: Path) -> list[str]:
    page = (repo_root / "docs/testing-and-ci.md").read_text(encoding="utf-8", errors="replace")
    named = re.findall(r"`\.github/workflows/([^`]+)`", page)
    return [f"docs/testing-and-ci.md does not name workflow {wf.name}"
            for wf in sorted((repo_root / ".github/workflows").glob("*.yml"))
            if not any(fnmatch.fnmatch(wf.name, name) for name in named)]


def _check_c_symbols(repo_root: Path) -> list[str]:
    errors: list[str] = []
    text = _active_c_text((repo_root / "core/include/timelog/timelog.h").read_text(encoding="utf-8", errors="replace"))
    for sym in REQUIRED_C_SYMBOLS:
        if not _declares_tl_api(text, sym):
            errors.append(f"Missing active TL_API declaration in header: {sym}")
    return errors


def _check_python_symbols(repo_root: Path) -> list[str]:
    return _python_method_errors((repo_root / "python/timelog/__init__.py").read_text(encoding="utf-8", errors="replace"))


def _python_method_errors(text: str) -> list[str]:
    errors: list[str] = []
    try:
        tree = ast.parse(text)
    except SyntaxError as exc:
        return [f"Failed parsing the Python API: {exc}"]

    timelog_class = next(
        (
            node for node in tree.body
            if isinstance(node, ast.ClassDef) and node.name == REQUIRED_PY_CLASS
        ),
        None,
    )
    if timelog_class is None:
        return [f"Missing Python API class: {REQUIRED_PY_CLASS}"]

    # A method may be declared in a class-level `if TYPE_CHECKING:` with its runtime binding in the else branch
    # (Timelog.__setitem__ is the C append, F-107).
    methods = {
        node.name
        for stmt in timelog_class.body
        for node in (stmt.body + stmt.orelse if isinstance(stmt, ast.If) else [stmt])
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    for method in REQUIRED_PY_METHODS:
        if method not in methods:
            errors.append(
                f"Missing Python API method: {REQUIRED_PY_CLASS}.{method}"
            )
    return errors


def _check_binding_methods(repo_root: Path) -> list[str]:
    errors: list[str] = []
    text = _active_c_text((repo_root / "bindings/cpython/src/py_timelog.c").read_text(encoding="utf-8", errors="replace"))
    match = METHOD_TABLE_RE.search(text)
    if match is None:
        return ["Missing PyTimelog_methods method table"]
    body = match.group("body")
    method_names = set(re.findall(r'\{\s*"([^"]+)"\s*,', body))
    for name in REQUIRED_BINDING_METHODS:
        if name not in method_names:
            errors.append(f"Missing or misconfigured binding method-table entry: {name}")
    for name, pattern in REQUIRED_BINDING_PATTERNS.items():
        if pattern.search(body) is None:
            errors.append(f"Binding method-table entry has wrong flags/callee: {name}")
    return errors


# A field or variable that is a lock or points to one, one or several names; an alias with an initializer is not a lock.
LOCK_DECL_RE = re.compile(r"^\s*(?:PyThread_type_lock|tl_py_mutex_t|PyMutex|pthread_mutex_t)\s*\**\s*"
                          r"(\w+(?:\s*,\s*\**\s*\w+)*)\s*;", re.MULTILINE)
# Where the binding's locks are described: (file, start marker, end marker).
LOCK_DOCS = [
    ("docs/timelog_lld_gil_free_subinterpreters.md", "\n## 5.4 ", "\n## 5.5 "),
    ("bindings/cpython/include/timelogpy/py_timelog.h", "internal synchronization layers", "\n *\n"),
    ("CLAUDE.md", "**Internal locks**", "**Hard invariant**"),
]


def _check_binding_locks(repo_root: Path) -> list[str]:
    """F-100: v1.4.0's LLD lock inventory and order left out pin_lock; a lock added later must not drift the same way."""
    sources = [*(repo_root / "bindings/cpython/include/timelogpy").glob("*.h"),
               *(repo_root / "bindings/cpython/src").glob("*.c")]
    locks = sorted({name.strip(" *") for f in sources
                    for names in LOCK_DECL_RE.findall(_strip_c_comments(f.read_text(encoding="utf-8")))
                    for name in names.split(",")})
    if not locks:
        return ["No binding lock declarations found in bindings/cpython/include/timelogpy and src"]
    errors: list[str] = []
    for rel, start, end in LOCK_DOCS:
        text = (repo_root / rel).read_text(encoding="utf-8", errors="replace")
        if start not in text:
            errors.append(f"Lock description not found: {rel} has no {start.strip()!r}")
            continue
        section = text.split(start, 1)[1]
        if end not in section:
            errors.append(f"Lock description has no end: {rel} has no {end.strip() or end!r} after {start.strip()!r}")
            continue
        section = section.split(end, 1)[0]
        errors += [f"Binding lock {name} is not named in {rel} ({start.strip()!r})"
                   for name in locks if not re.search(rf"\b{name}\b", section)]
    return errors


COMPARISON_PAGE = "docs/performance.md"
COMPARISON_HEADING = "## Compared with plain Python structures"
COMPARISON_LINK = "docs/performance.md#compared-with-plain-python-structures"
COMPARISON_HARNESS = "demo/compare_baselines.py"


def _check_comparison(repo_root: Path) -> list[str]:
    """F-151: one table row per workload the harness measures and one bullet per structure, no more and no fewer."""
    harness = repo_root / COMPARISON_HARNESS
    if not harness.is_file():
        return [f"Missing required file: {COMPARISON_HARNESS}"]
    tree = ast.parse(harness.read_text(encoding="utf-8"))
    workloads = next((ast.literal_eval(node.value) for node in tree.body if isinstance(node, ast.Assign)
                      and getattr(node.targets[0], "id", "") == "WORKLOADS"), None)
    if not workloads:
        return [f"No WORKLOADS table in {COMPARISON_HARNESS}"]
    page = (repo_root / COMPARISON_PAGE).read_text(encoding="utf-8", errors="replace")
    if COMPARISON_HEADING not in page:
        return [f"{COMPARISON_PAGE} has no section {COMPARISON_HEADING!r}"]
    section = page.split(COMPARISON_HEADING, 1)[1].split("\n## ", 1)[0]
    errors: list[str] = []
    for kind, pattern, want in (("workload", r"^\| `([\w-]+)` \|", set(workloads)),
                                ("structure", r"^- `([\w-]+)`: ", {s for _, ss in workloads.values() for s in ss})):
        got = set(re.findall(pattern, section, re.M))
        errors += [f"{COMPARISON_PAGE}: the section lacks {kind} {name}, which {COMPARISON_HARNESS} measures"
                   for name in sorted(want - got)]
        errors += [f"{COMPARISON_PAGE}: the section names {kind} {name}, which {COMPARISON_HARNESS} does not measure"
                   for name in sorted(got - want)]
    if COMPARISON_LINK not in (repo_root / "README.md").read_text(encoding="utf-8", errors="replace"):
        errors.append(f"README.md does not link {COMPARISON_LINK}")
    return errors


def _run_self_check() -> int:
    good = '''
    static PyMethodDef PyTimelog_methods[] = {
        {"append", (PyCFunction)(void(*)(void))PyTimelog_append,
         METH_FASTCALL | METH_KEYWORDS, "doc"},
        {NULL, NULL, 0, NULL}
    };
    '''
    bad_comment = '''
    static PyMethodDef PyTimelog_methods[] = {
        /* {"append", (PyCFunction)(void(*)(void))PyTimelog_append,
           METH_FASTCALL | METH_KEYWORDS, "doc"}, */
        {NULL, NULL, 0, NULL}
    };
    '''
    bad_if0 = '''
    static PyMethodDef PyTimelog_methods[] = {
    #if 0
        {"append", (PyCFunction)(void(*)(void))PyTimelog_append,
         METH_FASTCALL | METH_KEYWORDS, "doc"},
    #endif
        {NULL, NULL, 0, NULL}
    };
    '''

    def has_append(src: str) -> bool:
        match = METHOD_TABLE_RE.search(_active_c_text(src))
        if match is None:
            return False
        body = match.group("body")
        return REQUIRED_BINDING_PATTERNS["append"].search(body) is not None

    if not has_append(good):
        print("Self-check failed: active append entry was not detected")
        return 1
    if has_append(bad_comment):
        print("Self-check failed: commented append entry was detected")
        return 1
    if has_append(bad_if0):
        print("Self-check failed: #if 0 append entry was detected")
        return 1

    good_c_api = "TL_API tl_status_t tl_open(const tl_config_t* cfg, tl_timelog_t** out);"
    bad_c_api_comment = "/* TL_API tl_status_t tl_open(const tl_config_t* cfg, tl_timelog_t** out); */"
    bad_c_api_if0 = "#if 0\nTL_API tl_status_t tl_open(const tl_config_t* cfg, tl_timelog_t** out);\n#endif"
    if not _declares_tl_api(_active_c_text(good_c_api), "tl_open"):
        print("Self-check failed: active TL_API declaration was not detected")
        return 1
    if _declares_tl_api(_active_c_text(bad_c_api_comment), "tl_open"):
        print("Self-check failed: commented TL_API declaration was detected")
        return 1
    if _declares_tl_api(_active_c_text(bad_c_api_if0), "tl_open"):
        print("Self-check failed: #if 0 TL_API declaration was detected")
        return 1

    good_py = f"class {REQUIRED_PY_CLASS}:\n" + "".join(f"    def {name}(self): pass\n" for name in REQUIRED_PY_METHODS)
    bad_py_comment = good_py.replace("    def ", "    # def ", 1)
    if _python_method_errors(good_py):
        print("Self-check failed: active Python methods were not detected")
        return 1
    if not _python_method_errors(bad_py_comment):
        print("Self-check failed: commented Python method was detected")
        return 1

    for pattern, sample in ((CURRENT_VERSION_RE, "Current package version: **1.3.0**"),
                            (CURRENT_VERSION_RE, "## Current Release (1.3.0)"),
                            (CURRENT_VERSION_RE, "## Current Release Snapshot (v1.3.0)"),
                            (PATH_SPAN_RE, "`docs/archive/`")):
        if not pattern.search(sample):
            print(f"Self-check failed: {sample!r} was not detected")
            return 1
    print("Docs consistency self-check passed.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Run docs consistency checks.")
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root path.",
    )
    parser.add_argument(
        "--self-check",
        action="store_true",
        help="Run only the internal parser self-check fixtures.",
    )
    args = parser.parse_args()
    if _run_self_check():
        return 1
    if args.self_check:
        return 0

    repo_root = args.repo_root.resolve()

    issues: list[str] = []
    for check in (_check_links, _check_c_symbols, _check_python_symbols, _check_binding_methods, _check_binding_locks,
                  _check_comparison, _check_stated_versions, _check_backtick_paths, _check_workflows_named):
        try:
            issues.extend(check(repo_root))
        except FileNotFoundError as exc:
            issues.append(f"Missing required file: {exc.filename}")

    if issues:
        print("Docs consistency check failed:")
        for issue in issues:
            print(f"- {issue}")
        return 1

    print("Docs consistency check passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
