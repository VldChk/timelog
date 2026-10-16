#!/usr/bin/env python3
"""C consumer smoke (F-156), run by tests-pr and by the mutants.py suite "consumer".

    python3 core/tests/consumer/smoke.py BUILD_DIR WORK_DIR [CHECK,...]    (BUILD_DIR: a built Release tree)

The checks, cheapest first; the first failure ends the run. Each uses fresh directories under WORK_DIR (a kept CMake
cache would hide a changed default).
  fortify  a Release compile gets _FORTIFY_SOURCE 2 or more, never below the compiler's default (Ubuntu's GCC: 3) or
           a packager's level (F-202)
  skbuild  a wheel build (scikit-build sets SKBUILD) compiles no fat LTO objects: it ships no archive (F-204)
  sanitized_install  a top-level Debug build (ASan+UBSan by default) refuses cmake --install --component core
           (cp2b-a-10: its archive left a plain consumer with thousands of undefined sanitizer references)
  parent_variable  a parent's normal variable TIMELOG_SANITIZER reaches timelog on the first configure (CMP0126,
           cp2b-a-3; CMakeLists.txt here checks what timelog's directory sees)
  shared   TIMELOG_BUILD_SHARED=ON stops at configure while the core tests are on, and the shared library's soname
           is libtimelog.so.<major>.<minor> of pyproject.toml's version (cp2b-b-10; read from the link command)
  mingw    a top-level MinGW Debug configure (clang for x86_64-w64-windows-gnu, which sets CMake's MINGW) defaults
           to no sanitizer: MinGW's GCC ships no sanitizer runtime (F-160; a proxy, no MinGW build here)
  install  the core component installs libtimelog.a, and it links without GCC's LTO plugin (clang -fno-lto)
  embed    a Debug parent embeds timelog with add_subdirectory(): no sanitizer reaches its link; a parent with no
           build type keeps none (CMakeLists.txt here checks both at configure)
  clang_embed  a Clang Release parent links the embedded libtimelog.a (fat LTO objects), and so does gcc (F-204)
A step that needs clang prints SKIP with the reason when clang is missing.
"""
import json
import re
import shlex
import shutil
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[2]
build, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
clang = shutil.which("clang")
OFF = ["-DTIMELOG_BUILD_PYTHON=OFF", "-DTIMELOG_BUILD_CORE_TESTS=OFF", "-DTIMELOG_BUILD_DEMOS=OFF"]


def sh(*cmd, fail=False, cwd=None) -> str:
    """Run cmd and return its output; end the smoke if it fails (with fail=True: if it succeeds)."""
    print("+", *cmd, flush=True)
    p = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, cwd=cwd)
    if (p.returncode != 0) != fail:
        print(p.stdout + p.stderr, end="")
        sys.exit(f"C consumer smoke failed (exit {p.returncode}{', expected a failure' if fail else ''}): "
                 f"{' '.join(map(str, cmd))}")
    return p.stdout + p.stderr


def need(ok: bool, what: str) -> None:
    if not ok:
        sys.exit(f"C consumer smoke failed: {what}")


def fresh(name: str) -> Path:
    shutil.rmtree(work / name, ignore_errors=True)
    return work / name


def compile_line(name: str, *flags: str) -> dict:
    """The compile command of tl_timelog.c in a fresh Release configure of this repository."""
    d = fresh(name)
    sh("cmake", "-S", root, "-B", d, "-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON", *OFF, *flags)
    return next(e for e in json.loads((d / "compile_commands.json").read_text()) if e["file"].endswith("tl_timelog.c"))


def fortify_level(args: list, cwd: str) -> int:
    m = re.search(r"^#define _FORTIFY_SOURCE (\d+)", sh(*args, "-dM", "-E", cwd=cwd), re.M)
    return int(m.group(1)) if m else 0


def fortify() -> None:
    cases = (("toolchain default", "", None), ("no default", "-U_FORTIFY_SOURCE", 2),
             ("a packager's 3", "-U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3", 3))
    for i, (name, flags, want) in enumerate(cases):
        e = compile_line(f"fortify{i}", f"-DCMAKE_C_FLAGS={flags}")
        args = shlex.split(e["command"])  # preprocess instead of compiling: drop "-o OBJ" and "-c"
        o = args.index("-o")
        del args[o:o + 2]
        args.remove("-c")
        want = want or max(2, fortify_level([args[0], "-O3", "-x", "c", "/dev/null"], e["directory"]))
        got = fortify_level(args, e["directory"])
        print(f"fortify, {name}: _FORTIFY_SOURCE {got}, want {want}")
        need(got == want, f"a Release compile ({name}) gets _FORTIFY_SOURCE {got}, not {want} (F-202)")


def skbuild() -> None:
    need("-ffat-lto-objects" not in compile_line("skbuild", "-DSKBUILD=2")["command"],
         "a scikit-build (wheel) build compiles fat LTO objects (F-204)")


def sanitized_install() -> None:
    d, prefix = fresh("debug-install"), fresh("debug-tl")
    sh("cmake", "-S", root, "-B", d, "-DCMAKE_BUILD_TYPE=Debug", *OFF)
    out = sh("cmake", "--install", d, "--component", "core", "--prefix", prefix, fail=True)
    need("Debug build is sanitized" in " ".join(out.split()) and not prefix.exists(),
         "a sanitized Debug build installs (cp2b-a-10)")


def parent_variable() -> None:
    sh("cmake", "-S", here, "-B", fresh("embed-var"), "-DCONSUMER_SANITIZER=thread")


def shared() -> None:
    out = sh("cmake", "-S", root, "-B", fresh("shared-tests"), "-DTIMELOG_BUILD_SHARED=ON",
             "-DTIMELOG_BUILD_PYTHON=OFF", fail=True)
    need("needs -DTIMELOG_BUILD_CORE_TESTS=OFF" in " ".join(out.split()),
         "a SHARED build with the core tests passes configure (cp2b-b-10)")
    d = fresh("shared")
    sh("cmake", "-S", root, "-B", d, "-G", "Unix Makefiles", "-DCMAKE_BUILD_TYPE=Release", "-DTIMELOG_BUILD_SHARED=ON",
       *OFF)
    v = re.search(r'^version = "(\d+)\.(\d+)\.', (root / "pyproject.toml").read_text(), re.M)
    soname = f"libtimelog.so.{v[1]}.{v[2]}"
    need(f"-soname,{soname} " in (d / "CMakeFiles" / "timelog.dir" / "link.txt").read_text(),
         f"the shared library's soname is not {soname} (cp2b-b-10)")


def mingw() -> None:
    if not clang:
        print("SKIP: mingw (clang not found)")
        return
    d = fresh("mingw")
    sh("cmake", "-S", root, "-B", d, "-DCMAKE_SYSTEM_NAME=Windows", f"-DCMAKE_C_COMPILER={clang}",
       "-DCMAKE_C_COMPILER_TARGET=x86_64-w64-windows-gnu", "-DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY",
       "-DCMAKE_BUILD_TYPE=Debug", *OFF)
    need("TIMELOG_SANITIZER:STRING=none\n" in (d / "CMakeCache.txt").read_text(),
         "a MinGW Debug build defaults to a sanitizer MinGW cannot link (F-160)")


def install() -> None:
    tl = fresh("tl")
    sh("cmake", "--install", build, "--component", "core", "--prefix", tl)
    need((tl / "lib" / "libtimelog.a").is_file(), "cmake --install --component core installs no libtimelog.a")
    if not clang:
        print("SKIP: the clang -fno-lto link of the installed archive (clang not found)")
        return
    sh(clang, "-fno-lto", here / "main.c", "-I", tl / "include", tl / "lib" / "libtimelog.a", "-lpthread", "-lm",
       "-o", work / "consumer")
    sh(work / "consumer")


def embed() -> None:
    d = fresh("embed")
    sh("cmake", "-S", here, "-B", d, "-DCMAKE_BUILD_TYPE=Debug")
    sh("cmake", "--build", d, "-j", "2")
    sh(d / "consumer")
    sh("cmake", "-S", here, "-B", fresh("embed-default"))


def clang_embed() -> None:
    if not clang:
        print("SKIP: clang_embed (clang not found)")
        return
    d = fresh("embed-clang")
    sh("cmake", "-S", here, "-B", d, f"-DCMAKE_C_COMPILER={clang}", "-DCMAKE_BUILD_TYPE=Release")
    sh("cmake", "--build", d, "-j", "2")
    sh(d / "consumer")
    sh(shutil.which("gcc") or "cc", here / "main.c", "-I", root / "core" / "include", d / "timelog" / "libtimelog.a",
       "-lpthread", "-lm", "-o", work / "consumer-gcc")  # the Clang-built archive, linked by GCC
    sh(work / "consumer-gcc")


CHECKS = [fortify, skbuild, sanitized_install, parent_variable, shared, mingw, install, embed, clang_embed]
names = sys.argv[3].split(",") if len(sys.argv) > 3 else [c.__name__ for c in CHECKS]
need(set(names) <= {c.__name__ for c in CHECKS}, f"unknown check in {names}")
work.mkdir(parents=True, exist_ok=True)
for check in CHECKS:
    if check.__name__ in names:
        check()
print("C consumer smoke: ok")
