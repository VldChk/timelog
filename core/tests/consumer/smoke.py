#!/usr/bin/env python3
"""C consumer smoke (F-156), run by tests-pr and by the mutation ratchet's suite "consumer".

    python3 core/tests/consumer/smoke.py BUILD_DIR WORK_DIR [CHECK,...]    (BUILD_DIR: a built Release tree)

The checks, cheapest first; the first failure ends the run. Each uses fresh directories under WORK_DIR (a kept CMake
cache would hide a changed default).
  fortify  a Release compile gets _FORTIFY_SOURCE 2 or more and -fstack-protector-strong or -all, never below the
           compiler's default (Ubuntu's GCC: 3, -strong) or a packager's level, nor a parent's, which embeds timelog
           and sets 3 with add_compile_definitions or add_compile_options (gcc and clang); the compile line, -Werror
           included, must preprocess (F-202, cp2b-v-4)
  skbuild  a wheel build (scikit-build sets SKBUILD) compiles no fat LTO objects: it ships no archive (F-204)
  sanitized_install  a top-level Debug build (ASan+UBSan by default) refuses cmake --install --component core, also
           with --config Release (cp2b-a-10, cp2b-v-3: its archive left a plain consumer with thousands of undefined
           sanitizer references)
  parent_variable  a parent's normal variable TIMELOG_SANITIZER reaches timelog on the first configure (CMP0126,
           cp2b-a-3; CMakeLists.txt here checks what timelog's directory sees)
  shared   the shared library's soname is libtimelog.so.<major>.<minor> of pyproject.toml's version (cp2b-b-10; read
           from the link command)
  mingw    a top-level MinGW Debug configure (clang for x86_64-w64-windows-gnu, which sets CMake's MINGW) defaults
           to no sanitizer: MinGW's GCC ships no sanitizer runtime (F-160; a proxy, no MinGW build here, so no
           MinGW headers either: the step gives the TL_THREAD_LOCAL check's result, F-337)
  darwin   a Release build for arm64-apple-darwin compiles without -ffat-lto-objects, which Apple clang refuses beside
           -flto there and takes alone (CI26-MACOS-FATLTO; a proxy: clang for that target, no SDK, so the compile line)
  thread_local  a compiler that cannot compile TL_THREAD_LOCAL stops the configure by that name (F-337; a proxy:
           _Thread_local defined away)
  install  the core component installs libtimelog.a, without the test seams (TL_TEST_HOOKS' tl_test_* symbols,
           F-040), and it links without GCC's LTO plugin (clang -fno-lto)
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


def compile_line(name: str, *flags: str, src: Path = root) -> dict:
    """The compile command of tl_timelog.c in a fresh Release configure of src: this repository, or here (the parent
    that embeds it)."""
    d = fresh(name)
    sh("cmake", "-S", src, "-B", d, "-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON", *OFF, *flags)
    return next(e for e in json.loads((d / "compile_commands.json").read_text()) if e["file"].endswith("tl_timelog.c"))


def hardening(args: list, cwd: str) -> tuple:
    """(_FORTIFY_SOURCE level, stack protector macro) of a compile line, -Werror included."""
    out = sh(*args, "-dM", "-E", cwd=cwd)
    m = re.search(r"^#define _FORTIFY_SOURCE (\d+)", out, re.MULTILINE)
    ssp = re.findall(r"^#define (__SSP\w*__)", out, re.MULTILINE)
    return int(m.group(1)) if m else 0, ssp[0] if ssp else "none"


def fortify() -> None:
    flags = "-DCMAKE_C_FLAGS="
    cases = [("toolchain default", [], None, root), ("no default", [flags + "-U_FORTIFY_SOURCE"], 2, root),
             ("a packager's 3", [flags + "-U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3"], 3, root),
             ("a packager's -fstack-protector-all", [flags + "-fstack-protector-all"], None, root)]
    # A parent's level (cp2b-v-4): core/tests/consumer embeds timelog; CMake includes the file after its project().
    # Its own 1 ends at 2 and redefines nothing; unrelated options keep the probe working (GCC's 3 stays).
    parents = (("add_compile_definitions(_FORTIFY_SOURCE=3)", 3), ("add_compile_options(-D_FORTIFY_SOURCE=3)", 3),
               ("add_compile_options(-D_FORTIFY_SOURCE=1)", 2),
               ("add_compile_options($<$<COMPILE_LANGUAGE:CXX>:-fno-rtti> --coverage)", None))
    for i, (how, want) in enumerate(parents):
        (work / f"parent{i}.cmake").write_text(how + "\n")
        for cc in (shutil.which("gcc") or "cc", clang):
            if not cc:
                print(f"SKIP: fortify, a clang parent's {how} (clang not found)")
                continue
            cases.append((f"a {Path(cc).name} parent's {how}", [f"-DCMAKE_C_COMPILER={cc}",
                          f"-DCMAKE_PROJECT_timelog_consumer_INCLUDE={work / f'parent{i}.cmake'}"], want, here))
    for i, (name, args, want, src) in enumerate(cases):
        e = compile_line(f"fortify{i}", *args, src=src)
        cmd = shlex.split(e["command"])  # preprocess instead of compiling: drop "-o OBJ" and "-c"
        o = cmd.index("-o")
        del cmd[o:o + 2]
        cmd.remove("-c")
        level, ssp = hardening([cmd[0], "-O3", "-x", "c", "/dev/null"], e["directory"])  # the compiler's own
        want = want or max(2, level)
        all_ = "-fstack-protector-all" in " ".join(args) or ssp == "__SSP_ALL__"  # a packager's, or the compiler's
        want_ssp = "__SSP_ALL__" if all_ else "__SSP_STRONG__"
        got, got_ssp = hardening(cmd, e["directory"])
        print(f"fortify, {name}: _FORTIFY_SOURCE {got}, want {want}; {got_ssp}, want {want_ssp}")
        need(got == want, f"a Release compile ({name}) gets _FORTIFY_SOURCE {got}, not {want} (F-202)")
        need(got_ssp == want_ssp, f"a Release compile ({name}) gets {got_ssp}, not {want_ssp} (F-202)")


def skbuild() -> None:
    need("-ffat-lto-objects" not in compile_line("skbuild", "-DSKBUILD=2")["command"],
         "a scikit-build (wheel) build compiles fat LTO objects (F-204)")


def sanitized_install() -> None:
    d, prefix = fresh("debug-install"), fresh("debug-tl")
    sh("cmake", "-S", root, "-B", d, "-DCMAKE_BUILD_TYPE=Debug", *OFF)
    for config in ([], ["--config", "Release"]):  # what a single-config tree built, whatever --config says (cp2b-v-3)
        out = sh("cmake", "--install", d, "--component", "core", "--prefix", prefix, *config, fail=True)
        need("Debug build is sanitized" in " ".join(out.split()) and not prefix.exists(),
             f"a sanitized Debug build installs (cp2b-a-10) {' '.join(config)}")


def parent_variable() -> None:
    sh("cmake", "-S", here, "-B", fresh("embed-var"), "-DCONSUMER_SANITIZER=thread")


def shared() -> None:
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
       "-DCMAKE_BUILD_TYPE=Debug", "-DTIMELOG_THREAD_LOCAL_COMPILES=1", *OFF)
    need("TIMELOG_SANITIZER:STRING=none\n" in (d / "CMakeCache.txt").read_text(),
         "a MinGW Debug build defaults to a sanitizer MinGW cannot link (F-160)")


def darwin() -> None:
    if not clang:
        print("SKIP: darwin (clang not found)")
        return
    e = compile_line("darwin", f"-DCMAKE_C_COMPILER={clang}", "-DCMAKE_C_COMPILER_TARGET=arm64-apple-darwin",
                     "-DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY", "-DTIMELOG_THREAD_LOCAL_COMPILES=1")
    need("-ffat-lto-objects" not in e["command"],
         "a Release compile for arm64-apple-darwin passes -ffat-lto-objects beside -flto, which its clang refuses")


def thread_local() -> None:
    out = sh("cmake", "-S", root, "-B", fresh("thread-local"), "-DCMAKE_C_FLAGS=-D_Thread_local=tl_no_such_keyword",
             *OFF, fail=True)
    need("timelog: TL_THREAD_LOCAL" in out, "the thread-local configure check names no TL_THREAD_LOCAL (F-337)")


def install() -> None:
    tl = fresh("tl")
    sh("cmake", "--install", build, "--component", "core", "--prefix", tl)
    need((tl / "lib" / "libtimelog.a").is_file(), "cmake --install --component core installs no libtimelog.a")
    seams = sorted(set(re.findall(r" [A-Za-z] (tl_+test_\w+)$", sh("nm", tl / "lib" / "libtimelog.a"), re.M)))
    need(not seams, f"the installed libtimelog.a carries the test seams {', '.join(seams)} (F-040)")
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


CHECKS = [fortify, skbuild, sanitized_install, parent_variable, shared, mingw, darwin, thread_local, install, embed,
          clang_embed]
names = sys.argv[3].split(",") if len(sys.argv) > 3 else [c.__name__ for c in CHECKS]
need(set(names) <= {c.__name__ for c in CHECKS}, f"unknown check in {names}")
work.mkdir(parents=True, exist_ok=True)
for check in CHECKS:
    if check.__name__ in names:
        check()
print("C consumer smoke: ok")
