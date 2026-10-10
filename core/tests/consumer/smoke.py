#!/usr/bin/env python3
"""C consumer smoke (F-156), run by tests-pr and by the mutants.py suite "consumer".

    python3 core/tests/consumer/smoke.py BUILD_DIR WORK_DIR    (BUILD_DIR: a built Release tree of this repository)

1. The core component installs libtimelog.a, and it links without GCC's LTO plugin (clang -fno-lto).
2. A Debug parent embeds timelog with add_subdirectory(): no sanitizer reaches its link.
3. A parent with no build type keeps none (CMakeLists.txt here checks both at configure).
"""
import shutil
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
build, work = Path(sys.argv[1]), Path(sys.argv[2])
tl = work / "tl"
for d in (tl, work / "embed", work / "embed-default"):  # fresh parents: a kept cache would hide a changed default
    shutil.rmtree(d, ignore_errors=True)
work.mkdir(parents=True, exist_ok=True)
for cmd in (["cmake", "--install", build, "--component", "core", "--prefix", tl],
            ["clang", "-fno-lto", here / "main.c", "-I", tl / "include", tl / "lib" / "libtimelog.a",
             "-lpthread", "-lm", "-o", work / "consumer"],
            [work / "consumer"],
            ["cmake", "-S", here, "-B", work / "embed", "-DCMAKE_BUILD_TYPE=Debug"],
            ["cmake", "--build", work / "embed", "-j", "2"],
            [work / "embed" / "consumer"],
            ["cmake", "-S", here, "-B", work / "embed-default"]):
    print("+", *cmd, flush=True)
    if subprocess.run([str(c) for c in cmd]).returncode:
        sys.exit(f"C consumer smoke failed: {' '.join(map(str, cmd))}")
print("C consumer smoke: ok")
