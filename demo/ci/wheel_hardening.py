#!/usr/bin/env python3
"""Check timelog's extension in every Linux wheel of a directory for the hardening the Release flags give it (F-085):
full RELRO (a GNU_RELRO segment and BIND_NOW), a stack protector and FORTIFY_SOURCE imports. The manylinux toolchain
enables none of them by default. readelf reads x86_64 and aarch64 ELF alike.

    python3 demo/ci/wheel_hardening.py DIR

Exits 1 when a check fails or DIR holds no Linux wheel.
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

CHECKS = (  # what, readelf arguments, a pattern its output must hold
    ("full RELRO (GNU_RELRO segment)", ["-lW"], r"\bGNU_RELRO\b"),
    ("full RELRO (BIND_NOW)", ["-dW"], r"\bBIND_NOW\b"),
    ("full RELRO (FLAGS_1 NOW)", ["-dW"], r"FLAGS_1.*\bNOW\b"),
    ("stack protector (__stack_chk_fail)", ["--dyn-syms", "-W"], r"\b__stack_chk_fail\b"),
    ("FORTIFY_SOURCE (*_chk imports)", ["--dyn-syms", "-W"], r"_chk@"),
)


def main(dist: str) -> int:
    wheels = sorted(Path(dist).glob("*linux*.whl"))
    if not wheels:
        print(f"::error::no Linux wheel in {dist}")
        return 1
    fail = 0
    with tempfile.TemporaryDirectory() as td:
        for i, whl in enumerate(wheels):
            with zipfile.ZipFile(whl) as z:
                ext = [n for n in z.namelist() if re.fullmatch(r"timelog/_timelog[^/]*\.so", n)]
                if len(ext) != 1:
                    print(f"::error::{whl.name}: {len(ext)} timelog extensions")
                    fail = 1
                    continue
                so = z.extract(ext[0], Path(td) / str(i))
            for what, args, pattern in CHECKS:
                out = subprocess.run(["readelf", *args, so], capture_output=True, text=True, check=True).stdout
                ok = re.search(pattern, out)
                print(f"ok: {what}: {whl.name}" if ok else f"::error::no {what}: {whl.name}")
                fail |= not ok
    return fail


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
