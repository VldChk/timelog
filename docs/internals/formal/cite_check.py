#!/usr/bin/env python3
"""Check that the code the formal models cite is still the code they were mapped to.

Every file under docs/internals/formal names the lines it stands for: a file name, a colon and a line or
a range, and after it a bare colon and range for more lines of the same file. cited-lines.txt holds a hash
of each cited range's text at the commit its first line names. The check fails when the text under a
citation differs, when a citation is not listed there, or when a citation names no single file.

When it fails, move the citations to the code they stand for, rerun the models that cite it, then record
the new text:

    python3 docs/internals/formal/cite_check.py --update COMMIT
"""
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
LOCK = os.path.join(HERE, "cited-lines.txt")
FILE = r"(?<![\w/.-])((?:[\w-]+/)*[\w-]+\.(?:c|h|py|md)):(\d+(?:-\d+)?)?"
BARE = r"(?:(?<=[\s(,`;])|^):(\d+(?:-\d+)?)\b"
TOKEN = re.compile(FILE + "|" + BARE, re.M)

files = subprocess.run(["git", "-C", ROOT, "ls-files"], capture_output=True, text=True, check=True).stdout.split()


def resolve(name):
    hits = [f for f in files if f == name or f.endswith("/" + name)]
    return hits[0] if len(hits) == 1 else None


def digest(path, a, b):
    with open(os.path.join(ROOT, path), encoding="utf-8") as f:
        lines = f.read().split("\n")
    return hashlib.sha256("\n".join(lines[a - 1:b]).encode()).hexdigest()[:16] if b <= len(lines) else "past-end"


found, errors = {}, []
for folder, _, names in sorted(os.walk(HERE)):
    for name in sorted(names):
        if not name.endswith((".tla", ".md", ".c", ".h", ".py", ".sh")):
            continue
        path = os.path.join(folder, name)
        with open(path, encoding="utf-8") as f:
            text = f.read()
        current = None
        for m in TOKEN.finditer(text):
            current, span = (m.group(1), m.group(2)) if m.group(1) else (current, m.group(3))
            if not span or not current:
                continue
            where = f"{os.path.relpath(path, HERE)}:{text.count(chr(10), 0, m.start()) + 1}"
            target = resolve(current)
            if target is None:
                errors.append(f"{where}: {current} names no single file")
                continue
            a, _, b = span.partition("-")
            key = f"{target}:{a}-{b or a}"
            found.setdefault(key, (digest(target, int(a), int(b or a)), where))

if len(sys.argv) == 3 and sys.argv[1] == "--update" and not errors:
    with open(LOCK, "w", encoding="utf-8") as f:
        f.write(f"# The cited ranges' text at {sys.argv[2]}, hashed by cite_check.py --update\n")
        f.writelines(f"{key} {h}\n" for key, (h, _) in sorted(found.items()))
    print(f"recorded {len(found)} cited ranges")
    sys.exit(0)

with open(LOCK, encoding="utf-8") as f:
    head, *rows = f.read().split("\n")
locked = dict(row.split() for row in rows if row)
at = head.split(" at ")[1].split(",")[0]
for key, (h, where) in sorted(found.items(), key=lambda kv: kv[1][1]):
    if key not in locked:
        errors.append(f"{where}: {key} is not in cited-lines.txt")
    elif locked[key] != h:
        errors.append(f"{where}: {key} differs from its text at {at}")
print(f"{len(found)} cited ranges, {len(errors)} errors")
print("\n".join(errors))
sys.exit(1 if errors else 0)
