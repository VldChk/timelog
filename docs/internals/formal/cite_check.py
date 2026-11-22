#!/usr/bin/env python3
"""Check that the code the formal models cite is still the code they were mapped to.

Every file under docs/internals/formal names the lines it stands for: a file name, a colon and a line or
a range, and after it a bare colon and range for more lines of the same file. A file may also cite by a short
name it declares as `NAME = PATH`, as Lifecycle.tla declares pt for py_timelog.c. A bare range binds to the
file named just before it, short or full. cited-lines.txt holds a hash of each cited range's text at the
commit its first line names. The check fails when the text under a citation differs, when a citation is not
listed there, when a name is neither a single file nor a short name the file declares, when a range is
reversed, starts at line 0 or ends past its file's last line, and when a paths filter of formal-models.yml
leaves out a cited file.

When code moves, --remap follows it: for each changed range whose recorded text sits unchanged at exactly one
other place of the same file, it rewrites the range in every citation and in its row. A range whose text
changed, or sits at more than one place, still fails. Move those citations to the code they stand for by
hand, rerun the models that cite it, then record the new text:

    python3 docs/internals/formal/cite_check.py --remap
    python3 docs/internals/formal/cite_check.py --update COMMIT
"""
import fnmatch
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
LOCK = os.path.join(HERE, "cited-lines.txt")
WORKFLOW = os.path.join(ROOT, ".github", "workflows", "formal-models.yml")
SPAN = r"(\d+(?:-\d+)?)"
FILE = r"(?<![\w/.-])((?:[\w-]+/)*[\w-]+\.\w+):" + SPAN + "?"   # a file name: a bare range after it binds to it
SHORT = r"(?<![\w/.-])([A-Za-z]\w*):" + SPAN                     # a short name, always with a range
BARE = r"(?:(?<=[\s(,`;])|^):" + SPAN + r"\b"
TOKEN = re.compile(FILE + "|" + SHORT + "|" + BARE, re.M)
DECL = re.compile(r"(?<![\w/.-])([A-Za-z]\w*) = ((?:[\w-]+/)+[\w-]+\.\w+)(?![\w/.-])")

files = subprocess.run(["git", "-C", ROOT, "ls-files"], capture_output=True, text=True, check=True).stdout.split()
texts = {}


def lines(path):
    if path not in texts:
        with open(os.path.join(ROOT, path), encoding="utf-8") as f:
            texts[path] = f.read().split("\n")
    return texts[path]


def count(path):
    return len(lines(path)) - (lines(path)[-1] == "")


def digest(path, a, b):
    return hashlib.sha256("\n".join(lines(path)[a - 1:b]).encode()).hexdigest()[:16]


def resolve(name, short):
    name = short.get(name, name)
    hits = [f for f in files if f == name or f.endswith("/" + name)]
    return hits[0] if len(hits) == 1 else None


# (path, a, b) -> every place that cites it: (model file, span start, span end, span text, "file:line")
cites, errors = {}, []
for folder, _, names in sorted(os.walk(HERE)):
    for name in sorted(names):
        if not name.endswith((".tla", ".md", ".c", ".h", ".py", ".sh")):
            continue
        model = os.path.join(folder, name)
        with open(model, encoding="utf-8") as f:
            text = f.read()
        short = dict(DECL.findall(text))
        current = None
        for m in TOKEN.finditer(text):
            g = 2 if m.group(1) else 4 if m.group(3) else 5   # the range's group
            if g < 5:
                current = m.group(g - 1)
            span = m.group(g)
            if not span or not current:
                continue
            where = f"{os.path.relpath(model, HERE)}:{text.count(chr(10), 0, m.start()) + 1}"
            path = resolve(current, short)
            if path is None:
                errors.append(f"{where}: {current} names no single file and no short name declared there")
                continue
            a, _, b = span.partition("-")
            a, b = int(a), int(b or a)
            if not 1 <= a <= b <= count(path):
                errors.append(f"{where}: {path}:{span} is no range of the file's {count(path)} lines")
                continue
            cites.setdefault((path, a, b), []).append((model, m.start(g), m.end(g), span, where))

with open(WORKFLOW, encoding="utf-8") as f:
    filters = [re.findall(r'- "([^"]+)"', block) for block in re.findall(r"paths:\n((?:[ \t]+- .*\n)+)", f.read())]
for path in sorted({c[0] for c in cites}):
    if not filters or not all(any(fnmatch.fnmatch(path, p) for p in pats) for pats in filters):
        errors.append(f"{path} is cited, but a paths filter of formal-models.yml leaves it out")

mode = sys.argv[1:2]
if mode == ["--update"] and len(sys.argv) == 3:
    if errors:
        sys.exit("\n".join(errors + ["nothing recorded"]))
    with open(LOCK, "w", encoding="utf-8") as f:
        f.write(f"# The cited ranges' text at {sys.argv[2]}, hashed by cite_check.py --update\n")
        f.writelines(sorted(f"{p}:{a}-{b} {digest(p, a, b)}\n" for p, a, b in cites))
    print(f"recorded {len(cites)} cited ranges")
    sys.exit(0)
if mode not in ([], ["--remap"]):
    sys.exit(__doc__)

with open(LOCK, encoding="utf-8") as f:
    head, *rows = f.read().split("\n")
locked = dict(row.split() for row in rows if row)
at = head.split(" at ")[1].split(",")[0]
moved, edits = {}, {}   # moved: old key -> new key; edits: model file -> [(span start, span end, new text)]
for (path, a, b), places in sorted(cites.items(), key=lambda kv: kv[1][0][4]):
    key, where = f"{path}:{a}-{b}", places[0][4]
    if key not in locked:
        errors.append(f"{where}: {key} is not in cited-lines.txt")
    elif locked[key] != digest(path, a, b):
        if mode != ["--remap"]:
            errors.append(f"{where}: {key} differs from its text at {at}")
            continue
        found = [i for i in range(1, count(path) - (b - a) + 1) if digest(path, i, i + b - a) == locked[key]]
        if len(found) != 1:
            errors.append(f"{where}: {key}: its text at {at} sits at {len(found)} places, not one: move it by hand")
            continue
        i = found[0]
        moved[key] = f"{path}:{i}-{i + b - a}"
        for model, s, e, span, _ in places:
            edits.setdefault(model, []).append((s, e, f"{i}-{i + b - a}" if "-" in span else str(i)))
        print(f"{where}: {key} moved to {moved[key]}")

if moved:
    for model, spans in edits.items():
        with open(model, encoding="utf-8") as f:
            text = f.read()
        for s, e, new in sorted(spans, reverse=True):
            text = text[:s] + new + text[e:]
        with open(model, "w", encoding="utf-8") as f:
            f.write(text)
    locked = {**{k: h for k, h in locked.items() if k not in moved}, **{new: locked[old] for old, new in moved.items()}}
    with open(LOCK, "w", encoding="utf-8") as f:
        f.write(head + "\n")
        f.writelines(f"{key} {locked[key]}\n" for key in sorted(locked))
print(f"{len(cites)} cited ranges, {len(errors)} errors")
print("\n".join(errors))
sys.exit(1 if errors else 0)
