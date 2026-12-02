#!/usr/bin/env python3
"""Check that the code the formal models cite is still the code they were mapped to.

Every file under docs/internals/formal names the lines it stands for: a file name, a colon and a line or
a range, and after it a bare colon and range for more lines of the same file. A file may also cite by a short
name it declares as `NAME = PATH`, as Lifecycle.tla declares pt for py_timelog.c. A bare range binds to the
file named just before it, short or full. cited-lines.txt holds one row per citation, in its file's order: the
citing file, the range, a hash of the range's text at the commit its first line names, and a hash of that text
with the two lines on each side. A file's k-th citation is checked against its k-th row, never another
citation's, so two citations of one range keep their own texts. When a file gains or loses a citation, only a
range it cites once, as its row does, keeps its row. The check fails when a citation's range or text differs from
its row's, when it has no row, when a name is neither a single file nor a short name the file declares, when a
range is reversed, starts at line 0 or ends past its file's last line, and when a paths filter of
formal-models.yml leaves out a cited file.

When code moves, --remap follows it, citation by citation, in the citing file and in the row: a range goes where
its own recorded text sits unchanged at one place of its file. A single line goes there only when the two lines on
each side match too, and a text at several places goes to the one place where they match. Any other citation
still fails: move it to the code it stands for by hand, rerun the models that cite it, then record the new text:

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
AROUND = 2   # the lines on each side --remap matches for a single line, or for a text that sits at several places

files = subprocess.run(["git", "-C", ROOT, "ls-files"], capture_output=True, text=True, check=True).stdout.split()
texts = {}


def lines(path):
    if path not in texts:
        with open(os.path.join(ROOT, path), encoding="utf-8") as f:
            texts[path] = f.read().split("\n")
    return texts[path]


def count(path):
    return len(lines(path)) - (lines(path)[-1] == "")


def digest(path, a, b, around=0):
    """The hash of lines a to b with `around` lines on each side; a line past either end of the file reads as NUL."""
    text = (lines(path)[i - 1] if 1 <= i <= count(path) else "\0" for i in range(a - around, b + around + 1))
    return hashlib.sha256("\n".join(text).encode()).hexdigest()[:16]


def resolve(name, short):
    name = short.get(name, name)
    hits = [f for f in files if f == name or f.endswith("/" + name)]
    return hits[0] if len(hits) == 1 else None


def write(head, rows):
    with open(LOCK, "w", encoding="utf-8") as f:
        f.write(head + "\n")
        f.writelines(f"{model} {p}:{a}-{b} {h} {c}\n" for model in sorted(rows) for p, a, b, h, c in rows[model])


# citing file, relative to HERE -> its citations in order: (span start, span end, span, "file:line", path, a, b)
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
            cites.setdefault(os.path.relpath(model, HERE), []).append((m.start(g), m.end(g), span, where, path, a, b))

with open(WORKFLOW, encoding="utf-8") as f:
    filters = [re.findall(r'- "([^"]+)"', block) for block in re.findall(r"paths:\n((?:[ \t]+- .*\n)+)", f.read())]
for path in sorted({c[4] for cs in cites.values() for c in cs}):
    if not filters or not all(any(fnmatch.fnmatch(path, p) for p in pats) for pats in filters):
        errors.append(f"{path} is cited, but a paths filter of formal-models.yml leaves it out")

mode = sys.argv[1:]
if mode[:1] == ["--update"] and len(mode) == 2:
    if errors:
        sys.exit("\n".join(errors + ["nothing recorded"]))
    rows = {model: [(p, a, b, digest(p, a, b), digest(p, a, b, AROUND)) for *_, p, a, b in cs]
            for model, cs in cites.items()}
    write(f"# The cited text at {mode[1]}, one row per citation in its file's order: the citing file, the range, "
          f"the hash of its text and the hash with {AROUND} lines on each side; written by cite_check.py", rows)
    print(f"recorded {sum(map(len, rows.values()))} citations")
    sys.exit(0)
if mode not in ([], ["--remap"]):
    sys.exit(__doc__)

with open(LOCK, encoding="utf-8") as f:
    head, *body = f.read().split("\n")
at = head.split(" at ")[1].split(",")[0]
recorded = {}   # citing file -> its rows in order: (path, a, b, hash, hash with the lines around)
for row in filter(None, body):
    if len(row.split()) != 4:
        sys.exit(f"cited-lines.txt: {row!r} is no row of this check's format; re-read the citations, then --update")
    model, key, h, c = row.split()
    path, _, span = key.rpartition(":")
    a, _, b = span.partition("-")
    recorded.setdefault(model, []).append((path, int(a), int(b), h, c))

rows, edits, total = {}, {}, 0
for model, cs in cites.items():
    old = recorded.get(model, [])
    if len(old) == len(cs):   # a citation's row is the row at its place in the file's order
        pair = {j: j for j in range(len(cs))}
    else:   # a citation was added or removed: only a range cited once, as its row, keeps the row
        ko, kn = [r[:3] for r in old], [c[4:] for c in cs]
        pair = {j: ko.index(k) for j, k in enumerate(kn) if kn.count(k) == 1 and ko.count(k) == 1}
    rows[model] = []
    for j, (s, e, span, where, path, a, b) in enumerate(cs):
        total += 1
        key = f"{path}:{a}-{b}"
        if j not in pair:
            errors.append(f"{where}: {key} has no row in cited-lines.txt")
            continue
        row = rp, ra, rb, h, c = old[pair[j]]
        if (rp, ra, rb) != (path, a, b):   # moved by hand: re-read it, then --update
            errors.append(f"{where}: {key} is not its row's {rp}:{ra}-{rb}")
        elif h != digest(path, a, b):
            n = b - a
            found = [i for i in range(1, count(path) - n + 1) if digest(path, i, i + n) == h] if mode else []
            near = [i for i in found if digest(path, i, i + n, AROUND) == c]
            go = found if n and len(found) == 1 else near   # a single line goes only where its lines around match
            if not mode:
                errors.append(f"{where}: {key} differs from its text at {at}")
            elif len(go) == 1:
                row = (path, go[0], go[0] + n, h, digest(path, go[0], go[0] + n, AROUND))
                edits.setdefault(model, []).append((s, e, f"{go[0]}-{go[0] + n}" if "-" in span else str(go[0])))
                print(f"{where}: {key} moved to {path}:{go[0]}-{go[0] + n}")
            else:
                errors.append(f"{where}: {key}: its text at {at} sits at {len(found)} places, and with its {AROUND} "
                              f"lines on each side at {len(near)}, not one: move it by hand")
        rows[model].append(row)

if mode == ["--remap"]:
    for model, spans in edits.items():
        with open(os.path.join(HERE, model), encoding="utf-8") as f:
            text = f.read()
        for s, e, new in sorted(spans, reverse=True):
            text = text[:s] + new + text[e:]
        with open(os.path.join(HERE, model), "w", encoding="utf-8") as f:
            f.write(text)
    if rows != recorded:
        write(head, rows)
print(f"{total} citations, {len(errors)} errors")
print("\n".join(errors))
sys.exit(1 if errors else 0)
