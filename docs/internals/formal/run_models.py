#!/usr/bin/env python3
"""Run the TLC configurations of ci-models.txt; exit 1 when a result differs from the one listed, or a pass
finds another number of distinct states than its line lists.

    TLA2TOOLS=/path/to/tla2tools.jar TLC_STATES=/a/folder/on/disk \
        python3 docs/internals/formal/run_models.py [CONFIG ...]

TLC_WORKERS sets TLC's workers, 1 by default; TLC_TIMEOUT each run's limit in seconds, 3,600 by default; JAVA
the java binary. Each run writes its state files under TLC_STATES, which the caller deletes after the run. With
CONFIG names, only those run.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
jar, states = os.environ["TLA2TOOLS"], os.environ["TLC_STATES"]
java, workers = os.environ.get("JAVA", "java"), os.environ.get("TLC_WORKERS", "1")
limit = int(os.environ.get("TLC_TIMEOUT", "3600"))
only = {c.removesuffix(".cfg") for c in sys.argv[1:]}


def properties(cfg_text):
    """The names a configuration lists after PROPERTY or PROPERTIES."""
    words = re.findall(r"\S+", cfg_text)
    names, inside = [], False
    for w in words:
        if w in ("PROPERTY", "PROPERTIES"):
            inside = True
        elif w.isupper() and w.replace("_", "").isalpha():
            inside = False
        elif inside:
            names.append(w)
    return names


rows = []
with open(os.path.join(HERE, "ci-models.txt"), encoding="utf-8") as f:
    for line in f:
        fields = line.split("#")[0].split()
        if fields:
            rows.append(fields)

mismatches = 0
for folder, module, cfg, expect, listed in rows:
    if only and cfg.removesuffix(".cfg") not in only:
        continue
    cwd = os.path.join(HERE, "tla", folder)
    meta = os.path.join(states, f"{cfg}-{os.getpid()}")
    try:
        out = subprocess.run([java, "-XX:+UseParallelGC", "-Xmx3g", "-XX:MaxDirectMemorySize=640m",
                              f"-Djava.io.tmpdir={states}", "-jar", jar, "-workers", workers, "-metadir", meta,
                              "-config", cfg, module + ".tla"], cwd=cwd, capture_output=True, text=True,
                             timeout=limit).stdout
    except subprocess.TimeoutExpired:
        out = "timeout"
    with open(os.path.join(cwd, cfg), encoding="utf-8") as f:
        props = properties(f.read())
    if "Model checking completed. No error has been found." in out:
        got = "pass"
    elif "Deadlock reached" in out:
        got = "deadlock"
    elif m := re.search(r"Invariant (\w+) is violated", out):
        got = m.group(1)
    elif "Temporal properties were violated" in out:
        got = props[0] if len(props) == 1 else "temporal"
    else:
        got = "timeout" if out == "timeout" else "error"
    found = re.findall(r"([\d,]+) distinct states found", out)
    count = found[-1].replace(",", "") if found else "?"
    ok = got == expect and (got != "pass" or count == listed)   # a pass's count does not depend on the workers
    mismatches += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {folder}/{cfg}: {got}, {count} states (listed: {expect}, {listed})", flush=True)
    if got == "error":
        print(out[-3000:])
print(f"{mismatches} mismatches")
sys.exit(1 if mismatches else 0)
