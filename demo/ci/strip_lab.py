#!/usr/bin/env python3
"""Make a branch for a push: a tip's history with lab/ filtered out of every commit.

    python3 demo/ci/strip_lab.py TIP NEW_BRANCH [--repo DIR]

lab/ stays private (owner decision 1, 18 Oct 2026), so what reaches GitHub must never hold it. This rewrites every commit
from the first that holds lab/ up to TIP, byte for byte but for its tree and parents (a signature cannot survive), and
drops a commit that changed only lab/. One commit on top then rewrites the commit IDs in demo/ci/revert_map.txt and
revert_deferred.txt to the new ones; a revert_map line of a dropped commit goes with it. Commits older than the first
that holds lab/ keep their IDs, so the new branch still shares them with what GitHub has.

It only adds objects and the branch NEW_BRANCH, which must not exist: it moves no ref or tag and touches no working tree.
It reads the raw history a push sends, replace refs off, and refuses a shallow repository, whose cut can hide lab/.
It checks its result before it makes the branch: no commit holds lab/, no object that was ever under lab/ is reachable
under another name, the tree equals TIP but for lab/ and the two files, and every ID in revert_map.txt resolves to a
commit of the result. Exit 1 if not, and no branch.

It pushes nothing: the push is the owner's. From the top of the checkout, with demo/ci/pre-push installed:
    python3 demo/ci/strip_lab.py fix/review-2026-10 review-2026-10-public
    git push origin review-2026-10-public:refs/heads/review-2026-10-public
A later run from a newer tip gives the same rewritten commits but a new top commit, so a new local name and
git push --force-with-lease origin review-2026-10-public-2:refs/heads/review-2026-10-public
Never --tags, --all, --mirror or a bare branch name: the cp-* tags and the original branches hold lab/, and a commit
stays readable by its ID after its ref is deleted.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile

LAB = "lab"
EMPTY_BLOB = "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"  # any empty file, not the lab's own
MAP, DEFERRED = "demo/ci/revert_map.txt", "demo/ci/revert_deferred.txt"


def strip(repo: str, tip: str, branch: str) -> int:
    def git(*args: str, data: bytes | None = None, env: dict | None = None) -> bytes:
        return subprocess.run(["git", "-C", repo, *args], input=data, capture_output=True, check=True,
                              env={**os.environ, **(env or {})}).stdout.strip()

    def text(*args: str) -> str:
        return git(*args).decode()

    if text("rev-parse", "--is-shallow-repository") != "false":
        print("the repository is shallow: a commit past its cut can hold lab/ unseen; git fetch --unshallow first",
              file=sys.stderr)
        return 2
    tip = text("rev-parse", "--verify", tip + "^{commit}")
    if subprocess.run(["git", "-C", repo, "rev-parse", "--verify", "-q", f"refs/heads/{branch}"],
                      capture_output=True).returncode == 0:
        print(f"branch {branch} exists: name a new one", file=sys.stderr)
        return 2
    holders = text("rev-list", "--full-history", "--topo-order", "--reverse", tip, "--", LAB).split()
    if not holders:
        print(f"no commit of {tip[:9]} holds {LAB}/: nothing to strip", file=sys.stderr)
        return 2
    commits = text("rev-list", "--topo-order", "--reverse", tip, "--not", *text("rev-parse", holders[0] + "^@").split()
                   ).split()

    trees: dict[str, str] = {}  # a commit's new tree
    stripped: dict[str, str] = {}  # old tree -> tree without lab/

    def tree_of(sha: str) -> str:
        if sha not in trees:
            trees[sha] = text("rev-parse", sha + "^{tree}")
        return trees[sha]

    def strip_tree(tree: str) -> str:
        if tree not in stripped:
            entries = [e for e in git("ls-tree", "-z", tree).split(b"\0") if e]
            kept = [e for e in entries if e.split(b"\t", 1)[1] != LAB.encode()]
            stripped[tree] = tree if len(kept) == len(entries) else git(
                "mktree", "-z", data=b"".join(e + b"\0" for e in kept)).decode()
        return stripped[tree]

    new: dict[str, str] = {}
    dropped: list[str] = []
    for c in commits:
        head, _, message = subprocess.run(["git", "-C", repo, "cat-file", "commit", c], capture_output=True,
                                          check=True).stdout.partition(b"\n\n")
        lines = re.sub(rb"\ngpgsig(?:-sha256)? .*(?:\n .*)*", b"", head).split(b"\n")
        old_tree = lines[0].split()[1].decode()
        parents = [ln.split()[1].decode() for ln in lines if ln.startswith(b"parent ")]
        mapped = list(dict.fromkeys(new.get(p, p) for p in parents))
        tree = strip_tree(old_tree)
        if len(mapped) == 1 and tree == tree_of(mapped[0]) and old_tree != text("rev-parse", parents[0] + "^{tree}"):
            new[c] = mapped[0]  # it changed only lab/
            dropped.append(c)
            continue
        rest = [ln for ln in lines[1:] if not ln.startswith(b"parent ")]
        raw = b"\n".join([b"tree " + tree.encode(), *[b"parent " + p.encode() for p in mapped], *rest])
        new[c] = git("hash-object", "-t", "commit", "-w", "--stdin", data=raw + b"\n\n" + message).decode()
        trees[new[c]] = tree

    def new_id(token: str) -> str | None:
        """The ID that replaces a token: None if it names no rewritten commit (older ones keep theirs)."""
        hit = next((c for c in new if c.startswith(token)), None)
        return text("rev-parse", f"--short={len(token)}", new[hit]) if hit and hit not in dropped else None

    def rewrite(path: str) -> str:
        lines = []
        for line in text("show", f"{tip}:{path}").splitlines():
            first = line.split()[0] if line.strip() and not line.startswith("#") else ""
            if path == MAP and first and any(c.startswith(first) for c in dropped):
                print(f"revert_map.txt: dropped the line of a commit that changed only {LAB}/: {line}")
                continue
            lines.append(re.sub(r"\b[0-9a-f]{7,40}\b", lambda m: new_id(m.group()) or m.group(), line))
        return "\n".join(lines) + "\n"

    top = new[tip]
    with tempfile.TemporaryDirectory() as td:
        env = {"GIT_INDEX_FILE": os.path.join(td, "index")}
        git("read-tree", top, env=env)
        for path in (MAP, DEFERRED):
            blob = git("hash-object", "-w", "--stdin", data=rewrite(path).encode()).decode()
            git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", env=env)
        tree = git("write-tree", env=env).decode()
    if tree != tree_of(top):
        message = f"ci: the revert map's commit IDs after filtering {LAB}/ out\n"
        top = git("commit-tree", tree, "-p", top, data=message.encode()).decode()

    bad = []
    if holding := text("rev-list", "--full-history", top, "--", LAB).split():
        bad.append(f"{len(holding)} commits hold {LAB}/, the first {holding[-1][:9]}")
    objects = lambda *args: {ln.split()[0] for ln in text("rev-list", "--objects", *args).splitlines() if len(ln.split()) > 1}  # noqa: E731
    if moved := objects(tip, "--", LAB) - {EMPTY_BLOB} & objects(top):
        bad.append(f"{len(moved)} objects of {LAB}/ are reachable under another name, one is {sorted(moved)[0][:9]}")
    changed = set(text("diff", "--name-only", tip, top).splitlines())
    if other := sorted(p for p in changed - {MAP, DEFERRED} if not p.startswith(LAB + "/")):
        bad.append(f"the tree differs from the tip: {other[:5]}")
    branch_commits = text("rev-list", top).split()
    for line in text("show", f"{top}:{MAP}").splitlines():
        first = line.split()[0] if line.strip() and not line.startswith("#") else ""
        if first and not any(c.startswith(first) for c in branch_commits):
            bad.append(f"revert_map.txt names {first}, no commit of the branch")
    print(f"{branch} at {top[:9]}: {len(commits) - len(dropped)} commits rewritten, {len(dropped)} dropped "
          f"({' '.join(c[:9] for c in dropped)}), history from {holders[0][:9]}")
    for b in bad:
        print(f"FAILED: {b}", file=sys.stderr)
    if bad:
        return 1
    git("update-ref", f"refs/heads/{branch}", top, "")  # "": the ref must not exist
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("tip", help="the commit to strip")
    ap.add_argument("branch", help="the new branch; it must not exist")
    ap.add_argument("--repo", default=".", help="the repository (default: the current directory)")
    a = ap.parse_args()
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"  # every git call below reads the raw history a push sends (F-311)
    try:
        return strip(a.repo, a.tip, a.branch)
    except subprocess.CalledProcessError as e:
        print(f"git {e.cmd[3]} failed: {e.stderr.decode(errors='replace').strip()}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
