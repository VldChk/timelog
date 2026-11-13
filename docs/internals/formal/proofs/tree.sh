#!/bin/bash
# tree.sh TREE: prints OUT/src-TREE-KEY, a copy of this checkout's core/ with the bug TREE plants by
# mutants.py, none for "tip". KEY hashes every file under core/ and mutants.py, so a copy is reused
# only while the checkout is unchanged: a proof never runs on an older copy of the code.
set -u
here=$(cd "$(dirname "$0")" && pwd)
REPO=${REPO:-$(git -C "$here" rev-parse --show-toplevel)}
OUT=${OUT:-/tmp/timelog-beu}
key=$(cd "$REPO" && find core -type f -print0 | sort -z | xargs -0 sha1sum | cat - "$here/mutants.py" | sha1sum | cut -c1-12)
src=$OUT/src-$1-$key
if [ ! -f "$src/.ok" ]; then
    # ponytail: a half-made tree is never reused or deleted here; remove it by hand
    [ -e "$src" ] && { echo "$src is incomplete: remove it and rerun" >&2; exit 1; }
    mkdir -p "$src" && cp -r "$REPO/core" "$src/core" || exit 1
    if [ "$1" != tip ]; then
        python3 "$here/mutants.py" "$src" "$1" >/dev/null || exit 1
    fi
    touch "$src/.ok"
fi
echo "$src"
