#!/bin/bash
# beu.sh TREE HARNESS [-DNAME=V ...]: the bounded exhaustive enumeration of HARNESS.c against the
# core of this checkout, "tip" for the code as it is or a row of mutants.py, built with ASan, UBSan and
# TL_DEBUG; prints the harness's verdict line. The core comes from tree.sh, so it is always this
# checkout's. Set OUT to a scratch folder; set WRAP to a command prefix if sanitizers need one on this
# machine.
set -u
here=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-/tmp/timelog-beu}
tree=$1; h=$2; shift 2
src=$("$here/tree.sh" "$tree") || exit 1
key=${src##*-}
CF="-std=c17 -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=undefined"
CF="$CF -D_GNU_SOURCE -DTL_DEBUG -I$src/core/include -I$src/core/src"
obj=$OUT/obj-$tree-$key
if [ ! -f "$obj/lib.a" ]; then
    mkdir -p "$obj"
    tip=$OUT/src-tip-$key/core
    tipobj=$OUT/obj-tip-$key
    # A mutant of one .c file reuses the tip's other objects; a mutant header rebuilds all.
    hdr=1; [ "$tree" != tip ] && [ -f "$tipobj/lib.a" ] && diff -rq --exclude='*.c' "$tip" "$src/core" >/dev/null && hdr=0
    for f in $(find "$src/core/src" -name '*.c'); do
        o=$obj/$(basename "$f" .c).o
        rel=${f#$src/core/}
        if [ $hdr = 0 ] && cmp -s "$f" "$tip/$rel"; then
            cp "$tipobj/$(basename "$o")" "$o"
        else
            gcc $CF -c "$f" -o "$o" || exit 1
        fi
    done
    ar rcs "$obj/lib.a" "$obj"/*.o
fi
tag=$(echo "$*" | tr -c 'A-Za-z0-9=_\n' '_')
bin=$OUT/bin-$tree-$key-$h$tag
gcc $CF "$@" -I"$here" "$here/$h.c" "$obj/lib.a" -lpthread -lm -o "$bin" || exit 1
${WRAP:-} "$bin" > "$bin.log" 2>&1
rc=$?
tail -3 "$bin.log"
echo "rc=$rc"
exit $rc
