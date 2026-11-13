#!/bin/bash
# cbmc.sh TREE HARNESS TIMEOUT [-DNAME=V ... cbmc args]: CBMC on HARNESS.c and the core sources it
# needs (FILES below), from tree.sh's copy of this checkout's core with TREE planted, with every built-in
# check the cp12-b proofs used but the conversion and unsigned-overflow ones (the hash and size code
# wraps on purpose). Set CBMC to the binary and CAP to a command prefix that caps memory. Prints the
# verdict line and the peak memory.
set -u
here=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-/tmp/timelog-beu}
CBMC=${CBMC:-cbmc}
tree=$1; h=$2; tmo=$3; shift 3
src=$("$here/tree.sh" "$tree")/core || exit 1
case $h in
  iv_harness) FILES="internal/tl_intervals.c internal/tl_alloc.c" ;;
  filter_harness) FILES="query/tl_filter.c internal/tl_intervals.c" ;;
  mem_harness) FILES="delta/tl_memtable.c delta/tl_memrun.c delta/tl_ooorun.c delta/tl_flush.c
      delta/tl_memview.c storage/tl_segment.c storage/tl_page.c internal/tl_intervals.c
      internal/tl_recvec.c internal/tl_seqvec.c internal/tl_heap.c internal/tl_alloc.c internal/tl_sync.c" ;;
  *) echo "no file list for $h"; exit 2 ;;
esac
paths=""
for f in $FILES; do paths="$paths $src/src/$f"; done
tag=$(echo "$*" | tr -c 'A-Za-z0-9=_\n' '_')
log=$OUT/cbmc-$tree-$h$tag.log
CHECKS="--bounds-check --pointer-check --signed-overflow-check --div-by-zero-check --pointer-overflow-check --unwinding-assertions"
echo "# cbmc $h.c $FILES --function harness $CHECKS $* on $src" > "$log"
${CAP:-} timeout "$tmo" /usr/bin/time -f "maxrss %MKB" "$CBMC" "$here/$h.c" $paths -I"$here" -I"$src/include" -I"$src/src" \
    -DTL_DEBUG -D_GNU_SOURCE --function harness $CHECKS --sat-solver cadical "$@" >> "$log" 2>&1
rc=$?
echo "rc=$rc :: $(grep -E '^\*\* [0-9]+ of [0-9]+ failed|^VERIFICATION|out of memory|no body for|PARSING ERROR|CONVERSION ERROR|maxrss' "$log" | sort | uniq -c | tr '\n' ' ' | tr -s ' ')"
