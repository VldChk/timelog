#!/bin/bash
# run.sh HARNESS FUNCTION [cbmc args]: a CP12 review CBMC proof on this checkout's core, with the
# bounds, pointer, signed and unsigned overflow, conversion, division and unwinding checks. Set CBMC to
# the binary, CAP to a command prefix that caps memory and OUT to a scratch folder for the log. Prints
# the verdict line and the peak memory.
set -u
here=$(cd "$(dirname "$0")" && pwd)
S=${REPO:-$(git -C "$here" rev-parse --show-toplevel)}/core
OUT=${OUT:-/tmp/timelog-beu}
CBMC=${CBMC:-cbmc}
h=$1; fn=$2; shift 2
INC="-I$S/include -I$S/src/internal -I$S/src -I$S/src/storage -I$S/src/query -I$S/src/delta -I$S/src/maint -DTL_DEBUG"
CHECKS="--bounds-check --pointer-check --signed-overflow-check --unsigned-overflow-check --conversion-check --div-by-zero-check --pointer-overflow-check --unwinding-assertions"
tag=$(echo "$*" | tr -c 'A-Za-z0-9=_\n' '_')
mkdir -p "$OUT" || exit 1
log=$OUT/cp12b-${h%.c}-$fn$tag.log
echo "# cbmc $h $INC --function $fn $CHECKS $*" > "$log"
${CAP:-} /usr/bin/time -f "maxrss %MKB" "$CBMC" "$here/$h" $INC --function "$fn" $CHECKS "$@" >> "$log" 2>&1
rc=$?
echo "rc=$rc :: $(grep -E '^\*\* [0-9]+ of [0-9]+ failed|^VERIFICATION|out of memory|PARSING ERROR|CONVERSION ERROR|no body for|maxrss' "$log" | sort | uniq -c | tr '\n' ' ' | tr -s ' ')"
