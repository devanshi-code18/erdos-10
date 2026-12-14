#!/bin/bash
# run2.sh CODE DEV LO HI CHUNK [rev] : like run.sh, but claims chunks with mkdir locks and can go in reverse;
# skips chunks already finished by any runner (files CODE_* or CODE r_*)
CODE=$1; DEV=$2; LO=$3; HI=$4; CH=$5; REV=${6:-0}
BIN=/tmp/f4/$CODE/${CODE}_prod
chunks=(); for ((a=LO; a<HI; a+=CH)); do chunks+=($a); done
if [ "$REV" = 1 ]; then chunks=($(printf '%s\n' "${chunks[@]}" | sort -rn)); fi
for a in "${chunks[@]}"; do
  b=$((a+CH)); f=/tmp/f4/prod/${CODE}_${a}_${b}; r=/tmp/f4/prod/${CODE}r_${a}_${b}
  if [ -s $f.log ] && grep -q exceptions= $f.log; then continue; fi
  if [ -s $r.log ] && grep -q exceptions= $r.log; then continue; fi
  if pgrep -f "${CODE}_prod $a $b" > /dev/null; then continue; fi
  mkdir $r.lock 2>/dev/null || continue
  $BIN $a $b 20 $DEV > $r.txt 2> $r.log
done
echo done $CODE $LO $HI
