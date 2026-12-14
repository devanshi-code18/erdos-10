#!/bin/bash
# run.sh CODE DEV LO HI CHUNK : runs CODE (g1|g2) on [LO,HI) in chunks, one result+log file per chunk, skips finished chunks
CODE=$1; DEV=$2; LO=$3; HI=$4; CH=$5
BIN=/tmp/f4/$CODE/${CODE}_prod
for ((a=LO; a<HI; a+=CH)); do
  b=$((a+CH)); f=/tmp/f4/prod/${CODE}_${a}_${b}
  if [ -s $f.log ] && grep -q exceptions= $f.log; then continue; fi
  $BIN $a $b 20 $DEV > $f.txt 2> $f.log
done
echo done $CODE $LO $HI
