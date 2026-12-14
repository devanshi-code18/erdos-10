#!/bin/bash
# extend the both-codes range: chunk by chunk from 2^50 + 2^46, G1 then G2 on GPU 0
C=$((1<<44)); S=$(( (1<<50) + (1<<46) ))
for k in $(seq 0 40); do
  a=$((S + k*C)); b=$((a + C))
  for code in g1 g2; do
    f=/tmp/f4/prod/${code}x_${a}_${b}
    [ -s $f.log ] && grep -q exceptions= $f.log && continue
    /tmp/f4/$code/${code}_prod $a $b 20 0 > $f.txt 2> $f.log
  done
done
