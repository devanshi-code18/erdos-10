#!/bin/bash
# Implementation B over dyadic intervals [2^k, 2^(k+1)), k = $1 .. $2-1 ; threads $3
cd ~/erdos10/A07
for k in $(seq $1 $(($2-1))); do
  lo=$((1<<k)); hi=$((1<<(k+1)))
  /usr/bin/time -f "%e s wall %U s user" python3 src/bwd.py $lo $hi 21 24 ${3:-150} > runs/B_E2_k$k.txt 2> runs/B_E2_k$k.log
done
