#!/bin/bash
# Implementation A over dyadic intervals [2^k, 2^(k+1)), k = $1 .. $2-1
cd ~/erdos10/A07
for k in $(seq $1 $(($2-1))); do
  lo=$((1<<k)); hi=$((1<<(k+1)))
  /usr/bin/time -f "%e s wall %U s user" src/fwd $lo $hi 2 18 ${3:-120} 24 > runs/A_E2_k$k.txt 2> runs/A_E2_k$k.log
done
