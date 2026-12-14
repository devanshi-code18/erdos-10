#!/bin/bash
# compile one D module: $1 = d
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
s=$(date +%s.%N)
if lake env lean -o .lake/build/lib/lean/E9/R2/D$1.olean -i .lake/build/lib/lean/E9/R2/D$1.ilean E9/R2/D$1.lean > logs/D$1.log 2>&1; then st=OK; else st=FAIL; fi
e=$(date +%s.%N)
echo "D$1 $st $(echo "$e - $s" | bc)" >> logs/summary.txt
