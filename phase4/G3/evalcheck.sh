#!/bin/bash
# for each C run dir: re-evaluate resid.out with the python code; print C final and py eval
d=$1; K=$(echo $d | sed 's/.*K\([0-9]\)_H.*/\1/'); H=$(echo $d | sed 's/.*_H\([0-9]*\)_.*/\1/'); S=$(echo $d | sed 's/runs\/K[0-9]_H[0-9]*_\(.*\)_s[0-9]*/\1/')
py=$(cd $d && python3 ../../cov.py $K $H ../../sets/$S.txt 2 0 0 resid.out | sed 's/.*uncovered_final=\([0-9]*\).*/\1/')
c=$(cd $d && ../../cov $K $H ../../sets/$S.txt 2 0 0 resid.out | sed 's/.*uncovered_final=\([0-9]*\).*/\1/')
echo "$d C=$c py=$py $([ "$c" == "$py" ] && echo MATCH || echo MISMATCH)"
