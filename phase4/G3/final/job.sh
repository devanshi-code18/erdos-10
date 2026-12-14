#!/bin/bash
# job.sh K H setname seed sweeps rounds
K=$1; H=$2; S=$3; seed=$4; sw=${5:-6}; rd=${6:-10}
d=runs/K${K}_H${H}_${S}_s$seed; mkdir -p $d; cd $d
r0=$(../../cov $K $H ../../sets/$S.txt 0 0 $seed | sed 's/.*uncovered_final=[0-9]* (\([0-9.]*\)).*/\1/')
r1=$(../../cov $K $H ../../sets/$S.txt 3 $sw $seed $rd 2>/dev/null)
echo "K=$K H=$H set=$S seed=$seed random=$r0 :: $r1"
