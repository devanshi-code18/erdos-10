#!/usr/bin/env bash
# Memory-bounded build of lean/E9 (for a 32 GB machine): modules compiled in dependency order with
# a fixed number of parallel jobs, then the core evaluation and the axiom audit.
set -euo pipefail
cd "$(dirname "$0")/.."
J="${J:-4}"
O=.lake/build/lib/lean
mkdir -p $O/E9/R2 logs
lake exe cache get
lake build E9Fast
DYN=$(ls $O/*E9Fast*.so | head -1)
c() { lake env lean --load-dynlib="$DYN" -o $O/$1.olean -i $O/$1.ilean $1.lean; }
c E9/Pock; c E9/R2Gen
ls E9/R2/ | sed 's/D//; s/.lean//' | sort -n | xargs -P "$J" -I{} sh -c \
  'lake env lean -o '$O'/E9/R2/D{}.olean -i '$O'/E9/R2/D{}.ilean E9/R2/D{}.lean > logs/D{}.log 2>&1 || echo FAIL {}'
c E9/R2All; c E9/Atom; c E9/Three; c E9/Peel; c E9/PeelData
c E9/PeelMain          # about 5 min, 21 GB
c E9/CoreSpec; c E9/CoreAlg
time c E9/CoreMain     # native_decide on the precompiled evaluator (38 min, 2.7 GB)
c E9
lake env lean --load-dynlib="$DYN" Axioms.lean | tee axioms.txt
