#!/bin/bash
ulimit -s unlimited 2>/dev/null || ulimit -s 1048576
# lean_batch.sh n1 n2 ... : one module per exception (Exc_<n>.lean), compiled in parallel, then an axiom audit
cd /tmp/f4/leanwork
LEAN=/tmp/f4/lean/lean-4.10.0-linux/bin/lean; export LEAN_PATH=/tmp/f4/leanwork:/tmp/f4/lean/lean-4.10.0-linux/lib/lean
for n in "$@"; do [ -f Exc_$n.lean ] || python3 gen_lean.py Exc_$n $n 2>> gen.log; done
printf '%s\n' "$@" | xargs -P 8 -I{} sh -c "[ -f Exc_{}.olean ] || { /usr/bin/time -f '%e s Exc_{}' $LEAN --trust=0 -D warningAsError=true -o Exc_{}.olean Exc_{}.lean > Exc_{}.out 2>&1 || echo FAIL {}; }"
{ for n in "$@"; do echo "import Exc_$n"; done
  for n in "$@"; do echo "#print axioms Erdos10.F4.Exc_$n.needs_four_$((n+1))"; done; } > AuditF4.lean
$LEAN --trust=0 AuditF4.lean | tee axioms_f4.txt
grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.ofReduce' axioms_f4.txt && echo "UNEXPECTED AXIOM" || echo "axiom audit clean"
