#!/usr/bin/env bash
# Build and audit Prop 6.16 (cluster E2) on the grh-lean pin of this directory
# (Lean 4.35.0, Mathlib 56a00585, PrimeNumberTheoremAnd a4fb6989), with no hypotheses.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build +E2.GRHLean
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean -DautoImplicit=false E2Audit616.lean | tee "$out"
diff -u e2-616-axioms.txt "$out"
awk '
  !/\[propext, Classical.choice, Quot.sound\]/ { bad = 1 }
  END { exit bad || NR != 9 }
' "$out"
echo "E2 6.16: all checked"
