#!/usr/bin/env bash
# E6 (Erdős #10 Lean, cluster E6): build + axiom audit. Lean 4.36.0, Mathlib fc4f59e5.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build
lake env lean Axioms.lean | tee axioms.txt
if grep -q "sorryAx" axioms.txt; then echo "sorryAx found"; exit 1; fi
echo "native_decide uses (documented in THEOREMS.md):"
grep -o "[A-Za-z0-9_.]*_native\.native_decide\.ax_[0-9_]*" axioms.txt | sort -u
others=$(tr -d '\n' < axioms.txt | grep -o "depends on axioms: \[[^]]*\]" | sed 's/depends on axioms: \[//; s/\]//' | tr ',' '\n' | tr -d ' ' \
  | grep -v -e '^propext$' -e '^Classical.choice$' -e '^Quot.sound$' -e '_native.native_decide.ax' | sort -u || true)
if [ -n "$others" ]; then echo "NONSTANDARD AXIOMS FOUND: $others"; else echo "axioms: standard + documented native_decide only"; fi
grep -rn "sorry" E6/ && { echo "sorry found"; exit 1; } || echo "no sorry"
