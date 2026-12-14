#!/usr/bin/env bash
# Build and axiom audit for cluster E0. Needs elan with leanprover/lean4:v4.36.0 and the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build
lake env lean Axioms.lean | tee axioms.txt
! grep -rn "sorry\|^axiom" ErdosE0/
