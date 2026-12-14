#!/usr/bin/env bash
# Lean 4.36.0 + Mathlib fc4f59e5 (pinned in lean-toolchain / lake-manifest.json)
set -euo pipefail
command -v lake >/dev/null || { curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | bash -s -- -y --default-toolchain none; export PATH=$HOME/.elan/bin:$PATH; }
lake exe cache get
lake build
lake env lean Audit.lean | tee axioms.txt
if grep -v "\[propext, Classical.choice, Quot.sound\]" axioms.txt; then echo "UNEXPECTED AXIOMS"; exit 1; fi
grep -rn "sorry" E4/ && { echo "SORRY FOUND"; exit 1; } || echo "OK: no sorry, standard axioms only"
