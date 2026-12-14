#!/usr/bin/env bash
# E3 (Erdős #10): build and axiom audit. Needs elan (Lean v4.36.0, see lean-toolchain) and network or a Mathlib cache.
# The E0 package (lean/E0 of the project repository) must sit next to this directory as ../E0: it supplies
# Mertens (proved), the statements of BGK, Bourgain–Chang (two-prime), polynomial BSG and Brun–Titchmarsh,
# and the bridges for (5) and the atom lemma.
set -euo pipefail
cd "$(dirname "$0")"
test -f ../E0/lakefile.toml || { echo "missing ../E0 (the E0 package)"; exit 1; }
test -f ../E0/ErdosE0/HeadLawZM.lean || { echo "../E0 is too old: needs the head law (ErdosE0/HeadLawZM.lean)"; exit 1; }
grep -q "v4.36.0" lean-toolchain || { echo "lean-toolchain is not Lean v4.36.0"; exit 1; }
lake exe cache get
lake build
lake env lean scripts/Axioms.lean > axioms.txt
cat axioms.txt
# Every audited declaration depends on the standard axioms only (no sorryAx, no new axioms).
bad=$(grep "depends on axioms" axioms.txt | sed 's/.*depends on axioms: \[\(.*\)\]/\1/' | tr ',' '\n' \
  | sed 's/^ *//' | grep -v -x -e propext -e Classical.choice -e Quot.sound || true)
if [ -n "$bad" ]; then echo "non-standard axioms: $bad"; exit 1; fi
if grep -rnw "sorry" E3/; then echo "sorry found"; exit 1; fi
echo "audit ok: standard axioms only, no sorry"
