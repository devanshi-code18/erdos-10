#!/usr/bin/env bash
# Build cluster E2 and print the axiom audit. Lean 4.36.0 + Mathlib fc4f59e5 (lake-manifest.json).
# The legacy F4 certificates Exc_* take ~25 min each (Exc_2251772613973305: ~1 h, ~23 GB RAM);
# set E2_SKIP_EXC=1 to skip them. Theorem 5.8's chunks (E2.S58.*) take ~3.2 h; E2_SKIP_S58=1 skips them.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake exe cache get
lake build E2 Vendor Erdos10 Applications FiniteCertificate ExplicitExceptions FirstFour CoprimeRemainders \
  F4Generic F4Prime F4Kernel F4Chunks
if [[ "${E2_SKIP_EXC:-0}" != 1 ]]; then
  for f in legacy/Exc_*.lean; do m=$(basename "$f" .lean); lake build "$m"; done
  lake env lean AxiomsF4.lean | tee axioms_f4.txt
fi
lake env lean Axioms.lean | tee axioms.out
diff -u axioms.txt axioms.out
# Join each `#print axioms` entry onto one line; only the whitelisted theorems may use
# native_decide (their auxiliary `..._native.native_decide.ax_*` axiom); see THEOREMS.md.
awk '/^\x27/{if (e) print e; e=$0; next} {e=e" "$0} END{print e}' axioms.out > axioms.joined
if grep -E 'sorryAx|ofReduceBool|ofReduceNat|trustCompiler|native_decide' axioms.joined \
    | grep -vE "^'Erdos10\.E2\.(Heads\.heads_16|DeltaBounds\.prop_fixed_delta|DeltaBounds\.prop_fixed_delta_E1|PPower\.cong_ppower|PPower\.cong_ppower_of|PPower\.base_two_sum)' |^'Erdos10\.E6\.Heads\.heads_(48|60|64|72|80|96)' " | grep -q .; then
  echo "unexpected axiom" >&2; exit 1
fi
# Theorem 5.8 witnesses and minimality rescans: ~3.2 h on 3 cores (24 kernel chunks, 18 native
# chunks); set E2_SKIP_S58=1 to skip.
if [[ "${E2_SKIP_S58:-0}" != 1 ]]; then
  lake build E2.S58.Final
  lake env lean Axioms58.lean | tee axioms58.out
  diff -u axioms58.txt axioms58.out
  awk '/^\x27/{if (e) print e; e=$0; next} {e=e" "$0} END{print e}' axioms58.out > axioms58.joined
  if grep -E 'sorryAx|ofReduceBool|ofReduceNat|trustCompiler|native_decide' axioms58.joined \
      | grep -vE "^'Erdos10\.E2\.BPSW\.(rz_all|rw_all|sparse58|sparse_witnesses)' " | grep -q .; then
    echo "unexpected axiom (5.8)" >&2; exit 1
  fi
fi
echo "E2: all checked"
