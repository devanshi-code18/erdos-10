#!/usr/bin/env bash
# E7 (Erdős #10 Lean phase): build and axiom audit.
# Pin: Lean 4.36.0 (lean-toolchain), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (lakefile.toml).
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build
lake env lean Axioms.lean > axioms.txt
python3 - <<'PY'
import re, sys
txt = open("axioms.txt").read()
std = {"propext", "Classical.choice", "Quot.sound"}
# the one allowed native_decide (E2's Heads.lean, Corollary 10.7 at Λ = 16; used only by hu16, heads16_tail)
nd = "Erdos10.E2.Heads.heads_16_min._native.native_decide.ax_1_1"
bad = False
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", txt, re.S):
    name, axs = m.group(1), {a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()}
    extra = axs - std
    # documented native_decide computations of Theorem 10.3's numeric core (E7/FermatData.lean, E7/FD_*.lean):
    # exact fiber counts for q = 3, 5, 17, 257 and the pair checks for the factors of F_6, F_7, F_8
    fermat_ok = all(re.fullmatch(r"E7\.FermatData\.M3_\w+\._native\.native_decide\.ax_[0-9_]+", a) for a in extra) and \
        (name.startswith("E7.FermatData.") or name.startswith("E7.FermatSumProof."))
    if extra and fermat_ok:
        continue
    # documented native_decide runs of E6's head minima (vendored E7/Vendor/Heads*.lean; Corollary 10.7 at
    # Λ = 48, 60, 64, 72, 80, 96; used only by heads<Λ>_tail)
    m6 = re.fullmatch(r"E7\.(?:Tail\.heads|Budget\.no_budget_five_)(48|60|64|72|80|96)(?:_tail)?", name)
    if extra and m6 and all(re.fullmatch(r"Erdos10\.E6\.Heads\.(attained|cert|verify)_" + m6.group(1) +
            r"\._native\.native_decide\.ax_[0-9_]+", a) for a in extra):
        continue
    if extra and not (extra == {nd} and name in {"E7.Tail.hu16", "E7.Tail.heads16_tail", "E7.Budget.no_budget_five_16"}):
        print("NONSTANDARD:", name, extra); bad = True
n = len(re.findall(r"depends on axioms", txt))
print(f"{n} theorems audited")
sys.exit(1 if bad else 0)
PY
if grep -rnw "sorry" --include=*.lean E7/ E7.lean | grep -v "^\s*--"; then echo "SORRY FOUND"; exit 1; fi
echo "OK: standard axioms only (plus the documented native_decide in hu16/heads16_tail, heads<Λ>_tail and in the 10.3 numeric core, E7.FermatData/E7.FermatSumProof)"
