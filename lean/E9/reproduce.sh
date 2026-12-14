#!/usr/bin/env bash
# E9 (Erdős #10 Lean certificates): build and axiom audit.
# Pin: Lean 4.36.0 (lean-toolchain), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (lakefile.toml).
# Memory: each E9/R2/D<d> module needs about 4 GB; E9/PeelMain about 21 GB; E9/CoreMain runs the
# precompiled core evaluator (E9Fast, `precompileModules`) under native_decide: 38 min, 1 core, 2.7 GB.
# On a 32 GB machine use gen/night_build.sh (bounded parallelism) instead of a plain `lake build`.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" lake build
lake env lean Axioms.lean | tee axioms.txt
# Allowed: [propext, Classical.choice, Quot.sound]; under CoreMain additionally the auxiliary axiom of
# the one native_decide, Erdos10.E9.CoreMain.core_ok._native.native_decide.ax_1_1.
python3 - <<'PY'
import re, sys
s = open('axioms.txt').read()
entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", s, re.S)
std = {'propext', 'Classical.choice', 'Quot.sound'}
nat = 'Erdos10.E9.CoreMain.core_ok._native.native_decide.ax_1_1'
bad = []
for name, ax in entries:
    extra = {a.strip() for a in ax.split(',') if a.strip()} - std
    if extra and not (name.startswith('Erdos10.E9.CoreMain.') and extra == {nat}):
        bad.append((name, sorted(extra)))
if len(entries) != s.count('depends on axioms') or bad:
    print('AXIOM AUDIT FAILED', bad); sys.exit(1)
print('axiom audit OK:', len(entries), 'declarations')
PY
if grep -rn "sorry" E9/ E9Fast/ E9.lean; then echo "SORRY FOUND"; exit 1; fi
if grep -rln "by native_decide" E9/ E9Fast/ | grep -v "^E9/CoreMain.lean$"; then echo "UNEXPECTED native_decide"; exit 1; fi
echo "OK"
