#!/usr/bin/env bash
set -euo pipefail

lake --no-cache build +E5.TiltPNTGRH +E5.TiltAdditiveGRH
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean TiltPNTGRHAudit.lean | tee "$out"
python3 - "$out" <<'PY'
import pathlib
import re
import sys

std = {"propext", "Classical.choice", "Quot.sound"}
a = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]+)\]", pathlib.Path(sys.argv[1]).read_text(), re.S)
rows = {n: {x.strip() for x in b.split(',')} for n, b in a}
assert len(a) == len(rows) == 9, rows
certs = set()
for name in ("E5.certF_ok", "E5.certG_ok"):
    axioms = rows.pop(name)
    axiom = name + "._native.native_decide.ax_1_1"
    assert axioms == std | {axiom}, (name, axioms)
    certs.add(axiom)
for name in ("E5.lemmaGcharRestricted_of_twists", "E5.lemmaGcharRestricted_grhLean", "E5.lemmaGRestricted_grhLean"):
    assert rows.pop(name) == std, (name, rows)
assert set(rows) == {"E5.thm_A3_grhLean", "E5.thm_A3c_grhLean", "E5.cor_6_15_v24_grhLean", "E5.cor_6_16_GRH_grhLean"}
assert all(x == std | certs for x in rows.values()), rows
print("Restricted analytic bridge: only the standard three axioms")
print("All four wrappers inherit exactly these original certificate axioms:")
for name in sorted(certs):
    print(name)
PY
lake env leanchecker E5.TiltAdditiveGRH
lake env leanchecker E5.TiltPNTGRH
printf 'Both tilt modules passed leanchecker\n'
