#!/usr/bin/env bash
set -euo pipefail

lake --no-cache build +E6.FixedGRHConsequences +E6.FixedExplicitGRH +E6.FixedExplicitCertified
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean FixedExplicitGRHAudit.lean | tee "$out"
python3 - "$out" <<'PY'
import pathlib
import re
import sys

std = {"propext", "Classical.choice", "Quot.sound"}
a = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]+)\]", pathlib.Path(sys.argv[1]).read_text(), re.S)
rows = {n: {x.strip() for x in b.split(',')} for n, b in a}
assert len(a) == len(rows) == 17, rows
cap = rows.pop("Erdos10.Delta10.DeltaK10_le")
assert std <= cap and len(cap-std) == 9, cap
for n in ("thm_fixed_explicit_grhLean_cert", "cor_fixed_classes_grhLean_cert"):
    assert rows.pop("Erdos10.Explicit.Signed." + n) == cap, n
assert all(axioms == std for axioms in rows.values()), rows
print("Fourteen cap-parametric declarations: exactly the three standard axioms")
print("Both certified wrappers inherit the same nine existing DeltaK10 certificate axioms")
print("All six numerical rows type-checked")
PY
lake env leanchecker E6.FixedGRHConsequences
lake env leanchecker E6.FixedExplicitGRH
lake env leanchecker E6.FixedExplicitCertified
printf 'All three headline modules passed leanchecker\n'
