#!/usr/bin/env bash
set -euo pipefail

lake --no-cache build +E6.PRWindow +E6.PRWindowCertified
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean PRWindowAudit.lean | tee "$out"
python3 - "$out" <<'PY'
import pathlib
import re
import sys

standard = {"propext", "Classical.choice", "Quot.sound"}
a = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]+)\]", pathlib.Path(sys.argv[1]).read_text(), re.S)
rows = {n: {x.strip() for x in b.split(',')} for n, b in a}
assert len(a) == len(rows) == 9, rows
cap = rows.pop("Erdos10.Delta10.DeltaK10_le")
cert = rows.pop("Erdos10.Explicit.Signed.x3_k10_density_grhLean_cert")
assert cert == cap and standard <= cap and len(cap-standard) == 9, (cert, cap)
assert all(axioms == standard for axioms in rows.values()), rows
print("Seven cap-parametric declarations use exactly the standard axioms")
print("Certified corollary inherits exactly the nine existing DeltaK10 certificate axioms")
PY
lake env leanchecker E6.PRWindow
lake env leanchecker E6.PRWindowCertified
printf 'Both headline modules passed leanchecker\n'
