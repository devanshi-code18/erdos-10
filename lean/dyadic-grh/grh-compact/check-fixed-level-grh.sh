#!/usr/bin/env bash
set -euo pipefail

lake --no-cache build +E5.Fixed.GRHLean
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean FixedLevelGRHAudit.lean | tee "$out"
python3 - "$out" <<'PY'
import pathlib
import re
import sys

standard = {"propext", "Classical.choice", "Quot.sound"}
a = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]+)\]", pathlib.Path(sys.argv[1]).read_text(), re.S)
rows = {n: {x.strip() for x in b.split(',')} for n, b in a}
assert len(a) == len(rows) == 11, rows
for rate in ("05", "06", "07", "072", "08", "073"):
    name = f"E5.boxes{rate}_ok"
    axioms = rows.pop(name)
    assert axioms == standard | {name + "._native.native_decide.ax_1_1"}, (name, axioms)
for name in ("E5.grhSup_of_selection", "E5.grhSup_fixedResidual"):
    assert rows.pop(name) == standard, name
assert set(rows) == {
    "E5.prop_8_10_consequently",
    "E5.prop_8_10_consequently_of_selection",
    "E5.prop_8_10_consequently_grhLean",
}, rows
cert = "E5.boxes073_ok._native.native_decide.ax_1_1"
assert all(axioms == standard | {cert} for axioms in rows.values()), rows
print("Localized sup bound: only the standard three axioms")
print("Each level-set consequence inherits exactly " + cert)
PY
lake env leanchecker E5.Fixed.GRHLean
printf 'Level-set module passed leanchecker\n'
