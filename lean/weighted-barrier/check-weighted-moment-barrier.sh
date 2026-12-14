#!/usr/bin/env bash
set -euo pipefail

lake --no-cache build +E5.WeightedMomentBarrier

out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean WeightedMomentBarrierAudit.lean | tee "$out"
python3 - "$out" <<'PY'
import pathlib
import re
import sys

standard = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "weighted_moment_barrier",
    "no_black_box_below_cRH",
    "weighted_moment_barrier_sharp",
    "budget_eventually_of_selberg",
    "no_short_mersenne_powerlist",
}
rows = re.findall(r"'Erdos10\.WeightedBarrier\.([^']+)' depends on axioms:\s*\[([^]]+)\]", pathlib.Path(sys.argv[1]).read_text(), re.S)
assert {name for name, _ in rows} == expected and len(rows) == len(expected), rows
for name, axioms in rows:
    assert {a.strip() for a in axioms.split(',')} == standard, (name, axioms)
print("Headline declarations: exactly the three standard axioms")
PY
lake env leanchecker E5.WeightedMomentBarrier
