#!/usr/bin/env bash
# Build the no-hypotheses theorem and reject unexpected axiom dependencies.
set -euo pipefail
cd "$(dirname "$0")"
lake build +DyadicGRH.MarkovMain
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean -DautoImplicit=false MarkovFinalAudit.lean | tee "$out"
awk '
  !/\[propext, Classical.choice, Quot.sound\]/ { bad = 1 }
  /^\x27DyadicGRH.carryBound_023460702\x27 depends on axioms:/ { exact = 1 }
  /^\x27DyadicGRH.carryBound_0234608\x27 depends on axioms:/ { round = 1 }
  END { exit bad || !exact || !round || NR != 10 }
' "$out"
