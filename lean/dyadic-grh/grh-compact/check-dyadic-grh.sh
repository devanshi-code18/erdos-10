#!/usr/bin/env bash
# Build and audit the theorem on the toolchain and dependency revisions in this directory.
set -euo pipefail
cd "$(dirname "$0")"
lake build +DyadicGRH.Main
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean -DautoImplicit=false FinalAudit.lean | tee "$out"
awk '
  !/\[propext, Classical.choice, Quot.sound\]/ { bad = 1 }
  /^\x27DyadicGRH.carryBound_02347\x27 depends on axioms:/ { found = 1 }
  END { exit bad || !found || NR != 7 }
' "$out"
