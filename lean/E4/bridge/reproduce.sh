#!/usr/bin/env bash
# Rebuild E4 + rh on grh-lean's pin (Lean v4.35.0, Mathlib 56a00585, PNT+ a4fb698) and discharge
# RiemannHypothesis with grh-lean's proof.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/.." && pwd)
WORK=${WORK:-/tmp/e4-bridge}
mkdir -p "$WORK"; cd "$WORK"
[ -d grh-lean ] || git clone https://github.com/lsernau/grh-lean
cd grh-lean && git checkout 72fead102f663d5c7a407964a13dc0cf9d977207
cd grh-compact
mkdir -p src/e4/E4 src/e4/E4RH
cp "$ROOT"/E4/*.lean src/e4/E4/ && cp "$ROOT"/E4.lean src/e4/
cp "$ROOT"/rh/E4RH/*.lean src/e4/E4RH/ && cp "$ROOT"/rh/E4RH.lean src/e4/
cp "$HERE"/E4Bridge.lean "$HERE"/E4BridgeRH.lean "$HERE"/BridgeAudit.lean src/e4/
(cd .. && git apply "$HERE/lakefile.patch")
cp "$HERE/lake-manifest.json" lake-manifest.json   # pins PNT+ a4fb698 and its dependencies
lake exe cache get
lake build E4BridgeRH          # grh-lean itself: ~40 min on 10 threads
lake env lean src/e4/BridgeAudit.lean | tee "$HERE/axioms.txt"
! grep -v "\[propext, Classical.choice, Quot.sound\]" "$HERE/axioms.txt"
