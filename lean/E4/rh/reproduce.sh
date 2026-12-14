#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build
lake env lean Audit.lean | tee axioms.txt
! grep -v "\[propext, Classical.choice, Quot.sound\]" axioms.txt
! grep -rn "sorry\|^axiom" E4RH
