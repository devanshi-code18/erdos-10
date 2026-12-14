#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake --no-cache build +E6.SignedWitnessGRHLean +E6.SignedWitnessCertifiedAP +E6.SignedRepeatFinal
{
  lake env lean WitnessAnalyticAudit.lean
  lake env lean SignedWitnessAuditAP.lean
  lake env lean SignedWitnessAudit.lean
} | tee signed-witnesses-audit.txt
python3 verify-signed-witness-audit.py signed-witnesses-audit.txt
