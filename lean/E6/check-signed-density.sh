#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake --no-cache build +E6.SignedMain
lake env lean SignedAudit.lean
if [[ ${1:-} == --certified ]]; then
  lake --no-cache build +E6.SignedCertified
  lake env lean SignedCertifiedAudit.lean
fi
