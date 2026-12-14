#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake --no-cache build +E6.SignedGRHDensity +E6.SignedModelFourier
lake env lean SignedGRHDensityAudit.lean
