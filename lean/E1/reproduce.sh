#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
output=$(mktemp)
trap 'rm -f "$output"' EXIT
lake env lean Axioms.lean | tee "$output"
diff -u axioms.txt "$output"
