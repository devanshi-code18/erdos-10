#!/usr/bin/env bash
set -euo pipefail

proof_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if (( $# )); then
    lean_bin=$(command -v -- "$1")
else
    lean_bin=$(command -v lean)
fi
if [[ "$lean_bin" != /* ]]; then
    lean_bin="$(pwd)/$lean_bin"
fi
work=$(mktemp -d)
clean() {
    cd -- "$proof_dir"
    for file in Erdos10.lean Applications.lean FiniteCertificate.lean ExplicitExceptions.lean FirstFour.lean CoprimeRemainders.lean Audit.lean \
        Erdos10.olean Applications.olean FiniteCertificate.olean ExplicitExceptions.olean FirstFour.olean CoprimeRemainders.olean axioms.txt; do
        if [[ -f "$work/$file" ]]; then
            rm -- "$work/$file"
        fi
    done
    rmdir -- "$work"
}
trap clean EXIT
cp "$proof_dir"/{Erdos10,Applications,FiniteCertificate,ExplicitExceptions,FirstFour,CoprimeRemainders,Audit}.lean "$work/"
cd "$work"
export LEAN_PATH="$work"

"$lean_bin" --version
for module in Erdos10 Applications FiniteCertificate ExplicitExceptions FirstFour CoprimeRemainders; do
    "$lean_bin" --trust=0 -D warningAsError=true -o "$module.olean" "$module.lean"
    printf 'Checked %s.lean\n' "$module"
done
"$lean_bin" --trust=0 -D warningAsError=true Audit.lean | tee axioms.txt
if grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.ofReduce' axioms.txt; then
    printf 'Unexpected admitted or externally evaluated axiom\n' >&2
    exit 1
fi
