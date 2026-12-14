#!/usr/bin/env bash
# Reproduce the F4 Lean checks. Usage: bash check_f4.sh /path/to/lean (Lean 4.10.0) /path/to/erdos-10/lean
set -euo pipefail
LEAN=${1:-$(command -v lean)}; REPO=${2:-../../lean}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
cp "$REPO"/{Erdos10,Applications,FiniteCertificate,ExplicitExceptions}.lean "$here"/F4Generic.lean "$here"/F4Prime.lean "$here"/F4Kernel.lean "$here"/F4Chunks.lean "$here"/Exc_*.lean "$work/"
cd "$work"; export LEAN_PATH="$work:$(dirname "$(dirname "$LEAN")")/lib/lean"
"$LEAN" --version
for m in Erdos10 Applications FiniteCertificate ExplicitExceptions F4Generic F4Prime F4Kernel F4Chunks; do
  "$LEAN" --trust=0 -D warningAsError=true -o $m.olean $m.lean; echo "Checked $m.lean"; done
ulimit -s unlimited 2>/dev/null || true
for f in Exc_*.lean; do m=${f%.lean}; /usr/bin/time -f "%e s $m" "$LEAN" --trust=0 -D warningAsError=true -o $m.olean $f; done
{ for f in Exc_*.lean; do echo "import ${f%.lean}"; done
  for f in Exc_*.lean; do n=${f#Exc_}; n=${n%.lean}; echo "#print axioms Erdos10.F4.Exc_$n.needs_four_$((n+1))"; done; } > AuditF4.lean
"$LEAN" --trust=0 AuditF4.lean | tee axioms.txt
if grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.ofReduce' axioms.txt; then echo "Unexpected axiom" >&2; exit 1; fi
echo "F4 Lean certificates: all checked"
