#!/usr/bin/env bash
# DA (definition adequacy) branch: every Theorem, Lemma and Corollary in
# theories/DA*.v is closed under the global context (no Admitted, no
# axioms), and the alternative definitions of theories/DADefs.v use none
# of SD v1.0's definitions (scripts/da-indep.py, docs/da-independence-v1.md).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/DA*.v; then
  echo "error: unfinished proof or axiom in theories/DA*.v" >&2
  exit 1
fi

dune build $(for f in theories/DA*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/DA*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/DA*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckDA.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckDA.v")
[ "$n" -ge 20 ] || { echo "error: only $n DA results found" >&2; exit 1; }
check_closed "definition-adequacy" "$tmp/CheckDA.v" -R _build/default/theories FvHttp
finish_checks
python3 scripts/da-indep.py --check docs/da-independence-v1.md
