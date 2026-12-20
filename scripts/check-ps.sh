#!/usr/bin/env bash
# PS (protocol security) branch: every Theorem, Lemma and Corollary in
# theories/PS*.v is closed under the global context (no Admitted, no
# axioms).  docs/ps-v1.md.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/PS*.v; then
  echo "error: unfinished proof or axiom in theories/PS*.v" >&2
  exit 1
fi

dune build $(for f in theories/PS*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/PS*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/PS*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckPS.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckPS.v")
[ "$n" -ge 20 ] || { echo "error: only $n PS results found" >&2; exit 1; }
check_closed "protocol-security" "$tmp/CheckPS.v" -R _build/default/theories FvHttp
finish_checks
