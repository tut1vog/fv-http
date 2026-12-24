#!/usr/bin/env bash
# SC (Semantic Correspondence) branch, docs/sc-i-v1.md, docs/sc-ii-v1.md and docs/sc-iii-v1.md:
# - every Theorem, Lemma and Corollary in theories/SC*.v is closed under the
#   global context (no Admitted, no axioms);
# - the sc-count marker of docs/sc-iii-v1.md matches the files.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/SC*.v; then
  echo "error: unfinished proof or axiom in theories/SC*.v" >&2
  exit 1
fi

dune build $(for f in theories/SC*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/SC*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/SC*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckSC.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckSC.v")
files=$(for f in theories/SC*.v; do basename "${f%.v}"; done | tr '\n' ' ' | sed 's/ $//')
grep -qF "<!-- sc-count: $files = $n -->" docs/sc-iii-v1.md ||
  { echo "error: docs/sc-iii-v1.md needs <!-- sc-count: $files = $n -->" >&2; exit 1; }
echo "sc-count: $n results in $files"
check_closed "semantic-correspondence" "$tmp/CheckSC.v" -R _build/default/theories FvHttp

finish_checks
