#!/usr/bin/env bash
# HS (HTTP Standard Safety) branch, docs/hs-v1.md:
# - every Theorem, Lemma and Corollary in theories/HS*.v is closed under the
#   global context (no Admitted, no axioms);
# - the HS files import no Profile v1-v3, TD, PC or implementation-model
#   module directly (HS principle 1: no Profile, no implementation);
# - the hs-count marker of docs/hs-v1.md matches the files.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/HS*.v; then
  echo "error: unfinished proof or axiom in theories/HS*.v" >&2
  exit 1
fi

# Direct imports: the RFC layer, the RFC writer and the frozen SD carrier only.
bad=$(grep -hE '^From FvHttp Require' theories/HS*.v | tr ' .' '\n\n' |
  grep -E '^(P3|ProfileV|Profile[A-Z]|TD|PC|Ngx|Hap|Pingora|Curl|Envoy|Go[A-Z]|Apache|Tomcat|Llhttp|Node)' || true)
[ -z "$bad" ] || { echo "error: HS files import $bad" >&2; exit 1; }

dune build $(for f in theories/HS*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/HS*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/HS*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckHS.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckHS.v")
total=$(cat theories/HS*.v | grep -cE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' || true)
files=$(for f in theories/HS*.v; do basename "${f%.v}"; done | tr '\n' ' ' | sed 's/ $//')
grep -qF "<!-- hs-count: $files = $total -->" docs/hs-v1.md ||
  { echo "error: docs/hs-v1.md needs <!-- hs-count: $files = $total -->" >&2; exit 1; }
echo "hs-count: $n results in $files"
check_closed "http-standard-safety" "$tmp/CheckHS.v" -R _build/default/theories FvHttp
finish_checks
