#!/usr/bin/env bash
# HF (HTTP Formalization) branch, docs/hf-i-a-v1.md, hf-i-b-v1.md, hf-i-c-v1.md,
# hf-i-d-v1.md, hf-ii-a-v1.md, hf-ii-b-v1.md, hf-ii-c-v1.md,
# hf-ii-d-v1.md, hf-ii-e-v1.md, hf-iii-a-v1.md, hf-iii-b-v1.md, hf-iii-c-v1.md,
# hf-iii-d-v1.md:
# - every Theorem, Lemma, Corollary and Example in theories/HF*.v is closed
#   under the global context (no Admitted, no axioms);
# - the whole import closure of the HF files is the RFC layer: no security
#   notion, TD, implementation model or Profile v1-v3 (HF principle 3);
# - the hf-count marker of the current HF report (docs/hf-*.md) matches the files.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/HF*.v; then
  echo "error: unfinished proof or axiom in theories/HF*.v" >&2
  exit 1
fi

tmp=$(mktemp -d)
python3 scripts/hf-trace.py --require erratum --require keyword --require section --rocq "$tmp/CheckTrace.v"
python3 scripts/hf-review.py --strict
python3 scripts/test_hf_abnf.py
python3 scripts/test_hf_trace.py
python3 scripts/test_hf_review.py
python3 scripts/hf-entries.py --self-test
python3 scripts/hf-entries.py --rocq "$tmp/CheckEntries.v"
python3 scripts/hf-imports.py --self-test
python3 scripts/hf-imports.py

dune build $(for f in theories/HF*.v; do echo "./${f%.v}.vo"; done)
rocq c -R _build/default/theories FvHttp "$tmp/CheckTrace.v" > "$tmp/CheckTrace.log"
echo "hf-trace: $(grep -c '^Check ' "$tmp/CheckTrace.v") linked declarations checked by Rocq"
rocq c -R _build/default/theories FvHttp "$tmp/CheckEntries.v" > "$tmp/CheckEntries.log"
{
  echo "From FvHttp Require $(for f in theories/HF*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/HF*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary|Example) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckHF.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckHF.v")
files=$(for f in theories/HF*.v; do basename "${f%.v}"; done | tr '\n' ' ' | sed 's/ $//')
grep -qF "<!-- hf-count: $files = $n -->" docs/hf-*.md ||
  { echo "error: a docs/hf-*.md report needs <!-- hf-count: $files = $n -->" >&2; exit 1; }
echo "hf-count: $n results in $files"
check_closed "http-formalization" "$tmp/CheckHF.v" -R _build/default/theories FvHttp

finish_checks
