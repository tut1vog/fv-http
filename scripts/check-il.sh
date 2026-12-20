#!/usr/bin/env bash
# IL (interoperability language) branch: every Theorem, Lemma and
# Corollary in theories/IL*.v is closed under the global context (no
# Admitted, no axioms; in particular no functional or propositional
# extensionality: languages are compared with lequiv, families with
# pointwise equality); the SD v1.0 sources are unchanged; the theorem
# names docs/il-v1.md to docs/il-v19.md and the IL summary cite exist in the sources; the receiver
# grammar of ILRecv.v is independent of the parser (check-il-indep.py); the
# IL v1.0 core definitions and main statements are unchanged (il-freeze.py).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' theories/IL*.v; then
  echo "error: unfinished proof or axiom in theories/IL*.v" >&2
  exit 1
fi
if grep -nE 'Classical|FunctionalExtensionality|PropExtensionality|ProofIrrelevance|Epsilon|ChoiceFacts|Description' theories/IL*.v; then
  echo "error: classical or extensionality library mentioned in theories/IL*.v" >&2
  exit 1
fi

dune build $(for f in theories/IL*.v theories/SD*.v; do echo "./${f%.v}.vo"; done)
python3 scripts/sd-freeze.py --check
python3 scripts/il-freeze.py --check
python3 scripts/check-il-indep.py
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/IL*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/IL*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckIL.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIL.v")
[ "$n" -ge 60 ] || { echo "error: only $n IL results found" >&2; exit 1; }
check_closed "interoperability-language" "$tmp/CheckIL.v" -R _build/default/theories FvHttp
finish_checks

missing=0
for doc in docs/il-v1.md docs/il-v2.md docs/il-v3.md docs/il-v4.md docs/il-v5.md docs/il-v6.md docs/il-v7.md docs/il-v8.md docs/il-v9.md docs/il-v10.md docs/il-v11.md docs/il-v12.md docs/il-v13.md docs/il-v14.md docs/il-v15.md docs/il-v16.md docs/il-v17.md docs/il-v18.md docs/il-v19.md docs/interoperability-language-summary.md; do
  while read -r ref; do
    m=${ref%%.*} t=${ref#*.}
    [ "$t" != v ] || continue
    if ! grep -qE "^ *(Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record) $t\b" "theories/$m.v"; then
      echo "error: $doc cites $ref, not found in theories/$m.v" >&2; missing=1
    fi
  done < <(grep -oE '`IL[A-Za-z]+\.[A-Za-z_0-9'"'"']+`' "$doc" | tr -d '`' | sort -u)
done
[ "$missing" -eq 0 ]
