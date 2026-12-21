#!/usr/bin/env bash
# Profile 3.0 (P3) branch, docs/p3-v1.md and docs/p3-v2.md: every Theorem, Lemma and Corollary
# in theories/P3*.v is closed under the global context (no Admitted, no
# axioms); theories/P3Core.v depends on nothing in FvHttp but INVCore (the
# stateful interface reuses the INV transition systems and does not define
# its own); theories/P3Refine.v depends only on INVCore, INVEvent and P3Core
# (the simulations are INV's); the theorem names the P3 documents cite exist
# in the sources.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' theories/P3*.v; then
  echo "error: unfinished proof or axiom in theories/P3*.v" >&2
  exit 1
fi
if grep -nE 'Classical|FunctionalExtensionality|ProofIrrelevance|Epsilon|ChoiceFacts|Description' theories/P3*.v | grep -vE '^\S+:[0-9]+: *\(\*|^\S+:[0-9]+:.*\*\)'; then
  echo "error: classical or extensionality library mentioned in theories/P3*.v" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/P3Core.v | grep -vE 'Require Import INVCore\.$'; then
  echo "error: theories/P3Core.v depends on an FvHttp module other than INVCore" >&2
  exit 1
fi

if grep -nE '^ *From FvHttp Require' theories/P3Refine.v | grep -vE 'Require Import INVCore INVEvent P3Core\.$'; then
  echo "error: theories/P3Refine.v depends on an FvHttp module other than INVCore, INVEvent, P3Core" >&2
  exit 1
fi

dune build $(for f in theories/P3*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/P3*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/P3*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckP3.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckP3.v")
[ "$n" -ge 80 ] || { echo "error: only $n P3 results found" >&2; exit 1; }
check_closed "profile-3" "$tmp/CheckP3.v" -R _build/default/theories FvHttp
finish_checks

missing=0
for doc in docs/p3-v1.md docs/p3-v2.md; do
  while read -r ref; do
    m=${ref%%.*} t=${ref#*.}
    [ "$t" != v ] || continue
    if ! grep -qE "^ *(Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record) $t\b" "theories/$m.v"; then
      echo "error: $doc cites $ref, not found in theories/$m.v" >&2; missing=1
    fi
  done < <(grep -oE '`P3[A-Za-z]+\.[A-Za-z_0-9'"'"']+`' "$doc" | tr -d '`' | sort -u)
done
[ "$missing" -eq 0 ]
