#!/usr/bin/env bash
# PF (proof and falsification) branch: every Theorem, Lemma, Corollary and
# Example in theories/PF*.v is closed under the global context (no
# Admitted, no axioms); no classical library is imported, so a classical
# step can only enter as an explicit hypothesis (LEM, DNE, MP, ... of
# theories/PFLogic.v); the PF files depend on nothing in FvHttp but each
# other; the theorem names docs/pf-v1.md to docs/pf-v8.md cite exist in the sources.
# The connection modules theories/ProfileAssure.v (PF41-PF49) and
# theories/AssureMatrix.v (PF60) and theories/AssureAudit.v (PF63-PF70) are
# checked the same way; AssureAudit must require PFAssure and PFCert; ProfileAssure must
# require a PF module and the Profile theory (UpperEvidence), AssureMatrix
# must require PFAssure, and no PF file may require either.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' theories/PF*.v; then
  echo "error: unfinished proof or axiom in theories/PF*.v" >&2
  exit 1
fi
if grep -nE 'Classical|ClassicalFacts|FunctionalExtensionality|ProofIrrelevance|Epsilon|ChoiceFacts|Description' theories/PF*.v | grep -vE '^\S+:[0-9]+: *\(\*|^\S+:[0-9]+:.*\*\)' ; then
  echo "error: classical or extensionality library mentioned in theories/PF*.v" >&2
  exit 1
fi
# Abstract theory: the only FvHttp modules a PF file may require are PF files.
if grep -nE '^ *From FvHttp Require' theories/PF*.v | grep -vE 'Require (Import |Export )?(PF[A-Za-z]+ ?)+\.' ; then
  echo "error: a PF file depends on a non-PF FvHttp module" >&2
  exit 1
fi

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' theories/ProfileAssure.v theories/AssureMatrix.v theories/AssureAudit.v; then
  echo "error: unfinished proof or axiom in a connection module" >&2
  exit 1
fi
if grep -nE '^ *(From [A-Za-z]+ )?Require[^.]*(Classical|FunctionalExtensionality|ProofIrrelevance|Epsilon|ChoiceFacts|Description)' theories/ProfileAssure.v theories/AssureMatrix.v theories/AssureAudit.v; then
  echo "error: classical or extensionality library in a connection module" >&2
  exit 1
fi
tr '\n' ' ' < theories/ProfileAssure.v | grep -qE 'From FvHttp Require[^.]*\bPF[A-Za-z]+' || { echo "error: ProfileAssure.v requires no PF module" >&2; exit 1; }
tr '\n' ' ' < theories/ProfileAssure.v | grep -qE 'From FvHttp Require[^.]*\bUpperEvidence\b' || { echo "error: ProfileAssure.v does not require UpperEvidence" >&2; exit 1; }
tr '\n' ' ' < theories/AssureMatrix.v | grep -qE 'From FvHttp Require[^.]*\bPFAssure\b' || { echo "error: AssureMatrix.v does not require PFAssure" >&2; exit 1; }
for m in PFAssure PFCert; do
  tr '\n' ' ' < theories/AssureAudit.v | grep -qE "From FvHttp Require[^.]*\\b$m\\b" || { echo "error: AssureAudit.v does not require $m" >&2; exit 1; }
done

dune build $(for f in theories/PF*.v theories/ProfileAssure.v theories/AssureMatrix.v theories/AssureAudit.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/PF*.v theories/ProfileAssure.v theories/AssureMatrix.v theories/AssureAudit.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/PF*.v theories/ProfileAssure.v theories/AssureMatrix.v theories/AssureAudit.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary|Example) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckPF.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckPF.v")
[ "$n" -ge 100 ] || { echo "error: only $n PF results found" >&2; exit 1; }
check_closed "proof-and-falsification" "$tmp/CheckPF.v" -R _build/default/theories FvHttp
finish_checks

missing=0
for doc in docs/pf-v1.md docs/pf-v2.md docs/pf-v3.md docs/pf-v4.md docs/pf-v5.md docs/pf-v6.md docs/pf-v7.md docs/pf-v8.md; do
  while read -r ref; do
    m=${ref%%.*} t=${ref#*.}
    [ "$t" != v ] || continue
    if ! grep -qE "^ *(Theorem|Lemma|Corollary|Example|Definition|Fixpoint|Inductive|Record) $t\b" "theories/$m.v"; then
      echo "error: $doc cites $ref, not found in theories/$m.v" >&2; missing=1
    fi
  done < <(grep -oE '`(PF[A-Za-z]+|ProfileAssure|AssureMatrix|AssureAudit)\.[A-Za-z_0-9'"'"']+`' "$doc" | tr -d '`' | sort -u)
done
[ "$missing" -eq 0 ]
