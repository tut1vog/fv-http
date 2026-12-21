#!/usr/bin/env bash
# INV (invariant framework) branch: every Theorem, Lemma and Corollary in
# theories/INV*.v is closed under the global context (no Admitted, no
# axioms); theories/INVCore.v depends on nothing in FvHttp (only Stdlib) and
# theories/INVCompose.v and theories/INVEvent.v only on INVCore, theories/INVChain.v
# only on INVCore and INVEvent, theories/INVInterval.v only on INVCore, INVEvent,
# INVChain and the HTTP-independent SDGeneric; theories/INVOblig.v only on INVCore, INVEvent
# and INVChain; theories/INVJoint.v only on INVCore and INVOblig;
# no INV section hypothesis assumes an invariant, a preservation or a
# simulation; the theorem names docs/inv-v1.md to docs/inv-v24.md and docs/inv-final.md cite exist in the sources;
# INV v1.0 is frozen: the core definitions and main statements match
# docs/inv-v1-freeze.txt (scripts/es-freeze.py --set inv).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' theories/INV*.v; then
  echo "error: unfinished proof or axiom in theories/INV*.v" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/INVCore.v; then
  echo "error: theories/INVCore.v depends on an FvHttp module" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/INVCompose.v | grep -vE 'Require Import INVCore\.$'; then
  echo "error: theories/INVCompose.v depends on an FvHttp module other than INVCore" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/INVEvent.v | grep -vE 'Require Import INVCore\.$'; then
  echo "error: theories/INVEvent.v depends on an FvHttp module other than INVCore" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/INVChain.v | grep -vE 'Require Import INVCore INVEvent\.$'; then
  echo "error: theories/INVChain.v depends on an FvHttp module other than INVCore and INVEvent" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/INVInterval.v | grep -vE 'Require Import INVCore INVEvent INVChain SDGeneric\.$'; then
  echo "error: theories/INVInterval.v depends on an FvHttp module other than INVCore, INVEvent, INVChain and SDGeneric" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/INVOblig.v | grep -vE 'Require Import INVCore INVEvent INVChain\.$'; then
  echo "error: theories/INVOblig.v depends on an FvHttp module other than INVCore, INVEvent and INVChain" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/INVJoint.v | grep -vE 'Require Import INVCore INVOblig\.$'; then
  echo "error: theories/INVJoint.v depends on an FvHttp module other than INVCore and INVOblig" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/SDGeneric.v; then
  echo "error: theories/SDGeneric.v (used by INVInterval) depends on an FvHttp module" >&2
  exit 1
fi
if grep -nE '^ *(Hypothes[ie]s?|Variables?)\b.*\b(Invariant|IndInv|Preserved|Initiated|FwdSim|FwdSimStar|EventSafe|HInvariant|Sim|Compatible|Simultaneous|DependsOn)\b' theories/INV*.v; then
  echo "error: an INV section assumes an invariant or a simulation" >&2
  exit 1
fi

dune build $(for f in theories/INV*.v; do echo "./${f%.v}.vo"; done)
# INV v1.0 is frozen (INV-F05); its statements live in INV and ES files.
dune build ./theories/ESFinal.vo
python3 scripts/es-freeze.py --set inv --check
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/INV*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/INV*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckINV.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckINV.v")
[ "$n" -ge 20 ] || { echo "error: only $n INV results found" >&2; exit 1; }
check_closed "invariant-framework" "$tmp/CheckINV.v" -R _build/default/theories FvHttp
finish_checks

missing=0
for doc in docs/inv-v1.md docs/inv-v2.md docs/inv-v3.md docs/inv-v4.md docs/inv-v5.md docs/inv-v6.md docs/inv-v7.md docs/inv-v8.md docs/inv-v9.md docs/inv-v10.md docs/inv-v11.md docs/inv-v12.md docs/inv-v13.md docs/inv-v14.md docs/inv-v15.md docs/inv-v16.md docs/inv-v17.md docs/inv-v18.md docs/inv-v19.md docs/inv-v20.md docs/inv-v21.md docs/inv-v22.md docs/inv-v23.md docs/inv-v24.md docs/inv-final.md; do
  while read -r ref; do
    m=${ref%%.*} t=${ref#*.}
    [ "$t" != v ] || continue
    if ! grep -qE "^ *(Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record) $t\b" "theories/$m.v"; then
      echo "error: $doc cites $ref, not found in theories/$m.v" >&2; missing=1
    fi
  done < <(grep -oE '`INV[A-Za-z]+\.[A-Za-z_0-9'"'"']+`' "$doc" | tr -d '`' | sort -u)
done
[ "$missing" -eq 0 ]
