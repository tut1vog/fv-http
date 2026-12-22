#!/usr/bin/env bash
# Profile 3.0 (P3) branch, docs/p3-v1.md to docs/p3-v17.md, docs/p3-final.md and the P3 audits: every Theorem,
# Lemma and Corollary in theories/P3*.v and in the nginx bridges
# implementations/nginx/bridge/P3LifeBridge.v, P3PCNgx.v, P3NgxChain.v and P3NgxRfc.v is closed under the global
# context (no Admitted, no axioms); theories/P3Core.v depends on nothing in FvHttp but INVCore (the
# stateful interface reuses the INV transition systems and does not define
# its own); theories/P3Refine.v depends only on INVCore, INVEvent and P3Core
# (the simulations are INV's); no theories/P3*.v file requires the nginx
# bridge or model (the incremental theory stays general); the theorem names the P3 documents cite exist
# in the sources; Profile 3.0 is frozen: docs/p3-v3-frozen.txt matches the regenerated texts (scripts/check-p3-freeze.py).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

BRIDGE=implementations/nginx/bridge/P3LifeBridge.v
BRIDGE2=implementations/nginx/bridge/P3PCNgx.v
BRIDGE3=implementations/nginx/bridge/P3NgxChain.v
BRIDGE4=implementations/nginx/bridge/P3NgxRfc.v
if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' theories/P3*.v "$BRIDGE" "$BRIDGE2" "$BRIDGE3" "$BRIDGE4"; then
  echo "error: unfinished proof or axiom in theories/P3*.v or $BRIDGE" >&2
  exit 1
fi
if grep -nE 'Classical|FunctionalExtensionality|ProofIrrelevance|Epsilon|ChoiceFacts|Description' theories/P3*.v "$BRIDGE" "$BRIDGE2" "$BRIDGE3" "$BRIDGE4" | grep -vE '^\S+:[0-9]+: *\(\*|^\S+:[0-9]+:.*\*\)'; then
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

if grep -nE 'FvNgxBridge|NginxFV' theories/P3*.v; then
  echo "error: a theories/P3*.v file depends on the nginx bridge or model" >&2
  exit 1
fi

dune build $(for f in theories/P3*.v "$BRIDGE" "$BRIDGE2" "$BRIDGE3" "$BRIDGE4"; do echo "./${f%.v}.vo"; done)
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
{
  echo "From FvNgxBridge Require P3LifeBridge P3PCNgx P3NgxChain P3NgxRfc."
  { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$BRIDGE" || true; } | awk '{print "Print Assumptions P3LifeBridge." $2 "."}'
  { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$BRIDGE2" || true; } | awk '{print "Print Assumptions P3PCNgx." $2 "."}'
  { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$BRIDGE3" || true; } | awk '{print "Print Assumptions P3NgxChain." $2 "."}'
  { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$BRIDGE4" || true; } | awk '{print "Print Assumptions P3NgxRfc." $2 "."}'
} > "$tmp/CheckP3Life.v"
nb=$(grep -c '^Print Assumptions' "$tmp/CheckP3Life.v")
[ "$nb" -ge 6 ] || { echo "error: only $nb P3 bridge results found" >&2; exit 1; }
check_closed "profile-3 lifecycle bridge" "$tmp/CheckP3Life.v" -R _build/default/theories FvHttp -R _build/default/implementations/nginx/model NginxFV \
  -R _build/default/common/compcert compcert.lib -R _build/default/implementations/nginx/bridge FvNgxBridge
finish_checks

missing=0
for doc in docs/p3-v1.md docs/p3-v2.md docs/p3-v3.md docs/p3-v4.md docs/p3-v5.md docs/p3-v6.md docs/p3-v7.md docs/p3-v8.md docs/p3-v9.md docs/p3-v10.md docs/p3-v11.md docs/p3-v12.md docs/p3-v13.md docs/p3-v14.md docs/p3-v15.md docs/p3-v16.md docs/p3-v17.md docs/p3-final.md docs/profile-v3-coverage.md docs/p3-composition-audit.md docs/p3-f001-review.md docs/f001-joint-review.md; do
  while read -r ref; do
    m=${ref%%.*} t=${ref#*.}
    [ "$t" != v ] || continue
    f=theories/$m.v; [ -f "$f" ] || f=implementations/nginx/bridge/$m.v
    if ! grep -qE "^ *(Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record) $t\b" "$f"; then
      echo "error: $doc cites $ref, not found in $f" >&2; missing=1
    fi
  done < <(grep -oE '`P3[A-Za-z]+\.[A-Za-z_0-9'"'"']+`' "$doc" | tr -d '`' | sort -u)
done
[ "$missing" -eq 0 ]
python3 scripts/check-p3-freeze.py
