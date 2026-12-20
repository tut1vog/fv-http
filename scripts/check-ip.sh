#!/usr/bin/env bash
# IP (intent preservation) branch: every Theorem, Lemma, Corollary and
# Example in theories/IP*.v is closed under the global context (no
# Admitted, no axioms); no classical or extensionality library is
# imported; the abstract IP files depend on nothing in FvHttp but each
# other, and only the bridges theories/IPBridge.v,
# theories/IPAuthBridge.v (IP-III-B: HopSpec / Conforms),
# theories/IPSDBridge.v and theories/IPInstance7.v (IP-IV-B: SD's
# request integrity against multi-message IP), theories/IPMultiBridge.v
# and theories/IPInstance8.v (IP-IV-C: SDTransMulti's chains against
# n-hop IP attribution), theories/IPLinearBridge.v and
# theories/IPInstance9.v (IP-IV-D: request integrity as resource-sensitive
# preservation), theories/IPH23Bridge.v and theories/IPH23Instance.v
# (IP-V-A: the H2/H3 -> H1 joint runs of SDChainInt), theories/IPFieldObs.v,
# theories/IPFieldAudit.v and theories/IPFieldChain.v (IP-V-B: HTTP field
# semantics and the authorisation policies), theories/IPXComp.v,
# theories/IPXJoint.v and theories/IPXUnify.v (IP-VI-A: exact composition
# and the joint runs) import SD modules; the
# theorem names docs/ip-v1.md (IP-I), docs/ip-v2.md (IP-II-A),
# docs/ip-v3.md (IP-II-B), docs/ip-v4.md (IP-III-A), docs/ip-v5.md
# (IP-III-B), docs/ip-v6.md (IP-IV-A), docs/ip-v7.md (IP-IV-B),
# docs/ip-v8.md (IP-IV-C), docs/ip-v9.md (IP-IV-D), docs/ip-v10.md
# (IP-V-A), docs/ip-v11.md (IP-V-B) and docs/ip-v12.md (IP-VI-A) cite
# exist in the sources.  IP-VI-B (IP v1.0 — Frozen): scripts/ip-freeze.py
# checks every theories/IP*.v against the hash and result record
# docs/ip-v1-freeze.txt (no frozen file may change, none may be added),
# and every `Module.name` that docs/intent-preservation-summary.md cites
# for a module in theories/ (IP, SD and mainline alike) must exist.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

# IP v1.0 is frozen: the IP sources must match docs/ip-v1-freeze.txt.
python3 scripts/ip-freeze.py

# The bridge allow-list: the only IP files that may import non-IP FvHttp modules.
BRIDGES="theories/IPBridge.v theories/IPAuthBridge.v theories/IPSDBridge.v theories/IPInstance7.v theories/IPMultiBridge.v theories/IPInstance8.v theories/IPLinearBridge.v theories/IPInstance9.v theories/IPH23Bridge.v theories/IPH23Instance.v theories/IPFieldObs.v theories/IPFieldAudit.v theories/IPFieldChain.v theories/IPXComp.v theories/IPXJoint.v theories/IPXUnify.v"
if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' theories/IP*.v; then
  echo "error: unfinished proof or axiom in theories/IP*.v" >&2
  exit 1
fi
if grep -nE 'Classical|ClassicalFacts|FunctionalExtensionality|PropExtensionality|ProofIrrelevance|Epsilon|ChoiceFacts|Description' theories/IP*.v | grep -vE '^\S+:[0-9]+: *\(\*|^\S+:[0-9]+:.*\*\)' ; then
  echo "error: classical or extensionality library mentioned in theories/IP*.v" >&2
  exit 1
fi
# Abstract theory: outside the bridges, the only FvHttp modules an IP file may require are IP files.
for f in theories/IP*.v; do
  case " $BRIDGES " in *" $f "*) continue ;; esac
  if grep -nE '^ *From FvHttp Require' "$f" | grep -vE 'Require (Import |Export )?(IP[A-Za-z0-9]+ ?)+\.' ; then
    echo "error: $f depends on a non-IP FvHttp module (only $BRIDGES may)" >&2
    exit 1
  fi
done

dune build $(for f in theories/IP*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/IP*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/IP*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary|Example) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckIP.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIP.v")
[ "$n" -ge 1139 ] || { echo "error: only $n IP results found" >&2; exit 1; }
check_closed "intent-preservation" "$tmp/CheckIP.v" -R _build/default/theories FvHttp
finish_checks

missing=0
for doc in docs/ip-v1.md docs/ip-v2.md docs/ip-v3.md docs/ip-v4.md docs/ip-v5.md docs/ip-v6.md docs/ip-v7.md docs/ip-v8.md docs/ip-v9.md docs/ip-v10.md docs/ip-v11.md docs/ip-v12.md; do
  while read -r ref; do
    m=${ref%%.*} t=${ref#*.}
    [ "$t" != v ] || continue
    if ! grep -qE "^ *(Theorem|Lemma|Corollary|Example|Definition|Fixpoint|Inductive|Record) $t\b" "theories/$m.v"; then
      echo "error: $doc cites $ref, not found in theories/$m.v" >&2; missing=1
    fi
  done < <(grep -oE '`IP[A-Za-z]+\.[A-Za-z_0-9'"'"']+`' "$doc" | tr -d '`' | sort -u)
done
# The IP v1.0 summary cites IP, SD and mainline names: check every one whose module is in theories/.
doc=docs/intent-preservation-summary.md
while read -r ref; do
  m=${ref%%.*} t=${ref#*.}
  [ "$t" != v ] && [ -f "theories/$m.v" ] || continue
  if ! grep -qE "^ *(Theorem|Lemma|Corollary|Example|Definition|Fixpoint|Inductive|Record|Variable|Hypothesis) $t\b" "theories/$m.v"; then
    echo "error: $doc cites $ref, not found in theories/$m.v" >&2; missing=1
  fi
done < <(grep -oE '`[A-Z][A-Za-z0-9]+\.[A-Za-z_][A-Za-z_0-9'"'"']*`' "$doc" | tr -d '`' | sort -u)
[ "$missing" -eq 0 ]
