#!/usr/bin/env bash
# MT (metatheory) branch, docs/mt-v1.md: every Theorem, Lemma and Corollary
# in theories/MT*.v is closed under the global context (no Admitted, no
# axioms, no classical or choice library: classical principles appear only
# as explicit premises, PFLogic.LEM and MTExpressiveness.ChoiceFor);
# theories/MTUniverse.v requires nothing from FvHttp; the foundation files
# require only Stdlib, PF*, PS* and MT* modules, and no foundation file
# requires the instance files MTToy and MTBridge; the independence audit
# scripts/mt-indep.py passes; the MT names docs/mt-v1.md and docs/mt-v2.md
# and docs/mt-v3.md, docs/mt-v4.md, docs/mt-v5.md, docs/mt-v6.md, docs/mt-v7.md, docs/mt-v8.md, docs/mt-v9.md, docs/mt-v10.md, docs/mt-v11.md, docs/mt-v12.md, docs/mt-v13.md, docs/mt-v14.md, docs/mt-v15.md, docs/mt-v16.md, docs/mt-v17.md, docs/mt-v18.md and docs/mt-final.md cite exist (for
# docs/mt-final.md the names of every other Rocq module too); the core
# definitions and statements are those of docs/mt-v1-freeze.txt (scripts/mt-freeze.py).  Σ-typed definitions of MT-F02/F03/F05/F06
# are checked closed too.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

FOUNDATION="MTUniverse MTSemantics MTObservation MTContext MTCriterion MTExpressiveness MTAdequacy MTDecision MTCentral
MTSemanticStrength MTEffective MTEquivalence MTCharacterization MTMinimal MTSufficiency MTPropExpr MTSemAdequacy MTSystem MTEffPres MTFinite MTComput MTRelDec MTSynth MTJoint MTAdmit MTEval"

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' theories/MT*.v; then
  echo "error: unfinished proof or axiom in theories/MT*.v" >&2
  exit 1
fi
if grep -nE 'Classical|FunctionalExtensionality|ProofIrrelevance|Epsilon|ChoiceFacts|Description' theories/MT*.v | grep -vE '^\S+:[0-9]+: *\(\*|^\S+:[0-9]+:.*\*\)'; then
  echo "error: classical or extensionality library mentioned in theories/MT*.v" >&2
  exit 1
fi
if grep -nE '^ *From FvHttp Require' theories/MTUniverse.v; then
  echo "error: theories/MTUniverse.v depends on an FvHttp module" >&2
  exit 1
fi
for m in $FOUNDATION; do
  for dep in $(python3 -c 'import re,sys; s=open(sys.argv[1]).read(); [print(d) for b in re.findall(r"From FvHttp Require(?: Import| Export)?\s+([^.]*)\.", s) for d in b.split()]' "theories/$m.v"); do
    case "$dep" in
      MTToy|MTToyEffective|MTBridge|MTNonVacuity|MTRepresentation|MTHttp|MTHttpHap|MTHttpCompose|MTHttpBuf|MTHttpEff|MTPortTrace|MTHttpCrit|MTSDCarrier|MTBaseline|MTSDAssess|MTFinInst) echo "error: theories/$m.v requires the instance file $dep" >&2; exit 1 ;;
      MT*|PF*|PS*) ;;
      *) echo "error: foundation file theories/$m.v requires $dep" >&2; exit 1 ;;
    esac
  done
done

dune build $(for f in theories/MT*.v; do echo "./${f%.v}.vo"; done)
python3 scripts/mt-indep.py
python3 scripts/mt-freeze.py --check

tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/MT*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/MT*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary|Example) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
  # Σ-typed and computational definitions (MT-F02, MT-F03): closed as well.
  for q in MTToy.toy_effective MTEffective.effective_raw_decider MTEffective.unat_effective_decider \
           MTEffective.unat_decider_effective MTEffective.unat_raw MTToyEffective.toy_raw \
           MTToyEffective.toy_effective_cq MTToyEffective.toy_raw_decider \
           MTEffective.raw_to_effective MTEffective.effective_to_raw MTEffective.for_to_effective \
           MTEffective.effective_to_for MTHttpEff.h1e_rawrep MTHttpEff.h1c_rawrep; do
    echo "Print Assumptions $q."
  done
} > "$tmp/CheckMT.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckMT.v")
[ "$n" -ge 100 ] || { echo "error: only $n MT results found" >&2; exit 1; }
check_closed "metatheory" "$tmp/CheckMT.v" -R _build/default/theories FvHttp
finish_checks

missing=0
for doc in docs/mt-v1.md docs/mt-v2.md docs/mt-v3.md docs/mt-v4.md docs/mt-v5.md docs/mt-v6.md docs/mt-v7.md docs/mt-v8.md docs/mt-v9.md docs/mt-v10.md docs/mt-v11.md docs/mt-v12.md docs/mt-v13.md docs/mt-v14.md docs/mt-v15.md docs/mt-v16.md docs/mt-v17.md docs/mt-v18.md docs/mt-final.md; do
  while read -r ref; do
    m=${ref%%.*} t=${ref#*.}
    [ "$t" != v ] || continue
    f=theories/$m.v
    if [ ! -f "$f" ] || ! grep -qE "^ *(Theorem|Lemma|Corollary|Example|Definition|Fixpoint|Inductive|Record) $t\b" "$f"; then
      echo "error: $doc cites $ref, not found in $f" >&2; missing=1
    fi
  done < <(grep -oE '`MT[A-Za-z]+\.[A-Za-z_0-9'"'"']+`' "$doc" | tr -d '`' | sort -u)
done
while read -r ref; do
  m=${ref%%.*} t=${ref#*.}
  if ! git ls-files "$m.v" "*/$m.v" | xargs -r grep -qE "^ *(Theorem|Lemma|Corollary|Example|Definition|Fixpoint|Inductive|Record) $t\b"; then
    echo "error: docs/mt-final.md cites $ref, not found" >&2; missing=1
  fi
done < <(grep -oE '`[A-Z][A-Za-z0-9]*\.[A-Za-z_][A-Za-z_0-9'"'"']*`' docs/mt-final.md | tr -d '`' | grep -v '^MT' | sort -u)
[ "$missing" -eq 0 ]
