#!/usr/bin/env bash
# ES (execution semantics) branch: every Theorem, Lemma and Corollary in
# theories/ES*.v is closed under the global context (no Admitted, no
# axioms); the SD v1.0 sources the ES files build on are unchanged; the
# theorem names docs/execution-semantics-v1.md to -v35.md and docs/es-final.md cite exist in the sources;
# ES v1.0 is frozen: the core definitions and main statements match
# docs/es-v1-freeze.txt (scripts/es-freeze.py).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/ES*.v; then
  echo "error: unfinished proof or axiom in theories/ES*.v" >&2
  exit 1
fi

# The simulation is proved, never assumed: no hypothesis of an ES section
# mentions the runs or the relation.
if grep -nE '^ *Hypothes[ie]s?\b.*\b(SimR|KStep|KRun|ARun|Path|PathS|PathR|QInv|RS|Sim|Compatible)\b' theories/ES*.v; then
  echo "error: an ES hypothesis assumes a run property" >&2
  exit 1
fi

dune build $(for f in theories/ES*.v theories/SD*.v; do echo "./${f%.v}.vo"; done)

# ES reuses KStep, ReachH and CompTrace as they are: the SD freeze still holds.
python3 scripts/sd-freeze.py --check
# ES v1.0 is frozen (ES-F08): core definitions and main statements.
python3 scripts/es-freeze.py --check
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/ES*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/ES*.v; do
    m=$(basename "${f%.v}")
    grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckES.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckES.v")
[ "$n" -ge 30 ] || { echo "error: only $n ES results found" >&2; exit 1; }
check_closed "execution-semantics" "$tmp/CheckES.v" -R _build/default/theories FvHttp

finish_checks

# Every `ESFile.name` cited in the ES documents is a result of that file.
missing=0
for doc in docs/execution-semantics-v1.md docs/execution-semantics-v2.md docs/execution-semantics-v3.md docs/execution-semantics-v4.md docs/execution-semantics-v5.md docs/execution-semantics-v6.md docs/execution-semantics-v7.md docs/execution-semantics-v8.md docs/execution-semantics-v9.md docs/execution-semantics-v10.md docs/execution-semantics-v11.md docs/execution-semantics-v12.md docs/execution-semantics-v13.md docs/execution-semantics-v14.md docs/execution-semantics-v15.md docs/execution-semantics-v16.md docs/execution-semantics-v17.md docs/execution-semantics-v18.md docs/execution-semantics-v19.md docs/execution-semantics-v20.md docs/execution-semantics-v21.md docs/execution-semantics-v22.md docs/execution-semantics-v23.md docs/execution-semantics-v24.md docs/execution-semantics-v25.md docs/execution-semantics-v26.md docs/execution-semantics-v27.md docs/execution-semantics-v28.md docs/execution-semantics-v29.md docs/execution-semantics-v30.md docs/execution-semantics-v31.md docs/execution-semantics-v32.md docs/execution-semantics-v33.md docs/execution-semantics-v34.md docs/execution-semantics-v35.md docs/es-final.md; do
  while read -r ref; do
    m=${ref%%.*} t=${ref#*.}
    [ "$t" != v ] && [ "$m" != ESFile ] || continue
    if ! grep -qE "^ *(Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record) $t\b" "theories/$m.v"; then
      echo "error: $doc cites $ref, not found in theories/$m.v" >&2; missing=1
    fi
  done < <(grep -oE '`ES[A-Za-z0-9]+\.[A-Za-z_0-9]+`' "$doc" | tr -d '`' | sort -u)
done
[ "$missing" -eq 0 ]
