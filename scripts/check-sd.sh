#!/usr/bin/env bash
# SD (smuggling definition) branch: every Theorem, Lemma and Corollary in
# theories/SD*.v is closed under the global context (no Admitted, no
# axioms).  The list is read off the sources, so a new SD result is
# checked without editing this script.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/SD*.v; then
  echo "error: unfinished proof or axiom in theories/SD*.v" >&2
  exit 1
fi

dune build $(for f in theories/SD*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/SD*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/SD*.v; do
    m=$(basename "${f%.v}")
    # Names inside a Section are global after End; Local ones are skipped.
    grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckSD.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckSD.v")
[ "$n" -ge 60 ] || { echo "error: only $n SD results found" >&2; exit 1; }
check_closed "smuggling-definition" "$tmp/CheckSD.v" -R _build/default/theories FvHttp
# SD37: the signature audit in docs is the one Rocq gives now.
python3 scripts/sd-signature.py --check docs/smuggling-signature-audit.md
# SD38: the frozen candidate definitions have not changed.
python3 scripts/sd-freeze.py --check
# SD151, SD171: the dependency graph and the v1.0 release list are the ones the sources give.
python3 scripts/sd-depgraph.py --check docs/smuggling-core-v1.md
python3 scripts/sd-core.py --check docs/smuggling-core-v1.md
# SD54: the review script's unit tests and the v5 reproduction.
python3 scripts/test_sd_review.py
finish_checks
