#!/usr/bin/env bash
# HS (HTTP Standard Safety) branch, docs/hs-v1.md:
# - every Theorem, Lemma and Corollary in theories/HS*.v is closed under the
#   global context (no Admitted, no axioms);
# - the HS files import no Profile v1-v3, TD, PC or implementation-model
#   module directly (HS principle 1: no Profile, no implementation), and its
#   whole import closure is reported against a baseline commit (HS152);
# - the hs-count marker of the current HS report (docs/hs-*.md) matches the files;
# - HS-Proto v1.0 (the frozen protocol execution domain, HS-F41) is unchanged.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/HS*.v; then
  echo "error: unfinished proof or axiom in theories/HS*.v" >&2
  exit 1
fi

# Direct imports, whole sentences (they span lines): the RFC layer, the RFC
# writer and the frozen SD carrier only.  HS-F04.
python3 scripts/hs-imports.py --self-test
python3 scripts/hs-imports.py

# The whole import closure, not just the direct imports, reported against a
# baseline commit - decided by looking at that commit and not at a module's
# name (HS152, HS-F72).  It is a report: a module this tree has and the
# baseline does not is listed, not refused (HS-F72-R1).
python3 scripts/hs-deps.py

dune build $(for f in theories/HS*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/HS*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/HS*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckHS.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckHS.v")
total=$(cat theories/HS*.v | grep -cE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' || true)
files=$(for f in theories/HS*.v; do basename "${f%.v}"; done | tr '\n' ' ' | sed 's/ $//')
# The current round's report carries the marker (docs/hs-v1.md for HS-I,
# docs/hs-ii-a-v1.md for HS-II-A); earlier reports keep their own counts.
# grep reads the files itself: under pipefail a pipe from cat could fail
# with SIGPIPE once grep -q has found the marker (HS-F09).
grep -qF "<!-- hs-count: $files = $total -->" docs/hs-*.md ||
  { echo "error: a docs/hs-*.md report needs <!-- hs-count: $files = $total -->" >&2; exit 1; }
echo "hs-count: $n results in $files"
check_closed "http-standard-safety" "$tmp/CheckHS.v" -R _build/default/theories FvHttp

# HS-F41: the protocol execution domain of HS-IV-A is frozen by meaning, not
# only by name: ProtoExec, what it unfolds to inside HS, the anchors outside
# HS, and the statements of HSProto.v.
python3 scripts/hs-freeze.py --check

finish_checks
