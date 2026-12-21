#!/usr/bin/env bash
# PES (Profile–execution–smuggling correspondence) branch: every Theorem,
# Lemma and Corollary in theories/PES*.v is closed under the global context
# (no Admitted, no axioms).  docs/pes-v1.md.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/PES*.v; then
  echo "error: unfinished proof or axiom in theories/PES*.v" >&2
  exit 1
fi

dune build $(for f in theories/PES*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/PES*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/PES*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckPES.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckPES.v")
[ "$n" -ge 10 ] || { echo "error: only $n PES results found" >&2; exit 1; }
# docs/pes-f001-review.md: F001 fields, verdict values, cited names (PES-R07)
python3 scripts/check-pes-review.py
# docs/pes-v7.md PES70, pes-v9.md PES90, pes-v10.md PES100, pes-v11.md PES110, pes-v12.md PES-F11-A/B: contract source and dependency matrices (16 fields, cited names, counts)
python3 scripts/check-pes-matrix.py
check_closed "profile-execution-smuggling" "$tmp/CheckPES.v" -R _build/default/theories FvHttp
finish_checks
