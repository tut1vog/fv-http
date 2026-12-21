#!/usr/bin/env bash
# PES (Profile–execution–smuggling correspondence) branch: every Theorem,
# Lemma and Corollary in theories/PES*.v and in the nginx bridges
# implementations/nginx/bridge/PESNgxChain.v, PESNgxRfc.v is closed under the global context
# (no Admitted, no axioms).  docs/pes-v1.md.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/PES*.v implementations/nginx/bridge/PESNgx*.v; then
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
# PES-IV-B-FINAL nginx bridges (docs/pes-v15.md)
PBR1=implementations/nginx/bridge/PESNgxChain.v
PBR2=implementations/nginx/bridge/PESNgxRfc.v
dune build "./${PBR1%.v}.vo" "./${PBR2%.v}.vo"
{
  echo "From FvNgxBridge Require PESNgxChain PESNgxRfc."
  { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$PBR1" || true; } | awk '{print "Print Assumptions PESNgxChain." $2 "."}'
  { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$PBR2" || true; } | awk '{print "Print Assumptions PESNgxRfc." $2 "."}'
} > "$tmp/CheckPESBridge.v"
nb=$(grep -c '^Print Assumptions' "$tmp/CheckPESBridge.v")
[ "$nb" -ge 4 ] || { echo "error: only $nb PES bridge results found" >&2; exit 1; }
check_closed "profile-execution-smuggling bridge" "$tmp/CheckPESBridge.v" -R _build/default/theories FvHttp -R _build/default/implementations/nginx/model NginxFV \
  -R _build/default/common/compcert compcert.lib -R _build/default/implementations/nginx/bridge FvNgxBridge
finish_checks
