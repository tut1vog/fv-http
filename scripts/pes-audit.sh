#!/usr/bin/env bash
# PES158: the unified PES 1.0 audit (docs/pes-final.md).
#   1. scripts/check-pes.sh: every result of theories/PES*.v and of the PES
#      nginx bridges is closed (no Admitted, no axiom); the review and
#      contract-matrix checks (check-pes-review.py, check-pes-matrix.py).
#   2. The entry implementations/nginx/bridge/PESFinal.v builds
#      and each of its aliases is closed.
#   3. scripts/pes-freeze.py --check: the frozen statements, core
#      definitions and dependency boundary match the frozen manifest docs/pes-v1-frozen.txt (PES157).
#      --selftest first shows that a duplicate, added, removed or changed
#      entry fails the comparison.
#   4. scripts/pes-deps.py --check: the actual proof dependencies of pes143
#      and pes144 match docs/pes-deps.txt (PES150).
# Run inside `nix develop`.
set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/check-pes.sh
. scripts/closed-lib.sh
E=implementations/nginx/bridge/PESFinal.v
if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' "$E"; then
  echo "error: unfinished proof or axiom in $E" >&2; exit 1
fi
dune build "./${E%.v}.vo"
tmp=$(mktemp -d)
{
  echo "From FvNgxBridge Require PESFinal."
  grep -oE "^Definition [A-Za-z0-9_']+ := @" "$E" | awk '{print "Print Assumptions PESFinal." $2 "."}'
} > "$tmp/CheckPESFinal.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckPESFinal.v")
[ "$n" -ge 60 ] || { echo "error: only $n PESFinal aliases found" >&2; exit 1; }
# one shard: every shard loads the whole entry (about 8 GB with the nginx bridges)
CLOSED_SHARD=1000 check_closed "PES 1.0 final entry" "$tmp/CheckPESFinal.v" -R _build/default/theories FvHttp -R _build/default/implementations/nginx/model NginxFV \
  -R _build/default/common/compcert compcert.lib -R _build/default/implementations/nginx/bridge FvNgxBridge
# finish the closure check first: the freeze and dependency runs also load the
# whole entry, and two such processes side by side do not fit in 16 GB
finish_checks
python3 scripts/pes-freeze.py --selftest
# AUDIT_LEDGER (CI): take the result verified on main for the same inputs, or
# run the two comparisons (scripts/audit-cache.py, docs/ci.md §8)
if [ -n "${AUDIT_LEDGER:-}" ]; then
  record=(); [ "${AUDIT_RECORD:-}" = true ] && record=(--record)
  [ -n "${AUDIT_PR_LEDGER:-}" ] && record+=(--pr-ledger "$AUDIT_PR_LEDGER")
  python3 scripts/audit-cache.py run pes --ledger "$AUDIT_LEDGER" --mode "${AUDIT_MODE:-full}" "${record[@]}" \
    -- scripts/check-pes-frozen.sh
else
  scripts/check-pes-frozen.sh
fi
