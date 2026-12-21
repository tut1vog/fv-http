#!/usr/bin/env bash
# PES155: the unified PES 1.0 pre-freeze audit (docs/pes-v16.md).
#   1. scripts/check-pes.sh: every result of theories/PES*.v and of the PES
#      nginx bridges is closed (no Admitted, no axiom); the review and
#      contract-matrix checks (check-pes-review.py, check-pes-matrix.py).
#   2. The baseline entry implementations/nginx/bridge/PESPreFreeze.v builds
#      and each of its candidate aliases is closed.
#   3. scripts/pes-freeze.py --check: the candidate statements and core
#      definitions match docs/pes-v1-candidate.txt.
#   4. scripts/pes-deps.py --check: the actual proof dependencies of pes143
#      and pes144 match docs/pes-deps.txt (PES150).
# Run inside `nix develop`.
set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/check-pes.sh
. scripts/closed-lib.sh
E=implementations/nginx/bridge/PESPreFreeze.v
if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' "$E"; then
  echo "error: unfinished proof or axiom in $E" >&2; exit 1
fi
dune build "./${E%.v}.vo"
tmp=$(mktemp -d)
{
  echo "From FvNgxBridge Require PESPreFreeze."
  grep -oE "^Definition [A-Za-z0-9_']+ := @" "$E" | awk '{print "Print Assumptions PESPreFreeze." $2 "."}'
} > "$tmp/CheckPESPreFreeze.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckPESPreFreeze.v")
[ "$n" -ge 60 ] || { echo "error: only $n PESPreFreeze aliases found" >&2; exit 1; }
# one shard: every shard loads the whole entry (about 8 GB with the nginx bridges)
CLOSED_SHARD=1000 check_closed "PES pre-freeze baseline" "$tmp/CheckPESPreFreeze.v" -R _build/default/theories FvHttp -R _build/default/implementations/nginx/model NginxFV \
  -R _build/default/common/compcert compcert.lib -R _build/default/implementations/nginx/bridge FvNgxBridge
# finish the closure check first: the freeze and dependency runs also load the
# whole entry, and two such processes side by side do not fit in 16 GB
finish_checks
python3 scripts/pes-freeze.py --check
python3 scripts/pes-deps.py --check
