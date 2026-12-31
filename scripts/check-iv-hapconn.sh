#!/usr/bin/env bash
# DELTA-IV-C (docs/delta-iv-c.md): a client, HAProxy and nginx in the terms of
# SD 2.1, implementations/hapconn/ (library IVHapConn), over the tables of
# IVDelta and the duties of implementations/models/attribution/:
# - nothing else loads it, and it defines no judgement; its two inductive
#   relations are a client that reads by the grammar (HcHop.Reads, Reads_to);
# - its theorems use no theorem of IV-XIII or IV-XIV that there is no desync in
#   the sense of SD 2.0: the verdicts of SD 2.1 are proved from the models;
# - every result is closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=implementations/hapconn

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture|CoInductive|Variant)\b' $dir/*.v; then
  echo "error: unfinished proof or axiom in $dir" >&2
  exit 1
fi
if grep -nE '\bInductive\b' $dir/*.v | grep -vE '/HcHop\.v:[0-9]+:Inductive Reads(_to)? '; then
  echo "error: another inductive relation in $dir" >&2
  exit 1
fi
if grep -rnwE 'IVHapConn' --include='*.v' --include=dune theories implementations common | grep -v "^$dir/"; then
  echo "error: a file outside $dir loads IVHapConn" >&2
  exit 1
fi

dune build $(for f in $dir/*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
b=_build/default
m=implementations/models
args=(-R $b/theories FvHttp -R $b/implementations/nginx/model NginxFV -R $b/common/compcert compcert.lib
  -R $b/implementations/nginx/bridge FvNgxBridge -R $b/implementations/haproxy/model HapFV -R $b/implementations/haproxy/bridge FvHapBridge
  -R $b/implementations/conformance IVHF -R $b/implementations/lifecycle IVLife
  -R $b/$m/common DMCommon -R $b/$m/nginx DMNginx -R $b/$m/nginx-proxy DMNgxProxy -R $b/$m/haproxy DMHaproxy -R $b/$m/joint DMJoint
  -R $b/$m/source DMSource -R $b/$m/attribution DMAttr -R $b/implementations/delta IVDelta -R $b/$dir IVHapConn)
{
  echo "From IVHapConn Require $(for f in $dir/*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in $dir/*.v; do
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$(basename "${f%.v}")" '{print "Print Assumptions IVHapConn." m "." $2 "."}'
  done
} > "$tmp/CheckIVHapConn.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIVHapConn.v")
[ "$n" -ge 120 ] || { echo "error: only $n results found in $dir" >&2; exit 1; }
check_closed "a client, HAProxy and nginx by SD 2.1" "$tmp/CheckIVHapConn.v" "${args[@]}"

{
  echo "From IVHapConn Require HcUp HcHop HcCut."
  for c in HcUp.up_conn HcHop.hop_link HcHop.head_hop HcCut.strict_client; do echo "Print All Dependencies IVHapConn.$c."; done
} > "$tmp/Uses.v"
rocq compile "${args[@]}" "$tmp/Uses.v" > "$tmp/Uses.out"
grep -q 'ConnDuty\.impl_conn :' "$tmp/Uses.out" || { echo "error: no dependencies read" >&2; exit 1; }
if grep -E "^([A-Za-z_0-9']+\.)*Delta[A-Za-z_0-9']*\.[A-Za-z_0-9']*(no_desync|Desync)[A-Za-z_0-9']* :" "$tmp/Uses.out"; then
  echo "error: the theorems of $dir use these" >&2; exit 1
fi
echo "ok: the theorems on this link use no theorem that there is no desync by SD 2.0"

finish_checks
