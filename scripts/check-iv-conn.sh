#!/usr/bin/env bash
# DELTA-IV-B3 (docs/delta-iv-b3.md): the connection between nginx as a proxy
# and nginx as an origin in the terms of SD 2.1, implementations/conn/ (library
# IVConn), over the general duties of implementations/models/attribution/:
# - only implementations/whole/ (scripts/check-iv-whole.sh) loads it, and it
#   defines no judgement and no inductive relation of its own;
# - its theorems use no safety theorem and no desync of IV-XV and later but in
#   NgxBoth, whose subject is that both hold of one state;
# - they use no constant of a model or bridge of HAProxy;
# - every result is closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=implementations/conn

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture|Inductive|CoInductive|Variant)\b' $dir/*.v; then
  echo "error: unfinished proof, axiom or inductive relation in $dir" >&2
  exit 1
fi
if grep -rnwE 'IVConn' --include='*.v' --include=dune theories implementations common | grep -vE "^($dir|implementations/whole)/"; then
  echo "error: a file outside $dir loads IVConn" >&2
  exit 1
fi

# a constant can be printed under another name of its module, so the files are asked too
if grep -nE '^From IVPair Require' $dir/*.v | grep -vE ':From IVPair Require PairPlace\.$|/NgxBoth\.v:[0-9]+:From IVPair Require PairSafe\.$'; then
  echo "error: another file of IVPair than PairPlace is loaded, or PairSafe outside NgxBoth" >&2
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
  -R $b/$m/source DMSource -R $b/$m/attribution DMAttr -R $b/implementations/pair IVPair -R $b/$dir IVConn)
{
  echo "From IVConn Require $(for f in $dir/*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in $dir/*.v; do
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$(basename "${f%.v}")" '{print "Print Assumptions IVConn." m "." $2 "."}'
  done
} > "$tmp/CheckIVConn.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIVConn.v")
[ "$n" -ge 60 ] || { echo "error: only $n results found in $dir" >&2; exit 1; }
check_closed "one connection of nginx and nginx" "$tmp/CheckIVConn.v" "${args[@]}"

mods() { ls "$@" | sed 's!.*/!!; s!\.v$!!' | paste -sd'|'; }
bridge=$(mods implementations/nginx/bridge/*.v implementations/nginx/model/*.v)
# the files of theories/ named Hap* are left out, as in check-iv-pair.sh
hap=$(mods implementations/haproxy/bridge/*.v implementations/haproxy/model/*.v $m/haproxy/*.v | tr '|' '\n' | grep -vxF "$(echo "$bridge" | tr '|' '\n')" | paste -sd'|')
{
  echo "From IVConn Require NgxBook NgxReal NgxAnyClient."
  for c in NgxBook.nginx_no_inter NgxReal.nginx_real NgxReal.nginx_source NgxAnyClient.same_ends NgxAnyClient.any_client_safe; do echo "Print All Dependencies IVConn.$c."; done
} > "$tmp/Uses.v"
rocq compile "${args[@]}" "$tmp/Uses.v" > "$tmp/Uses.out"
grep -q 'BF\.jsays :$' "$tmp/Uses.out" || { echo "error: no dependencies read" >&2; exit 1; }
if grep -E "^([A-Za-z_0-9']+\.)*($hap|PairSafe|PairLined|WholeSafe|LinkRun|RefusedLined)\.[A-Za-z_0-9'.]+ :" "$tmp/Uses.out"; then
  echo "error: the theorems of $dir use these" >&2; exit 1
fi
echo "ok: the theorems on one connection use no safety theorem of IV-XV and nothing of HAProxy"

finish_checks
