#!/usr/bin/env bash
# DELTA-IV-B4 (docs/delta-iv-b4.md): the two proofs about nginx + nginx on one
# execution, implementations/whole/ (library IVWhole): the history of the whole
# chain of IVPair, with the record of the upstream connection of IVConn:
# - nothing else loads it, and it defines no judgement and no inductive
#   relation of its own;
# - its theorems use no constant of a model or bridge of HAProxy;
# - the registered execution asks nothing of the connection to the origin but
#   the domain: Kept_b, whose second half speaks of it, is not used;
# - SK-II-A checks client use directly, without Kept_down either;
# - with many clients on shared connections (DELTA-V-C, docs/delta-v.md) nothing
#   is asked of the requests to the origins: not the strict grammar
#   (OverNgx.Writes), nor that they keep the connection open (PoolSeen.Fit);
# - Fact*.v (FS-V-B, docs/fs-v-b.md) set the facts of this history next to those
#   of any execution of HF with the same octets;
# - Fact23.v (DELTA-23-A, docs/delta-23-a.md) reads the facts of SD 2.3 off the
#   executions that were registered for SD 2.1;
# - a client that may send anything (DELTA-O72-A, docs/delta-o72-a.md): the
#   connection that it has in SD 2.2 uses no grammar of requests, and reading
#   it off an execution asks no rule of its sending or receiving;
# - the responses on the shared connections (DELTA-O73-A, docs/delta-o73-a.md)
#   are matched with nothing of HAProxy, no grammar of what a client sends, no
#   rule of its receiving, and without the facts that were hypotheses before;
# - every result is closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=implementations/whole

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture|Inductive|CoInductive|Variant)\b' $dir/*.v; then
  echo "error: unfinished proof, axiom or inductive relation in $dir" >&2
  exit 1
fi
if grep -rnwE 'IVWhole' --include='*.v' --include=dune theories implementations common | grep -v "^$dir/"; then
  echo "error: a file outside $dir loads IVWhole" >&2
  exit 1
fi

dune build $(for f in $dir/*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
b=_build/default
m=implementations/models
args=(-R $b/theories FvHttp -R $b/implementations/nginx/model NginxFV -R $b/common/compcert compcert.lib
  -R $b/implementations/nginx/bridge FvNgxBridge -R $b/implementations/haproxy/model HapFV -R $b/implementations/haproxy/bridge FvHapBridge
  -R $b/implementations/conformance IVHF -R $b/implementations/lifecycle IVLife -R $b/implementations/delta IVDelta
  -R $b/$m/common DMCommon -R $b/$m/nginx DMNginx -R $b/$m/nginx-proxy DMNgxProxy -R $b/$m/haproxy DMHaproxy -R $b/$m/joint DMJoint
  -R $b/$m/source DMSource -R $b/$m/attribution DMAttr -R $b/implementations/pair IVPair -R $b/implementations/conn IVConn -R $b/$dir IVWhole)
{
  echo "From IVWhole Require $(for f in $dir/*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in $dir/*.v; do
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$(basename "${f%.v}")" '{print "Print Assumptions IVWhole." m "." $2 "."}'
  done
} > "$tmp/CheckIVWhole.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIVWhole.v")
[ "$n" -ge 20 ] || { echo "error: only $n results found in $dir" >&2; exit 1; }
check_closed "one execution of nginx and nginx" "$tmp/CheckIVWhole.v" "${args[@]}"

mods() { ls "$@" | sed 's!.*/!!; s!\.v$!!' | paste -sd'|' -; }
bridge=$(mods implementations/nginx/bridge/*.v implementations/nginx/model/*.v)
# the files of theories/ named Hap* are left out, as in check-iv-pair.sh
hap=$(mods implementations/haproxy/bridge/*.v implementations/haproxy/model/*.v $m/haproxy/*.v | tr '|' '\n' | grep -vxF "$(echo "$bridge" | tr '|' '\n')" | paste -sd'|' -)
{
  echo "From IVWhole Require OneRegister."
  for c in one_registers one_real_source; do echo "Print All Dependencies IVWhole.OneRegister.$c."; done
} > "$tmp/Uses.v"
rocq compile "${args[@]}" "$tmp/Uses.v" > "$tmp/Uses.out"
grep -q 'BF\.jsays :$' "$tmp/Uses.out" || { echo "error: no dependencies read" >&2; exit 1; }
if grep -E "^([A-Za-z_0-9']+\.)*($hap)\.[A-Za-z_0-9'.]+ :|^([A-Za-z_0-9']+\.)*Kept_b :" "$tmp/Uses.out"; then
  echo "error: the theorems of $dir use these" >&2; exit 1
fi
echo "ok: the registered execution uses nothing of HAProxy and does not ask that the connection to the origin was kept"

{
  echo "From IVWhole Require PoolWide PoolBook."
  for c in PoolBook.pool_conn_safe PoolWide.wide_sd21 PoolWide.wide_registers PoolWide.wide_real PoolWide.wide_whole; do echo "Print All Dependencies IVWhole.$c."; done
} > "$tmp/Pool.v"
rocq compile "${args[@]}" "$tmp/Pool.v" > "$tmp/Pool.out"
# a record is not listed, its fields are
grep -q 'phist_w :' "$tmp/Pool.out" && grep -q 'fa_down :' "$tmp/Pool.out" || { echo "error: no dependencies read for many clients" >&2; exit 1; }
if grep -E "^([A-Za-z_0-9']+\.)*($hap)\.[A-Za-z_0-9'.]+ :|^([A-Za-z_0-9']+\.)*(Writes|Up_asks|fi_up) :" "$tmp/Pool.out"; then
  echo "error: the theorems on many clients ask something of the requests to the origins, or use HAProxy" >&2; exit 1
fi
echo "ok: with many clients nothing is asked of the requests to the origins"

# The concrete refusal witness uses a persistent example. Check only
# the universal delivery and reuse guarantees for persistence dependencies.
{
  echo "From IVWhole Require SKDelivery."
  for c in configured_delivery delivery_isolation before_reuse reuse_requires_completion after_refusal refusal_last; do
    echo "Print All Dependencies IVWhole.SKDelivery.$c."
  done
} > "$tmp/Delivery.v"
rocq compile "${args[@]}" "$tmp/Delivery.v" > "$tmp/Delivery.out"
grep -q 'real_took_b :$' "$tmp/Delivery.out" || { echo "error: no delivery dependencies read" >&2; exit 1; }
if grep -E "^([A-Za-z_0-9']+\.)*(Kept_b|Kept_down) :" "$tmp/Delivery.out"; then
  echo "error: SK delivery relies on a connection persistence hypothesis" >&2; exit 1
fi
echo "ok: SK delivery uses neither Kept_down nor Kept_b"

{
  echo "From DMAttr Require OuterConn OuterMany."
  for c in OuterConn.oside_desync OuterConn.unmark_side OuterConn.in_step OuterConn.outer_lawful OuterMany.outer_wider; do echo "Print All Dependencies DMAttr.$c."; done
} > "$tmp/OuterAny.v"
{
  echo "From IVWhole Require OuterSeen."
  for c in seen_run asks_seen takes_seen vague_seen; do echo "Print All Dependencies IVWhole.OuterSeen.$c."; done
} > "$tmp/OuterRead.v"
for f in OuterAny OuterRead; do rocq compile "${args[@]}" "$tmp/$f.v" > "$tmp/$f.out"; done
grep -q '^OuterConn\.' "$tmp/OuterAny.out" && grep -q 'phist_o :' "$tmp/OuterRead.out" || { echo "error: no dependencies read for a client that may send anything" >&2; exit 1; }
if grep -E "^([A-Za-z_0-9']+\.)*(Grammar|Spec|HF[A-Z][A-Za-z0-9]*)\.[A-Za-z_0-9'.]+ :" "$tmp/OuterAny.out" ||
   grep -E "^([A-Za-z_0-9']+\.)*(by_rfc|Writes|Kept_b|Kept_down) :" "$tmp/OuterRead.out"; then
  echo "error: the connection of a client that may send anything asks for a rule of sending or receiving" >&2; exit 1
fi
echo "ok: the connection of a client that may send anything asks no rule of its sending"

{
  echo "From IVWhole Require UpOuter."
  for c in responses_same transaction responses_apart octet_from outer_agree idle_even failed_never; do echo "Print All Dependencies IVWhole.UpOuter.$c."; done
} > "$tmp/UpOuter.v"
rocq compile "${args[@]}" "$tmp/UpOuter.v" > "$tmp/UpOuter.out"
grep -q 'phist_o :' "$tmp/UpOuter.out" && grep -q 'tn_stand :' "$tmp/UpOuter.out" || { echo "error: no dependencies read for the responses on shared connections" >&2; exit 1; }
if grep -E "^([A-Za-z_0-9']+\.)*($hap)\.[A-Za-z_0-9'.]+ :|^([A-Za-z_0-9']+\.)*(by_rfc|Writes|Fit|Fit_any|Kept_b|Kept_down|DownAgree) :" "$tmp/UpOuter.out"; then
  echo "error: the responses on shared connections are matched with a rule of the client, a hypothesis of an older result, or HAProxy" >&2; exit 1
fi
echo "ok: the responses on shared connections are matched for clients that may send anything"

finish_checks
