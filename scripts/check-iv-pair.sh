#!/usr/bin/env bash
# IV-XV (docs/iv-xv.md): the proof that a client, nginx as a proxy and nginx
# as an origin have no desync, implementations/pair/ (library IVPair):
# - nothing else loads it;
# - it loads the frozen facts of DELTA and SD 2.0 and defines no judgement of
#   its own: its inductive relations are the steps of the whole, the same steps
#   as they were before DELTA-O13-D (compared in WholeBefore), and the runs of
#   the witnesses, and no more;
# - what the client did ([client_facts], [Kstep]) uses no constant of a role
#   model, and what the two nginx did ([PairFacts.jsays]) none of the client.
#   So that the two counts meet is not put in by a definition;
# - no step or theorem asks for the bound on the count of a body
#   (IV-O600); the role of the origin has none either (scripts/check-delta-i.sh);
#   and the domain asks for none on the octets of the client (DELTA-O13-C);
# - the theorems use no constant of a model or bridge of HAProxy;
# - every result is closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=implementations/pair

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' $dir/*.v; then
  echo "error: unfinished proof or axiom in $dir" >&2
  exit 1
fi
if grep -rnwE 'IVPair' --include='*.v' --include=dune theories implementations common | grep -v "^$dir/"; then
  echo "error: a file outside $dir loads IVPair" >&2
  exit 1
fi
python3 - <<'PY'
import glob, re, sys
own = {"ClientRun.v": ["wstep"], "WholeWit.v": ["Go"], "WholeBefore.v": ["wstep_before"]}
bad = []
for f in sorted(glob.glob("implementations/pair/*.v")):
    s = open(f, encoding="utf-8").read()
    while (t := re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", "", s, flags=re.S)) != s: s = t
    got = re.findall(r"\b(?:Inductive|CoInductive|Variant)\s+(\w+)", s)
    if got != own.get(f.split("/")[-1], []): bad.append(f"{f}: inductive definitions {got}")
    if re.search(r"\bSmall\b", s): bad.append(f"{f}: the bound Small is back (IV-O600)")
dom = re.search(r"\bDefinition Domain_w\b.*?\.(?=\s)", open("implementations/pair/ClientRun.v", encoding="utf-8").read(), flags=re.S)
if not dom or "Short" in dom[0]: bad.append("ClientRun.v: Domain_w is not found, or the bound on the octets of the client is back (DELTA-O13-C)")
if bad: sys.exit("error:\n" + "\n".join(bad))
PY

dune build $(for f in $dir/*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
b=_build/default
m=implementations/models
args=(-R $b/theories FvHttp -R $b/implementations/nginx/model NginxFV -R $b/common/compcert compcert.lib
  -R $b/implementations/nginx/bridge FvNgxBridge -R $b/implementations/haproxy/model HapFV -R $b/implementations/haproxy/bridge FvHapBridge
  -R $b/implementations/conformance IVHF -R $b/implementations/lifecycle IVLife
  -R $b/$m/common DMCommon -R $b/$m/nginx DMNginx -R $b/$m/nginx-proxy DMNgxProxy -R $b/$m/haproxy DMHaproxy -R $b/$m/joint DMJoint -R $b/$dir IVPair)
{
  echo "From IVPair Require $(for f in $dir/*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in $dir/*.v; do
    awk -v m="$(basename "${f%.v}")" '/^Module NS\.$/ {q = "NS."} /^End NS\.$/ {q = ""}
      match($0, /^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+/) {split(substr($0, RSTART, RLENGTH), a, " "); print "Print Assumptions IVPair." m "." q a[2] "."}' "$f"
  done
} > "$tmp/CheckIVPair.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIVPair.v")
[ "$n" -ge 300 ] || { echo "error: only $n results found in $dir" >&2; exit 1; }
check_closed "client, nginx and nginx" "$tmp/CheckIVPair.v" "${args[@]}"

uses() {  # uses NAME FORBIDDEN SEEN REQUIRE CONSTANT...: none of the modules FORBIDDEN, and SEEN is there, so the list is not empty
  local name=$1 no=$2 seen=$3 req=$4 c; shift 4
  { echo "$req"; for c in "$@"; do echo "Print All Dependencies $c."; done; } > "$tmp/$name.v"
  rocq compile "${args[@]}" "$tmp/$name.v" > "$tmp/$name.out"
  grep -qE "^$seen :" "$tmp/$name.out" || { echo "error: no dependencies read for $name" >&2; exit 1; }
  if grep -E "^($no)\.[A-Za-z_0-9'.]+ :" "$tmp/$name.out"; then echo "error: $name uses these" >&2; exit 1; fi
  echo "ok: $name uses nothing of $(echo "$no" | tr '|' '\n' | wc -l) modules"
}
mods() { ls "$@" | sed 's!.*/!!; s!\.v$!!' | paste -sd'|'; }
roles=$(mods $m/nginx/*.v $m/nginx-proxy/*.v $m/haproxy/*.v $m/joint/*.v)
bridge=$(mods implementations/nginx/bridge/*.v implementations/nginx/model/*.v)
# the files of theories/ named Hap* are left out: some lemmas about lists are there
hap=$(mods implementations/haproxy/bridge/*.v implementations/haproxy/model/*.v $m/haproxy/*.v | tr '|' '\n' | grep -vxF "$(echo "$bridge" | tr '|' '\n')" | paste -sd'|')
uses ClientFacts "$roles|$bridge" 'HFClientConn\.c_owner' "From IVPair Require ClientRun." IVPair.ClientRun.client_facts IVPair.ClientRun.Kstep
uses NginxFacts "HFClientConn|HFClientRead|HFXRun|HFConn" 'NgxSide\.s_resp' "From DMJoint Require PairFacts." DMJoint.PairFacts.jsays
uses WholeProof "$hap" 'ClientRun\.Kstep' "From IVPair Require WholeSafe WholeBound ClientTold." \
  IVPair.WholeSafe.whole_safe IVPair.WholeSafe.whole_right IVPair.WholeSafe.whole_seen IVPair.WholeSafe.did_into \
  IVPair.WholeBound.source_bound IVPair.WholeBound.whole_apart IVPair.ClientTold.octet_is IVPair.ClientTold.head_open_none IVPair.ClientTold.step_told

finish_checks
