#!/usr/bin/env bash
# IV-XV (docs/iv-xv.md): the proof that a client, nginx as a proxy and nginx
# as an origin have no desync, implementations/pair/ (library IVPair):
# - nothing else loads it but the proof about one connection
#   (implementations/conn/, scripts/check-iv-conn.sh);
# - it loads the frozen facts of DELTA and SD 2.0 and defines no judgement of
#   its own: its inductive relations are the steps of the whole, the same steps
#   as they were before DELTA-O13-D (compared in WholeBefore), the runs of the
#   witnesses, and the facts told in the terms of SD 2.1 ([ConnSide]);
# - what the client did ([client_facts], [Kstep]) uses no constant of a role
#   model, and what the two nginx did ([PairFacts.jsays]) none of the client.
#   So that the two counts meet is not put in by a definition;
# - no step or theorem asks for the bound on the count of a body
#   (IV-O600); the role of the origin has none either (scripts/check-delta-i.sh);
#   and the domain asks for none on the octets of the client (DELTA-O13-C);
# - the theorems use no constant of a model or bridge of HAProxy;
# - IV-XVI (docs/iv-xvi.md): the links of SD 2.1 are put together with no
#   implementation named ([LinkRun]), and the count of handlers started
#   ([JobNo.jobs]) uses nothing of the client;
# - IV-XVII (docs/iv-xvii.md): the same for an origin that may refuse; it uses
#   no constant of HAProxy or of the client;
# - IV-XVIII (docs/iv-xviii.md): that the two interfaces of SD 2.1 agree is
#   shown with no implementation named (PledgeSame, OneConn, OverConn, OverLink);
#   where a refused request began is measured at the origin alone (stood);
# - IV-XIX (docs/iv-xix.md): the same where both nginx may refuse, with the
#   client before them;
# - IV-XX (docs/iv-xx.md): a connection at any moment, and two connections as
#   one execution of TRLink, with no implementation named (PartConn, PartLink);
# - IV-XXI (docs/iv-xxi.md): what each octet was taken from is said without the
#   record: its definition uses nothing of the files that make the record;
# - IV-XXIV (docs/iv-xxiv.md): a connection on which a request was refused, with
#   no implementation named (RefuseRun); and nginx + nginx;
# - IV-XXII (docs/iv-xxii.md): what a pool of connections has to keep is said
#   with no implementation named (PoolRight, PoolRule, PoolSource);
# - DELTA-V (docs/delta-v.md): the steps of many clients, a pool and its
#   origins name no judgement of SD 2.0 or 2.1 (PoolWorld), so none is left out
#   for being unsafe; the entries of the pool do not look at whom the model
#   notes a request for (PoolLoans.deals); and connections are put together
#   with no implementation named (PoolLink); what an octet was really taken
#   from is said without the record and without a judgement (PoolTaken.Taken);
# - DELTA-D1-A (docs/delta-d1-a.md): the same steps where the proxy and the
#   origins refuse requests, and who made an answer and each octet of it: no
#   judgement is used for these either (RefuseWorld, RefuseFacts);
# - DELTA-D1-B (docs/delta-d1-b.md): the same history where a client may send a
#   body in chunks, and what was read and written of a body at each of its four
#   places: no judgement is used for these either (ChunkWorld, ChunkFacts);
# - DELTA-D2-A (docs/delta-d2-a.md): the same history where a client may send
#   any octets: what a line lets it do and what the program did with the octets
#   uses no grammar and no client of HF (OuterClient.Can, OuterFacts.Took);
#   what was sent, read, meant and used is said without a judgement;
# - DELTA-D2-B (docs/delta-d2-b.md): the attempts for one request on many
#   connections, and how each ended: the rule of the source for a second attempt
#   is said without the model (TryRule.again), and the book of the attempts
#   without a judgement and without what a client meant (TryBook, TryFacts);
# - DELTA-D2-C1 (docs/delta-d2-c1.md): what an origin read, if the reading has
#   an end and if it answered is said of the origin alone, with no proxy, no
#   attempt and no client (NgxServe); the joint facts use no
#   rule of a client of HF-X, strict or not, and nothing of HAProxy (ServeJoint):
#   of a client they use only the field of the octets that it sent (c_out).  A module
#   that is only another name (ClientRun.X is NgxProxy) is read as the module that
#   it names, so neither a name hides a use nor looks like one;
# - DELTA-D2-C2-A (docs/delta-d2-c2-a.md): what is on the way between the two
#   ends of a connection, who has found what of its end, and why an attempt
#   ended: no judgement is used for these either (TcpWorld, TcpFacts), what a
#   step needs of the line is said of octets and ends alone, and the decision
#   about another attempt names no step of the model (TcpWorld.decide);
# - DELTA-O91 (docs/delta-o91.md): the executions of D2-B and D2-C1 are in that
#   layer too (TcpWhen, TcpOld), and nothing of HAProxy is used for it;
# - DELTA-D2-C2-B, DELTA-O90 (docs/delta-d2-c2-b.md): workers, clocks and timers
#   beside that layer. They use no judgement either (LifeWorld), when a timer is
#   set again and its deadline name no step of the model (NgxTimes.Reset, with
#   the models of nginx since DELTA-D3-B), and
#   nothing of HAProxy is used (LifeTime, LifePart, LifeEnd, LifeOld, LifeTwo);
# - DELTA-O93 (docs/delta-o93.md): the limits beside that layer. They use no
#   judgement (CapWorld), and nothing of HAProxy is used (CapTime, CapOld, CapTwo);
# - DELTA-O95 (docs/delta-o95.md): which connection of a cache is used and which
#   is closed for another, beside that layer. The rules use no judgement
#   (CacheWorld), and nothing of HAProxy is used (CacheFacts, CacheOld, CacheTwo);
# - DELTA-O92 (docs/delta-o92.md): the other executions of the older layers are in
#   the layer with the limits and the order of the caches (OldKept, OldOne, OldTwo,
#   OldEnd), and nothing of HAProxy is used for it;
# - every result is closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=implementations/pair

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' $dir/*.v; then
  echo "error: unfinished proof or axiom in $dir" >&2
  exit 1
fi
if grep -rnwE 'IVPair' --include='*.v' --include=dune theories implementations common | grep -vE "^($dir|implementations/conn|implementations/whole)/"; then
  echo "error: a file outside $dir loads IVPair" >&2
  exit 1
fi
python3 - <<'PY'
import glob, re, sys
own = {"ClientRun.v": ["wstep"], "ConnSide.v": ["Conn_facts", "Conn_deeds"], "OneConn.v": ["Talk"], "WholeWit.v": ["Go"],
       "FrontRun.v": ["front_step"], "WholeBefore.v": ["wstep_before"], "RefusedFrontWit.v": ["Go"], "WideFrontWit.v": ["Go"],
       "SameHead.v": ["eats"], "TakenFrom.v": ["from", "ann_field", "ann_fields", "ann_frame", "ann_head", "eat_from", "wrote"], "RefuseTaken.v": ["wide_wrote"], "RefusePage.v": ["part"],
       "PoolView.v": ["xstep", "xrun", "mrun"], "PoolRule.v": ["step", "run", "qstep", "qrun"], "PoolSource.v": ["wstep", "wrun"], "PoolWit.v": ["psteps"],
       "PoolLoans.v": ["deal", "stand", "lrun"], "PoolWorld.v": ["pstep_w"], "PoolRefuse.v": ["xwstep", "xwrun", "wrun", "wlrun", "goes_w"],
       "RefuseWorld.v": ["pstep_r", "New_step", "maker"], "RefuseFacts.v": ["gives"],
       "PoolChunk.v": ["xbstep", "xbrun", "brun", "blrun", "goes_b"], "ChunkWorld.v": ["pstep_c", "Chunk_step", "pstep_any"],
       "OuterClient.v": ["xdo"], "OuterWorld.v": ["pstep_o", "same_deed"], "OuterFacts.v": ["told"], "OneEnd.v": ["Nginx_at"],
       "TryRule.v": ["why"], "TryBook.v": ["fate", "entry", "rst", "trun"],
       "TcpLine.v": ["conn", "endp"], "TcpWorld.v": ["stop", "timer", "cause", "reason", "note", "Travels", "Why", "notes", "lstep"], "TcpFacts.v": ["aside"],
       "OldKept.v": ["goes"],
       "LifeWorld.v": ["wid", "tstep"], "CapWorld.v": ["lent_step", "cstep"],
       "CacheWorld.v": ["Why_shut", "outs", "qstep", "turn"]}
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
  -R $b/implementations/conformance IVHF -R $b/implementations/lifecycle IVLife -R $b/implementations/delta IVDelta
  -R $b/$m/common DMCommon -R $b/$m/nginx DMNginx -R $b/$m/nginx-proxy DMNgxProxy -R $b/$m/haproxy DMHaproxy -R $b/$m/joint DMJoint -R $b/$m/source DMSource -R $b/$dir IVPair)
{
  echo "From IVPair Require $(for f in $dir/*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in $dir/*.v; do
    awk -v m="$(basename "${f%.v}")" '/^Module NS\.$/ {q = "NS."} /^End NS\.$/ {q = ""}
      match($0, /^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+/) {split(substr($0, RSTART, RLENGTH), a, " "); print "Print Assumptions IVPair." m "." q a[2] "."}' "$f"
  done
} > "$tmp/CheckIVPair.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIVPair.v")
[ "$n" -ge 500 ] || { echo "error: only $n results found in $dir" >&2; exit 1; }
check_closed "client, nginx and nginx" "$tmp/CheckIVPair.v" "${args[@]}"

uses() {  # uses NAME FORBIDDEN SEEN REQUIRE CONSTANT...: none of the modules FORBIDDEN, and SEEN is there, so the list is not empty
  local name=$1 no=$2 seen=$3 req=$4 c; shift 4
  { echo "$req"; for c in "$@"; do echo "Print All Dependencies $c."; done; } > "$tmp/$name.v"
  rocq compile "${args[@]}" "$tmp/$name.v" > "$tmp/$name.out"
  if [ -n "${REAL:-}" ]; then sed -i -E -f "$tmp/real.sed" "$tmp/$name.out"; fi
  grep -qE "^$seen :" "$tmp/$name.out" || { echo "error: no dependencies read for $name" >&2; exit 1; }
  if grep -E "^($no)\.[A-Za-z_0-9'.]+ :" "$tmp/$name.out" | grep -vE "^(${BUT:-}) :"; then echo "error: $name uses these" >&2; exit 1; fi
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
# PairSD and BodySD name no implementation here: the reading of the frozen facts (IV-XV) is in BodySD since DELTA-III-C2
uses LinkOnly "$(echo "$roles|$bridge" | tr '|' '\n' | grep -vxE 'PairSD|BodySD' | paste -sd'|')" 'TRLink\.Rec_of' "From IVPair Require LinkRun." \
  IVPair.LinkRun.links_run IVPair.LinkRun.links_record IVPair.LinkRun.links_right IVPair.LinkRun.links_core IVPair.LinkRun.links_source
uses Jobs "NgxFacts|NgxProxy|NgxProxyFacts|HFClientConn|HFClientRead|HFXRun|HFConn|ClientRun" 'NgxSide\.s_cur' "From IVPair Require JobNo." IVPair.JobNo.jobs
uses LinkProof "$hap" 'ClientRun\.Kstep' "From IVPair Require WholeLinks JobNo LinkWit." \
  IVPair.WholeLinks.whole_run IVPair.WholeLinks.whole_sd21 IVPair.WholeLinks.whole_core21 IVPair.WholeLinks.whole_source \
  IVPair.WholeLinks.source_first IVPair.JobNo.job_answer IVPair.JobNo.job_sent IVPair.LinkWit.link_two IVPair.LinkWit.link_wrong
uses Refusal "$hap|HFClientConn|HFClientRead|HFXRun|HFConn|ClientRun" 'Refused\.refusing_origin' "From IVPair Require RefusedWit." \
  IVPair.RefusedLined.refused_core IVPair.RefusedLined.refused_backed IVPair.RefusedLined.refused_safe IVPair.RefusedWit.refused_told IVPair.RefusedWit.refused_sharp
uses Agree "$(echo "$roles|$bridge" | tr '|' '\n' | grep -vxE 'PairSD|BodySD' | paste -sd'|')" 'TRLinks\.pledge1' "From IVPair Require OverConn OverLink." \
  IVPair.PledgeSame.same_verdict IVPair.PledgeSame.lined_pledge IVPair.OneConn.talk_spoken IVPair.OverConn.over_expressed IVPair.OverLink.same_relay
uses Expressed "$hap" 'TRLinks\.pledge1' "From IVPair Require OverHops." \
  IVPair.OverNgx.ngx_expressed IVPair.OverWit.over_two IVPair.OverHops.ngx_hops IVPair.OverHops.hops_two
uses Parts "$(echo "$roles|$bridge" | tr '|' '\n' | grep -vxE 'PairSD|BodySD' | paste -sd'|')" 'TRLinks\.pledge1' "From IVPair Require PartLink." \
  IVPair.PartRun.partly_run IVPair.PartSeen.part_quiet IVPair.PartFull.full_quiet IVPair.PartLink.one_run IVPair.PartLink.one_quiet IVPair.PartLink.one_source
uses PartProof "$hap" 'TRLinks\.pledge1' "From IVPair Require PartWit." IVPair.PartWhole.ngx_link IVPair.PartWhole.ngx_link_part IVPair.PartWit.part_two
uses Sources "$hap|ConnDrawn|WholeLinks|PartWhole|LinkRun|TRLink|TRLinks|HFClientConn|HFClientRead|HFXRun|HFConn" 'NgxProxy\.decide_head' "From IVPair Require TakenFrom." IVPair.TakenFrom.wrote
uses OneRow "$hap|HFClientConn|HFClientRead|HFXRun|HFConn|ClientRun" 'NgxProxy\.up_frame' "From IVPair Require SameHead." IVPair.SameHead.px_framed IVPair.SameHead.wrote_row
uses TakenProof "$hap" 'TakenLink\.real_took' "From IVPair Require TakenWit." \
  IVPair.TakenLink.ngx_registers IVPair.TakenLink.ngx_registers_part IVPair.SameInstance.same_instance IVPair.TakenWit.taken_two
uses Refusing "$(echo "$roles|$bridge" | tr '|' '\n' | grep -vxE 'PairSD|BodySD' | paste -sd'|')" 'TRPart1\.part_side' "From IVPair Require RefuseRun." \
  IVPair.RefuseRun.refusing_solid IVPair.RefuseRun.sw_prun IVPair.RefuseRun.got_so IVPair.RefuseRun.sw_quiet
uses RefusingProof "$hap" 'BothRefuse\.wide_proxy' "From IVPair Require RefuseWit RefuseTakenWit RefusePage RefuseInstance." \
  IVPair.RefuseNgx.both_link IVPair.RefuseNgx.both_verdicts IVPair.RefuseWit.proxy_refuses IVPair.RefuseWit.origin_refuses \
  IVPair.RefuseTaken.both_registers IVPair.RefuseTaken.own_page IVPair.RefuseTakenWit.own_page_real IVPair.RefuseTakenWit.passed_page_real \
  IVPair.RefusePage.ann_text IVPair.RefusePage.self_page IVPair.RefuseInstance.one_instance IVPair.RefuseInstance.row_at_origin
uses Stood "NgxProxy|NgxProxyFacts|HFClientConn|HFClientRead|HFXRun|HFConn|ClientRun" '[A-Za-z.]+\.s_lives' "From IVPair Require RefusedStood." IVPair.RefusedStood.stood
uses Pages "$hap|HFClientConn|HFClientRead|HFXRun|HFConn|ClientRun" 'Refused\.refusing_origin' "From IVPair Require RefusedStood." \
  IVPair.RefusedStood.all_safe IVPair.RefusedStood.page_made IVPair.RefusedStood.page_checked IVPair.RefusedStood.stood_adds
uses Both "$hap" 'BothRefuse\.wide_proxy' "From IVPair Require WideWhole WideFrontWit." \
  IVPair.WideWhole.both_safe IVPair.WideWhole.both_right IVPair.WideWhole.both_looked IVPair.WideWhole.both_checked IVPair.WideFrontWit.refused_client
uses Origin "$hap" 'Refused\.refusing_origin' "From IVPair Require RefusedFrontWit." IVPair.RefusedWhole.front_safe IVPair.RefusedFrontWit.refused_front
uses Pool "$roles|$bridge|NodeSource|EarlyPool" 'TRMany\.Sent_for' "From IVPair Require PoolRight PoolRule." \
  IVPair.PoolRight.ledger_safe IVPair.PoolRight.ledger_exact IVPair.PoolRule.lent_right IVPair.PoolRule.each_counts IVPair.PoolRule.queue_right IVPair.PoolRule.books_ledger
uses PoolBoth "$roles|$bridge|NodeSource|EarlyPool" 'EarlyConn\.right' "From IVPair Require PoolSource." \
  IVPair.PoolSource.whole_right IVPair.PoolSource.whole_exact IVPair.PoolSource.once_whole IVPair.PoolSource.late_whole
uses PoolNginx "$hap|HFClientConn|HFClientRead|HFXRun|HFConn|ClientRun" 'PoolView\.as_one' "From IVPair Require PoolNgx PoolWit." \
  IVPair.PoolView.pool_seen IVPair.PoolDraw.pool_drawn IVPair.PoolNgx.ngx_pool_exact IVPair.PoolWit.pool_two
uses PoolSteps "TRCommon|TRDesync|TRUnits|TRTwice|TRRelay|TRLink|TRMany|PoolRight|PoolRule|PoolNgx|PoolJoin" 'PoolView\.Alone' "From IVPair Require PoolWorld." IVPair.PoolWorld.phist_w
uses RefuseSteps "TRCommon|TRDesync|TRUnits|TRTwice|TRRelay|TRLink|TRMany|PoolRight|PoolRule|PoolNgx|PoolJoin" 'PoolView\.Alone' "From IVPair Require RefuseFacts." \
  IVPair.RefuseWorld.phist_r IVPair.RefuseWorld.made_by IVPair.RefuseFacts.gives IVPair.RefuseFacts.Answered
uses ChunkSteps "TRCommon|TRDesync|TRUnits|TRTwice|TRRelay|TRLink|TRMany|PoolRight|PoolRule|PoolNgx|PoolJoin" 'PoolView\.Alone' "From IVPair Require ChunkFacts." \
  IVPair.ChunkWorld.phist_c IVPair.ChunkWorld.Sendable IVPair.ChunkFacts.In_body IVPair.ChunkFacts.Attempt
uses PoolEntries "PoolView" 'NgxProxy\.u_open' "From IVPair Require PoolLoans." IVPair.PoolLoans.deals IVPair.PoolLoans.loans
uses PoolPut "$roles|$bridge|PoolView|PoolLoans" 'TRMany\.Sent_for|TRLink\.Rec_of' "From IVPair Require PoolLink." IVPair.PoolLink.multi_run IVPair.PoolLink.multi_rec IVPair.PoolLink.multi_sent
uses PoolWhole "$hap" 'PoolWorld\.phist_w' "From IVPair Require PoolGive PoolOne PoolTwo." \
  IVPair.PoolGive.given IVPair.PoolGive.handed IVPair.PoolOne.one_client IVPair.PoolTwo.two_clients
uses PoolSources "$hap|ConnDrawn|PoolDraw|PoolNgx|PoolJoin|PoolGive|PoolSeen|TRDesync|TRRelay|TRLink|HFClientConn|HFClientRead|HFXRun|HFConn" 'NgxProxy\.decide_head' "From IVPair Require PoolTaken." IVPair.PoolTaken.Taken
uses PoolReal "$hap" 'PoolWorld\.phist_w' "From IVPair Require PoolSeenWit PoolTakenWit." \
  IVPair.PoolSeen.pool_sd21 IVPair.PoolSeenWit.two_joint IVPair.PoolTaken.pool_real IVPair.PoolTaken.pool_whole IVPair.PoolTakenWit.two_taken

uses RefuseMany "$hap" 'RefuseWorld\.phist_r' "From IVPair Require RefuseFacts RefuseTwo." \
  IVPair.RefuseWorld.or_refusal_of IVPair.RefuseFacts.each_octet IVPair.RefuseTwo.beside_a_refusal IVPair.RefuseTwo.refused_by_origin
uses ChunkMany "$hap" 'ChunkWorld\.phist_c' "From IVPair Require ChunkFacts ChunkTwo." \
  IVPair.ChunkFacts.one_body IVPair.ChunkFacts.moment_body IVPair.ChunkFacts.each_octet_c IVPair.ChunkTwo.chunks_beside IVPair.ChunkTwo.chunks_told

uses OuterSteps "TRCommon|TRDesync|TRUnits|TRTwice|TRRelay|TRLink|TRMany|PoolRight|PoolRule|PoolNgx|PoolJoin" 'PoolView\.Alone' "From IVPair Require OuterFacts." \
  IVPair.OuterWorld.phist_o IVPair.OuterFacts.Took IVPair.OuterFacts.what_meant IVPair.OuterFacts.used_for IVPair.OuterFacts.At_hand
# sending: no message that parses, no client of HF
uses OuterSends "$roles|$bridge|HFOctets|HFClientConn|HFClientRead|HFXRun|ClientRun" 'OuterClient\.sent' "From IVPair Require OuterClient." IVPair.OuterClient.Can IVPair.OuterClient.sent
# and what the program took is said without a client of HF
uses OuterTook "HFXRun|HFClientRead|HFClientConn|ClientRun" '[A-Za-z.]+\.s_lives' "From IVPair Require OuterFacts." IVPair.OuterFacts.Took
uses OuterMany "$hap" 'OuterWorld\.phist_o' "From IVPair Require OuterFacts OuterTwo." \
  IVPair.OuterFacts.three_names IVPair.OuterFacts.strict_means IVPair.OuterTwo.outside_beside IVPair.OuterTwo.loose_through

# the rule of the source names no step of the model
uses TryRules "$roles|PoolView|PoolLoans|PoolChunk|TryBook" 'TryRule\.is_error' "From IVPair Require TryRule." IVPair.TryRule.again IVPair.TryRule.dflt
uses TryBooks "TRCommon|TRDesync|TRUnits|TRTwice|TRRelay|TRLink|TRMany|PoolRight|PoolRule|PoolNgx|PoolJoin|OuterClient|OuterFacts|HFXRun|ClientRun" 'PoolView\.Alone' "From IVPair Require TryBook TryFacts." \
  IVPair.TryBook.trun IVPair.TryBook.Ended IVPair.TryBook.trials IVPair.TryFacts.on_wire IVPair.TryFacts.at_origin
uses TryMany "$hap" 'ChunkWorld\.phist_any' "From IVPair Require TryFacts TryTwo." \
  IVPair.TryFacts.once_read_once IVPair.TryFacts.source_attempt IVPair.TryFacts.lost_still IVPair.TryTwo.retry_beside

# FILE.A.x is M.x, for each `Module A := ... M.` of FILE
grep -HoE '^Module [A-Za-z0-9_]+ := [A-Za-z0-9_.]+' $m/*/*.v $dir/*.v | sed -E "s!^.*/([A-Za-z0-9_']+)\.v:Module ([A-Za-z0-9_]+) := ([A-Za-z0-9_]+\.)*([A-Za-z0-9_]+)\.?\$!s/^\1\\\\.\2\\\\./\4./!" > "$tmp/real.sed"
grep -qxF 's/^ClientRun\.X\./NgxProxy./' "$tmp/real.sed" || { echo "error: the other names of modules are not read" >&2; exit 1; }
client="HFXRun|ClientRun|HFClientConn|HFClientRead|HFConn|ClientTold|WholeSafe"
REAL=1 uses ServeAlone "NgxProxy|NgxProxyFacts|NgxProxyChunk|PoolView|PoolLoans|PoolWorld|ChunkWorld|TryBook|OuterClient|$client|TRCommon|TRDesync" 'NgxSide\.s_lives' "From DMNginx Require NgxServe." \
  DMNginx.NgxServe.reading_of DMNginx.NgxServe.Answered DMNginx.NgxServe.serves DMNginx.NgxServe.serve_run
REAL=1 BUT='HFClientConn\.c_out' uses ServeFacts "$hap|$client" 'ChunkWorld\.phist_any' "From IVPair Require ServeJoint." \
  IVPair.ServeJoint.may_wait IVPair.ServeJoint.goes_on_alone IVPair.ServeJoint.handled IVPair.ServeJoint.refused IVPair.ServeJoint.made_once IVPair.ServeJoint.never_before
uses ServeMany "$hap" 'OuterWorld\.phist_o' "From IVPair Require ServeTwo." IVPair.ServeTwo.serve_beside IVPair.ServeTwo.may_end
REAL=1 uses TcpDecides "$roles|PoolView|PoolLoans|PoolChunk|TryBook|OuterClient|OuterWorld" 'TryRule\.again' "From IVPair Require TcpWorld." IVPair.TcpWorld.decide
REAL=1 uses TcpSteps "$hap|TRCommon|TRDesync|TRUnits|TRTwice|TRRelay|TRLink|TRMany|PoolRight|PoolRule|PoolNgx|PoolJoin|OuterFacts" 'PoolView\.Alone' "From IVPair Require TcpFacts." \
  IVPair.TcpWorld.lhist IVPair.TcpWorld.Fit IVPair.TcpWorld.Later IVPair.TcpFacts.half IVPair.TcpFacts.aside
uses TcpMany "$hap" 'OuterWorld\.phist_o' "From IVPair Require TcpFail TcpFacts TcpTwo." \
  IVPair.TcpFail.retry_gate IVPair.TcpFail.log_book IVPair.TcpFail.log_true IVPair.TcpFacts.other_then_pool IVPair.TcpFacts.pool_then_other \
  IVPair.TcpTwo.two_rules IVPair.TcpTwo.half_closed IVPair.TcpTwo.timer_race
uses TcpOldMany "$hap" 'TcpWorld\.lhist' "From IVPair Require TcpWhen TcpOld." \
  IVPair.TcpWhen.lift_at IVPair.TcpWhen.must_cut IVPair.TcpOld.retry_there IVPair.TcpOld.serve_there
REAL=1 uses LifeTimers "$(echo "$roles" | tr '|' '\n' | grep -vxF NgxTimes | paste -sd'|')|PoolView|PoolLoans|PoolChunk|TryBook|TryRule|OuterClient|OuterWorld" 'NgxTimes\.hi' "From DMNginx Require NgxTimes." DMNginx.NgxTimes.Reset
REAL=1 uses LifeSteps "$hap|TRCommon|TRDesync|TRUnits|TRTwice|TRRelay|TRLink|TRMany|PoolRight|PoolRule|PoolNgx|PoolJoin|OuterFacts" 'PoolView\.Alone' "From IVPair Require LifeWorld." \
  IVPair.LifeWorld.thist IVPair.LifeWorld.Tidy
uses LifeMany "$hap" 'TcpWorld\.lhist' "From IVPair Require LifeTime LifePart LifeEnd LifeOld." \
  IVPair.LifeWorld.life_under IVPair.LifeTime.never_early IVPair.LifeTime.timed_by IVPair.LifeTime.in_order IVPair.LifePart.ladder IVPair.LifePart.cut_marks \
  IVPair.LifeEnd.release IVPair.LifeEnd.quit_never_again IVPair.LifeEnd.fault_not_again IVPair.LifeOld.timeless
uses LifeReal "$hap" 'LifeWorld\.thist' "From IVPair Require LifeTwo." \
  IVPair.LifeTwo.late_answer IVPair.LifeTwo.part_answer IVPair.LifeTwo.reload_beside IVPair.LifeTwo.killed_beside
REAL=1 uses CapSteps "$hap|TRCommon|TRDesync|TRUnits|TRTwice|TRRelay|TRLink|TRMany|PoolRight|PoolRule|PoolNgx|PoolJoin|OuterFacts" 'LifeWorld\.Obeys' "From IVPair Require CapWorld." \
  IVPair.CapWorld.chist IVPair.CapWorld.Fact
uses CapMany "$hap" 'LifeWorld\.thist' "From IVPair Require CapTime CapOld CapTwo." \
  IVPair.CapWorld.cap_under IVPair.CapTime.count_dn IVPair.CapTime.old_dn IVPair.CapTime.old_up IVPair.CapTime.thirty IVPair.CapTime.quit_dn IVPair.CapTime.quit_up \
  IVPair.CapOld.old_enters IVPair.CapTwo.last_attempt IVPair.CapTwo.last_request
REAL=1 uses CacheSteps "$hap|TRCommon|TRDesync|TRUnits|TRTwice|TRRelay|TRLink|TRMany|PoolRight|PoolRule|PoolNgx|PoolJoin|OuterFacts" 'NgxCaps\.throws' "From IVPair Require CacheWorld." \
  IVPair.CacheWorld.qhist IVPair.CacheWorld.Rank
uses CacheMany "$hap" 'CapWorld\.chist' "From IVPair Require CacheFacts CacheOld CacheTwo." \
  IVPair.CacheWorld.cache_under IVPair.CacheWorld.rank_all IVPair.CacheFacts.line_exact IVPair.CacheFacts.apart_workers IVPair.CacheFacts.one_line IVPair.CacheFacts.takes_head \
  IVPair.CacheFacts.by_age IVPair.CacheFacts.leaves_why IVPair.CacheFacts.makes_room IVPair.CacheFacts.last_first IVPair.CacheFacts.room_used IVPair.CacheFacts.line_fit IVPair.CacheFacts.quit_line \
  IVPair.CacheOld.line_enters IVPair.CacheTwo.full_cache
uses OldMany "$hap" 'CacheWorld\.qhist' "From IVPair Require OldKept OldOne OldTwo OldEnd." \
  IVPair.OldOne.one_enters IVPair.OldOne.one_kept IVPair.OldTwo.two_clients_kept IVPair.OldTwo.beside_a_refusal_kept \
  IVPair.OldTwo.refused_by_origin_kept IVPair.OldTwo.chunks_beside_kept IVPair.OldTwo.outside_beside_kept IVPair.OldTwo.meant_else_kept \
  IVPair.OldTwo.hundred_beside_kept IVPair.OldTwo.loose_through_kept IVPair.OldTwo.refused_closed_kept \
  IVPair.OldEnd.end_by_timer IVPair.OldEnd.keep_gap IVPair.OldEnd.not_by_keep

finish_checks
