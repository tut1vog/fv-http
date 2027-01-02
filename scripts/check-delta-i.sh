#!/usr/bin/env bash
# DELTA-I (docs/delta-i.md), DELTA-II-A (docs/delta-ii-a.md), DELTA-II-B
# (docs/delta-ii-b.md), DELTA-II-C (docs/delta-ii-c.md), DELTA-III-A
# (docs/delta-iii-a.md), DELTA-III-B (docs/delta-iii-b.md), DELTA-III-C
# (docs/delta-iii-c.md), DELTA-III-D (docs/delta-iii-d.md) and, for HAProxy with many clients and a pool, DELTA-D3-A (docs/delta-d3-a.md) and, with the file server of nginx in one execution, DELTA-D3-B (docs/delta-d3-b.md) and, with responses that HAProxy sends on while they arrive, DELTA-O97 (docs/delta-o97.md): the independent role models in implementations/models/, libraries DMCommon, DMNginx, DMNgxProxy, DMHaproxy
# and DMJoint; DMSource (docs/delta-iv-b1.md), which loads nothing of the project, only Stdlib;
# and DMAttr (docs/delta-iv-b2.md), which puts DMSource in the terms of SD 2.1 and loads no implementation:
# - nothing outside the directory loads them but the proof about a pair
#   (implementations/pair/, scripts/check-iv-pair.sh) and the proof about one
#   connection of it (implementations/conn/, scripts/check-iv-conn.sh), and only joint/ names IV's or
#   more than one implementation's libraries;
# - what Rocq loads for a role ([Print Libraries], so through every file) has no
#   library of the other implementation, none of IV and no file of theories/
#   that is about the other one or defines a security judgement.  One exception,
#   counted here: HAProxy's bridge uses lemmas of the files in HAP_LOADS, and
#   the stage of the witness HapNormal was proved beside those in HAP_RUN_LOADS;
# - no definition or theorem of a role uses a constant of the other
#   implementation ([Print All Dependencies]), whatever is loaded;
# - joint/ is asked the same and must be found to use both, so that the check is
#   not empty;
# - the theorems between nginx and nginx (DELTA-II-A, II-B, II-C, III-A, III-B, III-C, III-C2, III-D) use no
#   constant of a file with a security definition;
# - neither do those between HAProxy and the file server (DELTA-D3-B, DELTA-O97), which are
#   seen to use both;
# - of the files here only joint/BodySD.v, joint/PairSD.v and the witness of the
#   latter name SD 2.0, and no other file but the witness joint/MixedRun.v loads
#   these three; attribution/ is about SD 2.1, and names no file of theories/
#   about an implementation;
# - no role and no theorem asks for a bound on the count of a request body
#   ([Small], DELTA-O13), and [Reach] asks for none on the octets of a
#   connection ([Short], DELTA-O13-B), nor does any theorem on the octets that
#   follow a chunked request ([Countable], [Fits], DELTA-F31); the length of a response is bounded by
#   the origin's own rule, not by a premise ([Paged], DELTA-O13-D and O13-E);
# - every result is closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=implementations/models
subs=(common nginx nginx-proxy haproxy joint source attribution)

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' $dir/*/*.v; then
  echo "error: unfinished proof or axiom in $dir" >&2
  exit 1
fi
if grep -rnwE 'DMCommon|DMNginx|DMNgxProxy|DMHaproxy|DMJoint|DMSource|DMAttr' --include='*.v' --include=dune theories implementations common | grep -vE "^($dir|implementations/pair|implementations/conn|implementations/whole|implementations/hapconn|implementations/delta)/"; then
  echo "error: a file outside $dir loads a role model" >&2
  exit 1
fi
if grep -lE '\bTR(Common|Desync|Units|Twice|HistMade)\b' $dir/*/*.v | grep -vE '/joint/(BodySD|PairSD|PairSDWit)\.v$|/attribution/' ||
   grep -lE '^From .*Require.*\b(BodySD|PairSD|PairSDWit)\b' $dir/*/*.v | grep -vE '/joint/(PairSD|PairSDWit|MixedRun)\.v$'; then
  echo "error: another file than BodySD.v, PairSD.v, their witnesses and attribution/ uses SD 2.0 or 2.1" >&2
  exit 1
fi
python3 - <<'PY'
import glob, re, sys
base = {"Stdlib", "FvHttp"}
ngx = base | {"compcert", "NginxFV", "FvNgxBridge", "DMCommon", "DMNginx"}
may = {"common": base | {"DMCommon"}, "nginx": ngx, "nginx-proxy": ngx | {"DMNgxProxy"}, "haproxy": base | {"HapFV", "FvHapBridge", "DMCommon", "DMHaproxy"}, "source": {"Stdlib", "DMSource"}, "attribution": {"Stdlib", "FvHttp", "DMSource", "DMAttr"}}
bad = []
for d, ok in may.items():
    for f in sorted(glob.glob(f"implementations/models/{d}/*.v")):
        s = open(f, encoding="utf-8").read()
        while (t := re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", "", s, flags=re.S)) != s: s = t
        bad += [f"{f}: loads {x}" for x in sorted(set(re.findall(r"\bFrom\s+(\w+)\s+Require\b", s)) - ok)]
        if re.search(r"^\s*Require\b", s, flags=re.M): bad.append(f"{f}: a Require without its library")
for f in sorted(glob.glob("implementations/models/*/*.v")):
    s = open(f, encoding="utf-8").read()
    while (t := re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", "", s, flags=re.S)) != s: s = t
    if re.search(r"\bSmall\b", s): bad.append(f"{f}: the bound Small on the count of a body is back (DELTA-O13)")
    if re.search(r"\b(Short|Fitted|Fitting|Countable|BodyCount\.Fits?)\b", s): bad.append(f"{f}: a bound on the octets that follow a request is back (DELTA-F31)")
    if re.search(r"\bPaged\b|\b(Definition|Inductive) sized_(step|origin)\b", s): bad.append(f"{f}: a bound on the length of a response beside the origin's own rule is back (DELTA-O13-D, O13-E)")
for f in sorted(glob.glob("implementations/models/attribution/*.v")):
    bad += [f"{f}: names {m}" for m in sorted(set(re.findall(r"\b(?:Ngx|Hap)[A-Z]\w*", open(f, encoding="utf-8").read())))]
s = open("implementations/lifecycle/BodyCount.v", encoding="utf-8").read()
while (t := re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", "", s, flags=re.S)) != s: s = t
if re.search(r"\b(Fits?|Short)\b", s): bad.append("BodyCount.v: a bound on the octets that follow a request is back (DELTA-F31)")
reach = re.search(r"\bDefinition Reach\b.*?\.(?=\s)", open("implementations/models/joint/ReqAgree.v", encoding="utf-8").read(), flags=re.S)
if not reach or "InDomain" not in reach[0] or "Short" in reach[0]: bad.append("ReqAgree.v: Reach is not found, or the bound on the octets of a connection is back (DELTA-O13-B)")
if bad: sys.exit("error:\n" + "\n".join(bad))
PY

dune build $(for f in $dir/*/*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
b=_build/default
args=(-R $b/theories FvHttp -R $b/implementations/nginx/model NginxFV -R $b/common/compcert compcert.lib
  -R $b/implementations/nginx/bridge FvNgxBridge -R $b/implementations/haproxy/model HapFV -R $b/implementations/haproxy/bridge FvHapBridge
  -R $b/implementations/conformance IVHF -R $b/implementations/lifecycle IVLife
  -R $b/$dir/common DMCommon -R $b/$dir/nginx DMNginx -R $b/$dir/nginx-proxy DMNgxProxy -R $b/$dir/haproxy DMHaproxy -R $b/$dir/joint DMJoint -R $b/$dir/source DMSource -R $b/$dir/attribution DMAttr)
lib_of() { sed -n 's/^ *(name \(.*\))/\1/p' "$dir/$1/dune"; }
{
  for s in "${subs[@]}"; do echo "From $(lib_of "$s") Require $(for f in $dir/$s/*.v; do basename "${f%.v}"; done | tr '\n' ' ')."; done
  for f in $dir/*/*.v; do
    m=$(lib_of "$(basename "$(dirname "$f")")").$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckDeltaI.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckDeltaI.v")
[ "$n" -ge 1550 ] || { echo "error: only $n results found in $dir" >&2; exit 1; }
check_closed "independent role model" "$tmp/CheckDeltaI.v" "${args[@]}"

ask() {  # ask NAME DIR CONSTANT...: the libraries that the constants' files load, and what the constants use
  local name=$1 s=$2 c; shift 2
  { echo "From $(lib_of "$s") Require $(printf '%s\n' "${@%%.*}" | sort -u | tr '\n' ' ')."; echo "Print Libraries."; } > "$tmp/$name.v"
  for c in "$@"; do echo "Print All Dependencies $(lib_of "$s").$c."; done >> "$tmp/$name.v"
  rocq compile "${args[@]}" "$tmp/$name.v" > "$tmp/$name.out" 2> "$tmp/$name.err" || { cat "$tmp/$name.err" >&2; exit 1; }
}
ask Origin nginx NgxContent.received_split NgxChunk.nginx_body NgxChunk.body_grows NgxChunk.body_text NgxChunk.body_old NgxBodies.content_conserved NgxBodies.absent_no_class NgxBodies.not_come_no_class NgxBodies.present_stays NgxBodies.processed_stays NgxBodies.discarded_stays NgxBodies.content_whole NgxBodies.completed_none_pending NgxBodies.abandoned_stays_pending NgxBodies.content_bounded NgxBytes.took_not_lost NgxBytes.body_on_line NgxBytes.body_place_there \
  NgxChunkNormal.chunk_normal NgxChunkNormal.chunk_partial NgxChunkNormal.half_for_ever NgxChunkNormal.chunk_refused NgxChunkNormal.chunk_discarded NgxInst.one_state NgxInst.next_state NgxInst.response_started NgxUri.uri_bad NgxLook.refusal_looks NgxOrigin.nginx_origin NgxOrigin.origin_grows NgxOrigin.origin_text NgxOrigin.origin_whole NgxOrigin.unmodified_text NgxNormal.origin_normal NgxOctets.side_class NgxOctets.dropped_last NgxOctets.side_dropped_stays \
  NgxRefuse.nginx_wide NgxRefuse.refused_split NgxRefuse.wide_grows NgxEnds.one_end NgxEnds.last_ends NgxRefuseNormal.refused_400 NgxRefuseNormal.refused_head NgxRefuseNormal.served_nine \
  NgxServe.never_processed NgxServe.only_bad NgxServe.answer_when NgxServe.returns_files NgxServe.apart NgxServe.reading_up NgxServe.over_still NgxServe.whole_is NgxServe.next_needs_whole NgxServe.answer_known NgxServe.answer_once NgxServe.made_at \
  NgxFile.parts_ok NgxFile.reply_len NgxFile.error_code NgxFile.reply_codes NgxFile.range_codes NgxFile.cond_codes NgxFile.cut_is_412 NgxFile.sent_right NgxFile.sent_front NgxFile.sent_shaped NgxFile.short_is_less NgxFile.still_file NgxFile.single_exact \
  NgxFileRun.file_steps NgxFileRun.file_client NgxFileRun.plain_old NgxFileRun.file_text NgxFileRun.file_discards NgxFileRun.file_answer NgxFileRun.last_still NgxFileRun.last_request NgxFileRun.mute_short NgxFileRun.claimed \
  NgxFileRfc.verdicts NgxFileRfc.all_four NgxFileRfc.head_range NgxFileRfc.asked_single NgxFileRfc.backward NgxFileTwo.ends_412 NgxFileTwo.gives_206 NgxFileTwo.cut_short NgxFileTwo.page_405 \
  NgxFileRole.role_file NgxFileRole.role_all NgxFileRole.file_fed NgxFileRole.file_fits NgxFileRole.record_right NgxFileRole.no_page_old NgxFileRole.reads_up NgxFileRole.answers_apart NgxFileRole.tells_on NgxFileRole.made_why NgxFileRole.all_made NgxFileRole.one_answer NgxFileRole.wire_front \
  NgxFileRole.hosted_record NgxFileRole.hosted_tells NgxFileRole.done_stays NgxFileRole.silent_stays NgxFileRole.beside_any NgxFileRoleTwo.three_at_once NgxFileRoleTwo.page_made \
  NgxServer.server_hosts NgxServer.good_step NgxServer.good_all NgxServerFacts.line_fits NgxServerFacts.timer_due NgxServerFacts.idle_since NgxServerFacts.keep_closes NgxServerFacts.keep_75 NgxServerFacts.keep_65 NgxServerFacts.count_cap NgxServerFacts.count_last NgxServerFacts.old_one_more \
  NgxServerFacts.throws_since NgxServerFacts.throws_end NgxServerFacts.quit_none NgxServerFacts.dead_still NgxServerTwo.first_one NgxServerTwo.next_one NgxServerTwo.inner_run NgxServerTwo.idle_timer
ask NgxProxy nginx-proxy NgxProxyChunk.nginx_proxy_body NgxProxyChunk.old_is_body NgxProxyChunk.pbody_good NgxProxyChunk.sent_content NgxProxyChunk.sent_read NgxProxyChunk.unread_unsent NgxProxyWide.wide_good NgxProxyWide.wide_source NgxProxyWide.local_source NgxProxyWide.refusal_local NgxProxyWide.refused_tail NgxProxyVersions.proxy_refuses NgxProxyVersions.proxy_nine NgxProxyVersions.proxy_ten NgxProxyVersions.proxy_ten_kept NgxProxy.nginx_proxy NgxProxyFacts.px_grows NgxProxyFacts.px_wire NgxProxyFacts.px_request NgxProxyFacts.px_paired NgxProxyLife.request_conserved NgxProxyLife.attempt_conserved NgxProxyLife.source_whole NgxProxyLife.answered_once NgxProxyNormal.proxy_normal NgxProxyOctets.octet_class NgxProxyOctets.read_once NgxProxyOctets.read_stays NgxProxyOctets.dropped_stays NgxProxyOctets.left_next NgxProxyOctets.grown NgxProxyOctets.drop_only NgxProxyOctets.leave_drops NgxProxyOctets.px_reach
ask Haproxy haproxy HapProxy.haproxy HapFacts.hap_grows HapFacts.hap_paired HapPool.hist_run HapPoolLine.line_all HapPoolLine.pool_all HapPoolLine.first_new HapPoolLine.bound_to \
  HapPoolFacts.pool_paired HapPoolFacts.m_grows HapPoolFacts.m_paired HapPoolFacts.one_maker HapPoolFacts.port_adds HapPoolFacts.port_fit HapOwner.lined_all HapOwner.owner_of HapOwner.owner_one HapOwner.owner_stays \
  HapPart.full_at HapPart.opens_whole HapPart.reads_opens HapFlow.flow_hist_run HapFlow.pool_sees HapFlow.pool_under HapFlow.pool_in HapFlowFacts.flow_step HapFlowFacts.flow_ok HapFlowSays.all_tiled HapFlowSays.all_relayed HapFlowSays.in_order HapFlowSays.read_in_order HapFlowSays.end_silent \
  HapFlowSays.out_grows HapFlowSays.given_from HapFlowSays.told_from HapFlowSays.every_octet HapFlowSays.cut_down HapFlowSays.cut_up HapFlowSays.not_kept HapFlowSays.back_whole HapFlowSays.last_can HapFlowSays.end_can
ask HaproxyRun haproxy HapNormal.hap_normal HapPoolTwo.alone_run HapPoolTwo.two_clients HapFlowTwo.part_then_whole HapFlowTwo.until_close
ask Joint joint JointCorr.iv_there JointCorr.iv_back RoleRun.haproxy_nginx RoleRun.nginx_nginx
ask HapFile joint HapFileWorld.joint_hap HapFileWorld.joint_srv HapFileWorld.joint_hosts HapFileWorld.fit_all HapFileFacts.got_sent HapFileFacts.read_owned HapFileFacts.owner_kept HapFileFacts.made_traced HapFileFacts.hap_says_on HapFileFacts.first_there HapFileFacts.lent_there HapFileFacts.own_pairing \
  HapFileFacts.ended_told HapFileFacts.ended_why HapFileFacts.idle_end HapFileFacts.same_number HapFileFacts.delivered HapFileTwo.shared_then_closed HapFileTwo.cdk_contracts
ask HapFlows joint HapFlowWorld.under_step HapFlowWorld.under_hist HapFlowWorld.joint_in HapFlowWorld.under_at HapFlowWorld.flow_runs HapFlowWorld.under_fit HapFlowWorld.four_places HapFlowWorld.given_made HapFlowWorld.whole_made HapFlowServe.sent_on
ask Pair joint WidePass.run_passed WidePass.sent_iff WidePass.wide_domain LooseRun.not_strict LooseRun.loose_run NgxWire.wire_end NgxWire.grammar_end ChunkReads.places ChunkPass.body_made ChunkPass.body_agree ChunkPass.body_kept ChunkPass.old_pair_is_body ChunkRun.chunk_exchange ChunkRun.chunk_exchange_fits ChunkRun.half_proxy \
  BodyPair.sent_no_chunk BodyPair.pair_inv BodyAgree.old_domain_body BodyAgree.both_is_body OldPair.old_hist BodyAgree.body_gave BodyAgree.body_response_agree BodyAgree.body_request_agree BodyAgree.body_settled BodyAgree.body_settled_stays BodyAgree.body_passed_on BodyAgree.body_passed_apart BodyAgree.body_own_made \
  BodyFacts.says_grows BodyFacts.fact_moment BodyFacts.lined_up BodyFacts.octet_moments BodyFacts.decided_right BodyFacts.decided_moment BodyCause.gave_cause BodyCause.passed_cause BodyCause.cause_moments BodyCause.request_fate BodyStop.shut_for_ever BodyStop.broken_never_whole BodyAll.nothing_silent BodyAll.quit_never_whole BodyAll.stop_facts BodyOctets.none_lost \
  BodyBytes.message_taken BodyBytes.body_all BodyBytes.open_all MixedRun.mixed_run MixedRun.mixed_fit MixedRun.mixed_octets RefusedReads.refused_shape RefusedReads.refused_agree RefusedReads.origin_not_nine RefusedRun.refused_run RefusedRun.refused_run_agrees RefusedRun.refused_history BothRefuse.wide_split BothRefuse.both_agree BothRefuse.both_placed RefusedLook.joint_look RefusedLook.nine_after ReqAgree.request_agree ReqAgree.request_facts RespAgree.response_agree RespAgree.response_head RespAgree.response_facts PairRun.exchange_fits Octets.none_dropped Octets.came_read \
  ReuseAgree.reuse_settled ReuseAgree.reuse_moment ReuseAgree.done_clean ReuseAgree.origin_conserved PartRead.part_response PartRead.part_request PartRead.part_handed PassOn.passed_on PassOn.passed_same PassOn.passed_apart PairTwo.two_exchanges PairTwo.two_fit \
  RoleEnds.closed_stays RoleEnds.reuse_ends PartAll.part_every Refused.joint_split Refused.refused_at EarlyRun.early_answer ServeRun.part_answered ServeRun.reads_late ServeRun.head_answered \
  PairFacts.lined_up PairFacts.octet_moments PairFacts.decided_right PairFacts.decided_moment PairFacts.lasting_along PairFacts.away_split PairCause.answer_there PairCause.body_consumed PairCause.gave_cause PairCause.passed_cause PairCause.cause_moments PairCause.body_read PairCause.start_one \
  PairStop.shut_for_ever PairStop.broken_never_whole PairStop.given_up_from \
  PairOctets.dropped_is PairOctets.away_stays PairOctets.none_lost PairOctets.away_consumed \
  PairAll.put_there PairAll.taken_there PairAll.at_hand PairAll.responses_told PairAll.attempts_told PairAll.readings_told PairAll.nothing_silent PairAll.quit_never_whole PairAll.stop_seen PairAll.stop_facts
python3 - "$tmp" <<'PY'
import glob, os, re, sys
tmp = sys.argv[1]
def mods(d): return {os.path.basename(f)[:-2] for f in glob.glob(d + "/**/*.v", recursive=True)}
theories = mods("theories")
# files of theories/ by name: about nginx, about HAProxy, and with a definition of
# desync, HTTP Safety or HCC (docs/iv-xi.md uses the same names)
NGX = {m for m in theories if m.startswith("Ngx")}
HAP = {m for m in theories if m.startswith("Hap")}
SEC = {m for m in theories if re.match(r"TR[A-Z]|SD|SNTarget|HCC|XOne|XTwo|RHcc|RHop|JD|TD|LR", m)}
HAP_LOADS = {"NgxChunked", "NgxHeaders", "NgxReq", "NgxReqLine", "NgxResp"}
HAP_RUN_LOADS = HAP_LOADS | {"NgxE2E", "NgxFull", "NgxFwd", "NgxNgx", "NgxNode", "NgxPolicy", "NgxRespAgree", "NgxTomcat", "NgxUri"}
ngx_mods = (NGX | mods("implementations/nginx/bridge") | mods("implementations/nginx/model") | mods("implementations/models/nginx") | mods("implementations/models/nginx-proxy")) - (theories - NGX)
hap_mods = (HAP | mods("implementations/haproxy/bridge") | mods("implementations/haproxy/model") | mods("implementations/models/haproxy")) - (theories - HAP)
both = ngx_mods & hap_mods
IV = {"IVHF", "IVLife", "IVDelta"}
def read(n):
    s = open(f"{tmp}/{n}.out", encoding="utf-8").read()
    libs = {(m[1], m[2]) for m in re.finditer(r"\b(FvHttp|NginxFV|FvNgxBridge|HapFV|FvHapBridge|IVHF|IVLife|IVDelta|DM[A-Z]\w*)\.(\w+)(?![\w.'])", s)}
    used = {(m[1], m[2]) for m in re.finditer(r"^([A-Z]\w*)\.([\w'.]+) :", s, flags=re.M)}
    if len(libs) < 10 or len(used) < 50: sys.exit(f"error: nothing read for {n}: {len(libs)} libraries, {len(used)} constants")
    return libs, used
bad, said = [], []
for n, other, words in (("Origin", {"HapFV", "FvHapBridge", "DMHaproxy", "DMNgxProxy", "DMJoint"}, HAP), ("NgxProxy", {"HapFV", "FvHapBridge", "DMHaproxy", "DMJoint"}, HAP),
                        *((x, {"NginxFV", "FvNgxBridge", "DMNginx", "DMNgxProxy", "DMJoint"}, NGX) for x in ("Haproxy", "HaproxyRun"))):
    libs, used = read(n)
    bad += [f"{n} loads {l}.{m}" for l, m in sorted(libs) if l in other | IV]
    seen = {m for l, m in libs if l == "FvHttp"}
    bad += [f"{n} loads FvHttp.{m}, a security definition" for m in sorted(seen & SEC)]
    bad += [f"{n} loads FvHttp.{m}" for m in sorted((seen & words) - {"Haproxy": HAP_LOADS, "HaproxyRun": HAP_RUN_LOADS}.get(n, set()))]
    theirs = (ngx_mods if n.startswith("Haproxy") else hap_mods) - both
    bad += [f"{n} uses {m}.{c}" for m, c in sorted(used) if m in theirs]
    said.append(f"{n} loads {len(libs)} files and uses {len(used)} constants" + (f" ({len(seen & NGX)} files about nginx loaded, none used)" if n.startswith("Haproxy") else ""))
_, used = read("Joint")
if not ({m for m, _ in used} & (ngx_mods - both)) or not ({m for m, _ in used} & (hap_mods - both)):
    bad.append("joint/ is not seen to use both implementations: the check is empty")
for n, what, both_ in (("HapFile", "DELTA-D3-B", {"NgxServer", "NgxFileRole", "HapPool", "HapProxy"}), ("HapFlows", "DELTA-O97", {"NgxServer", "NgxFileRole", "HapPool", "HapFlow"})):
    _, used = read(n)
    if not both_ <= {m for m, _ in used}: bad.append(f"the joint execution of {what} is not seen to use both sides: the check is empty")
    bad += [f"{n} uses {m}.{c}, of a file with a security definition" for m, c in sorted(used) if m in SEC]
_, used = read("Pair")
if not {"NgxProxy", "NgxOrigin"} <= {m for m, _ in used}: bad.append("the agreement theorems are not seen to use both roles: the check is empty")
bad += [f"Pair uses {m}.{c}, of a file with a security definition" for m, c in sorted(used) if m in SEC]
if bad: sys.exit("error:\n" + "\n".join(bad[:40]))
print("ok: " + "; ".join(said) + "; none of the other implementation, of IV or about security")
PY

finish_checks
