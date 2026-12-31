#!/usr/bin/env bash
# IV-VI-B, IV-VI-C, IV-VI-D1 to IV-VI-D6, IV-VI-E, IV-VI-F (docs/iv-vi-b.md, docs/iv-vi-c.md, docs/iv-vi-d1.md, docs/iv-vi-d2.md, docs/iv-vi-d3.md, docs/iv-vi-d4.md, docs/iv-vi-d5.md, docs/iv-vi-d.md, docs/iv-vi-e.md, docs/iv-vi-f.md), IV-VII-A, IV-VII-B (docs/iv-vii-a.md), IV-VIII-A, IV-VIII-B1, IV-VIII-B2, IV-VIII-C (docs/iv-viii-a.md, docs/iv-viii-b1.md, docs/iv-viii-b2.md, docs/iv-viii-c.md), IV-IX-A (docs/iv-ix-a.md), IV-X-A, IV-X-B, IV-X-C1, IV-X-C2 (docs/iv-x-a.md, docs/iv-x-b.md, docs/iv-x-c1.md, docs/iv-x-c2.md): the life of one request in
# the two callers, and two requests on one connection, implementations/lifecycle/
# (IVLife):
# - nothing else loads it: no implementation semantics, no theory; three layers
#   that compare may: implementations/delta/, implementations/pair/ and implementations/models/joint/
#   (docs/delta-i.md), which sets the independent role models beside IV's.
#   The role models themselves may not: scripts/check-delta-i.sh;
# - NgxLife, HapLife, NgxReuse, NgxEntry, NgxInit, NgxHand, NgxBody, NgxExit, NgxTwo and HapReuse, which say what the callers record and
#   what a contract of the reuse would have to give, load no HTTP theory
#   (FvHttp) and no comparison (IVHF): the events are not shaped by a definition
#   of security.  Only LifeHS, ConnHS and NgxTwoHS, the maps to HS, NgxTwoHF,
#   the one to HF's connections, NgxTwoSafe, which brings HS's result back,
#   and the witnesses LifeWit, ConnWit, ExitWit, TwoWit, HFWit and SafeWit do;
# - no file defines a step relation of its own for a caller: the events are
#   those of IVNgxCaller and HapDemux;
# - it loads no SD-II file other than SFDiscard, and no PES, TD
#   or Profile theory; ConnSafe, NgxTwoSafe, HapSafe and their
#   witnesses also load the SD 1.0 files that ChainSmuggling is defined in;
# - HapFwdRec and HapFwdObs, which make the forwarding record and the writes
#   of HAProxy, load neither SD-II nor nginx nor its bridge, and so HapReads,
#   its reads, and HapRelay and HapRespSrc, its responses; only the adapters
#   HapFwdC, ReqProj, HapReqC and HapRespObs and the examples HapFwdHops,
#   HapReqWit and HapRespWit load the two-hop observation (RHccI, RHop2), and
#   HapReqHop3 also RHop3 and HapRespHop4 RHop3 and RHop4, and nothing else of SD-II.  That is about what a file
#   names itself.  What the results use through all files is checked after the
#   build: no constant of nginx's model or bridge or of the two hops in their
#   statements and proofs, and for the records none of SD-II (IV-F137);
# - every result is closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=implementations/lifecycle

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' $dir/*.v; then
  echo "error: unfinished proof or axiom in $dir" >&2
  exit 1
fi
if grep -rnwE 'IVLife' --include='*.v' --include=dune theories implementations common | grep -vE "^($dir|implementations/delta|implementations/models/joint|implementations/pair|implementations/conn|implementations/whole|implementations/hapconn)/"; then
  echo "error: a file outside $dir loads IVLife" >&2
  exit 1
fi
# the function models of IV-VIII describe the code only: no serialisation, no reading of a request by the RFC, no comparison
if grep -nE '\b(H1Ser|FwdSer|ReqFwd|ReqFwdSp|HSSend|ser_ok|ser|Req|IVHF)\b' implementations/haproxy/bridge/HapHtx.v implementations/haproxy/bridge/HapEmit.v implementations/haproxy/bridge/HapBack.v; then
  echo "error: a function model of the forwarding names a target property" >&2
  exit 1
fi
python3 - <<'PY'
import glob, re, sys
bad = []
# the inductive relations of this layer, by file; [Del] counts the deletions along a run of HapDemux,
# [DStar] is DRun of HapDemux from any state instead of the initial one (run_star, star_run);
# [Conn] and [Runs] are lists of such runs, one for each request of a connection;
# [cmd] is the input of a function that computes witnesses;
# [xstep], [xrun]: how the streams of a client connection come to a server connection, the premise IV-O390
# [phase]: how much of a message was accepted; [lstep], [lrun]: [xstep] with some of its rules switched off, and [xstep] with none (strict_steps)
# [ystep], [yrun]: [xstep] with the responses, the premises IV-O393 to IV-O395; [ycmd]: input of a function that computes witnesses
# [nstep], [nrun]: what nginx keeps of a response between two requests, the premises IV-O400 to IV-O402; [ncmd]: input of a function that computes witnesses
# [zrun]: [yrun] with the octets on the client connection, the premise IV-O399a; it has no step of its own (z_run)
# [crun], [hrun]: [nrun] and [zrun] with the bit that decides on closing, the premises IV-O406 and IV-O407; no step of their own (crun_n, hrun_z)
# [Ahead]: what HAProxy did behind its last whole request, a run of HapDemux's steps; [point]: names of the four places of a witness
# [Kind]: the three kinds of such steps, seen from the records; [qstep], [qrun], [qlog]: [pstep] with "100 Continue" responses, the premise IV-O412; [istep], [irun], [ilog]: [jstep] with nginx's own, the premise IV-O413; [qcmd]: input of a function that computes witnesses
# [Cfg]: the writer's position with a part of the body and with all of it, for the projection; [sstep], [slog]: the client connection of [DStar] and [qstep] beside each other, a message written on while it arrives, the premise IV-O414; [gstep], [grun]: client, [sstep] and [istep] with the octets between them; [goes]: any number of [gstep]
# [rstep], [rrun]: nginx's reader of a body with a length, over its two buffers, the premise IV-O418; [kstep], [klog]: [jstep] and [ilog] with keepalive after a body that came late; [kgstep], [kgrun]: [gstep] and [grun] with [kstep]
# [estep], [elog]: [kstep] and [klog] with a response ahead of the body (IV-O402); [how], [called], [fev]: names of a call and records of the octets of a body; [i1]: one step of [elog]; [xstep], [xrun]: these with the fields of nginx that decide on the connection, the premises IV-O419 and IV-O420; [egstep], [egrun]: [kgstep] and [kgrun] with [xstep]; [Hchain], [xgoes], [egoes]: any number of steps
# [nlog]: [slog] with the numbers of the requests that the messages were made from (nlog_any); [later_on], [go]: any number of [egstep]
# [creads]: the client reads a response, by RFC 9112 (the part of IV-O417 that is needed); [tstep], [trun]: [egstep] and [egrun] with the client and the numbers of [nlog] beside them (run_beside, beside)
# [frame]: what delimits the content of a response; [pstep], [plrun]: [tstep] and [trun] with six fields for how far the readers and writers are, which can be left out (path_down) and always added (path_up); [quiet]: the new steps alone; [path], [plpath]: these runs with the states that they go through
# [bound], [fate]: what delimits a response, how it ended; [fstep], [frun]: [pstep] and [plrun] with a response that is passed on while it comes (waits_too, steps_down); [under_steps], [fsteps]: any number of steps; [Made]: where an octet was made; [under_way]: [fsteps] with a response under way
# [Text]: the octets are the request, by the strict grammar or as nginx passes one on (DELTA103)
# [ConnM] and [Log] are [Conn] with the evidence for the mode and with its steps written down (connm_conn, log_conn, conn_log)
inductive = {"HapLife.v": ["Del"], "HapReuse.v": ["DStar"], "HapMany.v": ["Conn", "Runs"], "HapServer.v": ["ConnM"], "HapSafe.v": ["Log"], "HapBackWit.v": ["cmd"], "HapOrigin.v": ["xstep", "xrun"],
             "HapFwdObs.v": ["phase"], "HapFwdRules.v": ["lstep", "lrun"],
             "HapRelay.v": ["ystep", "yrun"], "HapRelayRules.v": ["ycmd"],
             "NgxRespGen.v": ["nstep", "nrun"], "NgxRespGenWit.v": ["ncmd"], "HapRespOut.v": ["zrun"],
             "NgxClose.v": ["crun"], "HapClose.v": ["hrun"],
             "NgxJoint.v": ["Begins", "jstep", "jrun", "Follows", "Chain"], "HapPtr.v": ["Taken_in", "pstep", "prun", "plog"], "HccJointWit.v": ["pcmd"],
             "HapPartial.v": ["Ahead"], "NgxPartialWit.v": ["point"],
             "HapInterim.v": ["qstep", "qrun", "qlog", "Kind"], "NgxInterim.v": ["istep", "irun", "ilog"], "HccInterimWit.v": ["qcmd"],
             "HapFeed.v": ["sstep", "slog", "Cfg"], "HccFeed.v": ["gstep", "grun"], "HccFeedWit.v": ["goes"],
             "NgxLate.v": ["rstep", "rrun"], "NgxLateRun.v": ["kstep", "klog"], "HccLate.v": ["kgstep", "kgrun"], "HccLateWit.v": ["goes", "Hchain"],
             "NgxEarly.v": ["estep", "elog"], "NgxFate.v": ["how", "called", "fev", "i1", "xstep", "xrun"], "HccEarly.v": ["egstep", "egrun"], "HccEarlyWit.v": ["xgoes", "egoes"],
             "HapNums.v": ["nlog"], "HccOctets.v": ["later_on"], "HccEarlyRun.v": ["go"], "HccClient.v": ["creads"], "HccTwoSeen.v": ["tstep", "trun"],
             "RplyLook.v": ["frame"], "RplyPlus.v": ["pstep", "plrun", "quiet", "path", "plpath"],
             "RplyPart.v": ["bound"], "RplyStream.v": ["fate", "under_steps", "fstep", "frun", "fsteps", "Made", "under_way"],
             "SentText.v": ["Text"]}
for f in sorted(glob.glob("implementations/lifecycle/*.v")):
    s, base = open(f, encoding="utf-8").read(), f.split("/")[-1]
    while True:                                     # comments, innermost first
        t = re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", "", s, flags=re.S)
        if t == s: break
        s = t
    s = re.sub(r'"[^"]*"', '""', s)                 # strings: a reason phrase of HAProxy begins with "Variant"
    for lib, mods in re.findall(r"\bFrom\s+(\w+)\s+Require\b(?: Import| Export)?([^.]*)\.", s):
        if base in ("NgxLife.v", "HapLife.v", "NgxReuse.v", "NgxEntry.v", "NgxInit.v", "NgxHand.v", "NgxBody.v", "NgxExit.v", "NgxTwo.v", "HapReuse.v") and lib in ("FvHttp", "IVHF"):
            bad.append(f"{f}: loads {lib}")
        bad += [f"{f}: loads {w}" for w in mods.split()
                if lib == "FvHttp" and re.match(r"(SD|SF|PES|ES|TD|TS|LR|Profile|Pair|PC[A-Z])", w) and w not in ("SDCorrespondence", "SFDiscard")
                and not (base in ("ConnSafe.v", "NgxTwoSafe.v", "SafeWit.v", "HapSafe.v", "HapSafeWit.v", "HapNgx.v", "HapNgxWit.v", "HapOrigin.v", "HapToNgx.v", "HapToNgxWit.v", "NgxTextHF.v", "HapToNgxHF.v", "HapToNgxHFWit.v", "HapToNgxFinal.v", "NgxReads.v", "HapReads.v", "HapReqC.v") and w in ("SDGeneric", "SDTrans", "SDAudit", "SDCore"))
                and (base, w) not in (("HapStops.v", "PCHapStage"), ("HccClient.v", "ESBytesRFC"))]      # the reference header stages CF, of which HapStops.v speaks; more octets behind a response do not change its reading (resp_app)
    loaded = {(lib, w) for lib, mods in re.findall(r"\bFrom\s+(\w+)\s+Require\b(?: Import| Export)?([^.]*)\.", s) for w in mods.split()}
    if base in ("HapFwdRec.v", "HapFwdObs.v", "HapReads.v", "HapRelay.v", "HapRespSrc.v", "RespText.v", "HapRespOut.v", "HapClose.v", "HapPtr.v", "HapStops.v", "RespCut.v", "HapInterim.v", "HapFeed.v", "HapFeedOut.v", "HapFeedSrc.v", "HapNums.v", "HapWire.v", "HapSpans.v", "HapTaken.v", "HapReason.v"):      # made from HAProxy's own execution
        bad += [f"{f}: loads {lib} {w}" for lib, w in sorted(loaded) if re.match(r"(RH|Ngx|IVNgx|HapToNgx|HapNgx)", w) or lib in ("NginxFV", "FvNgxBridge")]
    if base in ("NgxRespGen.v", "NgxClose.v"):      # nginx's responses: nothing of HAProxy, of a client, of a reader or of a definition of security
        bad += [f"{f}: loads {lib} {w}" for lib, w in sorted(loaded) if (lib, w) not in (("Stdlib", "List"), ("Stdlib", "Bool"), ("Stdlib", "Arith"), ("Stdlib", "Lia"), ("FvHttp", "Bytes"))
                and (base, lib, w) not in (("NgxClose.v", "IVLife", "NgxRespGen"), ("NgxClose.v", "IVLife", "CloseRules"))]
    two = {"RHccI", "RHop2"}
    sd2 = {"HapFwdC.v": two, "HapFwdHops.v": two, "ReqProj.v": two, "HapReqC.v": two, "HapReqWit.v": two, "HapRespObs.v": two, "HapRespWit.v": two, "HapRespHop4.v": two | {"RHop3", "RHop4"}, "NgxServed.v": two | {"RHop3", "RHop4"}, "NgxToClient.v": two, "NgxToClientWit.v": two, "HapReqHop3.v": two | {"RHop3"},
           "HccMap.v": {"RHccI", "RHop3", "RHop4"}, "HccView.v": two | {"RHop3", "RHop4"}, "HccConn.v": {"RHccI", "RHop4"}, "HccLife.v": two | {"RHop3", "RHop4", "RHop5"}, "HccLifeWit.v": two, "HccClose.v": two | {"RHop3", "RHop4", "RHop5"}, "HccCloseWit.v": two, "HccJoint.v": two | {"RHop3", "RHop4", "RHop5"}, "HccJointWit.v": two,
           "HapPartial.v": {"RHccI"}, "HccPartial.v": two | {"RHop3", "RHop4", "RHop5"}, "HccPartialWit.v": two,
           "RespEvents.v": {"RHccI"}, "HccExpand.v": {"RHccI", "RHop3", "RHop4", "RHop5"}, "HccMerge.v": {"RHccI", "RHop3", "RHop4", "RHop5"}, "HccInterim.v": two | {"RHop3", "RHop4", "RHop5"}, "HccInterimWit.v": two,
           "HccFeed.v": {"RHccI", "RHop2"}, "HccFeedWit.v": two, "HccLate.v": two, "HccLateWit.v": two,
           "HccLess.v": {"RHccI", "RHop4", "RHop5", "RHop3"}, "HccEarly.v": two, "HccEarlyWit.v": two, "HccEarlyTwo.v": two, "HccEarlyRun.v": two, "HccXRun.v": two, "HccTwoSafe.v": {"RHop4"}}.get(base, set())
    have = {w for _, w in loaded if re.match(r"RH", w)}
    if have != sd2:
        bad.append(f"{f}: loads {sorted(have)} of SD-II, expected {sorted(sd2)}")
    hcc = {w for _, w in loaded if re.match(r"HCC", w)}     # HCC v1 only by its frozen entry, and only where it is judged
    if hcc != ({"HCCv1"} if base in ("HccLife.v", "HccLifeWit.v", "HccClose.v", "HccCloseWit.v", "HccJoint.v", "HccJointWit.v", "HccPartial.v", "HccPartialWit.v", "HccExpand.v", "HccMerge.v", "HccInterim.v", "HccInterimWit.v", "HccFeed.v", "HccFeedWit.v", "HccLate.v", "HccLateWit.v", "HccLess.v", "HccEarly.v", "HccEarlyWit.v", "HccEarlyTwo.v", "HccEarlyRun.v", "HccXRun.v") else set()):
        bad.append(f"{f}: loads {sorted(hcc)}, expected HCCv1 in HccLife.v, HccClose.v, HccJoint.v, HccPartial.v, HccExpand.v, HccMerge.v, HccInterim.v, HccFeed.v, HccLate.v, HccLess.v, HccEarly.v and their witnesses only")
    xone = {w for _, w in loaded if re.match(r"XO|XT", w)}     # HCC-X v0.1, frozen: only where a state is extracted for it and judged
    six = {"XOne", "XOneDec", "XOneH1B", "XOneH1Ex", "XOneH1Hist", "XOneView"}
    if xone != {"HccXLess.v": {"XOne", "XOneDec", "XOneH1B"}, "HccXSeen.v": {"XOne", "XOneDec", "XOneH1B", "XOneH1Ex", "XOneH1Hist", "XOneView"}, "HccXLook.v": {"XOne", "XOneDec", "XOneH1B", "XOneH1Ex", "XOneH1Hist", "XOneView"}, "HccXRun.v": {"XOne", "XOneDec", "XOneH1B", "XOneH1Ex", "XOneH1Hist", "XOneView"}, "HccXSafe.v": {"XOne", "XOneDec", "XOneH1B", "XOneH1Ex", "XOneH1Hist", "XOneView"}, "HccXSafeWit.v": {"XOne", "XOneDec", "XOneH1B", "XOneH1Ex", "XOneH1Hist", "XOneView"}, "HccTwoLook.v": six, "HccTwoSeen.v": six | {"XTwo"}, "HccTwoFirst.v": six | {"XTwo"}, "HccTwoSafe.v": six | {"XTwo"}, "HccTwoWit.v": six | {"XTwo"}, "HccTwoFinal.v": six | {"XTwo"}}.get(base, set()):
        bad.append(f"{f}: loads {sorted(xone)} of HCC-X, expected it in the files HccX*.v and HccTwo*.v only")
    got = re.findall(r"\b(?:Inductive|CoInductive|Variant)\s+(\w+)", s)
    if got != inductive.get(base, []):
        bad.append(f"{f}: inductive definitions {got}, expected {inductive.get(base, [])}")
if bad:
    sys.exit("error:\n" + "\n".join(bad))
PY

dune build $(for f in $dir/*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From IVLife Require $(for f in $dir/*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in $dir/*.v; do
    m=$(basename "${f%.v}")
    awk -v m="$m" '/^Module [A-Za-z]+\.$/ {sub(/\.$/, "", $2); q = $2 "."} /^End (NgxW|HapW|NgxC|HapC)\./ {q = ""}
      match($0, /^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+/) {split(substr($0, RSTART, RLENGTH), a, " "); print "Print Assumptions " m "." q a[2] "."}' "$f"
  done
  # the path between two requests in HAProxy, when it is taken, and the mode along a stream: functions of the C code, in FvHapBridge
  echo "From FvHapBridge Require HapNext HapMode HapStream."
  for m in HapNext HapMode HapStream; do
    { grep -oE '^ *(Theorem|Lemma) [A-Za-z_0-9]+' "implementations/haproxy/bridge/$m.v" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckIVLife.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIVLife.v")
[ "$n" -ge 2870 ] || { echo "error: only $n results found in $dir" >&2; exit 1; }
check_closed "request life cycle of the implementations" "$tmp/CheckIVLife.v" -R _build/default/theories FvHttp -R _build/default/implementations/nginx/model NginxFV \
  -R _build/default/common/compcert compcert.lib -R _build/default/implementations/nginx/bridge FvNgxBridge \
  -R _build/default/implementations/haproxy/model HapFV -R _build/default/implementations/haproxy/bridge FvHapBridge \
  -R _build/default/implementations/conformance IVHF -R _build/default/$dir IVLife

# what the forwarding record and the main theorem use, through every file (IV-F137)
args=(-R _build/default/theories FvHttp -R _build/default/implementations/nginx/model NginxFV -R _build/default/common/compcert compcert.lib
  -R _build/default/implementations/nginx/bridge FvNgxBridge -R _build/default/implementations/haproxy/model HapFV -R _build/default/implementations/haproxy/bridge FvHapBridge
  -R _build/default/implementations/conformance IVHF -R _build/default/$dir IVLife)
uses() {  # uses NAME FORBIDDEN CONSTANT...
  local name=$1 no=$2 c; shift 2
  { echo "From IVLife Require HapFwdC HapReads NgxReads HapReqC HapRespSrc HapRespOut NgxServed NgxToClient HccLife NgxClose HapClose HccClose NgxJoint HapPtr HccJoint HapPartial NgxPartial HccPartial HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext HccLate NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HapNums HapWire NgxPlace NgxOctets NgxSpans HapSpans HccXSeen HccXSafe HapTaken HapReason HccClient HccTwoSeen HccTwoFirst HccTwoSafe."; for c in "$@"; do echo "Print All Dependencies IVLife.$c."; done; } > "$tmp/$name.v"
  rocq compile "${args[@]}" "$tmp/$name.v" > "$tmp/$name.out"
  # an empty list or another format must not pass
  grep -qE "^(HapOrigin\.x_who|HapSafe\.x_kept|HccConn\.resp_view|NgxRespGen\.n_obj|NgxJoint\.j_(cur|lives)|HapNums\.n_att|RespEvents\.ev_(no|fin)) :" "$tmp/$name.out" || { echo "error: no dependencies read for $name" >&2; exit 1; }
  if grep -E "^($no)\.[A-Za-z_0-9'.]+ :" "$tmp/$name.out"; then
    echo "error: $name uses these" >&2; exit 1
  fi
  echo "ok: $name uses nothing of $(echo "$no" | tr '|' '\n' | wc -l) modules"
}
ngx=$(ls implementations/nginx/model/*.v implementations/nginx/bridge/*.v implementations/conformance/Ngx*.v $dir/Ngx*.v $dir/HapNgx*.v $dir/HapToNgx*.v | sed 's!.*/!!; s!\.v$!!' | paste -sd'|')
sd2=$(ls theories/RH*.v | sed 's!.*/!!; s!\.v$!!' | paste -sd'|')
uses ForwardingRecord "$ngx|$sd2" HapFwdRec.fwds HapFwdRec.fwds_step HapFwdRec.fwds_source HapFwdRec.fates HapFwdObs.up_w HapFwdObs.up_text HapFwdObs.up_cut
uses ForwardingClauses "$ngx" HapFwdC.req_fwdc HapFwdC.cut_together
uses ReadingRecord "$ngx|$sd2" HapReads.hap_ir HapReads.hap_reads HapReads.unread
uses ServerReads "$sd2" NgxReads.ngx_ir NgxReads.holds_values NgxReads.behind
uses FirstHop "$ngx" HapReqC.first_hop HapReqC.begun_client
uses ResponseRelay "$ngx|$sd2" HapRelay.relay_forwarded HapRelay.relay_numbers HapRespSrc.relay_source
uses ResponseOutput "$ngx|$sd2" HapRespOut.z_at HapRespOut.put_client HapRespOut.put_kept
uses ServerResponses "$sd2" NgxServed.served_made NgxServed.relayed_made
uses ClientReading "$sd2" NgxToClient.relayed_read NgxToClient.client_places
# HCC v1: each view of a response from its own component (IV-X-C2, IV614 to IV616)
uses NginxView "HapRelay|HapRespOut|HapFwdRec|HapReads" HccLife.NgxView
uses HaproxyReadView "NgxRespGen|NgxRespText|NgxServed|NgxToClient|NgxReads" HccLife.rd_view
uses HaproxyWriteView "NgxRespGen|NgxRespText|NgxServed|NgxToClient|NgxReads" HccLife.PutView
uses ClientView "HapRelay|HapRespOut|NgxRespGen|NgxRespText|NgxServed|HapReads|NgxReads" HccLife.CliView
# the closing of each connection, from its own program and without a word of what was announced before (IV-X-C3, IV658)
views=$(ls $dir/Hcc*.v theories/HCC*.v theories/RResp*.v | sed 's!.*/!!; s!\.v$!!' | paste -sd'|')
hap=$(ls $dir/Hap*.v | sed 's!.*/!!; s!\.v$!!' | paste -sd'|')
uses NginxClosing "$hap|$views|$sd2" NgxClose.crun NgxClose.ann_says NgxClose.ngx_last
uses HaproxyClosing "$ngx|$views|$sd2" HapClose.hrun HapClose.mode_says HapClose.hap_last
# one run of each program, by objects and addresses (IV-X-D1, IV688)
uses NginxOneRun "$hap|$views|$sd2" NgxJoint.jrun NgxJoint.control NgxJoint.requests NgxJoint.two_exec NgxJoint.any_place NgxJoint.all_lives
uses HaproxyPointers "$ngx|$views|$sd2" HapPtr.prun HapPtr.simulated_log HapPtr.ptr_bound HapPtr.apart
# what each program is reading: from its own states (IV-X-D2, IV694, IV701); the two intervals look at no request and no text of one
uses HaproxyReading "$ngx|$views|$sd2" HapPartial.hap_ip HapPartial.Ahead HapPartial.partial HapPartial.ahead_part
uses NginxReading "$views|$sd2|HapPartial|HapReads|HapPtr|HapSafe" NgxPartial.ngx_ip NgxPartial.partial_in NgxPartial.ngx_ip_in
uses HaproxyInterval "$ngx|$views|$sd2|HFOctets|H1Ser|Spec|SpRun|HapReqC|HapReads" HapPartial.hap_ip
uses NginxInterval "$hap|$views|$sd2|HFOctets|H1Ser|SpRun" NgxPartial.ngx_ip
# informational responses: the steps of each program say nothing of the other, of an observation or of a client (IV-X-D3-A, IV739)
uses HaproxyInterim "$ngx|$views|$sd2|Client|Response" HapInterim.qstep HapInterim.qrun
uses NginxInterim "$hap|$views|$sd2|Client" NgxInterim.istep NgxInterim.irun
# a request written on while it arrives: HAProxy's steps, what they write and where it comes from say nothing of nginx or of an observation (IV-X-D3-B1, IV749).
# HccExpand is left out: the record beside the run (HapInterim.lst) holds its [wev], places and numbers of written events
obs=$(echo "$views" | tr '|' '\n' | grep -vx HccExpand | paste -sd'|')
uses HaproxyStreaming "$ngx|$obs|$sd2" HapFeed.sstep HapFeed.slog HapFeed.projection HapFeed.embedding HapFeedOut.now_put HapFeedOut.body_prefix HapFeedOut.sent_order HapFeedSrc.feed_source
uses HaproxyStreamSteps "$ngx|$obs|$sd2|HFOctets|SpRun|HapReqC|HapReads" HapFeed.sstep
# a body that is late to nginx: the reader, keepalive after it and what the next request gets say nothing of HAProxy, of a client or of an observation (IV-X-D3-B1-R, IV779).
uses NginxLateBody "$hap|$views|$sd2|Client" NgxLate.rstep NgxLateRun.kstep NgxLateRun.klog NgxLateRun.brought
uses NginxNextRequest "$hap|$views|$sd2|Client" NgxLateNext.exchange NgxLateNext.same_next
# a response ahead of the body, and what became of the body: the steps and the records say nothing of HAProxy, of a client, of an observation or of a verdict (IV-X-D3-B2-A, IV809, IV820).
uses NginxEarlyResponse "$hap|$views|$sd2|Client" NgxEarly.estep NgxEarly.elog NgxEarly.beside_inv NgxEarly.attributed
uses NginxBodyFate "$hap|$views|$sd2|Client" NgxFate.xstep NgxFate.fev NgxFate.fate_past NgxFate.fate_open NgxFate.shut_stays NgxFate.reuse_done
# IV831 to IV850: the numbers on HAProxy's side without nginx, the places on nginx's side without HAProxy
uses HaproxyNumbers "$ngx|$obs|$sd2" HapNums.nlog HapNums.nlog_any HapNums.forwarded HapNums.relayed_unfinished HapWire.wire_texts
uses NginxPlaces "$hap|$views|$sd2|Client" NgxPlace.begins_at NgxPlace.method_is NgxPlace.answers_message NgxOctets.lost_tiles NgxOctets.took_once NgxOctets.apart NgxOctets.handed_rest
# IV861 to IV880: what HAProxy's messages hold without nginx, and what nginx has of each without the states of HAProxy (the lists of places are common to both)
uses HaproxyMessages "$ngx|$obs|$sd2" HapSpans.texts_now HapSpans.made_whole HapSpans.text_now
uses NginxSpans "HapFwdRec|HapReads|HapRelay|HapRespSrc|HapPtr|HapInterim|HapFeed|HapFeedOut|HapFeedSrc|HapNums|HapWire|HapSpans|$sd2|Client" NgxSpans.life_place NgxSpans.life_got NgxSpans.ip_place NgxSpans.number_method NgxSpans.answered
# the condition and the domain of the general theorem say nothing of an observation, of a verdict or of how lists agree
uses SettledStates "XOne|XOneDec|XOneH1B|XOneH1Ex|XOneH1Hist|XOneView|HCCv1|HccLess|HccConn|HccXLess|HccXLook|$sd2" HccXSafe.Settled
uses SettledDomain "XOne|XOneDec|XOneH1B|XOneH1Ex|XOneH1Hist|XOneView|HCCv1|HccLess|HccConn|HccXLess|HccXLook" HccXSafe.Env
# IV891 to IV919: HAProxy's reading and its reasons without nginx or an observation; the client's reading without either program; HAProxy's records of its forwarding without nginx, a view, a client or a judgement
uses HaproxyTaken "$ngx|$obs|$sd2" HapTaken.taken HapTaken.taking HapTaken.taken_at HapTaken.taking_at
uses HaproxyReason "$ngx|$obs|$sd2" HapReason.written_as
uses ClientReads "$hap|$ngx|$sd2|XOne|XOneH1B|XTwo" HccClient.creads
uses ProxyRecords "$ngx|$sd2|XOneH1B|XOneDec|HccConn|HccXLook|HccXSafe|HccTwoLook|HccClient|HccTwoFirst|HccTwoSafe" HccTwoSeen.forwards HccTwoSeen.relays
# the condition and the domain for two hops, as above
uses TwoSettled "XOne|XOneDec|XOneH1B|XOneH1Ex|XOneH1Hist|XOneView|XTwo|HCCv1|HccLess|HccConn|HccXLess|HccXLook|HccTwoLook|$sd2" HccTwoSafe.Settled2
uses TwoDomain "XOne|XOneDec|XOneH1B|XOneH1Ex|XOneH1Hist|XOneView|XTwo|HCCv1|HccLess|HccConn|HccXLess|HccXLook|HccTwoLook" HccTwoFirst.Env2
# the steps on the pointers use none of the numbered states HapRelay.yst, HapOrigin.xst and HapClose.hrun, nor a field of the first two; the last line shows that one would be seen.
# This says nothing of what they do use: Taken_in looks up the client's request by p_got, and HapBack.bst has b_log and b_sent.
{ echo "From IVLife Require HapPtr HapClose."; echo "Print All Dependencies IVLife.HapPtr.pstep."; } > "$tmp/Pointers.v"
{ echo "From IVLife Require HapPtr HapClose."; echo "Print All Dependencies IVLife.HapClose.hrun."; } > "$tmp/Numbers.v"
for f in Pointers Numbers; do rocq compile "${args[@]}" "$tmp/$f.v" > "$tmp/$f.out"; done
past='^(HapRelay\.(yst|ystep|y_[a-z]+|rd|wr)|HapOrigin\.(xst|xstep|x_[a-z]+)|HapClose\.hrun) :'
if grep -E "$past" "$tmp/Pointers.out"; then echo "error: HapPtr.pstep uses a numbered state of HapRelay, HapOrigin or HapClose" >&2; exit 1; fi
grep -qE '^HapPtr\.so_req :' "$tmp/Pointers.out" && grep -qE "$past" "$tmp/Numbers.out" || { echo "error: no dependencies read for HapPtr.pstep" >&2; exit 1; }
echo "ok: HapPtr.pstep uses no state or field of HapRelay.yst, HapOrigin.xst, HapClose.hrun"

finish_checks
