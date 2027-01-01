#!/usr/bin/env bash
# IV-XI (docs/iv-xi.md), the semantic delta pilot: implementations/delta/
# (IVDelta):
# - nothing else loads it but implementations/pair/, for the exchanges of a connection (IV-XVIII),
#   and implementations/hapconn/, which reads its tables by SD 2.1 (DELTA-IV-C).
#   Of implementations/whole/ only FactConn and FactNgx do (FS-V-B, docs/fs-v-b.md),
#   and only DeltaPath and DeltaSerial, for the texts of HF-X's requests and responses;
# - the files about the protocol alone load nothing of an implementation: what
#   they prove can be used for another one;
# - no file defines a step relation: the executions are those of HF-X;
# - the correspondence uses no verdict of IV-X.  In everything that
#   DeltaFinal.state_cover and the results behind it use, through every file, no
#   constant of IV-X's libraries has a statement that names a verdict of HCC v1
#   or HCC-X.  The same for DeltaFinal.state_safe, whose verdict therefore comes
#   from HF-X's side.  HccTwoFinal.two_hop_final is asked too and must be found
#   to use some, so that the check is not empty;
# - the protocol theorems DeltaTwo.two_safe and DeltaPict.rounds_run use no
#   constant of an implementation at all, nor do DeltaPart.part_run, DeltaLead and
#   DeltaBack;
# - IV-XII-A (docs/iv-xii-a.md): the growing correspondence of the two
#   connections (DeltaBoth.two_on, linked, declared_actual and what they show)
#   uses no verdict of IV-X and no constant of SD-2.0 (theories/TR*); the
#   protocol part (DeltaDuo, DeltaEnds, DeltaMute) uses no implementation;
# - IV-XII-B (docs/iv-xii-b.md): the same for where a response comes from in a
#   given history (DeltaPast), for the places and the closing (DeltaReply) and
#   for the two directions of the projection (IVLife's RplyPlus.path_down, path_up);
# - IV-XII-C (docs/iv-xii-c.md): the same for the joint execution (DeltaJoint) and
#   the steps that it is made of (DeltaSent); the protocol part (DeltaShut,
#   DeltaSide) uses no implementation;
# - IV-XII-D (docs/iv-xii-d.md): the same for a response that is passed on while
#   it comes (IVLife's RplyStream) and for what HF-X can carry of it (DeltaStream);
# - IV-XII-E (docs/iv-xii-e.md): the same for the joint execution of a streaming
#   history (DeltaFlowOn, DeltaFlowJoint); the protocol part (DeltaGrow) uses no
#   implementation;
# - IV-XII-F (docs/iv-xii-f.md): the same for the facts of a history (DeltaFact)
#   and for what HAProxy decided (DeltaFirm); TRCommon and TRDesync are named in
#   DeltaFactTR and its witness only, and no other file loads these two;
# - IV-XIII-A (docs/iv-xiii-a.md): the same for the facts that are read from the
#   programs (DeltaSeen, DeltaOwn), for how they lie (DeltaLaid), for a message of
#   which its reader has a part (DeltaPartial) and for the places of the messages
#   by their numbers (DeltaPlaces).  SD 2.0 is named in DeltaCore, DeltaHalf,
#   DeltaReuse, DeltaGiveUp, DeltaNoDesync and its witness besides the two above.  The
#   final theorem DeltaNoDesync.haproxy_nginx_sd2_no_desync uses no verdict of
#   IV-X, not TRSecure.Secure_b, and nothing of the other route (nine_facts);
# - IV-R1 to IV-R6 (docs/iv-pair-reuse.md): the theorems for any pair of implementations
#   (DeltaReuse.no_desync_any, DeltaGiveUp.no_desync_up) use no constant of an implementation;
# - every result is closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=implementations/delta

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' $dir/*.v; then
  echo "error: unfinished proof or axiom in $dir" >&2
  exit 1
fi
if grep -rnwE 'IVDelta' --include='*.v' --include=dune theories implementations common | grep -vE "^($dir|implementations/pair|implementations/hapconn)/" |
    grep -vE '^implementations/whole/(Fact(Conn|Ngx)\.v:[0-9]+:From IVDelta Require Import DeltaPath DeltaSerial\.$|dune:)'; then
  echo "error: a file outside $dir, implementations/pair and implementations/hapconn loads IVDelta (docs/fs-v-b.md says what two files of implementations/whole may load)" >&2
  exit 1
fi
python3 - <<'PY'
import glob, re, sys
bad = []
protocol = {"DeltaExact", "DeltaHop", "DeltaHopSafe", "DeltaTwo", "DeltaPath", "DeltaSerial", "DeltaObs", "DeltaPict", "DeltaRows", "DeltaPart", "DeltaLead", "DeltaBack",
            "DeltaDuo", "DeltaEnds", "DeltaEndsEx", "DeltaMute", "DeltaShut", "DeltaSide", "DeltaGrow"}
# lists of rounds, and how a connection goes through one; not steps of a program.
# DeltaFollow.later is the closure of IV-X's own steps (HccTwoSeen.tstep), and
# DeltaTexts.wait_on the same with the domain at each state.  DeltaEnds.Committed
# is a predicate on an execution; DeltaWhose.Carried one on a run of IV-X's steps.
# DeltaJoint.side names the two connections.  DeltaGrow.HPath is a list of HF-X's
# own steps, and DeltaFlowOn.mark names the kinds of events that generate
inductive = {"DeltaPath": ["Path", "Group"], "DeltaSerial": ["Valid"], "DeltaFollow": ["later"], "DeltaEnds": ["Committed"], "DeltaTexts": ["wait_on"], "DeltaWhose": ["Carried"], "DeltaJoint": ["side"], "DeltaGrow": ["HPath"], "DeltaFlowOn": ["mark"],
             # what a history shows, and the same in the words of SD 2.0
             "DeltaFact": ["conn", "stop", "ifact", "ViewFact", "FactAt"], "DeltaFactTR": ["Said", "Did"],
             # the same, read from the programs; what is claimed or taken where
             "DeltaSeen": ["Seen"], "DeltaCore": ["About", "Reply", "Took_"], "DeltaPartial": ["Halfway"], "DeltaHalf": ["Said_h", "Did_h", "Took_h"], "DeltaGiveUp": ["Said_a", "Did_a"],
             # IV-XIV: the facts of two tables
             "DeltaTable": ["TabFact"], "DeltaAnyHalf": ["Halfway_a"], "DeltaAnyRefuse": ["wst", "wstep", "wrun"],
             # a request under way; the length filled in for it is of the proof only
             "DeltaPend": ["Less", "gfact", "Ask_", "Did_g", "Done_"], "DeltaPendWit": ["where_"],
             # IV-XIV-D2: a chunked request on its way; DFrom is the reader's own steps from a state on
             "DeltaChunkOut": ["xst", "cstep", "crun"], "DeltaChunkRun": ["chst", "cstp", "crun_"], "DeltaChunkWit": ["DFrom"],
             # IV-XIV-D2-B: any number of requests on one connection.  hxstep and sq_step join the steps of the roles in implementations/models;
             # Put and Text_now are what stands on the connection; Goes, NGoes and JGoes are runs of those steps
             "DeltaSeqHap": ["hxstep"], "DeltaSeqPut": ["Put", "seq_run"], "DeltaSeqNow": ["Text_now"], "DeltaSeqNgx": ["sq_step", "sq_run"], "DeltaSeqWide": ["history"],
             "DeltaSeqWitHap": ["Goes"], "DeltaSeqWitNgx": ["NGoes"], "DeltaSeqWit": ["JGoes"],
             # IV-XIV-D2-B2: the same with a response under way and a refusal.  fxstep adds the reading of a response in part to hxstep;
             # Two is one or two steps of before; Tail_on is what the last item of the table may become; FGoes and JGoes are runs
             "DeltaMixHap": ["tail", "fxstep", "Two"], "DeltaMixTab": ["Tail_on"], "DeltaMixWide": ["history_"], "DeltaMixWitHap": ["FGoes"], "DeltaMixWit": ["JGoes"],
             # IV-XIV-D2-C1: end_ev is what happens between HAProxy and the client, jpart a step of the programs or of the client;
             # Walk is a client that reads one response after the other; RGoes is a run
             "DeltaRecv": ["end_ev", "ends", "jpart"], "DeltaRecvWit": ["RGoes"], "DeltaRecvWide": ["history_r"], "DeltaCliWalk": ["Walk"],
             # IV-XIV-D2-C2: Wtext is the two ways in which nginx writes a response, by length or in chunks; rst and rstep are the reader of
             # chunks, rrun its runs; Did_w is what is told of a client that also reads whole responses; FGoes is the run of DeltaMixWitHap
             "DeltaRespText": ["Wtext"], "DeltaRespPart": ["rst", "rstep", "rrun"], "DeltaClose": ["Did_w"],
             # IV-O459: what the text of a message on the server connection is made of
             "DeltaCarry": ["Tale"]}
seen = set()
for f in sorted(glob.glob("implementations/delta/*.v")):
    s, base = open(f, encoding="utf-8").read(), f.split("/")[-1][:-2]
    seen.add(base)
    while True:                                     # comments, innermost first
        t = re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", "", s, flags=re.S)
        if t == s: break
        s = t
    libs = set(re.findall(r"\bFrom\s+(\w+)\s+Require\b", s))
    if base in protocol:
        bad += [f"{f}: loads {x}" for x in sorted(libs - {"Stdlib", "FvHttp", "IVDelta"})]
        bad += [f"{f}: loads {w}" for mods in re.findall(r"\bFrom\s+IVDelta\s+Require\b(?: Import| Export)?([^.]*)\.", s) for w in mods.split() if w not in protocol]
    if re.search(r"^\s*Require\b", s, flags=re.M):
        bad.append(f"{f}: a Require without its library")
    if base not in ("DeltaChain", "DeltaBothWit", "DeltaReplyWit", "DeltaJointWit", "DeltaStreamWit", "DeltaFlowWit", "DeltaFactWit", "DeltaFactTRWit", "DeltaNoDesyncWit", "DeltaAnyRun", "DeltaAnyWit", "DeltaChunkWit") and re.search(r"\b(HccTwoFinal|HccTwoWit)\b", s):
        bad.append(f"{f}: names the theorem of IV-X that it is compared with")
    if base not in ("DeltaFactTR", "DeltaFactTRWit", "DeltaCore", "DeltaHalf", "DeltaReuse", "DeltaGiveUp", "DeltaLaidEdge", "DeltaNoDesync", "DeltaNoDesyncWit", "DeltaAnySafe", "DeltaAnyAll", "DeltaAnyOld", "DeltaAnyWit", "DeltaPend", "DeltaPendWit", "DeltaChunkSafe", "DeltaChunkAll", "DeltaChunkWit", "DeltaChunkCut", "DeltaSeqSafe", "DeltaSeqAll", "DeltaSeqWide", "DeltaSeqWit",
                    "DeltaSeqBefore", "DeltaMixSafe", "DeltaMixAll", "DeltaMixWide", "DeltaMixWit", "DeltaRecv", "DeltaRecvWide", "DeltaRecvWit", "DeltaCliRead", "DeltaCliReadWit",
                    "DeltaClose", "DeltaCliWhole", "DeltaCliWholeWit", "DeltaRespWit", "DeltaOwnWit") and re.search(r"\b(TRCommon|TRDesync|TRUnits|TRTwice|TRHistMade|TRSecure|TRFreePair|TRBackPair|DeltaFactTR|DeltaCore|DeltaHalf|DeltaNoDesync)\b", s):
        bad.append(f"{f}: names the core or the desync of SD 2.0")
    got = re.findall(r"^\s*(?:Inductive|CoInductive|Variant)\s+(\w+)", s, flags=re.M)
    if got != inductive.get(base, []):
        bad.append(f"{f}: inductive definitions {got}, expected {inductive.get(base, [])}")
bad += [f"no file {x}" for x in sorted(protocol - seen)]
if bad:
    sys.exit("error:\n" + "\n".join(bad))
PY

dune build $(for f in $dir/*.v; do echo "./${f%.v}.vo"; done) ./implementations/lifecycle/HccTwoFinal.vo   # the last is compared with below
tmp=$(mktemp -d)
args=(-R _build/default/theories FvHttp -R _build/default/implementations/nginx/model NginxFV -R _build/default/common/compcert compcert.lib
  -R _build/default/implementations/nginx/bridge FvNgxBridge -R _build/default/implementations/haproxy/model HapFV -R _build/default/implementations/haproxy/bridge FvHapBridge
  -R _build/default/implementations/conformance IVHF -R _build/default/implementations/lifecycle IVLife -R _build/default/$dir IVDelta
  -R _build/default/implementations/models/common DMCommon -R _build/default/implementations/models/nginx DMNginx -R _build/default/implementations/models/nginx-proxy DMNgxProxy
  -R _build/default/implementations/models/haproxy DMHaproxy -R _build/default/implementations/models/joint DMJoint)
{
  echo "From IVDelta Require $(for f in $dir/*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in $dir/*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckIVDelta.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIVDelta.v")
[ "$n" -ge 1700 ] || { echo "error: only $n results found in $dir" >&2; exit 1; }
check_closed "semantic delta pilot" "$tmp/CheckIVDelta.v" "${args[@]}"

deps() {  # deps NAME LIBRARY.MODULE.CONSTANT...
  local name=$1 c; shift
  { echo "From IVDelta Require DeltaTwo DeltaPict DeltaPart DeltaCover DeltaFinal DeltaAwait DeltaLead DeltaBack DeltaFollow DeltaDuo DeltaEnds DeltaMute DeltaUp DeltaDown DeltaBoth DeltaPast DeltaReply DeltaShut DeltaSide DeltaSent DeltaJoint DeltaStream DeltaStreamJoint DeltaGrow DeltaFlowOn DeltaFlowJoint DeltaFact DeltaFirm DeltaLaid DeltaSeen DeltaOwn DeltaPartial DeltaPlaces DeltaReuse DeltaGiveUp DeltaNoDesync DeltaAnySafe DeltaPend DeltaChunkSafe DeltaSeqWide DeltaMixWide DeltaRecvWide DeltaCliRead DeltaCliWhole. From IVLife Require HccTwoFinal RplyPlus RplyStream."; for c in "$@"; do echo "Print All Dependencies $c."; done; } > "$tmp/$name.v"
  rocq compile "${args[@]}" "$tmp/$name.v" > "$tmp/$name.out"
}
deps Protocol IVDelta.DeltaTwo.two_safe IVDelta.DeltaPict.rounds_run IVDelta.DeltaRows.table_cover IVDelta.DeltaPart.part_run IVDelta.DeltaLead.lead IVDelta.DeltaLead.own_down IVDelta.DeltaBack.straight_back \
  IVDelta.DeltaDuo.lead IVDelta.DeltaDuo.at_more IVDelta.DeltaEnds.committed_kept IVDelta.DeltaEnds.declared_generated IVDelta.DeltaMute.shut_silent IVDelta.DeltaMute.closed_silent IVDelta.DeltaMute.late_interim \
  IVDelta.DeltaShut.shut_on IVDelta.DeltaShut.shut_more IVDelta.DeltaSide.side_on IVDelta.DeltaSide.side_more IVDelta.DeltaSide.side_shuts IVDelta.DeltaSide.side_ends IVDelta.DeltaSide.side_shows \
  IVDelta.DeltaGrow.grow_open IVDelta.DeltaGrow.grow_append IVDelta.DeltaGrow.grow_finish IVDelta.DeltaGrow.grow_abort IVDelta.DeltaGrow.under_on IVDelta.DeltaGrow.grow_shows IVDelta.DeltaGrow.grow_text
deps Cover IVDelta.DeltaFinal.state_cover IVDelta.DeltaAwait.await_cover IVDelta.DeltaFollow.follow_on IVDelta.DeltaFollow.hap_cuts IVDelta.DeltaFollow.hap_keeps
deps Grow IVDelta.DeltaBoth.two_on IVDelta.DeltaBoth.read_pairs IVDelta.DeltaBoth.linked IVDelta.DeltaBoth.declared_actual IVDelta.DeltaUp.up_shows IVDelta.DeltaDown.down_shows
deps Reply IVDelta.DeltaPast.final_past IVDelta.DeltaPast.interim_past IVDelta.DeltaPast.wrote_once IVDelta.DeltaPast.read_once \
  IVDelta.DeltaReply.up_places IVDelta.DeltaReply.up_looks IVDelta.DeltaReply.down_places IVDelta.DeltaReply.down_looks IVDelta.DeltaReply.out_between IVDelta.DeltaReply.up_shut IVDelta.DeltaReply.down_shut \
  IVLife.RplyPlus.path_down IVLife.RplyPlus.path_up IVLife.RplyPlus.looked_first IVLife.RplyPlus.eof_closed IVLife.RplyPlus.ceof_closed
deps Joint IVDelta.DeltaSent.d_step IVDelta.DeltaSent.u_step IVDelta.DeltaJoint.joint_there IVDelta.DeltaJoint.joint_on IVDelta.DeltaJoint.joint_fork IVDelta.DeltaJoint.joint_shows IVDelta.DeltaJoint.joint_linked \
  IVDelta.DeltaJoint.plain IVDelta.DeltaJoint.prec_order IVDelta.DeltaJoint.same_step_open IVDelta.DeltaJoint.kept_events IVDelta.DeltaJoint.kept_order IVDelta.DeltaJoint.causes_same \
  IVDelta.DeltaJoint.source_first IVDelta.DeltaJoint.sent_later IVDelta.DeltaJoint.client_ends IVDelta.DeltaJoint.proxy_ends IVDelta.DeltaJoint.calm_on \
  IVDelta.DeltaJoint.caused_past IVDelta.DeltaJoint.joint_past_origins IVDelta.DeltaJoint.caused_from IVDelta.DeltaJoint.source_first_start
deps Stream IVLife.RplyStream.made_at IVLife.RplyStream.delivered_stays IVLife.RplyStream.whose_stays IVLife.RplyStream.told_late IVLife.RplyStream.completes IVLife.RplyStream.until_reads IVLife.RplyStream.missing_told \
  IVLife.RplyStream.cut_told IVLife.RplyStream.waits_too IVLife.RplyStream.steps_down IVLife.RplyStream.not_yet IVLife.RplyStream.old_waits IVDelta.DeltaStream.no_follower IVDelta.DeltaStream.front_run IVDelta.DeltaStreamJoint.stream_joint
deps Flow IVDelta.DeltaFlowOn.flow_on IVDelta.DeltaFlowOn.flow_shows IVDelta.DeltaFlowJoint.sjoint_there IVDelta.DeltaFlowJoint.sjoint_on IVDelta.DeltaFlowJoint.sjoint_fork IVDelta.DeltaFlowJoint.sjoint_front IVDelta.DeltaFlowJoint.sjoint_shows \
  IVDelta.DeltaFlowJoint.exec_runs IVDelta.DeltaFlowJoint.exec_kept IVDelta.DeltaFlowJoint.marks_upto IVDelta.DeltaFlowJoint.way_open IVDelta.DeltaFlowJoint.octet_step IVDelta.DeltaFlowJoint.sent_after \
  IVDelta.DeltaFlowJoint.decided_one IVDelta.DeltaFlowJoint.decision_moment IVDelta.DeltaFlowJoint.way_cause IVDelta.DeltaFlowJoint.way_fixed IVDelta.DeltaFlowJoint.given_up \
  IVDelta.DeltaFlowJoint.unseen_step IVDelta.DeltaFlowJoint.done_unseen IVDelta.DeltaFlowJoint.lost_unseen IVDelta.DeltaFlowJoint.flow_count IVDelta.DeltaFlowJoint.way_lost
deps Facts IVDelta.DeltaFact.up_view_is IVDelta.DeltaFact.down_view_is IVDelta.DeltaFact.going_view_is IVDelta.DeltaFact.facts_free IVDelta.DeltaFact.facts_kept IVDelta.DeltaFact.facts_linked \
  IVDelta.DeltaFact.open_fwd IVDelta.DeltaFact.start_choice IVDelta.DeltaFact.gave_asked IVDelta.DeltaFact.going_asked IVDelta.DeltaFact.going_source IVDelta.DeltaFact.took_put IVDelta.DeltaFact.read_gave \
  IVDelta.DeltaFact.going_last IVDelta.DeltaFact.going_stopped IVDelta.DeltaFact.stop_stays IVDelta.DeltaFact.done_stays IVDelta.DeltaFact.stays_http IVDelta.DeltaFirm.framed_when IVDelta.DeltaFirm.same_decision IVDelta.DeltaFirm.firm_response \
  IVDelta.DeltaLaid.laid IVDelta.DeltaSeen.seen_is IVDelta.DeltaSeen.seen_laid IVDelta.DeltaSeen.octet_seen IVDelta.DeltaSeen.fwd_seen IVDelta.DeltaSeen.wrote_seen IVDelta.DeltaSeen.way_seen IVDelta.DeltaSeen.asked_seen \
  IVDelta.DeltaPartial.halfway_put IVDelta.DeltaPartial.halfway_gave IVDelta.DeltaPlaces.read_all IVDelta.DeltaPlaces.passed_from IVDelta.DeltaPlaces.passing_from IVDelta.DeltaPlaces.fwd_asked IVDelta.DeltaPlaces.rsp_own IVDelta.DeltaPlaces.rsp_back IVDelta.DeltaPlaces.begun_at \
  IVDelta.DeltaOwn.own_read IVDelta.DeltaOwn.own_took
deps Desync IVDelta.DeltaNoDesync.haproxy_nginx_sd2_no_desync
deps Reuse IVDelta.DeltaReuse.no_desync_any IVDelta.DeltaGiveUp.no_desync_up IVDelta.DeltaPend.no_desync_g
# IV-XIV-B: a client that writes any octets
deps Any IVDelta.DeltaAnySafe.any_no_desync
# IV-XIV-D2: and with a chunked request under way
deps Chunk IVDelta.DeltaChunkSafe.chunk_no_desync
# and with any number of requests behind one another, by length or chunked
deps Seq IVDelta.DeltaSeqWide.either_no_desync
# and with responses under way and refusals among them
deps Mix IVDelta.DeltaMixWide.every_no_desync
# and with a client that has only a part of it, and reads that
deps Recv IVDelta.DeltaRecvWide.each_no_desync
deps Client IVDelta.DeltaCliRead.cli_no_desync
deps Whole IVDelta.DeltaCliWhole.whole_no_desync
deps Safe IVDelta.DeltaFinal.state_safe
deps Compared IVLife.HccTwoFinal.two_hop_final
python3 - "$tmp" <<'PY'
import glob, os, re, sys
tmp = sys.argv[1]
def mods(d): return {os.path.basename(f)[:-2] for f in glob.glob(d + "/**/*.v", recursive=True)}
ivx = mods("implementations/lifecycle")
# a module of the name of one of theories/ cannot be told apart in the output (nginx's Exec); that the protocol files load no implementation is checked above
impl = (ivx | mods("implementations/conformance") | mods("implementations/haproxy") | mods("implementations/nginx")) - mods("theories")
verdict = re.compile(r"\b(?:TSafe\w*|TViol\w*|TGap\w*|TConflict\w*|HSafe\w*|HViol\w*|HGap\w*|HConflict\w*|JSafe|JViol|JGap|Judged)\b")
def read(name):
    out, cur = {}, None
    for line in open(f"{tmp}/{name}.out", encoding="utf-8"):
        m = re.match(r"([A-Z]\w*)\.([\w'.]+) :(?:\s(.*))?$", line)     # a type goes on over the next lines, not indented
        if m:
            cur = (m[1], m[2]); out[cur] = m[3] or ""
        elif cur:
            out[cur] += " " + line.strip()
    return out
bad = []
d = {n: read(n) for n in ("Protocol", "Cover", "Grow", "Reply", "Joint", "Stream", "Flow", "Facts", "Desync", "Reuse", "Any", "Chunk", "Seq", "Mix", "Recv", "Client", "Whole", "Safe", "Compared")}
def of(n, ms): return sorted(k for k in d[n] if k[0] in ms)
def judged(n): return [k for k in of(n, ivx) if verdict.search(d[n][k]) or k[1] in ("J", "Judged")]
bad += [f"a protocol theorem uses {'.'.join(k)}" for k in of("Protocol", impl)]
bad += [f"a theorem for any pair uses {'.'.join(k)}, of an implementation" for k in of("Reuse", impl)]
for n, need in (("Protocol", "DeltaHop"), ("Cover", "HccTwoFirst"), ("Grow", "HccTwoFirst"), ("Reply", "RplyPlus"), ("Joint", "RplyPlus"), ("Stream", "RplyStream"), ("Flow", "RplyStream"), ("Facts", "RplyStream"), ("Desync", "TRHistMade"), ("Desync", "DeltaSeen"), ("Reuse", "TRHistMade"), ("Reuse", "DeltaLaid"), ("Reuse", "DeltaReuse"), ("Reuse", "DeltaGiveUp"), ("Reuse", "DeltaPend"), ("Any", "TRHistMade"), ("Any", "DeltaTable"), ("Any", "DeltaReuse"), ("Chunk", "TRHistMade"), ("Chunk", "DeltaPend"), ("Chunk", "DeltaChunkRun"), ("Chunk", "NgxHF"), ("Seq", "TRHistMade"), ("Seq", "DeltaPend"), ("Seq", "DeltaChunkRun"), ("Seq", "DeltaSeqJoint"), ("Seq", "ChunkReads"), ("Mix", "TRHistMade"), ("Mix", "DeltaPend"), ("Mix", "DeltaChunkRun"), ("Mix", "DeltaMixHap"), ("Mix", "DeltaMixJoint"), ("Mix", "ChunkReads"), ("Safe", "DeltaTwo"), ("Compared", "HccTwoSafe")):
    if not any(k[0] == need for k in d[n]):
        bad.append(f"no dependencies read for {n}")
for n in ("Cover", "Grow", "Reply", "Joint", "Stream", "Flow", "Facts", "Desync", "Any", "Chunk", "Seq", "Mix", "Recv", "Client", "Whole", "Safe"):
    bad += [f"{n} uses {'.'.join(k)}, a result about a verdict" for k in judged(n) if k != ("HccTwoSeen", "J") or n != "Safe"]
# IV-XII-A: the growing correspondence does not depend on a definition of desync.
# The files TR* are SD-2.0's; the others define SD-II's judgements
sd = {m for m in mods("theories") if m.startswith("TR") or m in ("XOne", "XTwo", "HCCv1", "RHccI", "RHop2", "RHop4")}
bad += [f"{n} uses {'.'.join(k)}, of a security definition" for n in ("Grow", "Reply", "Joint", "Stream", "Flow", "Facts") for k in of(n, sd) if (k[0].startswith("TR") or verdict.search(k[1]))]
# IV-XIII-A: the final theorem goes by the backing of the deeds (TRTwice, TRHistMade)
bad += [f"Desync uses {'.'.join(k)}, which is not of its route" for k in d["Desync"] if k[0] in ("TRSecure", "TRFreePair", "TRBackPair") or re.search(r"\b(Secure_b|nine_facts)\b", k[1] + " " + d["Desync"][k])]
# IV-XIV-B: not by the theorem of IV-XIII, and by no execution of HF-X that is built for the history
bad += [f"{n} uses {'.'.join(k)}, which is not of its route" for n in ("Any", "Chunk", "Seq", "Mix", "Recv", "Client", "Whole") for k in d[n] if k[0] in ("DeltaNoDesync", "TRSecure", "TRFreePair", "TRBackPair") or k[1] in ("sjoint_there", "joint_there", "laid", "seen_laid")]
if len(judged("Compared")) < 5:
    bad.append("the results about verdicts are not recognised in two_hop_final")
if bad:
    sys.exit("error:\n" + "\n".join(bad))
print(f"ok: the protocol theorems use no implementation; state_cover uses {len(of('Cover', ivx))} constants of IV-X and state_safe {len(of('Safe', ivx))}, none about a verdict; two_on and its companions use {len(of('Grow', ivx))}, none about a verdict and nothing of SD-2.0, the results of IV-XII-B {len(of('Reply', ivx))}, of IV-XII-C {len(of('Joint', ivx))}, of IV-XII-D {len(of('Stream', ivx))} and of IV-XII-E {len(of('Flow', ivx))}, the same; the theorem of IV-XIII-A uses {len(of('Desync', ivx))}, none about a verdict; two_hop_final uses {len(judged('Compared'))} such")
PY

finish_checks
