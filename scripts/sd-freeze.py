#!/usr/bin/env python3
"""SD38: freeze the candidate definitions before the external evaluation.

The candidates (ROOTS) and every SD definition they mention, followed
transitively, are printed by Rocq (`Set Printing All`, so no notation
hides a constant) and written to docs/smuggling-candidates-frozen.txt
with a SHA-256 of each printed text.  `--check` regenerates the texts
and fails if any differs from the frozen file: a change to the meaning
of a frozen candidate, or to anything it unfolds to, cannot go unnoticed.
Proofs, comments and new definitions do not affect the check.

Run inside `nix develop` after building theories/SD*.v.  Usage:
  scripts/sd-freeze.py            print the manifest
  scripts/sd-freeze.py --check    compare with the frozen manifest
"""
import hashlib, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
FROZEN = root / "docs" / "smuggling-candidates-frozen.txt"
# (constant, candidate tag): the definitions the evaluation applies.
ROOTS = [
    ("SDCorrespondence.PrefixFree", "A request prefix (v1)"),
    ("SDCorrespondence.CBoundary", "B boundary (v1)"),
    ("SDCorrespondence.Desync", "B desync (v1)"),
    ("SDCorrespondence.ProvFree", "C provenance (v1)"),
    ("SDCorrespondence.Integrity", "content integrity (v1)"),
    ("SDLayers.StructViolation", "interval provenance violation (v2, frozen)"),
    ("SDCarrier.ctrace", "H1 consumption trace (v2)"),
    ("SDCarrier.P_h1", "H1 policy (v2)"),
    ("SDCarrier.AlmostBoundary", "H1 characterisation (v2)"),
    ("SDSyntax.MClean", "message provenance (v3)"),
    ("SDSyntax.RefOK", "binary syntactic reference (v3)"),
    ("SDSyntax.RefViolation", "reference violation (v3)"),
    ("SDSyntax.HeadAgree", "head agreement (v3)"),
    ("SDPoint.RefExact", "exact reference (v4)"),
    ("SDPoint.RefTrunc", "truncated reference (v4)"),
    ("SDPoint.RefOK2", "finer reference (v4)"),
    ("SDPoint.CWF", "well-formed configuration (v4)"),
    ("SDMsg.MsgFaithful", "message-end contract (v3)"),
    ("SDSynObs.HeadFaithful", "head-end contract (v4)"),
    ("SDSynObs.WHead", "writer head contract (v4)"),
    ("SDUnique.StableOn", "alphabet stability (v4)"),
    ("SDControls.MsgViolation", "message provenance violation (v5)"),
    ("SDControls.Swallowed", "swallowed request (v5, O18)"),
    ("SDCausal.HeadOnly", "head-only reference violation (v6)"),
    ("SDSpec.SmugglingFree", "K3 structural definition (v7, SD55)"),
    ("SDGeneric.StructIntegrity", "protocol-independent structural integrity (v8, SD60)"),
    ("SDGenericWF.CarrierWF", "carrier well-formedness (v9, SD65)"),
    ("SDGenericH2.h2_w", "HTTP/2 writer projection (v9, SD67)"),
    ("SDGenericH2.h2_r", "HTTP/2 reader projection (v9, SD67)"),
    ("SDGenericH3.h3_w", "HTTP/3 writer projection (v10, SD75)"),
    ("SDGenericH3.h3_r", "HTTP/3 reader projection (v10, SD75)"),
    ("SDObsPos.ReachP", "execution positions (v11, SD84)"),
    ("SDObsPos.ObsAdequate", "observation adequacy (v11, SD85)"),
    ("SDObsInst.h3_wn", "HTTP/3 writer with units (v11, SD82)"),
    ("SDObsInst.alltags", "HTTP/3 available units (v11, SD88)"),
    ("SDObsJoint.ReachH", "one run as a history (v12, SD92)"),
    ("SDObsJoint.posof", "execution positions of a run (v12, SD92)"),
    ("SDObsJoint.ghost", "per-entry record of a run (v12, SD92)"),
    ("SDObsJoint.ObsPreserved", "observation-preserved safety (v12, SD98)"),
    ("SDObsH1.h1_tg", "HTTP/1.1 observed units (v12, SD94)"),
    ("SDObsH1.recx", "HTTP/1.1 parsed bytes (v12, SD94)"),
    ("SDObsH23.dtags", "HTTP/2 DATA units (v12, SD96)"),
    ("SDObsH23.J3TS", "HTTP/3 tag-carrying step (v12, SD92)"),
    ("SDObsH23.sbytes", "HTTP/3 stream bytes (v12, SD98)"),
    ("SDTrans.HopSI", "per-hop integrity (v13, SD103)"),
    ("SDTrans.TransSource", "translation source (v13, SD104)"),
    ("SDTrans.TransInj", "translation injectivity (v13, SD104)"),
    ("SDTrans.TransPolicy", "translation policy (v13, SD105)"),
    ("SDTrans.E2EOrigin", "end-to-end origin (v13, SD106)"),
    ("SDTrans.E2EExclusive", "end-to-end exclusivity (v13, SD106)"),
    ("SDTrans.SemPres", "semantic preservation (v13, SD107)"),
    ("SDTrans.LifeSafe", "lifecycle safety (v13, SD108)"),
    ("SDTransChain.SemFull", "semantic totality+preservation (v14, SD117)"),
    ("SDTransChain.h1hop", "H1 back hop from one execution (v14, SD114)"),
    ("SDTransChain.ctrace", "lifecycle trace of one execution (v14, SD118)"),
    ("SDTransChain.E2EWriterExclusive", "writer-level exclusivity (v14, SD116)"),
    ("SDTransH23.srcw", "state source map (v14, SD113)"),
    ("SDTransH23.h2A", "H2 front hop (v14, SD114)"),
    ("SDTransH23.h3A", "H3 front hop (v14, SD115)"),
    ("SDTransH23.Rel2", "H2 translation relation (v14, SD117)"),
    ("SDTransH23.Rel3", "H3 translation relation (v14, SD117)"),
    ("SDTransMulti.Own", "owner bridge (v15, SD123)"),
    ("SDTransMulti.BridgeSafe", "bridge conditions (v15, SD123)"),
    ("SDTransMulti.Path", "composite source relation (v15, SD124)"),
    ("SDTransMulti.srcN", "composite source function (v15, SD124)"),
    ("SDTransMulti.RelN", "composite semantic relation (v15, SD125)"),
    ("SDTransMulti.MidSafe", "hop semantic bridge (v15, SD126)"),
    ("SDTransMulti.proj", "local projection of a global event (v15, SD127)"),
    ("SDTransMulti.local", "local trace (v15, SD127)"),
    ("SDTransMulti.GlobalCoherence", "global coherence (v15, SD127)"),
    ("SDTransMulti.Back", "lifecycle chain (v15, SD128)"),
    ("SDTransRun.me_sp", "message end of the RFC back end (v15, SD122)"),
    ("SDTransStrong.CommitCover", "structure-to-event coverage (v16, SD131)"),
    ("SDTransJoint.KStep", "joint three-node step (v16, SD134)"),
    ("SDTransJoint.kev", "events of a joint step (v16, SD135)"),
    ("SDTransJoint.ktrace", "trace of a joint run (v16, SD135)"),
    ("SDTransJoint.MidR", "intermediary relation (v16, SD137)"),
    ("SDTransJoint.RelF", "forwarding relation (v16, SD137)"),
    ("SDTransJoint.idown", "owner function of an HTTP/1.1 hop (v16, SD136)"),
    ("SDTransJointH.E2E3", "three-hop conclusion (v16, SD138)"),
    ("SDSemPolicy.fnorm", "field value normalisation (v17, SD142)"),
    ("SDSemPolicy.Preserve", "end-to-end semantic policy (v17, SD142)"),
    ("SDSemPolicy.Graph", "graph relation of a function (v17, SD144)"),
    ("SDSemPolicy.CommitSemIntegrity", "final commit semantic integrity (v17, SD146)"),
    ("SDSemPolicy.ReadBridge", "reader bridge of the last hop (v17, SD145)"),
    ("SDSemPolicy.EPol", "policy on a decoded source (v17, SD142)"),
    ("SDSemJoint.Dec2", "HTTP/2 source decoding (v17, SD148)"),
    ("SDSemJoint.Dec3", "HTTP/3 source decoding (v17, SD149)"),
    ("SDAudit.rfc_rewritable", "names an intermediary may rewrite (v18, SD154)"),
    ("SDAudit.Kreq", "minimal required field scope (v18, SD154)"),
    ("SDAudit.PreserveRaw", "raw field preservation (v18, SD155)"),
    ("SDAudit.HopSpec", "hop specification: scope and authorisation (v18, SD156)"),
    ("SDAudit.Conforms", "conformance to a hop specification (v18, SD156)"),
    ("SDAudit.NgxAuth", "nginx's authorised rewrites (v18, SD156)"),
    ("SDAudit.BoundaryViolation", "smuggling as a boundary violation (v18, SD159)"),
    ("SDAudit.RequestIntegrity", "request integrity (v18, SD159)"),
    ("SDConsolidate.PreserveSem", "field-semantic preservation under an interpretation (v19, SD167)"),
    ("SDChainInt.mid_spec", "hop spec of the HTTP/1.1 reader of hop 1 (v19, SD168)"),
    ("SDChainInt.chain_spec", "hop spec of the three-hop chain (v19, SD168)"),
    ("SDChainInt.EConf", "end-to-end conformance to a hop spec (v19, SD168)"),
    ("SDChainInt.ChainIntegrity3", "chain-level request integrity (v19, SD169)"),
    ("SDCore.ChainBoundary", "boundary integrity of every hop of a finite chain (v1.0, SD173)"),
    ("SDCore.ChainSmuggling", "request smuggling on a finite chain (v1.0, SD173)"),
    ("SDCore.ChainLife3", "lifecycle guarantees of a three-hop chain (v1.0, SD174)"),
    ("SDCore.ChainIntegrityFull", "chain integrity with the full lifecycle (v1.0, SD174)"),
]
FOLLOW = re.compile(r"^SD[A-Za-z0-9]*\.")
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")
mods = sorted(p.stem for p in (root / "theories").glob("SD*.v"))


def print_each(keys):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Freeze.v"
        f.write_text("From FvHttp Require " + " ".join(mods) + ".\n"
                     "Set Printing All.\nSet Printing Width 1000000.\nSet Printing Depth 100000000.\n"
                     + "".join(f"Print {k}.\nCheck (I : True).\n" for k in keys))
        r = subprocess.run(["rocq", "c", "-R", "_build/default/theories", "FvHttp", str(f)],
                           cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr)
            sys.exit(2)
    chunks = re.split(r"^I : True\n\s*: True\n", r.stdout, flags=re.M)
    if len(chunks) != len(keys) + 1:
        sys.exit(f"error: {len(chunks) - 1} Print outputs for {len(keys)} names")
    return {k: " ".join(c.split("\nArguments")[0].split()) for k, c in zip(keys, chunks)}


texts = {}
todo = {r for r, _ in ROOTS}
while todo:
    got = print_each(sorted(todo))
    texts.update(got)
    todo = {q for t in got.values() for q in QNAME.findall(t) if FOLLOW.match(q)} - set(texts)

tags = dict(ROOTS)
out = ["# SD38: frozen candidate definitions (generated by scripts/sd-freeze.py; do not edit).",
       f"# {len(ROOTS)} candidates, {len(texts)} definitions in their closure.", ""]
for k in sorted(texts):
    out.append(f"## {k}" + (f"  [candidate: {tags[k]}]" if k in tags else ""))
    out.append("sha256 " + hashlib.sha256(texts[k].encode()).hexdigest())
    out.append(texts[k])
    out.append("")
gen = "\n".join(out)

if sys.argv[1:] == ["--check"]:
    old = FROZEN.read_text() if FROZEN.exists() else ""
    if old != gen:
        a = dict(re.findall(r"^## (\S+).*\nsha256 (\S+)", old, re.M))
        b = dict(re.findall(r"^## (\S+).*\nsha256 (\S+)", gen, re.M))
        for k in sorted(set(a) | set(b)):
            if a.get(k) != b.get(k):
                sys.stderr.write(f"error: frozen definition changed: {k}\n")
        sys.exit(1)
    print(f"sd-freeze: {len(texts)} frozen definitions unchanged")
else:
    sys.stdout.write(gen)
