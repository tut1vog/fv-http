#!/usr/bin/env python3
"""ES-F08, INV-F05: ES v1.0 and INV v1.0 freeze of the core definitions
and the main statements.

Same mechanism as scripts/il-freeze.py and scripts/ps-freeze.py: the core
definitions (DEFS) and every ES or INV definition they mention, followed
transitively, are printed by Rocq (`Print`, `Set Printing All`), and the
main theorems (THMS) are printed by `Check` -- the statement only, never
the proof.  Each text is written to the frozen file with its SHA-256.
`--check` regenerates the texts and fails if any differs.  Proofs,
comments, auxiliary lemmas, new instances and new files do not affect the
check.

Two independent sets:
  --set es   (default)  ES v1.0: the end-to-end entry theories/ESFinal.v, the
                        main theorem of every ES stage, docs/es-v1-freeze.txt;
  --set inv             INV v1.0: the INVCore framework and the joint
                        invariants with their reachability theorems,
                        docs/inv-v1-freeze.txt.

Run inside `nix develop` after building theories/ES*.v and theories/INV*.v.
Usage:
  scripts/es-freeze.py [--set es|inv]            print the manifest
  scripts/es-freeze.py [--set es|inv] --write    regenerate the frozen file (a
                                                 deliberate, documented unfreeze)
  scripts/es-freeze.py [--set es|inv] --check    compare with the frozen manifest
"""
import hashlib, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
args = sys.argv[1:]
SET = "es"
if args[:1] == ["--set"]:
    SET, args = args[1], args[2:]
if SET not in ("es", "inv"):
    sys.exit("error: --set es or --set inv")
D_ES = {
    "ESE2E": "Safe7 DelivSafe EndToEndSafe E2EContracts SafeB SafeS orig_b reqi_b ans_b commit_b orig_s reqi_s ans_s commit_s",
    "ESE2EOnce": "Tr dcount ylab zlab ZSt Fin XFin BFin",
    "ESXResp": "YStep YR YInit",
    "ESXStream": "zstep zguard ZR ZInit FinalSrc EarlySrc Deliv340",
    "ESXSync": "CSync",
    "ESRespConv": "cv_seq RespPreserved",
    "ESBi": "bstep bresp_of",
    "ESBiMain": "RequestMethod",
    "ESBridgeJoint": "BridgeScope",
}
T_ES = {
    "ESFinal": "es_final es_final_body",
    "ESE2E": "es350_buffered es350_streaming es350 es346 deliv_bidir es343 es344 es345 es342_buffered es342_streaming "
             "es347_once_buffered es347_once_streaming es347_abort_streaming es347_send_buffered",
    "ESE2EBody": "es345_body inv235_body",
    "ESE2EOnce": "es_f01_buffered es_f01_streaming tr_once",
    "ESE2EBridge": "es348",
    "ESE2EWitness": "contracts es349 es349_body es_f01_witness",
    "ESXStream": "es340",
    "ESXSync": "es330",
    "ESXResp": "es320",
    "ESXRoute": "es310",
    "ESStreamResp": "es300",
    "ESStreamLife": "es290",
    "ESStream": "es280",
    "ESBridgeJoint": "es270",
    "ESBridgeIP": "es260",
    "ESXMain": "es250",
    "ESBiMain": "es240",
    "ESMsgMain": "es230",
    "ESFrameMain": "es220",
    "ESFlowMain": "es210_es200",
    "ESMuxTermMain": "es200",
    "ESMuxMain": "es190_mux",
    "ESJointMain": "es180_joint",
    "ESUnify": "unify_safe",
    "ESRes": "res_safe",
    "ESPool": "es_pool_safe",
    "ESRetryConc": "es_z_safe",
    "ESChainAsync": "es_h2_async",
}
D_INV = {
    "INVCore": "Invariant IndInv",
    "ESXStream": "ZInv ZCore",
    "ESXResp": "YInv",
    "ESXSync": "YSync CSync",
    "ESE2EBody": "VBody",
    "INVBi": "BInv",
}
T_INV = {
    "ESFinal": "inv_final",
    "INVCore": "ind_invariant inv_iff_strengthen hist_iff inv_transfer_reach",
    "INVCompose": "simultaneous_ind",
    "INVPool": "pinv_ind",
    "INVRetry": "rinv_ind zinv_ind",
    "INVFrame": "xinv_reach",
    "INVMsg": "msginv_reach",
    "INVBi": "binv_reach",
    "ESXRoute": "xrinv_reach",
    "ESXResp": "yinv_reach",
    "ESXSync": "ysync_reach",
    "ESXStream": "zinv_reach",
    "ESE2EBody": "body_reach",
}
if SET == "es":
    FROZEN, D, T, NAME, DOC, TITLE, FLAG = (root / "docs" / "es-v1-freeze.txt", D_ES, T_ES, "ES v1.0",
                                            "docs/es-final.md", "ES v1.0 — Frozen (ES-F08)", "")
else:
    FROZEN, D, T, NAME, DOC, TITLE, FLAG = (root / "docs" / "inv-v1-freeze.txt", D_INV, T_INV, "INV v1.0",
                                            "docs/inv-final.md", "INV v1.0 — Frozen (INV-F05)", " --set inv")
DEFS = [(m + "." + n, "core definition") for m, ns in D.items() for n in ns.split()]
THMS = [m + "." + n for m, ns in T.items() for n in ns.split()]
FOLLOW = re.compile(r"^(ES|INV)[A-Za-z0-9]*\.")
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")
mods = sorted(p.stem for p in (root / "theories").glob("*.v") if re.match(r"(ES|INV)", p.stem))


def run(cmds):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Freeze.v"
        f.write_text("From FvHttp Require " + " ".join(mods) + ".\n"
                     "Set Printing All.\nSet Printing Width 1000000.\nSet Printing Depth 100000000.\n"
                     + "".join(f"{c}\nCheck (I : True).\n" for c in cmds))
        r = subprocess.run(["rocq", "c", "-R", "_build/default/theories", "FvHttp", str(f)],
                           cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr)
            sys.exit(2)
    chunks = re.split(r"^I : True\n\s*: True\n", r.stdout, flags=re.M)
    if len(chunks) != len(cmds) + 1:
        sys.exit(f"error: {len(chunks) - 1} outputs for {len(cmds)} commands")
    return [" ".join(c.split("\nArguments")[0].split()) for c in chunks[:-1]]


texts = {}
for k, t in zip(THMS, run([f"Check @{k}." for k in THMS])):
    texts[k] = t
todo = {d for d, _ in DEFS} | {q for t in texts.values() for q in QNAME.findall(t) if FOLLOW.match(q)}
todo -= set(texts)
while todo:
    keys = sorted(todo)
    got = dict(zip(keys, run([f"Print {k}." for k in keys])))
    texts.update(got)
    todo = {q for t in got.values() for q in QNAME.findall(t) if FOLLOW.match(q)} - set(texts)

tags = dict(DEFS)
out = [f"# {TITLE}: core definitions and main statements",
       f"# Generated by scripts/es-freeze.py{FLAG} --write; do not edit.  Checked by scripts/check-{SET}.sh.",
       f"# Summary: {DOC}.  Proofs are not frozen; statements are.",
       f"# {len(DEFS)} core definitions, {len(THMS)} main statements, "
       f"{len(texts)} texts in their closure.", ""]
for k in sorted(texts):
    kind = "statement" if k in THMS else ("core: " + tags[k] if k in tags else "closure")
    out.append(f"## {k}  [{kind}]")
    out.append("sha256 " + hashlib.sha256(texts[k].encode()).hexdigest())
    out.append(texts[k])
    out.append("")
gen = "\n".join(out)

if args == ["--check"]:
    old = FROZEN.read_text() if FROZEN.exists() else ""
    if old != gen:
        a = dict(re.findall(r"^## (\S+).*\nsha256 (\S+)", old, re.M))
        b = dict(re.findall(r"^## (\S+).*\nsha256 (\S+)", gen, re.M))
        for k in sorted(set(a) | set(b)):
            if a.get(k) != b.get(k):
                sys.stderr.write(f"error: {NAME} frozen text changed: {k}\n")
        if a == b:
            sys.stderr.write(f"error: {FROZEN} differs from the regenerated manifest (header or order)\n")
        sys.stderr.write(f"{NAME} is frozen: revert the change, or regenerate with scripts/es-freeze.py{FLAG} --write "
                         "as a deliberate, documented unfreeze.\n")
        sys.exit(1)
    print(f"es-freeze{FLAG}: {len(texts)} frozen texts unchanged ({len(DEFS)} core definitions, {len(THMS)} statements)")
elif args == ["--write"]:
    FROZEN.write_text(gen)
    print(f"wrote {FROZEN}: {len(texts)} texts")
else:
    sys.stdout.write(gen)
