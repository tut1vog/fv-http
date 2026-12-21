#!/usr/bin/env python3
"""Profile 3.0 candidate freeze list (P3-155): checks docs/p3-v3-candidate.txt.

P3-IV-C prepares the freeze; it does not freeze.  This script records the
interface that P3-FINAL is expected to freeze, by the same method as
scripts/check-profile-v2.py (whose sentence locator it reuses through
scripts/check-profile-v1.py):

- semantic: the sentence [Definition NAME ... .] (or Record, Inductive,
  Fixpoint) of each core P3 notion (P3-146), comments and layout ignored;
- interface: the sentences of the stage baselines and of the unified
  pre-freeze entry [P3PreFreeze] (theories/P3PreFreeze.v).

Until P3-FINAL the list is a candidate: a hash that changed is reported but
does not fail the check (the research line may still revise a definition,
and the report says which), while a listed name that can no longer be found,
or is defined twice, fails.  Pass --strict to make changed hashes fail too
(this is what the freeze will turn on), and --update to rewrite the list.
Run from anywhere.
"""
import hashlib, importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..")
_spec = importlib.util.spec_from_file_location("check_profile_v1", os.path.join(HERE, "check-profile-v1.py"))
v1 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(v1)

MANIFEST = "docs/p3-v3-candidate.txt"
KINDS = ("Definition", "Record", "Inductive", "Fixpoint", "CoInductive")
SEMANTIC = {
    "theories/P3Core.v": ["SP", "Step", "CStep", "Live", "Run", "Obs", "Obs1", "ObsEq", "of_rel", "SRun", "SObs",
                          "SStateless", "HistIndep", "ResidualClosed", "First", "Decomp", "Stateless"],
    "theories/P3Refine.v": ["ObsLe", "PRun", "PObs", "PObsLe", "Extendable", "VisSim", "Det", "TrLe", "ISim"],
    "theories/P3Inc.v": ["IStep", "IObs", "VObs", "IStable", "Accounted"],
    "theories/P3Stable.v": ["OutputDet", "NextDet", "FutLe", "FutureDet", "OStable", "SStable", "FStable"],
    "theories/P3Contract.v": ["SImplContract"],
    "theories/P3Compose.v": ["seq", "SObsLe", "SObsEq", "SObsLeBy", "Resp", "StepSim", "SRunTo"],
    "theories/P3System.v": ["RKind", "Refines", "SDecomp", "TDecomp", "IContract", "FExt"],
    "theories/P3Own.v": ["Indep", "JointInj"],
    "theories/P3Joint.v": ["JointInv", "JConf"],
    "theories/P3Async.v": ["AStep", "aseq", "AJointInv", "AConf"],
    "theories/P3ADec.v": ["HStep", "hide", "VObs", "VObsLe", "ADecomp"],
    "theories/P3Ord.v": ["ev1", "oev", "OObs", "OObsLe", "OHStep", "ohide", "SafeO", "OrdDec"],
    "theories/P3PC.v": ["evio", "lsp", "OObsOn", "OObsLeOn"],
    "theories/P3Chain.v": ["jio", "jcls", "jclass", "front", "fio", "JProf"],
}
INTERFACE = {
    "theories/P3Baseline.v": ["P3Stateless", "P3Conservative", "P3Strict"],
    "theories/P3RefineH.v": ["P3Refinement", "P3RefineEmbed"],
    "theories/P3Inc.v": ["P3IncBaseline"],
    "theories/P3Contract.v": ["P3ContractBaseline"],
    "theories/P3PContract.v": ["P3PrefixBaseline"],
    "theories/P3Compose.v": ["P3ComposeBaseline"],
    "theories/P3System.v": ["P3SystemBaseline"],
    "theories/P3Own.v": ["P3OwnBaseline"],
    "theories/P3Codec.v": ["P3CodecBaseline"],
    "theories/P3Joint.v": ["P3JointBaseline"],
    "theories/P3Async.v": ["P3AsyncBaseline"],
    "theories/P3Stream.v": ["P3StreamBaseline"],
    "theories/P3Resp.v": ["P3RespBaseline"],
    "theories/P3ADec.v": ["P3ADecBaseline"],
    "theories/P3Ord.v": ["P3OrdBaseline"],
    "theories/P3PC.v": ["P3PCBaseline"],
    "theories/P3Chain.v": ["P3ChainBaseline"],
    "theories/P3Audit.v": ["P3AuditBaseline"],
    "theories/P3PreFreeze.v": ["P3Stages", "P3Matrix", "P3PreFreeze"],
}


def current():
    rows = []
    for kind, table in (("semantic", SEMANTIC), ("interface", INTERFACE)):
        for path, names in table.items():
            src = open(path).read()
            for name in names:
                text = v1.locate(src, name, KINDS, path)
                rows.append((kind, f"{path}:{name}", hashlib.sha256(text.encode()).hexdigest()))
    return rows


def main():
    os.chdir(ROOT)
    rows = current()
    if "--update" in sys.argv:
        with open(MANIFEST, "w") as fh:
            fh.write("# Profile 3.0 candidate freeze list (P3-155): see scripts/check-p3-candidate.py and docs/p3-v17.md.\n")
            fh.write("# Candidate only: P3-FINAL decides the freeze; until then a changed hash is reported, not fatal.\n")
            for kind, name, h in rows:
                fh.write(f"{kind} {name} {h}\n")
        print(f"wrote {MANIFEST}")
        return
    want = {}
    for line in open(MANIFEST):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        kind, name, h = line.split()
        want[(kind, name)] = h
    changed = missing = 0
    for kind, name, h in rows:
        w = want.pop((kind, name), None)
        if w is None:
            missing += 1
            print(f"error: {kind} {name} is checked but not in {MANIFEST}")
        elif w != h:
            changed += 1
            print(f"changed: {kind} {name}: list {w}, now {h}")
    for kind, name in want:
        missing += 1
        print(f"error: {kind} {name} is in {MANIFEST} but no longer checked")
    if missing or (changed and "--strict" in sys.argv):
        print(f"{missing} list errors, {changed} changed entries; if deliberate, run with --update and record it in docs/p3-v17.md")
        sys.exit(1)
    nsem = sum(len(v) for v in SEMANTIC.values())
    note = f", {changed} changed since the list was written (candidate: not fatal)" if changed else ""
    print(f"ok: Profile 3.0 candidate list, {len(rows)} entries ({nsem} semantic definitions, {len(rows) - nsem} interface statements){note}")


if __name__ == "__main__":
    main()
