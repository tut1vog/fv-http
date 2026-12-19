#!/usr/bin/env python3
"""Profile v2 freeze (BX01): checks docs/profile-v2-freeze.txt.

Same method as scripts/check-profile-v1.py (whose lexer it reuses), with
one difference: the v2 notions live in files that also hold proofs, so the
semantic part hashes definition sentences, not whole files.

- semantic: the sentence [Definition NAME ... .] (or Record, Inductive,
  Fixpoint) of each notion v2 is made of, in CoreResidual.v ...
  StructSelect.v, comments and layout ignored.
- interface: the sentences of the baseline propositions [V2Decomposition]
  ... [V2Limits] (theories/ProfileV2.v) and [V2Lifecycle]
  (bridge/theories/ProfileV2Life.v).

A deliberate change runs this script with --update and records, in
docs/profile-research-summary.md (section "冻结记录"), what changed and
which results it affects.  Run from anywhere; exits 1 on a mismatch.
"""
import hashlib, importlib.util, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..")
_spec = importlib.util.spec_from_file_location("check_profile_v1", os.path.join(HERE, "check-profile-v1.py"))
v1 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(v1)

MANIFEST = "docs/profile-v2-freeze.txt"
SEMANTIC = {
    "theories/CoreResidual.v": ["core", "residual", "core_parser", "Outside", "ExtendedUpper"],
    "theories/ResidualDomain.v": ["RDom", "rclass", "gamma", "InAlpha", "IsAlpha", "eacc", "ext_le", "ExtUp", "empty"],
    "theories/StreamRealize.v": ["Realizable", "UpClosed", "SRel", "rel_of", "SRefines", "ext_srel"],
    "theories/ExtContract.v": ["SRefinesSim", "ResLegal", "compose", "decisive", "Compatible", "ext_model",
                               "ExtContract"],
    "theories/StructOrder.v": ["SLe", "SEq", "SLeast", "SMinimal", "ExtClass", "RLe", "runion", "rinter"],
    "theories/StructSelect.v": ["blt", "minimals", "allrel", "HCls", "cands", "front", "otrue", "osome", "Verdict",
                                "cdI", "cd", "complete", "verdict", "CertOK", "rmeet", "FinExt"],
}
INTERFACE = {
    "theories/ProfileV2.v": ["V2Decomposition", "V2Abstraction", "V2Realization", "V2Contract", "V2Order",
                             "SLeDecided", "V2Selection", "V2Limits"],
    "bridge/theories/ProfileV2Life.v": ["V2Lifecycle"],
}


def sentence(src, path, name):
    m = re.search(r"^(Definition|Record|Inductive|Fixpoint) " + re.escape(name) + r"\b", src, re.M)
    if not m:
        sys.exit(f"error: definition {name} not found in {path}")
    return v1.definition_from(src, m.start())


def current():
    rows = []
    for kind, table in (("semantic", SEMANTIC), ("interface", INTERFACE)):
        for path, names in table.items():
            src = open(path).read()
            for name in names:
                h = hashlib.sha256(sentence(src, path, name).encode()).hexdigest()
                rows.append((kind, f"{path}:{name}", h))
    return rows


def main():
    os.chdir(ROOT)
    rows = current()
    if "--update" in sys.argv:
        with open(MANIFEST, "w") as fh:
            fh.write("# Profile v2 freeze: see scripts/check-profile-v2.py and docs/profile-research-summary.md.\n")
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
    bad = 0
    for kind, name, h in rows:
        w = want.pop((kind, name), None)
        if w != h:
            bad += 1
            print(f"mismatch: {kind} {name}: manifest {w}, now {h}")
    for kind, name in want:
        bad += 1
        print(f"mismatch: {kind} {name} is in the manifest but no longer checked")
    if bad:
        print(f"{bad} mismatches: Profile v2 changed; if deliberate, run with --update and record it in "
              "docs/profile-research-summary.md")
        sys.exit(1)
    nsem = sum(len(v) for v in SEMANTIC.values())
    print(f"ok: Profile v2 freeze, {len(rows)} entries ({nsem} semantic definitions, {len(rows) - nsem} interface statements)")


if __name__ == "__main__":
    main()
