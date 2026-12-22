#!/usr/bin/env python3
"""MT181, MT189: freeze of the MT core definitions and core statements.

Modelled on scripts/il-freeze.py: meaning is frozen, proofs are not.

- Core definitions (DEFS): printed by Rocq (`Print`, `Set Printing All`),
  together with every MT definition they mention, transitively.
- Core statements: the names in the first column of the tables between
  `<!-- mt-core:begin -->` and `<!-- mt-core:end -->` in docs/mt-final.md,
  printed by `Check` (the statement or type only), with the MT definitions
  they mention.
- Premises: every Theorem, Lemma and Corollary of theories/MT*.v whose
  statement mentions excluded middle, double negation elimination, a
  limited principle of omniscience, Markov's principle or a choice
  principle.  The list shows that these occur in statements, never as
  axioms (scripts/check-mt.sh checks the latter), and must agree with the
  names between `<!-- mt-classical:begin -->` and `<!-- mt-classical:end -->`.

Run inside `nix develop` after building theories/MT*.v.  Usage:
  scripts/mt-freeze.py            print the manifest
  scripts/mt-freeze.py --write    regenerate docs/mt-v1-freeze.txt (a deliberate,
                                  documented unfreeze)
  scripts/mt-freeze.py --check    compare with the frozen manifest
"""
import hashlib, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
FROZEN = root / "docs" / "mt-v1-freeze.txt"
DOC = root / "docs" / "mt-final.md"
DEFS = """MTUniverse.Universe MTSemantics.ProfileSpace MTExpressiveness.Expressive MTAdequacy.Adequate
MTDecision.Decidable MTCentral.CentralQuestion MTEffective.RawRep MTEffective.EffectiveCQ MTEffective.EffectiveCQFor
MTSufficiency.ObsSufficient MTSufficiency.SDCorrect MTSemAdequacy.Faithful MTComput.Model MTComput.Computable
MTSynth.TotalOn MTRelDec.DecidesOn MTJoint.Context MTJoint.WellPosed MTJoint.Candidate MTJoint.Linked
MTJoint.Expressive MTJoint.Adequate MTJoint.Decides_dom MTJoint.Strong MTJoint.Weak MTJoint.Explanatory
MTJoint.Joint MTJoint.JointIn MTAdmit.ResearchGoal MTAdmit.Covers MTAdmit.HasDecider MTAdmit.ModelDecider
MTAdmit.StrongE MTAdmit.Exact MTAdmit.Preserving MTAdmit.DomCovers MTAdmit.EncData MTAdmit.ReadDerived
MTAdmit.Settled MTEval.JointBase MTEval.JointExists MTEval.JointModel""".split()
FOLLOW = re.compile(r"^MT[A-Za-z0-9]*\.")
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")
LOGIC = re.compile(r"(?<![\w'])(LEM|DNE|LPO|WLPO|MP|UniqueChoice|ChoiceFor)(?![\w'])")
# `forall P : Prop, P \/ ~ P` written out, with any bound name
EM = re.compile(r"\(?(\w+) : Prop\)?, or \1 \(not \1\)")
files = sorted((root / "theories").glob("MT*.v"))
mods = [p.stem for p in files]


def region(name):
    m = re.search(rf"<!-- {name}:begin -->(.*?)<!-- {name}:end -->", DOC.read_text(), re.S)
    if not m:
        sys.exit(f"error: no {name} region in {DOC}")
    return m[1]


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


thms = []
for line in region("mt-core").splitlines():
    if line.startswith("|"):
        thms += re.findall(r"`(MT\w+\.[\w']+)`", line.split("|")[1])
if len(thms) != len(set(thms)):
    sys.exit("error: duplicate core statement: " + ", ".join(sorted({t for t in thms if thms.count(t) > 1})))
every = [f"{p.stem}.{n}" for p in files
         for n in re.findall(r"^ *(?:Theorem|Lemma|Corollary) ([\w']+)", p.read_text(), re.M)]

got = run([f"Check @{k}." for k in thms + every])
texts = dict(zip(thms, got[:len(thms)]))
classical = sorted(k for k, t in zip(every, got[len(thms):]) if LOGIC.search(t.split(" : ", 1)[-1]) or EM.search(t))
listed = sorted(re.findall(r"`(MT\w+\.[\w']+)`", region("mt-classical")))
if listed != classical:
    sys.stderr.write(f"error: mt-classical region of {DOC.name}: missing {sorted(set(classical) - set(listed))}, "
                     f"extra {sorted(set(listed) - set(classical))}\n")
    if sys.argv[1:]:
        sys.exit(1)

todo = set(DEFS) | {q for t in texts.values() for q in QNAME.findall(t) if FOLLOW.match(q)}
todo -= set(texts)
while todo:
    keys = sorted(todo)
    new = dict(zip(keys, run([f"Print {k}." for k in keys])))
    texts.update(new)
    todo = {q for t in new.values() for q in QNAME.findall(t) if FOLLOW.match(q)} - set(texts)

out = ["# MT v1.0 — Frozen (MT181, MT189): core definitions and core statements",
       "# Generated by scripts/mt-freeze.py --write; do not edit.  Checked by scripts/check-mt.sh.",
       "# Summary: docs/mt-final.md.  Proofs are not frozen; statements are.",
       f"# {len(DEFS)} core definitions, {len(thms)} core statements, {len(texts)} texts in their closure; "
       f"{len(classical)} of {len(every)} MT results mention a classical or choice principle in the statement.", "",
       "## classical or choice principle in the statement", *classical, ""]
for k in sorted(texts):
    kind = "statement" if k in thms else ("core" if k in DEFS else "closure")
    out += [f"## {k}  [{kind}]", "sha256 " + hashlib.sha256(texts[k].encode()).hexdigest(), texts[k], ""]
gen = "\n".join(out)

if sys.argv[1:] == ["--check"]:
    old = FROZEN.read_text() if FROZEN.exists() else ""
    if old != gen:
        a = dict(re.findall(r"^## (\S+)  \[.*\nsha256 (\S+)", old, re.M))
        b = dict(re.findall(r"^## (\S+)  \[.*\nsha256 (\S+)", gen, re.M))
        for k in sorted(set(a) | set(b)):
            if a.get(k) != b.get(k):
                sys.stderr.write(f"error: MT v1.0 frozen text changed: {k}\n")
        if a == b:
            sys.stderr.write(f"error: {FROZEN} differs from the regenerated manifest (header, premise list or order)\n")
        sys.stderr.write("MT v1.0 is frozen: revert the change, or regenerate with scripts/mt-freeze.py --write "
                         "as a deliberate, documented unfreeze.\n")
        sys.exit(1)
    print(f"mt-freeze: {len(texts)} frozen texts unchanged ({len(DEFS)} core definitions, {len(thms)} statements, "
          f"{len(classical)} results with classical premises or conclusions listed)")
elif sys.argv[1:] == ["--write"]:
    FROZEN.write_text(gen)
    print(f"wrote {FROZEN}: {len(texts)} texts")
else:
    sys.stdout.write(gen)
