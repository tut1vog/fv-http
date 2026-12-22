#!/usr/bin/env python3
"""Profile 3.0 freeze (P3-F11, P3-157): checks docs/p3-v3-frozen.txt.

What is frozen, and how it is read: Rocq prints every text
(`Set Printing All`, so notations, implicit arguments and layout do not
matter, and a name is printed with its module).

- core: the 83 core definitions of P3-146 (CORE below), printed by
  `Print`;
- statement: the stage baselines, the pre-freeze entry and the frozen
  entry (STATEMENTS below; each is a `Definition ... : Prop`, so `Print`
  gives the statement itself, never a proof);
- closure: every P3 definition that a core or statement text mentions,
  followed transitively (P3-156).  This is what makes a change to, for
  example, `P3RefineH.ObsLeBy` or `P3Stable.PFStable` visible through
  `P3Contract.SImplContract`, although neither is in CORE;
- external: every definition outside P3 that a frozen text mentions,
  printed one level (not followed further) and hashed, with the version
  or owner that governs it (EXTERNAL_OWNER).  Rocq's standard library
  is not listed: it is pinned by the nix flake.

The check fails on any difference: a text that changed, an entry added
or removed (including an external name that a frozen text starts or
stops mentioning), a name listed twice in CORE or STATEMENTS, a key that
occurs twice in the manifest, and a manifest whose header or order does
not match.  A deliberate change is made with --write and recorded in
docs/p3-final.md ("冻结记录"): what changed, why, which results it affects.

The nginx and HAProxy bridges (implementations/nginx/bridge/P3*.v) are
not frozen and are never followed: theories/P3*.v does not require them.

Run inside `nix develop` after building theories/P3Final.vo.
Usage:
  scripts/check-p3-freeze.py            compare with docs/p3-v3-frozen.txt (default)
  scripts/check-p3-freeze.py --write    regenerate docs/p3-v3-frozen.txt
  scripts/check-p3-freeze.py --print    print the manifest
"""
import collections, hashlib, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
MANIFEST = root / "docs" / "p3-v3-frozen.txt"
CORE = {
    "P3Core": "SP Step CStep Live Run Obs Obs1 ObsEq of_rel SRun SObs SStateless HistIndep ResidualClosed First "
              "Decomp Stateless",
    "P3Refine": "ObsLe PRun PObs PObsLe Extendable VisSim Det TrLe ISim",
    "P3Inc": "IStep IObs VObs IStable Accounted",
    "P3Stable": "OutputDet NextDet FutLe FutureDet OStable SStable FStable",
    "P3Contract": "SImplContract",
    "P3Compose": "seq SObsLe SObsEq SObsLeBy Resp StepSim SRunTo",
    "P3System": "RKind Refines SDecomp TDecomp IContract FExt",
    "P3Own": "Indep JointInj",
    "P3Joint": "JointInv JConf",
    "P3Async": "AStep aseq AJointInv AConf",
    "P3ADec": "HStep hide VObs VObsLe ADecomp",
    "P3Ord": "ev1 oev OObs OObsLe OHStep ohide SafeO OrdDec",
    "P3PC": "evio lsp OObsOn OObsLeOn",
    "P3Chain": "jio jcls jclass front fio JProf",
}
STATEMENTS = {
    "P3Baseline": "P3Stateless P3Conservative P3Strict",
    "P3RefineH": "P3Refinement P3RefineEmbed",
    "P3Inc": "P3IncBaseline",
    "P3Contract": "P3ContractBaseline",
    "P3PContract": "P3PrefixBaseline",
    "P3Compose": "P3ComposeBaseline",
    "P3System": "P3SystemBaseline",
    "P3Own": "P3OwnBaseline",
    "P3Codec": "P3CodecBaseline",
    "P3Joint": "P3JointBaseline",
    "P3Async": "P3AsyncBaseline",
    "P3Stream": "P3StreamBaseline",
    "P3Resp": "P3RespBaseline",
    "P3ADec": "P3ADecBaseline",
    "P3Ord": "P3OrdBaseline",
    "P3PC": "P3PCBaseline",
    "P3Chain": "P3ChainBaseline",
    "P3Audit": "P3AuditBaseline",
    "P3PreFreeze": "P3Stages P3Matrix P3PreFreeze",
    "P3Final": "P3Compat P3Final",
}
# Who owns a definition outside P3 that a frozen text mentions (first match wins).  Whether it is
# also frozen is read from the other freeze manifests (frozen_in below), not assumed from its owner.
EXTERNAL_OWNER = [
    (r"INV", "INV"),
    (r"ES", "ES"),
    (r"PC", "PC"),
    (r"(ParserSpace|CoreResidual|ResidualDomain|StreamRealize|ExtContract|StructOrder|StructSelect|"
     r"PrefixSufficient|ImplContract)\.", "Profile v1/v2"),
    (r"", "main line"),
]
# Manifests that freeze printed texts (`Print`, `Set Printing All`): a name is frozen there when its
# text, printed as here, occurs in the manifest.
PRINTED = ["es-v1-freeze.txt", "inv-v1-freeze.txt", "il-v1-freeze.txt", "ps-ii-freeze.txt", "ps-iii-freeze.txt",
           "ps-iv-freeze.txt", "smuggling-candidates-frozen.txt"]
STDLIB = re.compile(r"^(Corelib|Stdlib|Coq|Init|Logic|Datatypes|Specif|Nat|PeanoNat|List|Lists|Bool|Arith|ZArith|"
                    r"BinNat|BinPos|BinInt|BinNums|Z|N|Pos|Ascii|String|Strings|Byte|Decimal|Hexadecimal|Number|"
                    r"Relations|Relation_Definitions|Morphisms|RelationClasses|Wf|Peano|Le|Lt|Plus|Mult|Minus|"
                    r"Compare_dec|EqNat|Sumbool|Ltac|Program|Classes|Setoid|Basics|Tactics|Wellfounded|"
                    r"Structures|OrderedType|Orders|Equalities|Sorting|Permutation|Lia|Omega|ListDef)\.")
INTERNAL = re.compile(r"^P3[A-Za-z0-9]*\.")
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")
RP = ["-R", "_build/default/theories", "FvHttp"]


def names(table):
    out = [f"{m}.{n}" for m, ns in table.items() for n in ns.split()]
    dup = [k for k, c in collections.Counter(out).items() if c > 1]
    if dup:
        sys.exit(f"error: listed twice in scripts/check-p3-freeze.py: {', '.join(dup)}")
    return out


def run(cmds):
    mods = sorted(p.stem for p in (root / "theories").glob("P3*.v"))
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "P3Freeze.v"
        f.write_text("From FvHttp Require " + " ".join(mods) + ".\n"
                     "Set Printing All.\nSet Printing Width 1000000.\nSet Printing Depth 100000000.\n"
                     + "".join(f"{c}\nCheck (I : True).\n" for c in cmds))
        r = subprocess.run(["rocq", "c", *RP, str(f)], cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr)
            sys.exit(2)
    chunks = re.split(r"^I : True\n\s*: True\n", r.stdout, flags=re.M)
    if len(chunks) != len(cmds) + 1:
        sys.exit(f"error: {len(chunks) - 1} outputs for {len(cmds)} commands")
    return [" ".join(c.split("\nArguments")[0].split()) for c in chunks[:-1]]


def mentioned(text):
    return {q for q in QNAME.findall(text) if not STDLIB.match(q)}


def owner(name):
    for pat, who in EXTERNAL_OWNER:
        if re.match(pat, name):
            return who
    raise AssertionError(name)


def frozen_in(name, text):
    """The freeze manifest that already covers [name], or "not frozen"."""
    mod, short = name.rsplit(".", 1)
    v1 = (root / "docs" / "profile-v1-freeze.txt").read_text()
    if re.search(rf"^semantic theories/{re.escape(mod)}\.v ", v1, re.M):
        return "frozen: Profile v1 (whole file)"
    v2 = (root / "docs" / "profile-v2-freeze.txt").read_text()
    if re.search(rf"^\S+ theories/{re.escape(mod)}\.v:{re.escape(short)} ", v2, re.M):
        return "frozen: Profile v2"
    for m in PRINTED:
        f = root / "docs" / m
        if f.exists() and ("\n" + text + "\n") in f.read_text():
            return "frozen: " + m
    return "not frozen"


def generate():
    core, stmts = names(CORE), names(STATEMENTS)
    both = set(core) & set(stmts)
    if both:
        sys.exit(f"error: both core and statement: {', '.join(sorted(both))}")
    texts, kind = {}, {}
    for k in core:
        kind[k] = "core"
    for k in stmts:
        kind[k] = "statement"
    todo = set(core) | set(stmts)
    while todo:
        keys = sorted(todo)
        got = dict(zip(keys, run([f"Print {k}." for k in keys])))
        texts.update(got)
        todo = {q for t in got.values() for q in mentioned(t) if INTERNAL.match(q)} - set(texts)
    for k in texts:
        kind.setdefault(k, "closure")
    ext = sorted({q for t in texts.values() for q in mentioned(t) if not INTERNAL.match(q)})
    ext_texts = dict(zip(ext, run([f"Print {k}." for k in ext]))) if ext else {}
    counts = collections.Counter(kind.values())
    out = ["# Profile 3.0 — FROZEN (P3-FINAL): core definitions, statements, their P3 closure, external dependencies",
           "# Generated by scripts/check-p3-freeze.py --write; do not edit.  Checked by scripts/check-p3.sh.",
           "# Record every change in docs/p3-final.md (冻结记录).",
           f"# {counts['core']} core definitions, {counts['statement']} statements, {counts['closure']} closure "
           f"definitions, {len(ext)} external definitions.", ""]
    for k in sorted(texts):
        out += [f"## {k}  [{kind[k]}]", "sha256 " + hashlib.sha256(texts[k].encode()).hexdigest(), texts[k], ""]
    for k in ext:
        out += [f"## {k}  [external: {owner(k)}; {frozen_in(k, ext_texts[k])}]", "sha256 " + hashlib.sha256(ext_texts[k].encode()).hexdigest(),
                ext_texts[k], ""]
    return "\n".join(out), counts, len(ext)


class Dup(Exception):
    pass


def entries(text):
    keys = re.findall(r"^## (\S+)  \[([^\]]*)\]\nsha256 (\S+)", text, re.M)
    dup = sorted(k for k, c in collections.Counter(k for k, _, _ in keys).items() if c > 1)
    if dup:
        raise Dup(", ".join(dup))
    return {k: (t, h) for k, t, h in keys}


def compare(old, gen):
    """The differences between the manifest [old] and the regenerated one [gen], one line each."""
    try:
        a = entries(old)
    except Dup as d:
        return [f"{MANIFEST.name} lists {d} more than once"]
    b = entries(gen)
    errs = []
    for k in sorted(set(a) | set(b)):
        if k not in b:
            errs.append(f"{k} is in {MANIFEST.name} but no longer frozen or mentioned")
        elif k not in a:
            errs.append(f"{k} [{b[k][0]}] is frozen or mentioned but not in {MANIFEST.name}")
        elif a[k] != b[k]:
            errs.append(f"Profile 3.0 frozen text changed: {k} [{b[k][0]}]")
    if not errs and old != gen:
        errs.append(f"{MANIFEST.name} differs from the regenerated manifest (header, order or text)")
    return errs


def main():
    args = sys.argv[1:]
    gen, counts, next_ = generate()
    if args == ["--write"]:
        MANIFEST.write_text(gen)
        print(f"wrote {MANIFEST.relative_to(root)}")
        return
    if args == ["--print"]:
        sys.stdout.write(gen)
        return
    if args:
        sys.exit(__doc__)
    old = MANIFEST.read_text() if MANIFEST.exists() else ""
    errs = compare(old, gen)
    for e in errs:
        print("error: " + e)
    if errs:
        print("Profile 3.0 is frozen: record the change in docs/p3-final.md (冻结记录) and regenerate with "
              "scripts/check-p3-freeze.py --write")
        sys.exit(1)
    b = entries(gen)
    print(f"ok: Profile 3.0 frozen, {len(b)} texts ({counts['core']} core, {counts['statement']} statements, "
          f"{counts['closure']} closure, {next_} external)")


if __name__ == "__main__":
    main()
