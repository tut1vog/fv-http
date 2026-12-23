#!/usr/bin/env python3
"""HS-F41: HS-Proto v1.0 freeze of the frozen protocol execution domain.

HS-IV-A calls `HSProto.ProtoExec` a frozen domain.  Freezing the name is
not enough: the domain is defined through `HSSpec.SpecSends`,
`ReqFwd.be_spec`, `Exec.spec`, `HSCons.CStep`, `HSCons.CReach` and
`HSCons.cobs`, so a change to any of those changes what
`HSProto.hs_proto_no` means, even if HSProto.v itself is untouched.

Same mechanism as scripts/il-freeze.py, scripts/es-freeze.py and
scripts/sd-freeze.py: the core definitions (DEFS) and every HS definition
they mention, followed transitively, are printed by Rocq (`Print FvHttp.X`, with
`Set Printing All`, so no notation hides a constant and no name collides with a
vernacular keyword such as `Print Grammar`), and the statements
of theories/HSProto.v are printed by `Check` -- the statement only, never
the proof.  Project constants outside the HS files that appear in those
texts are frozen one level deep, as anchors: their own printed text is
recorded, their closure is not followed (the baseline commit pins the
rest; see docs/hs-iv-a-v1.md section 12).  Each text is written to
docs/hs-proto-v1-freeze.txt with its SHA-256.

`--check` regenerates the texts and fails if any differs: a change to the
meaning of the protocol domain, to anything it unfolds to inside HS, to
an anchor, or to a statement of HSProto.v cannot go unnoticed.  Proofs,
comments, auxiliary lemmas and new files do not affect the check.

Run inside `nix develop` after building theories/HS*.v.  Usage:
  scripts/hs-freeze.py            print the manifest
  scripts/hs-freeze.py --write    regenerate docs/hs-proto-v1-freeze.txt (a
                                  deliberate, documented unfreeze: bump the
                                  version in the header and say why)
  scripts/hs-freeze.py --check    compare with the frozen manifest
"""
import hashlib, pathlib, re, subprocess, sys, tempfile

VERSION = "HS-Proto v1.0"
root = pathlib.Path(__file__).resolve().parent.parent
FROZEN = root / "docs" / "hs-proto-v1-freeze.txt"
DEFS = [
    ("HSProto.ProtoRecv", "the formal RFC receiver family (HS83)"),
    ("HSProto.ProtoExec", "the frozen protocol execution domain (HS83)"),
    ("HSSpec.SpecSends", "the byte-level specification sender (HS-II-B)"),
    ("HSCons.CStep", "H1-v8 execution step (HS-III-D)"),
    ("HSCons.CReach", "H1-v8 reachable state (HS-III-D)"),
    ("HSCons.cexec", "one chain execution (HS-III-D)"),
    ("HSCons.cpi", "the per-hop observation (HS-III-D)"),
    ("HSCons.cobs", "the SD 1.0 observation map (HS-III-D)"),
    ("HSMain.HSNo", "the shape of the answer NO (HS-I)"),
    ("ReqFwd.be_spec", "the receiver family as a framing function (HS-F38)"),
    ("Exec.spec", "the parsing algorithm the family is built from (HS-F38)"),
]
PROTO = root / "theories" / "HSProto.v"
THMS = ["HSProto." + n for n in re.findall(r"^(?:Theorem|Lemma|Corollary) ([A-Za-z_0-9']+)", PROTO.read_text(), re.M)]
HS = re.compile(r"^HS[A-Za-z0-9]*\.")
PROJ = {p.stem for p in (root / "theories").glob("*.v")}
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")
mods = sorted(p.stem for p in (root / "theories").glob("HS*.v"))


def names(t):
    return QNAME.findall(t)


def proj(q):
    return q.split(".")[0] in PROJ


def run(cmds):
    out = []
    for i in range(0, len(cmds), 400):
        part = cmds[i:i + 400]
        with tempfile.TemporaryDirectory() as d:
            f = pathlib.Path(d) / "Freeze.v"
            f.write_text("From FvHttp Require " + " ".join(mods) + ".\n"
                         "Set Printing All.\nSet Printing Width 1000000.\nSet Printing Depth 100000000.\n"
                         + "".join(f"{c}\nCheck (I : True).\n" for c in part))
            r = subprocess.run(["rocq", "c", "-R", "_build/default/theories", "FvHttp", str(f)],
                               cwd=root, capture_output=True, text=True)
            if r.returncode != 0:
                sys.stderr.write(r.stdout + r.stderr)
                sys.exit(2)
        chunks = re.split(r"^I : True\n\s*: True\n", r.stdout, flags=re.M)
        if len(chunks) != len(part) + 1:
            sys.exit(f"error: {len(chunks) - 1} outputs for {len(part)} commands")
        out += [" ".join(c.split("\nArguments")[0].split()) for c in chunks[:-1]]
    return out


texts = {}
for k, t in zip(THMS, run([f"Check @FvHttp.{k}." for k in THMS])):
    texts[k] = t
todo = {d for d, _ in DEFS} | {q for t in texts.values() for q in names(t) if HS.match(q)}
todo -= set(texts)
while todo:
    keys = sorted(todo)
    got = dict(zip(keys, run([f"Print FvHttp.{k}." for k in keys])))
    texts.update(got)
    todo = {q for t in got.values() for q in names(t) if HS.match(q)} - set(texts)

# Anchors: project constants outside the HS files, one level deep.
anchors = sorted({q for t in texts.values() for q in names(t) if proj(q) and not HS.match(q)})
texts.update(dict(zip(anchors, run([f"Print FvHttp.{k}." for k in anchors]))))

tags = dict(DEFS)
out = [f"# {VERSION} — Frozen (HS-F41): the protocol execution domain and the statements of HSProto.v",
       "# Generated by scripts/hs-freeze.py --write; do not edit.  Checked by scripts/check-hs.sh.",
       "# Summary: docs/hs-iv-a-v1.md (section 12 states the version rule and the baseline commit).",
       "# Proofs are not frozen; statements and definitions are.  Anchors are frozen one level deep.",
       f"# {len(DEFS)} core definitions, {len(THMS)} statements (theories/HSProto.v), "
       f"{len(anchors)} anchors, {len(texts)} texts in all.", ""]
for k in sorted(texts):
    kind = ("statement" if k in THMS else "core: " + tags[k] if k in tags
            else "anchor" if k in anchors else "closure")
    out.append(f"## {k}  [{kind}]")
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
                sys.stderr.write(f"error: {VERSION} frozen text changed: {k}\n")
        if a == b:
            sys.stderr.write(f"error: {FROZEN} differs from the regenerated manifest (header or order)\n")
        sys.stderr.write(f"{VERSION} is frozen: revert the change, or regenerate with scripts/hs-freeze.py "
                         "--write as a deliberate, documented unfreeze (bump the version, record why).\n")
        sys.exit(1)
    print(f"hs-freeze: {len(texts)} frozen texts unchanged ({len(DEFS)} core definitions, "
          f"{len(THMS)} statements, {len(anchors)} anchors)")
elif sys.argv[1:] == ["--write"]:
    FROZEN.write_text(gen)
    print(f"wrote {FROZEN}: {len(texts)} texts")
else:
    sys.stdout.write(gen)
