#!/usr/bin/env python3
"""DA: check that the alternative definitions do not use SD v1.0's definitions.

Every definition of theories/DADefs.v is printed by Rocq (`Set Printing
All`, so no notation hides a constant) and every FvHttp constant it
mentions is followed transitively.  The closure must contain none of
FORBIDDEN.  What it does contain outside DADefs is the shared carrier;
it is listed between <!-- da-indep:begin --> and <!-- da-indep:end --> in
the DA report, and `--check DOC` fails if that list is stale.  The
definitions of theories/DAEvent.v (DA14) and theories/DAMuxEvent.v (DA34)
are checked more strictly: their closure may contain no FvHttp constant
outside those two files, not even the carrier.

Run inside `nix develop` after building theories/DA*.v.  Usage:
  scripts/da-indep.py              print the generated section
  scripts/da-indep.py --check DOC  check it, and the forbidden list
"""
import pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
FORBIDDEN = {
    "SDGeneric.Owns", "SDGeneric.StructIntegrity", "SDGeneric.Exclusive", "SDGeneric.WellAnchored",
    "SDGeneric.Complete", "SDTrans.HopSI", "SDTransMulti.Own", "SDTransMulti.BridgeSafe",
    "SDAudit.BoundaryViolation", "SDAudit.RequestIntegrity", "SDCore.ChainSmuggling", "SDCore.ChainBoundary",
    "SDControls.MsgViolation", "SDSpec.SmugglingFree", "SDSyntax.MClean",
}
def defs(mod):
    src = (root / "theories" / f"{mod}.v").read_text()
    return [f"{mod}." + n for n in re.findall(r"^\s*Definition ([A-Za-z_][A-Za-z0-9_']*)", src, re.M)]


ROOTS = defs("DADefs")
# DA14: the raw event representation may use no FvHttp definition at all.
RAW = defs("DAEvent") + defs("DAMuxEvent")
MODS = {p.stem for p in (root / "theories").glob("*.v")}
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")
BEGIN, END = "<!-- da-indep:begin -->", "<!-- da-indep:end -->"


def print_each(keys):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "DaIndep.v"
        f.write_text("From FvHttp Require DADefs DAEvent DAMuxEvent.\n"
                     "Set Printing All.\nSet Printing Width 1000000.\n"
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


def closure(roots):
    seen = {}
    todo = set(roots)
    while todo:
        got = print_each(sorted(todo))
        seen.update(got)
        todo = {q for t in got.values() for q in QNAME.findall(t)
                if q.split(".")[0] in MODS and q not in seen} - set(seen)
    return seen


raw = sorted(k for k in closure(RAW) if not k.startswith(("DAEvent.", "DAMuxEvent.")))
if not RAW or raw:
    sys.exit("error: the DA14/DA34 event representations use FvHttp definitions: " + ", ".join(raw))
seen = closure(ROOTS)

bad = sorted(set(seen) & FORBIDDEN)
if bad:
    sys.exit("error: an alternative definition uses an SD v1.0 definition: " + ", ".join(bad))
shared = sorted(k for k in seen if not k.startswith("DADefs."))
section = "\n".join([BEGIN, "", f"{len(ROOTS)} definitions in `DADefs`; closure outside `DADefs` (the shared carrier):", ""]
                    + [f"- `{k}`" for k in shared] + ["", END]) + "\n"

if len(sys.argv) == 3 and sys.argv[1] == "--check":
    doc = pathlib.Path(sys.argv[2]).read_text()
    cur = doc[doc.index(BEGIN):doc.index(END) + len(END)] + "\n"
    if cur != section:
        sys.exit(f"error: {sys.argv[2]} shared-carrier list is stale (scripts/da-indep.py)")
    print(f"ok: {len(ROOTS)} DA definitions use none of {len(FORBIDDEN)} SD definitions; {len(shared)} shared carrier names;"
          f" {len(RAW)} event definitions use no FvHttp definition")
else:
    sys.stdout.write(section)
