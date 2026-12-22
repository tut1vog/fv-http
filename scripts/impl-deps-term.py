#!/usr/bin/env python3
"""AD2-04, proof-term level: which refinement lemmas the implementation
theorems' elaborated proof terms actually reference.

scripts/impl-deps.py scans the sources.  This script asks Rocq instead:
for each root theorem, `Print All Dependencies` lists every constant the
kernel reaches from it, through transparent bodies and opaque proofs
alike (the traversal `Print Assumptions` does, reporting the constants
instead of only the axioms).  `Set Printing Fully Qualified` makes the
names full paths; the FvNgxBridge ones are the constants of
implementations/nginx/bridge the root rests on.

Unlike the source scan, this sees exactly the constants in the kernel's
proof terms: lemmas found by automation (auto, eauto, typeclass
resolution) are included, a name mentioned only in a comment or a
same-named declaration elsewhere is not.  It exits 1 if a lemma in USED
is not reached from every root, or one in UNUSED is reached from any.

One Rocq run does all roots (about a minute after the build).  Until
2026-12 the script printed every proof term (`Print`, `Set Printing
All`) and followed the names in the text, one Rocq run per level of the
walk; that took twenty minutes in CI and gave the same verdicts.

Run after `dune build implementations/nginx/bridge`, inside `nix develop`.
Usage: scripts/impl-deps-term.py [--table]
"""
import re, subprocess, sys, tempfile, pathlib

here = pathlib.Path(__file__).resolve().parent
root = here.parent
# Reuse the lemma lists of the source-level audit without running it.
src = (here / "impl-deps.py").read_text()
ns = {"__file__": str(here / "impl-deps.py")}
exec(src.split("DECL = ")[0], ns)
USED, UNUSED = ns["USED"], ns["UNUSED"]

ROOTS = ["FvNgxBridge.ImplScope.impl_chain_secure_scoped", "FvNgxBridge.ImplRaw.impl_raw_secure",
         "FvNgxBridge.ImplPool.pool_isolation", "FvNgxBridge.ImplRR.rr_e2e", "FvNgxBridge.ImplRR.rr_e2e_indexed", "FvNgxBridge.ImplSD.int_secure", "FvNgxBridge.ImplEA.int_safe", "FvNgxBridge.ImplEA2.raw_impl_secure", "FvNgxBridge.ImplBi.bi_impl_secure", "FvNgxBridge.ImplExact.bi_impl_secure_exact", "FvNgxBridge.ImplRI.guarded_xsafe", "FvNgxBridge.ImplSR.relaxed_xsafe", "FvNgxBridge.ImplSR2.min_xsafe"]
FLAGS = ["-R", "_build/default/theories", "FvHttp", "-R", "_build/default/implementations/nginx/model", "NginxFV",
         "-R", "_build/default/common/compcert", "compcert.lib", "-R", "_build/default/implementations/nginx/bridge", "FvNgxBridge"]
# Load only the roots' own modules (their dependencies come with them).
# Requiring every bridge module also loaded P3NgxChain, PESNgx* and PCFinal,
# about 14 GB together, and the runner was killed (exit 143).
MODS = sorted({r.split(".")[1] for r in ROOTS})

def rocq(cmds):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Deps.v"
        f.write_text("From FvNgxBridge Require " + " ".join(MODS) + ".\n"
                     "Set Printing Fully Qualified.\nSet Printing Width 100000.\n" + cmds)
        r = subprocess.run(["rocq", "compile", *FLAGS, str(f)], cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr); sys.exit(2)
        return r.stdout

# The outputs of the roots, separated by a `Check tt`.  Each lists its
# constants under "Transparent constants:" and "Opaque constants:", one
# entry per constant: its name alone on a line, ending in " :", then its
# type, indented or starting with a character a name cannot.
SEP = re.compile(r"Corelib\.Init\.Datatypes\.tt\s*:\s*Corelib\.Init\.Datatypes\.unit\s*")
ENTRY = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.]*) :$", re.M)
out = rocq("".join(f"Print All Dependencies {r}.\nCheck Corelib.Init.Datatypes.tt.\n" for r in ROOTS))
parts = SEP.split(out)
if len(parts) != len(ROOTS) + 1:
    sys.exit(f"error: could not split the output of {len(ROOTS)} Print All Dependencies commands")
seen = {}
for r, part in zip(ROOTS, parts):
    if "Opaque constants:" not in part:
        sys.exit(f"error: no opaque constants listed for {r}")
    seen[r] = {c for c in ENTRY.findall(part) if c.startswith("FvNgxBridge.")}

short = lambda c: c.rsplit(".", 1)[1]
bad = 0
table = "--table" in sys.argv
if table:
    print("| 引理 | " + " | ".join(f"`{short(r)}`" for r in ROOTS) + " |")
    print("| --- | " + " | ".join("---" for _ in ROOTS) + " |")
for want, group in ((True, USED), (False, UNUSED)):
    for lem in group:
        hits = [any(short(c) == lem for c in seen[r]) for r in ROOTS]
        if table:
            print(f"| `{lem}` | " + " | ".join("✓" if h else "—" for h in hits) + " |")
        if want and not all(hits):
            print(f"error: {lem} is not in the proof term of every main theorem", file=sys.stderr); bad = 1
        if not want and any(hits):
            print(f"error: {lem} is now in a main theorem's proof term; move it to USED", file=sys.stderr); bad = 1
if not table:
    sizes = ", ".join(f"{short(r)}: {len(seen[r])} FvNgxBridge constants" for r in ROOTS)
    print(f"impl-deps-term: {len(USED)} refinement lemmas in the proof terms, {len(UNUSED)} not ({sizes})")
sys.exit(bad)
