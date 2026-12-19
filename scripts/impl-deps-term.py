#!/usr/bin/env python3
"""AD2-04, proof-term level: which refinement lemmas the implementation
theorems' elaborated proof terms actually reference.

scripts/impl-deps.py scans the sources.  This script asks Rocq instead:
starting from the two main theorems it prints each constant's body
(`Print`, with `Set Printing All` and `Set Printing Fully Qualified`, so
no notation or short name hides a constant), resolves every
FvNgxBridge.* name it finds to its canonical path (`About`: module
aliases such as `D.c_req` become `ImplDecide.c_req`), and follows those
names until no new FvNgxBridge constant appears.  Constants outside
FvNgxBridge (FvHttp, NginxFV, Stdlib) are not followed: the lemmas
audited here are all in implementations/nginx/bridge.

Unlike the source scan, this sees exactly the constants in the kernel's
proof terms: lemmas found by automation (auto, eauto, typeclass
resolution) are included, a name mentioned only in a comment or a
same-named declaration elsewhere is not.  It exits 1 if a lemma in USED
is not reached from every root, or one in UNUSED is reached from any.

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
NAME = re.compile(r"\bFvNgxBridge(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
MODS = sorted({p.stem for p in (root / "implementations" / "nginx" / "bridge").glob("*.v")})

def rocq(cmds):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Deps.v"
        f.write_text("From FvNgxBridge Require " + " ".join(MODS) + ".\n"
                     "Set Printing All.\nSet Printing Fully Qualified.\nSet Printing Width 100000.\nSet Printing Depth 100000000.\n" + cmds)
        r = subprocess.run(["rocq", "compile", *FLAGS, str(f)], cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr); sys.exit(2)
        return r.stdout

canon = {}
def canonical(names):
    todo = sorted(n for n in names if n not in canon)
    if not todo:
        return
    out = rocq("".join(f"About {n}.\n" for n in todo))
    exp = re.findall(r"Expands to: (Constant|Inductive|Constructor) (\S+)", out)
    if len(exp) != len(todo):
        sys.exit(f"error: About gave {len(exp)} expansions for {len(todo)} names")
    for n, (kind, c) in zip(todo, exp):
        canon[n] = (kind, c)

is_ctor = lambda c: any(k == "Constructor" and v == c for k, v in canon.values())

# One walk from all roots: print each FvNgxBridge constant once, the
# outputs separated by a `Check tt`, and record the canonical
# FvNgxBridge names in each body.
SEP = re.compile(r"Corelib\.Init\.Datatypes\.tt\s*:\s*Corelib\.Init\.Datatypes\.unit\s*")
edges, frontier = {}, list(ROOTS)
while frontier:
    out = rocq("".join(f"Print {n}.\nCheck Corelib.Init.Datatypes.tt.\n" for n in frontier))
    parts = SEP.split(out)
    if len(parts) != len(frontier) + 1:
        sys.exit(f"error: could not split the output of {len(frontier)} Print commands")
    per = [(n, set(NAME.findall(part))) for n, part in zip(frontier, parts)]
    canonical(set().union(*(f for _, f in per)))
    nxt = set()
    for n, found in per:
        edges[n] = {canon[x][1] for x in found if canon[x][1].startswith("FvNgxBridge.")} - {n}
        nxt |= edges[n]
    for c in nxt:
        if is_ctor(c):
            edges.setdefault(c, set())
    frontier = sorted(c for c in nxt if c not in edges)

def reach(r):
    seen, todo = {r}, [r]
    while todo:
        n = todo.pop()
        for d in edges.get(n, ()):
            if d not in seen:
                seen.add(d); todo.append(d)
    return seen

seen = {r: reach(r) for r in ROOTS}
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
