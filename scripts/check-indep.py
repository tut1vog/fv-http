#!/usr/bin/env python3
"""BK04: audit of the independence of the implementation instance of
theories/IndepParser.v, at the level of elaborated proof terms.

Starting from each root, the script prints every FvHttp constant it
reaches (`Print`, with `Set Printing All` and `Set Printing Fully
Qualified`), and follows the FvHttp names in the bodies until no new one
appears; Stdlib constants are not followed.  Then it checks:

- IMPL (the parser and its local evidence: the definitions [indep],
  [head3], [body3] and the lemmas [head_sound], [body_sound],
  [indep_stable], [indep_cps]; BM03: the family [IndepFamily.fam], its
  pre-pass [strip] and [fam_stable]) reaches only constants of the semantics (Bytes, Abnf,
  Grammar, Viable, Spec), of IndepParser and IndepFamily, and the
  definitions [Coverage.parser], [ParserSpace.Stable] and
  [PrefixSufficient.ConsumedPrefixSufficient]: no executable reader
  (Exec), none of its proofs (Sound, Mono, SpRun, CloseExec, Main, ...),
  no contract or coverage theory.
- CONTRACT ([indep_contract]; BM03: [fam_contract], [fam_cps]) reaches no coverage statement: nothing in
  CloseCoverage or CoverDecomp, no constant whose name contains Coverage,
  [contract_iff_*], [trace_decomp], [cover_decomp], [semantic_close_*].
  (It does reach the executable reference [spec] and [spec_complete]:
  [ReadsAs] is stated against [spec], so relating [Req] to [spec] is part
  of what the contract means.)
- CONTROL: [ContractEvidence.hybrid_contract] does reach [Exec.head_loop],
  so the walk sees what the rules forbid.

Run after `dune build theories`, inside `nix develop`.  Exits 1 on a
violation.  Usage: scripts/check-indep.py [--list]
"""
import re, subprocess, sys, tempfile, pathlib

root = pathlib.Path(__file__).resolve().parent.parent
FLAGS = ["-R", "_build/default/theories", "FvHttp"]
NAME = re.compile(r"\bFvHttp(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
SEP = re.compile(r"Corelib\.Init\.Datatypes\.tt\s*:\s*Corelib\.Init\.Datatypes\.unit\s*")

P = "FvHttp.IndepParser."
FM = "FvHttp.IndepFamily."
IMPL = [P + n for n in ["indep", "head3", "body3", "head_sound", "body_sound", "indep_stable", "indep_cps"]] + \
       [FM + n for n in ["fam", "strip", "fam_stable"]]
CONTRACT = [P + "indep_contract", FM + "fam_contract", FM + "fam_cps"]
CONTROL = "FvHttp.ContractEvidence.hybrid_contract"
ALLOWED_MODS = {"Bytes", "Abnf", "Grammar", "Viable", "Spec", "IndepParser", "IndepFamily"}
# the type of parsers and the statement of stability (definitions, no proofs)
ALLOWED_CONSTS = {"FvHttp.Coverage.parser", "FvHttp.ParserSpace.Stable", "FvHttp.PrefixSufficient.ConsumedPrefixSufficient"}
FORBIDDEN_CONTRACT = re.compile(r"^FvHttp\.(CloseCoverage|CoverDecomp)\.|Coverage[^.]*$|\.(contract_iff[^.]*|trace_decomp|cover_decomp|semantic_close[^.]*)$")


def rocq(cmds):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Deps.v"
        f.write_text("From FvHttp Require IndepParser IndepFamily ContractEvidence.\n"
                     "Set Printing All.\nSet Printing Fully Qualified.\nSet Printing Width 100000.\nSet Printing Depth 100000000.\n" + cmds)
        r = subprocess.run(["rocq", "compile", *FLAGS, str(f)], cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr); sys.exit(2)
        return r.stdout


canon = {}
def canonical(names):
    todo = sorted(n for n in names if n not in canon)
    for i in range(0, len(todo), 400):
        chunk = todo[i:i + 400]
        out = rocq("".join(f"About {n}.\n" for n in chunk))
        exp = re.findall(r"Expands to: (Constant|Inductive|Constructor) (\S+)", out)
        if len(exp) != len(chunk):
            sys.exit(f"error: About gave {len(exp)} expansions for {len(chunk)} names")
        for n, (kind, c) in zip(chunk, exp):
            canon[n] = (kind, c)


def module(c):
    return c.split(".")[1]


edges = {}
def walk(roots):
    canonical(roots)
    frontier = sorted({canon[r][1] for r in roots} - set(edges))
    while frontier:
        out = rocq("".join(f"Print {n}.\nCheck Corelib.Init.Datatypes.tt.\n" for n in frontier))
        parts = SEP.split(out)
        if len(parts) != len(frontier) + 1:
            sys.exit(f"error: could not split the output of {len(frontier)} Print commands")
        per = [(n, set(NAME.findall(part))) for n, part in zip(frontier, parts)]
        canonical(set().union(*(f for _, f in per)))
        nxt = set()
        for n, found in per:
            edges[n] = {canon[x][1] for x in found} - {n}
            nxt |= edges[n]
        # constructors are printed through their inductive
        frontier = sorted(c for c in nxt if c not in edges and not any(k == "Constructor" and v == c for k, v in canon.values()))
        for c in nxt:
            if c not in edges and c not in frontier:
                edges[c] = set()


def reach(r):
    r = canon[r][1]
    seen, todo = {r}, [r]
    while todo:
        n = todo.pop()
        for d in edges.get(n, ()):
            if d not in seen:
                seen.add(d); todo.append(d)
    return seen


walk(IMPL + CONTRACT + [CONTROL])
bad = 0
impl_seen = set().union(*(reach(r) for r in IMPL))
for c in sorted(impl_seen):
    if module(c) not in ALLOWED_MODS and c not in ALLOWED_CONSTS:
        print(f"error: the implementation side reaches {c}", file=sys.stderr); bad = 1
con_seen = set().union(*(reach(r) for r in CONTRACT))
for c in sorted(con_seen):
    if FORBIDDEN_CONTRACT.search(c):
        print(f"error: the contract side reaches the coverage statement {c}", file=sys.stderr); bad = 1
if "FvHttp.Exec.head_loop" not in reach(CONTROL):
    print("error: control failed: hybrid_contract should reach Exec.head_loop", file=sys.stderr); bad = 1
if "--list" in sys.argv:
    for c in sorted(impl_seen):
        print(c)
mods = sorted({module(c) for c in impl_seen})
print(f"check-indep: implementation side {len(impl_seen)} FvHttp constants in {', '.join(mods)}; "
      f"contract side {len(con_seen)} constants, none about coverage; control reaches Exec.head_loop")
sys.exit(bad)
