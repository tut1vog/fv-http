#!/usr/bin/env python3
"""BP09: audit that blind inference reads no reference answer.

Starting from each root, the script prints every FvHttp constant it
reaches (`Print`, with `Set Printing All` and `Set Printing Fully
Qualified`), and follows the FvHttp names in the bodies until no new one
appears, as scripts/check-indep.py does.  Then it checks:

- BLIND (the inference entry [BlindCompare.infer_rec] and the frozen
  records [rec_hap], [rec_ngx], [rec_hap_d], [rec_ngx_d], [rec_fam])
  reaches only the byte layer, the probes and the inference algorithm
  (Bytes, H1Infer, InferResult, ObsEvidence, BlindCompare) and not one of
  the models, their profiles or their contracts: nothing in the HAProxy
  or nginx models (Hap*, Ngx*), ReqFwd, InferenceValidation, the
  independent parsers (IndepParser, IndepFamily, IndepService) or
  ImplContract, and no profile record ([hap_profile], [strict],
  [lenient], [pskip], [ptheta]).
- CLASSIFIER (BS01): the residual classifier [ResidualDomain.rc3]
  reaches only Bytes and ResidualDomain: its classes are read off the
  bytes, not from any parser, profile or implementation.
- CONTROL: the faithfulness check [rec_hap_faithful] does reach the
  HAProxy model, so the walk sees what the rules forbid.

Run after `dune build theories`, inside `nix develop`.  Exits 1 on a
violation.  Usage: scripts/check-blind.py [--list]
"""
import re, subprocess, sys, tempfile, pathlib

root = pathlib.Path(__file__).resolve().parent.parent
FLAGS = ["-R", "_build/default/theories", "FvHttp"]
NAME = re.compile(r"\bFvHttp(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
SEP = re.compile(r"Corelib\.Init\.Datatypes\.tt\s*:\s*Corelib\.Init\.Datatypes\.unit\s*")

B = "FvHttp.BlindCompare."
BLIND = [B + n for n in ["infer_rec", "rec_hap", "rec_ngx", "rec_hap_d", "rec_ngx_d", "rec_fam"]]
CONTROL = B + "rec_hap_faithful"
# BS01: the residual classifier reads the bytes only
CLASSIFIER = ["FvHttp.ResidualDomain.rc3"]
CLASSIFIER_MODS = {"Bytes", "ResidualDomain"}
ALLOWED_MODS = {"Bytes", "H1Infer", "InferResult", "ObsEvidence", "BlindCompare"}
FORBIDDEN = re.compile(r"^FvHttp\.(Hap[A-Za-z]*|Ngx[A-Za-z]*|ReqFwd|InferenceValidation|IndepParser|IndepFamily|IndepService|ImplContract)\.|"
                       r"\.(hap_profile|strict|lenient|pskip|ptheta)$")


def rocq(cmds):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Deps.v"
        f.write_text("From FvHttp Require BlindCompare ResidualDomain.\n"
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


walk(BLIND + [CONTROL] + CLASSIFIER)
bad = 0
seen = set().union(*(reach(r) for r in BLIND))
for c in sorted(seen):
    if module(c) not in ALLOWED_MODS or FORBIDDEN.search(c):
        print(f"error: blind inference reaches {c}", file=sys.stderr); bad = 1
if not any(module(c) == "HapReq" for c in reach(CONTROL)):
    print("error: control failed: rec_hap_faithful should reach the HAProxy model", file=sys.stderr); bad = 1
cseen = set().union(*(reach(r) for r in CLASSIFIER))
for c in sorted(cseen):
    if module(c) not in CLASSIFIER_MODS:
        print(f"error: the residual classifier reaches {c}", file=sys.stderr); bad = 1
if "--list" in sys.argv:
    for c in sorted(seen):
        print(c)
mods = sorted({module(c) for c in seen})
print(f"check-blind: blind inference reaches {len(seen)} FvHttp constants in {', '.join(mods)}; "
      f"no model, profile or contract; control reaches the HAProxy model; "
      f"the residual classifier rc3 reaches {len(cseen)} constants, only in {', '.join(sorted({module(c) for c in cseen}))}")
sys.exit(bad)
