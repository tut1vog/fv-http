#!/usr/bin/env python3
"""BQ08, BR: audit of the conclusions that rest on a refuted premise.

BP and BQ prove that the premise [ImplContract.AcceptBound] holds for no
profile on the HAProxy model ([be_hap]) and on the nginx model
([be_ngx lim0]): [BlindCompare.hap_accept_bound_false],
[ngx_accept_bound_false], [Expressiveness.hap_vacuous], [ngx_vacuous].
So [ImplContract.hap_contract] and [ngx_contract] are vacuous on all
inputs.  The script makes sure no other result rests on them, in two
passes.

1. Text: every line of theories/ and implementations/nginx/bridge/ that names
   [hap_contract], [ngx_contract] or [AcceptBound]; a file outside the
   expected ones fails, and so does any Hint or Ltac line naming one.

2. Proof terms (BR, after the review of BQ): every constant and inductive
   type (from the .glob files, as scripts/check-axioms.py lists them) of
   every module that depends, directly or not, on ImplContract (theories/
   and implementations/nginx/bridge/) is a root.  One term names all the
   roots of a batch, with their types, and `Print All Dependencies` lists
   what the kernel's own traversal reaches from it, opaque proofs included.
   This sees uses that the text misses: through an intermediate lemma, a
   notation, a hint or a tactic.  Then
   - no root other than the two theorems reaches [hap_contract] or
     [ngx_contract];
   - the roots that reach [AcceptBound] are exactly the ones in
     PREMISE_USERS: its definition, the conditional theorems that take
     it as a premise, and the theorems that refute it.

The second pass needs `dune build` and runs inside `nix develop`.
About 2.5 minutes, at most about 9 GB.  A batch that fails is halved until
the declarations are found.

`--walk` does pass 2 as it was done until 2026-12: it prints each constant
(`Print`, `Set Printing All`) and follows the names in the bodies until no
new one appears, stopping at libraries verified by Rocq to load without
ImplContract (`--no-prune`: stopping nowhere).  About 25 minutes: over a
hundred processes, each loading its libraries again.  It is kept as the
independent comparison of scripts/test_check_vacuous.py.

Exits 1 on a violation.
Usage: scripts/check-vacuous.py [--text-only] [--list] [--walk [--no-prune]]
"""
import importlib.util, os, pathlib, re, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor

root = pathlib.Path(__file__).resolve().parent.parent
VACUOUS = ["hap_contract", "ngx_contract"]
PREMISE = ["AcceptBound"]
# where the names may appear: the definitions and the theorems that refute them
EXPECTED = {
    "theories/ImplContract.v": "definitions: AcceptBound, backend_contract (kept, conditional), "
                               "accept_bound_obs (kept, refutes the premise), hap_contract, ngx_contract (vacuous)",
    "theories/BlindCompare.v": "BP: hap_accept_bound_false, ngx_accept_bound_false",
    "theories/Expressiveness.v": "BQ: residual_refutes_accept_bound, hap_vacuous, ngx_vacuous",
    "theories/PSH1Conform.v": "PS18: acceptbound_below (conditional), below_acceptbound, "
                              "ngx_not_covered, hap_not_covered, ngx_not_accept_conform (use the refutations)",
}

# ---- pass 1: text --------------------------------------------------------
pat = re.compile(r"\b(" + "|".join(VACUOUS + PREMISE) + r")\b")
bad = 0
uses = {}
files = sorted(list((root / "theories").glob("*.v")) + list((root / "implementations" / "nginx" / "bridge").glob("*.v")))
for f in files:
    rel = str(f.relative_to(root))
    for n, line in enumerate(f.read_text().splitlines(), 1):
        if pat.search(line):
            uses.setdefault(rel, []).append((n, line.strip()))
            if re.match(r"\s*(#\[.*\]\s*)?(Global\s+|Local\s+|Export\s+)?(Hint|Ltac)\b", line):
                print(f"error: {rel}:{n}: a hint or Ltac mentions a refuted name", file=sys.stderr); bad = 1
for rel, ls in uses.items():
    if rel not in EXPECTED:
        for n, l in ls:
            print(f"error: {rel}:{n}: uses a vacuous theorem or the refuted premise: {l}", file=sys.stderr)
        bad = 1
for rel, why in EXPECTED.items():
    print(f"check-vacuous: {rel}: {len(uses.get(rel, []))} lines ({why})")
if not bad:
    print(f"check-vacuous: {len(files)} files scanned; no other file names hap_contract, ngx_contract or AcceptBound")
if "--text-only" in sys.argv:
    sys.exit(bad)

# ---- pass 2: proof terms -------------------------------------------------
IC = "FvHttp.ImplContract."
TARGET_VAC = {IC + n for n in VACUOUS}
TARGET_PREM = IC + "AcceptBound"
# the roots allowed to reach AcceptBound, with why
PREMISE_USERS = {
    IC + "AcceptBound": "the definition",
    IC + "backend_contract": "conditional on AcceptBound, kept",
    IC + "accept_bound_obs": "refutes AcceptBound on an observed request",
    IC + "hap_contract": "vacuous",
    IC + "ngx_contract": "vacuous",
    "FvHttp.BlindCompare.hap_accept_bound_false": "refutes it on be_hap",
    "FvHttp.BlindCompare.ngx_accept_bound_false": "refutes it on be_ngx lim0",
    "FvHttp.BlindCompare.blind_matrix": "states the two refutations",
    "FvHttp.Expressiveness.residual_refutes_accept_bound": "refutes it from a residual",
    "FvHttp.Expressiveness.hap_vacuous": "refutes it on be_hap",
    "FvHttp.Expressiveness.ngx_vacuous": "refutes it on be_ngx lim0",
    "FvHttp.PSH1Conform.acceptbound_below": "conditional on AcceptBound (PS18)",
    "FvHttp.PSH1Conform.below_acceptbound": "derives AcceptBound from Below, to refute coverage (PS18)",
    "FvHttp.PSH1Conform.ngx_not_covered": "uses ngx_accept_bound_false (PS18)",
    "FvHttp.PSH1Conform.hap_not_covered": "uses hap_accept_bound_false (PS18)",
    "FvHttp.PSH1Conform.ngx_not_accept_conform": "uses ngx_accept_bound_false (PS18)",
}

LIBS = [("theories", "FvHttp"), ("implementations/nginx/bridge", "FvNgxBridge")]
FLAGS = ["-R", "_build/default/theories", "FvHttp",
         "-R", "_build/default/common/compcert", "compcert.lib",
         "-R", "_build/default/implementations/nginx/model", "NginxFV",
         "-R", "_build/default/implementations/nginx/bridge", "FvNgxBridge"]
NAME = re.compile(r"\b(?:FvHttp|FvNgxBridge)(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
SEP = re.compile(r"Corelib\.Init\.Datatypes\.tt\s*:\s*Corelib\.Init\.Datatypes\.unit\s*")
DECL = re.compile(r"^(?:#\[[^\]]*\]\s*)?(?:Local\s+|Global\s+|Program\s+)*"
                  r"(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Definition|Fixpoint|CoFixpoint|Example|Instance)\s+"
                  r"([A-Za-z_][A-Za-z0-9_']*)", re.M)

# modules and their Require lines
mods = {}
for d, lib in LIBS:
    for f in sorted((root / d).glob("*.v")):
        mods[f.stem] = (f, lib)
deps = {}
for m, (f, _) in mods.items():
    s = re.sub(r"\(\*.*?\*\)", "", f.read_text(), flags=re.S)
    words = set()
    for line in re.findall(r"Require\b[^.]*(?:\.[A-Za-z][A-Za-z0-9_]*)*[^.]*\.", s):
        words |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", line))
    deps[m] = {w for w in words if w in mods and w != m}
down = {"ImplContract"}
changed = True
while changed:
    changed = False
    for m, ds in deps.items():
        if m not in down and ds & down:
            down.add(m); changed = True
down = sorted(down)
HEADER = "".join(f"From {mods[m][1]} Require {m}.\n" for m in down)
roots = []
for m in down:
    f, lib = mods[m]
    s = re.sub(r"\(\*.*?\*\)", "", f.read_text(), flags=re.S)
    roots += [f"{lib}.{m}.{n}" for n in DECL.findall(s)]


def kernel_pass():
    """Pass 2 by the kernel's traversal.  Returns (reach the vacuous theorems, reach the premise)."""
    spec = importlib.util.spec_from_file_location("check_axioms", root / "scripts" / "check-axioms.py")
    ca = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ca)

    def dependencies(lib, ms, groups):
        """For each group of names, what Rocq prints for one term naming them all."""
        text = "Set Printing Fully Qualified.\n"
        for i, ns in enumerate(groups):
            # other names for the terms of each group (a Module around them would cost gigabytes)
            text += ca.term(lib, ms, ns, f"all{i}").replace(
                f"Print Assumptions all{i}_top.", f"Print All Dependencies all{i}_top.") + "Check (I : True).\n"
        rc, out, err = ca.rocq(str(root), text)
        parts = re.split(r"^\S*\bI : \S*\bTrue\n\s*: \S*\bTrue\n", out, flags=re.M)
        if rc != 0 or len(parts) != len(groups) + 1 or parts[-1].strip():
            sys.exit(f"error: rocq ended with status {rc}, {len(parts) - 1} outputs for {len(groups)} terms "
                     f"(a negative status: killed, most likely out of memory)\n{err[-2000:]}")
        return parts[:-1]

    def names_in(out):
        return {t for t in TARGET_VAC | {TARGET_PREM} if re.search(r"(?<![\w.'])" + re.escape(t) + r"(?![\w'])", out)}

    vac, prem = [], []
    def search(lib, ms, ns, found):
        """The names of ns that reach a target, given that together they reach `found`."""
        if len(ns) == 1:
            (vac if found & TARGET_VAC else prem).append(ns[0])
            if found & TARGET_VAC and TARGET_PREM in found:
                prem.append(ns[0])
            return
        half = len(ns) // 2
        for part in (ns[:half], ns[half:]):
            got = names_in(dependencies(lib, ms, [part])[0])
            if got:
                search(lib, ms, part, got)

    total = 0
    for d, lib, ms in ca.batches(str(root)):
        ms = [m for m in ms if m in down]
        ns = [n for m in ms for n in ca.constants(str(root), d, lib, m)[0]]
        total += len(ns)
        ns = [n for n in ns if n not in PREMISE_USERS]
        if not ns:
            continue
        start = time.monotonic()
        found = names_in(dependencies(lib, ms, [ns])[0])
        print(f"check-vacuous: {lib}: {len(ns)} constants of {len(ms)} modules in {time.monotonic()-start:.0f}s", flush=True)
        if found:
            search(lib, ms, ns, found)
    # the expected users, one by one: they do reach the premise, which also
    # shows that the traversal and the search above see it
    users = sorted(PREMISE_USERS)
    outs = dependencies("FvHttp", sorted({u.split(".")[1] for u in users}), [[u] for u in users])
    for u, out in zip(users, outs):
        got = names_in(out)
        if TARGET_PREM in got:
            prem.append(u)
        if got & TARGET_VAC and u not in TARGET_VAC:
            vac.append(u)
    return vac, prem, f"{total} constants"


def rocq(cmds, header=HEADER):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Deps.v"
        f.write_text(header + "Set Printing All.\nSet Printing Fully Qualified.\n"
                     "Set Printing Width 100000.\nSet Printing Depth 100000000.\n" + cmds)
        r = subprocess.run(["rocq", "compile", *FLAGS, str(f)], cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            raise subprocess.CalledProcessError(r.returncode, r.args, r.stdout, r.stderr)
        return r.stdout


# Each process of the walk loads only the modules of the names it prints
# (a body names only constants of its own module's dependencies, so they
# are loaded with it), not the whole HEADER: loading every head at once
# reaches about 14 GB since the PES nginx bridges brought the connection
# model (PCNgxConn, PCNgxConnRun) into the closure.  A process whose
# modules' compiled closure is heavier than HEAVY_MB (about 16 bytes of
# memory per byte of .vo) runs alone among heavy ones.
HEAVY = int(os.environ.get("CHECK_HEAVY_MB") or 200) << 20
heavy_lock = threading.Lock()
VO = {lib: root / "_build" / "default" / d for d, lib in LIBS}
vo_closure = {}
def vo_weight(ms):
    seen, todo = set(ms), list(ms)
    while todo:
        for d in deps.get(todo.pop(), ()):
            if d not in seen:
                seen.add(d); todo.append(d)
    total = 0
    for m in seen:
        if m not in vo_closure:
            try:
                vo_closure[m] = (VO[mods[m][1]] / f"{m}.vo").stat().st_size
            except OSError:
                vo_closure[m] = 0
        total += vo_closure[m]
    return total


def rocq_names(names, cmds):
    ms = sorted({n.split(".")[1] for n in names if len(n.split(".")) > 2 and n.split(".")[1] in mods})
    header = "".join(f"From {mods[m][1]} Require {m}.\n" for m in ms)
    if vo_weight(ms) > HEAVY:
        with heavy_lock:
            return rocq(cmds, header=header)
    return rocq(cmds, header=header)


def independent_libraries():
    # The source scan only proposes candidates. Require their compiled
    # libraries together in a fresh process. Even a transitive dependency
    # loads ImplContract, making the fully qualified Check succeed and
    # thus the Fail command fail. Check the same name again after Require.
    closure, todo = set(down), list(down)
    while todo:
        for d in deps[todo.pop()] - closure:
            closure.add(d)
            todo.append(d)
    candidates = {f"{mods[m][1]}.{m}" for m in closure.difference(down)}
    if not candidates:
        return set()
    header = "".join(f"Require {lib}.\n" for lib in sorted(candidates))
    start = time.monotonic()
    try:
        rocq(f"Fail Check {TARGET_PREM}.\nRequire FvHttp.ImplContract.\n"
             f"Check {TARGET_PREM}.\n", header=header)
    except subprocess.CalledProcessError as e:
        print(f"check-vacuous: pruning probe failed, walking all names: {e.stderr[-500:]}", file=sys.stderr)
        return set()
    print(f"check-vacuous: verified {len(candidates)} independent libraries in {time.monotonic()-start:.2f}s")
    return candidates


# The chunks of one round are independent `rocq compile` runs (each loads
# the modules of its own names, see rocq_names), so they run side by side;
# the results are merged in chunk order, as if run one by one.  A light
# run stays under 6 GB and a heavy one (about 8 GB) never runs beside
# another heavy one, so the number side by side is bounded by the memory
# available as well as by the CPUs (a 16 GB CI runner takes two).
def default_jobs():
    cpus = os.cpu_count() or 1
    try:
        avail_kb = next(int(l.split()[1]) for l in open("/proc/meminfo") if l.startswith("MemAvailable:"))
    except (OSError, StopIteration):
        return 1
    return max(1, min(cpus, avail_kb // (6 * 1024 * 1024)))
JOBS = int(os.environ.get("CHECK_JOBS") or default_jobs())
def pmap(f, xs):
    with ThreadPoolExecutor(max(1, min(JOBS, len(xs)))) as ex:
        return list(ex.map(f, xs))


def mod_of(n):
    ps = n.split(".")
    return ps[1] if len(ps) > 2 and ps[1] in mods else None


def chunks_by_module(xs, k):
    # At least one chunk per CPU when there is enough to split; a chunk
    # never joins modules whose compiled closure
    # together is heavier than HEAVY: a heavy module's names go in chunks
    # of their own, so no process loads two heavy bridges at once.
    groups = {}
    for x in xs:
        groups.setdefault(mod_of(x), []).append(x)
    k = max(1, min(k, -(-len(xs) // JOBS)))
    out, cur, cur_ms = [], [], set()
    for m in sorted(groups, key=lambda m: (m is None, m or "")):
        ns = groups[m]
        if m is not None and vo_weight([m]) > HEAVY:
            out += [ns[i:i + k] for i in range(0, len(ns), k)]
            continue
        for x in ns:
            ms = cur_ms | ({m} if m else set())
            if cur and (len(cur) >= k or vo_weight(sorted(ms)) > HEAVY):
                out.append(cur); cur, cur_ms = [], set()
                ms = {m} if m else set()
            cur.append(x); cur_ms = ms
    if cur:
        out.append(cur)
    return out


def batches(label, f, names, size):
    parts = chunks_by_module(names, size)
    if not parts:
        return []
    start = time.monotonic()
    results = pmap(f, parts)
    print(f"check-vacuous: {label}: {len(names)} names, {len(parts)} processes, {time.monotonic()-start:.2f}s")
    return results


canon = {}
def canonical(names):
    todo = sorted(n for n in names if n not in canon)
    def about(chunk):
        out = rocq_names(chunk, "".join(f"About {n}.\n" for n in chunk))
        exp = re.findall(r"Expands to: (Constant|Inductive|Constructor) (\S+)", out)
        if len(exp) != len(chunk):
            sys.exit(f"error: About gave {len(exp)} expansions for {len(chunk)} names")
        return list(zip(chunk, exp))
    for res in batches("About", about, todo, 400):
        for n, (kind, c) in res:
            canon[n] = (kind, c)
            canon.setdefault(c, (kind, c))


edges = {}
def walk(rs, independent):
    canonical(rs)
    frontier = sorted({canon[r][1] for r in rs} - set(edges))
    round_no = 0
    while frontier:
        round_no += 1
        def prints(chunk):
            out = rocq_names(chunk, "".join(f"Print {n}.\nCheck Corelib.Init.Datatypes.tt.\n" for n in chunk))
            parts = SEP.split(out)
            if len(parts) != len(chunk) + 1:
                sys.exit(f"error: could not split the output of {len(chunk)} Print commands")
            return [(n, set(NAME.findall(part))) for n, part in zip(chunk, parts)]
        per = [x for res in batches(f"round {round_no} Print", prints, frontier, 300) for x in res]
        canonical(set().union(*(fs for _, fs in per)))
        for n, found in per:
            edges[n] = {canon[x][1] for x in found} - {n}
        nxt = set().union(*(edges[n] for n in frontier))
        # constructors are printed through their inductive
        ctors = {v for k, v in canon.values() if k == "Constructor"}
        # Only prune canonical names with a known library prefix.
        frontier = sorted(c for c in nxt if c not in edges and c not in ctors
                          and ".".join(c.split(".", 2)[:2]) not in independent)
        for c in nxt:
            if c not in edges and c in ctors:
                edges[c] = set()


reach_memo = {}
def reach(c):
    if c in reach_memo:
        return reach_memo[c]
    seen, todo = {c}, [c]
    while todo:
        n = todo.pop()
        for d in edges.get(n, ()):
            if d not in seen:
                seen.add(d); todo.append(d)
    reach_memo[c] = seen
    return seen


def walk_pass():
    try:
        walk(roots, set() if "--no-prune" in sys.argv else independent_libraries())
    except subprocess.CalledProcessError as e:
        sys.stderr.write(e.stdout + e.stderr)
        sys.exit(2)
    for t in TARGET_VAC | {TARGET_PREM}:
        if t not in edges:
            sys.exit(f"error: {t} was not reached from any root; the walk is broken")
    vac, prem = [], []
    for r in sorted(set(roots)):
        c = canon[r][1]
        rs = reach(c)
        if rs & TARGET_VAC and c not in TARGET_VAC:
            vac.append(c)
        if TARGET_PREM in rs:
            prem.append(c)
    return vac, prem, f"{len(set(roots))} declarations, {len(edges)} constants walked"


uses_vac, uses_prem, what = walk_pass() if "--walk" in sys.argv else kernel_pass()
for c in uses_vac:
    print(f"error: {c} rests on hap_contract or ngx_contract", file=sys.stderr); bad = 1
for c in uses_prem:
    if c not in PREMISE_USERS:
        print(f"error: {c} reaches AcceptBound and is not in PREMISE_USERS", file=sys.stderr); bad = 1
for c in sorted(set(PREMISE_USERS) - set(uses_prem)):
    print(f"error: {c} is listed in PREMISE_USERS but does not reach AcceptBound", file=sys.stderr); bad = 1
if "--list" in sys.argv:
    for c in sorted(uses_prem):
        print(f"  {c}: {PREMISE_USERS.get(c, '?')}")
if not bad:
    print(f"check-vacuous: {len(down)} modules depending on ImplContract, {what}; none rests on hap_contract or ngx_contract; "
          f"{len(uses_prem)} reach AcceptBound, all expected")
sys.exit(bad)
