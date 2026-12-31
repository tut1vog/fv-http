#!/usr/bin/env python3
"""No axiom under any result of the library (docs/ci.md section 8).

`Print Assumptions` of one theorem walks everything the theorem rests on.
Asking it theorem by theorem walks the shared part again every time.  This
script asks once per batch of modules: it writes one term that mentions
every constant of the batch,

    Definition all : True := let _ := @M.a in let _ := @M.b in ... I.
    Print Assumptions all.

and requires the answer "Closed under the global context".  Rocq visits each
constant once, so all of theories/ takes about half a minute.  An axiom, an
`Admitted`, or a constant accepted with a kernel check switched off is
listed by name; `--each` then finds the results that rest on it.

The constants are not guessed from the source text.  They are read from the
.glob files that Rocq writes next to each .vo: every theorem, definition,
instance and inductive type of every .v file, nested modules included,
section variables excluded.  An axiom declared in a .glob fails at once.

Batches: theories/ is one batch (about 1 GB of memory), the pure models of
implementations/nginx/model another, and so are the two libraries of
implementations/haproxy (Stdlib only, and its bridge).  The modules of
implementations/nginx/bridge are grouped so that the proofs one process
loads stay under BATCH_MB of .vo (about 9 GB of memory), and run one after
another beside the one of theories/: loading them all at once needs more than
a 16 GB runner has.  A module whose own closure is larger is a batch alone.

  --covers FILE...  only check that each `Print Assumptions NAME.` of the
                    files names a constant of the batches (a renamed or
                    deleted theorem fails here).  scripts/closed-lib.sh uses
                    it in CI, where this script does the axiom check itself.
  --each            one Print Assumptions per constant, for the batches that
                    fail (slow; run by hand to find the results affected)
  --since REV       only the modules that changed since REV, a commit where
                    this check passed, and the modules that rest on them: a
                    constant of the others is the one checked there.
                    Everything when the toolchain, this script or a dune file
                    changed, or when the changes cannot be determined
  --list            print the constants and the batches

Needs `dune build theories implementations/nginx/bridge implementations/haproxy/bridge
implementations/conformance implementations/lifecycle implementations/delta
implementations/models implementations/pair implementations/conn implementations/whole implementations/hapconn`;
run inside `nix develop`.
"""
import argparse, concurrent.futures, os, re, resource, subprocess, sys, tempfile, threading, time

REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
LIBS = [("theories", "FvHttp"), ("implementations/nginx/model", "NginxFV"),
        ("common/compcert", "compcert.lib"), ("implementations/nginx/bridge", "FvNgxBridge"),
        ("implementations/haproxy/model", "HapFV"), ("implementations/haproxy/bridge", "FvHapBridge"),
        ("implementations/conformance", "IVHF"), ("implementations/lifecycle", "IVLife"),
        ("implementations/delta", "IVDelta"),
        ("implementations/models/common", "DMCommon"), ("implementations/models/nginx", "DMNginx"),
        ("implementations/models/nginx-proxy", "DMNgxProxy"), ("implementations/models/haproxy", "DMHaproxy"),
        ("implementations/models/joint", "DMJoint"), ("implementations/models/source", "DMSource"),
        ("implementations/models/attribution", "DMAttr"), ("implementations/pair", "IVPair"),
        ("implementations/conn", "IVConn"), ("implementations/whole", "IVWhole"), ("implementations/hapconn", "IVHapConn")]
ROOTS = ("theories", "implementations/nginx/model", "implementations/nginx/bridge",
         "implementations/haproxy/model", "implementations/haproxy/bridge", "implementations/conformance",
         "implementations/lifecycle", "implementations/delta", "implementations/models/common", "implementations/models/nginx",
         "implementations/models/nginx-proxy", "implementations/models/haproxy", "implementations/models/joint", "implementations/models/source",
         "implementations/models/attribution", "implementations/pair", "implementations/conn", "implementations/whole", "implementations/hapconn")
BATCH_MB = 580
CHUNK = 200                     # constants per intermediate definition
TERMS = {"prf", "def", "inst", "ind", "rec"}
AXIOMS = {"ax", "prfax"}
CLOSED = "Closed under the global context"


def sources(root, d):
    p = os.path.join(root, d)
    return sorted(f[:-2] for f in os.listdir(p) if f.endswith(".v"))


def constants(root, d, lib, mod):
    """(constants, axioms) of a module, as full names, from its .glob."""
    path = os.path.join(root, "_build/default", d, mod + ".glob")
    vo = path[:-5] + ".vo"
    if not os.path.isfile(path) or not os.path.isfile(vo):
        sys.exit(f"error: {os.path.relpath(path, root)} or its .vo is missing: run dune build first")
    names, axioms = [], []
    with open(path, encoding="utf-8") as f:
        for line in f:
            w = line.split()
            if len(w) != 4 or w[0] not in TERMS | AXIOMS:
                continue
            inner = "" if w[2] == "<>" else w[2] + "."
            (axioms if w[0] in AXIOMS else names).append(f"{lib}.{mod}.{inner}{w[3]}")
    return list(dict.fromkeys(names)), axioms


def requires(root, mods):
    """The modules each module names in a Require line (an over-approximation)."""
    deps = {}
    for m, d in mods.items():
        with open(os.path.join(root, d, m + ".v"), encoding="utf-8") as f:
            s = re.sub(r"\(\*.*?\*\)", "", f.read(), flags=re.S)
        words = set()
        for line in re.findall(r"\bRequire\b[^.]*(?:\.[A-Za-z][A-Za-z0-9_]*)*[^.]*\.", s):
            words |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", line))
        deps[m] = {w for w in words if w in mods and w != m}
    return deps


def closures(deps):
    out = {}

    def go(m):
        if m not in out:
            out[m] = {m}
            for d in deps[m]:
                out[m] |= go(d)
        return out[m]
    for m in deps:
        go(m)
    return out


def batches(root, limit_mb=BATCH_MB):
    """[(dir, lib, modules)]: theories/, the models of nginx and HAProxy, HAProxy's bridge, and nginx's in groups."""
    libs = [(d, l) for d, l in LIBS if os.path.isdir(os.path.join(root, d))]
    out = []
    mods = {}
    for d, _ in libs:
        for m in sources(root, d):
            mods[m] = d
    clo = None
    for d, lib in libs:
        if d not in ROOTS:
            continue
        ms = sources(root, d)
        if d != "implementations/nginx/bridge":
            out.append((d, lib, ms))
            continue
        clo = clo or closures(requires(root, mods))
        size = {m: os.path.getsize(os.path.join(root, "_build/default", mods[m], m + ".vo")) / 1e6
                if os.path.isfile(os.path.join(root, "_build/default", mods[m], m + ".vo")) else 0 for m in mods}
        weight = {m: sum(size[x] for x in clo[m]) for m in ms}
        groups = []             # [union of closures, modules]
        for m in sorted(ms, key=lambda m: (-weight[m], m)):
            for g in groups:
                if sum(size[x] for x in g[0] | clo[m]) <= limit_mb:
                    g[0] |= clo[m]; g[1].append(m)
                    break
            else:
                groups.append([set(clo[m]), [m]])
        out += [(d, lib, sorted(g[1])) for g in groups]
    return out


def flags(root):
    return [x for d, l in LIBS if os.path.isdir(os.path.join(root, "_build/default", d))
            for x in ("-R", os.path.join(root, "_build/default", d), l)]


def rocq(root, text):
    with tempfile.TemporaryDirectory() as t:
        f = os.path.join(t, "Axioms.v")
        with open(f, "w", encoding="utf-8") as h:
            h.write(text)
        p = subprocess.run(["rocq", "c", *flags(root), f], capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


def term(lib, mods, names, top="all"):
    L = [f"From {lib} Require {' '.join(mods)}."]
    k = 0
    for i in range(0, len(names), CHUNK):
        L.append(f"Definition {top}_{k} : True :=\n" + "".join(f"  let _ := @{n} in\n" for n in names[i:i + CHUNK]) + "  I.")
        k += 1
    L.append(f"Definition {top}_top : True :=\n" + "".join(f"  let _ := {top}_{j} in\n" for j in range(k)) + "  I.")
    L.append(f"Print Assumptions {top}_top.")
    return "\n".join(L) + "\n"


def check(root, lib, mods, names):
    """None when the batch is closed, else what Rocq said."""
    rc, out, err = rocq(root, term(lib, mods, names))
    if rc == 0 and out.strip() == CLOSED:
        return None
    return (out + err).strip() or f"rocq ended with status {rc} (a negative status: killed, most likely out of memory)"


def each(root, lib, mods, names):
    rc, out, err = rocq(root, f"From {lib} Require {' '.join(mods)}.\n" + "".join(
        f"Check @{n}.\nPrint Assumptions {n}.\n" for n in names))
    print(out + err)


def covers(consts, files):
    """Names printed by the files that no constant of the batches has."""
    known = set()
    for n in consts:
        w = n.split(".")
        known.update(".".join(w[i:]) for i in range(len(w)))
    bad = total = 0
    for f in files:
        with open(f, encoding="utf-8") as h:
            for q in re.findall(r"^Print Assumptions (\S+)\.\s*$", h.read(), re.M):
                total += 1
                if q not in known:
                    print(f"error: {os.path.basename(f)}: {q} is not a theorem or definition of the library", file=sys.stderr)
                    bad += 1
    print(f"covers: {total} names listed, {total - bad} of them checked by scripts/check-axioms.py")
    return bad


def rest_on(root, changed):
    """The modules that a change of these files can affect; None for all of them."""
    mods, hit, twice = {}, set(), set()
    for d, _ in LIBS:
        if os.path.isdir(os.path.join(root, d)):
            for m in sources(root, d):
                if m in mods:
                    twice.add(m)        # in two libraries: requires() reads only one, so it always counts as changed
                mods.setdefault(m, d)
    dirs = {d for d, _ in LIBS}
    for f in changed:
        d, b = os.path.split(f)
        if not os.path.exists(os.path.join(root, f)) or d in dirs and not b.endswith(".v") and not b.endswith(".md") \
                or b in ("flake.nix", "flake.lock", "dune", "dune-project", "check-axioms.py"):
            return None
        if d in dirs and b.endswith(".v"):
            hit.add(b[:-2])
    if not hit:
        return set()
    hit |= twice
    clo = closures(requires(root, mods))
    return {m for m in mods if clo[m] & hit}


def changed_since(root, rev):
    def git(*a):
        p = subprocess.run(["git", "-C", root, *a], capture_output=True, text=True)
        return p.stdout if p.returncode == 0 else None
    a, b = git("diff", "--name-only", "--no-renames", "-z", rev), git("ls-files", "--others", "--exclude-standard", "-z")
    return None if a is None or b is None else {f for f in (a + b).split("\0") if f}


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=REPO)
    ap.add_argument("--covers", nargs="+", metavar="FILE")
    ap.add_argument("--each", action="store_true")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--since", metavar="REV", default="")
    ap.add_argument("--only", metavar="MODULE", help="only the batch holding MODULE")
    a = ap.parse_args(argv)
    todo, consts, axioms = [], [], []
    only = None
    if a.since:
        changed = changed_since(a.root, a.since)
        only = None if changed is None else rest_on(a.root, changed)
        print("check-axioms: everything" if only is None else f"check-axioms: {len(only)} modules changed or rest on a change since {a.since[:12]}")
    for d, lib, ms in batches(a.root):
        names = []
        for m in ms:
            n, ax = constants(a.root, d, lib, m)
            names += n; axioms += ax
        consts += names
        if only is not None:
            ms = [m for m in ms if m in only]
            names = [n for m in ms for n in constants(a.root, d, lib, m)[0]]
        if ms:
            todo.append((lib, ms, names))
    if axioms:
        print("error: axioms declared: " + " ".join(axioms), file=sys.stderr)
        return 1
    if a.covers:
        return 1 if covers(consts, a.covers) else 0
    if a.list:
        for lib, ms, names in todo:
            print(f"# {lib}: {len(ms)} modules, {len(names)} constants: {' '.join(ms)}")
        print("\n".join(consts))
        return 0
    if a.only:
        todo = [t for t in todo if a.only in t[1]]
    bridge = threading.Lock()   # beside theories/, one batch at a time

    def one(t):
        lib, ms, names = t
        if lib == "FvHttp":
            t0 = time.time(); r = check(a.root, lib, ms, names)
        else:
            with bridge:
                t0 = time.time(); r = check(a.root, lib, ms, names)
        what = f"{lib}: {len(names)} constants of {len(ms)} modules" + (f" ({' '.join(ms)})" if len(ms) <= 3 else "")
        print(f"ok: {what} closed under the global context ({time.time() - t0:.0f} s)" if r is None
              else f"error: {what}:\n{r[-6000:]}", flush=True)
        return t if r is not None else None
    with concurrent.futures.ThreadPoolExecutor(2) as ex:
        bad = [t for t in ex.map(one, todo) if t]
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1e6
    print(f"check-axioms: {len(consts)} constants, {len(todo)} batches, largest process {peak:.1f} GB")
    if bad and a.each:
        for t in bad:
            each(a.root, *t)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
