#!/usr/bin/env python3
"""PES157: the PES 1.0 freeze (docs/pes-v1-frozen.txt).

Statements and definitions are printed by Rocq (`Check`, `Print`, with
`Set Printing All`) and hashed (SHA-256); proofs are not frozen.

Internal (frozen here):
  - the main statements: the aliases of the entry
    implementations/nginx/bridge/PESFinal.v (`Definition a := @M.n.`);
  - the core definitions (DEFS);
  - every PES definition named by them, followed transitively.
External boundary (PES157): every other project name that a frozen text
names, followed transitively, is classified:
  - versioned: listed in the freeze manifest of the line that owns it
    (P3, ES, INV, IL, IP, SD, Profile v1/v2; see OWNERS).  Recorded with
    the manifest that versions it; that manifest's own check guards it.
  - pinned: a definition of no frozen line (core theories such as
    CompTrace, ReqFwd, ChainTrace): its text is hashed here and its own
    references are followed, so a change anywhere below a frozen text is
    seen.
  - instance: a PC or nginx-model definition (PC*, Ngx*, Hap*, ChainRun,
    the nginx bridges and model).  Mutable implementation instances owned
    by PC: the text is hashed one level (a direct change is seen), its
    references are not followed, and it is not frozen as PES.
  Library names (Stdlib, CompCert) are versioned by flake.lock.

`--check` fails on any added, removed or changed entry, on a duplicate
entry in the manifest, on a duplicate alias in PESFinal.v, and when a
versioned name is no longer in its owner's manifest.
Usage: scripts/pes-freeze.py [--write | --check | --selftest]   (inside `nix develop`, after building PESFinal.vo)
"""
import collections, hashlib, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
args = sys.argv[1:]
FROZEN = root / "docs" / "pes-v1-frozen.txt"
ENTRY = root / "implementations" / "nginx" / "bridge" / "PESFinal.v"
D = {
    "PESH1": "CompatB",
    "PESState": "SContract SDSafeSt",
    "PESJoint": "WSContract JExec Attr",
    "PESObs": "SysC Guar Causal ohist",
    "PESSys": "JSys GuarV GuarE CausalE AttrE oseq ObsCorr OrdCorr StateCorr",
    "PESCorr": "WSim RAcc P2View",
    "PESChain": "CSys DKA ViewAgree",
    "PESChainInst": "KA_s",
}
# owner manifests of other lines: name -> manifest (P3 frozen if present, else candidate)
p3m = "docs/p3-v3-frozen.txt" if (root / "docs" / "p3-v3-frozen.txt").exists() else "docs/p3-v3-candidate.txt"
OWNERS = [p3m, "docs/es-v1-freeze.txt", "docs/inv-v1-freeze.txt", "docs/il-v1-freeze.txt", "docs/ip-v1-freeze.txt",
          "docs/smuggling-candidates-frozen.txt", "docs/profile-v1-freeze.txt", "docs/profile-v2-freeze.txt"]
# a manifest versions only its own line's names (P3's lists its own external
# dependencies too, hashed one level; those stay external here)
FAMILY = {p3m: r"P3", "docs/es-v1-freeze.txt": r"(ES|INV)", "docs/inv-v1-freeze.txt": r"(ES|INV)",
          "docs/il-v1-freeze.txt": r"IL", "docs/ip-v1-freeze.txt": r"IP", "docs/smuggling-candidates-frozen.txt": r"SD"}
owned, owned_mod = {}, {}
for m in OWNERS:
    t = (root / m).read_text()
    fam = re.compile(FAMILY.get(m, r"") + r"[A-Za-z0-9_]*\.")
    for n in re.findall(r"^## (\S+)", t, re.M):
        if fam.match(n):
            owned.setdefault(n, m)
    for f, n in re.findall(r"^semantic theories/([A-Za-z0-9_]+)\.v:(\S+) ", t, re.M):
        owned.setdefault(f"{f}.{n}", m)
    for f in re.findall(r"^semantic theories/([A-Za-z0-9_]+)\.v [0-9a-f]+$", t, re.M):
        owned_mod.setdefault(f, m)


def entries(t):
    hs = re.findall(r"^## (\S+)  \[([^\]]*)\]\n(?:sha256 (\S+))?", t, re.M)
    dup = [k for k, c in collections.Counter(h[0] for h in hs).items() if c > 1]
    return {h[0]: (h[1], h[2]) for h in hs}, dup


def compare(old, gen):
    errs = []
    a, dup = entries(old)
    errs += [f"duplicate entry in {FROZEN.name}: {k}" for k in dup]
    b, _ = entries(gen)
    for k in sorted(set(a) | set(b)):
        if k not in b:
            errs.append(f"frozen entry removed: {k}")
        elif k not in a:
            errs.append(f"entry added to the frozen closure: {k} [{b[k][0]}]")
        elif a[k] != b[k]:
            errs.append(f"frozen entry changed: {k} ({a[k][0]} -> {b[k][0]})")
    if not errs and old != gen:
        errs.append(f"{FROZEN.name} differs from the regenerated manifest (header or order)")
    return errs


if args == ["--selftest"]:
    # the comparison catches each kind of drift, on the committed manifest itself
    cur = FROZEN.read_text()
    blocks = cur.split("\n## ")
    k0 = re.match(r"(\S+)", blocks[-1]).group(1)
    hashed = next(b for b in blocks[1:] if "\nsha256 " in b)
    kh = re.match(r"(\S+)", hashed).group(1)
    cases = {
        "unchanged": (cur, cur, []),
        "duplicate": (cur + "\n## " + blocks[-1], cur, ["duplicate entry"]),
        "removed": (cur, "\n## ".join(blocks[:-1]), ["frozen entry removed: " + k0]),
        "added": ("\n## ".join(blocks[:-1]), cur, ["entry added to the frozen closure: " + k0]),
        "changed": (cur, cur.replace("## " + hashed, "## " + re.sub(r"sha256 [0-9a-f]", "sha256 x", hashed, count=1), 1),
                    ["frozen entry changed: " + kh]),
    }
    bad = 0
    for name, (old, gen, want) in cases.items():
        got = compare(old, gen)
        ok = (not want and not got) or (want and all(any(w in g for g in got) for w in want))
        print(f"pes-freeze selftest {name}: {'ok' if ok else 'FAIL'} {got[:2]}")
        bad |= not ok
    sys.exit(1 if bad else 0)

entry = ENTRY.read_text()
aliases = re.findall(r"^Definition ([A-Za-z0-9_']+) := @([A-Za-z0-9_]+\.[A-Za-z0-9_']+)\.", entry, re.M)
errors = []
for kind, xs in (("alias", [a for a, _ in aliases]), ("statement", [q for _, q in aliases])):
    for x, c in collections.Counter(xs).items():
        if c > 1:
            errors.append(f"duplicate {kind} in {ENTRY.name}: {x}")
THMS = [q for _, q in aliases]
if len(THMS) < 60:
    sys.exit(f"error: only {len(THMS)} statements in {ENTRY}")
DEFS = {m + "." + n for m, ns in D.items() for n in ns.split()}

dirs = {"theories": "FvHttp", "implementations/nginx/bridge": "FvNgxBridge", "implementations/nginx/model": "NginxFV"}
modof = {}
for d in dirs:
    for p in (root / d).rglob("*.v"):
        modof.setdefault(p.stem, d)
for p in (root / "common" / "compcert").rglob("*.v"):
    modof.setdefault(p.stem, "compcert")
INSTANCE = re.compile(r"^(PC|Ngx|Hap|Caller|Bridge|Spec[A-Z]|RelayClose|ChainRun)")


def classify(q):
    m = q.split(".")[0]
    if m.startswith("PES"):
        return "internal"
    if m not in modof or modof[m] == "compcert":
        return None  # library
    if q in owned:
        return "versioned"
    if m in owned_mod:
        return "versioned-file"
    if modof[m] != "theories" or INSTANCE.match(m):
        return "instance"
    return "pinned"


QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")
RP = ["-R", "_build/default/theories", "FvHttp", "-R", "_build/default/implementations/nginx/model", "NginxFV",
      "-R", "_build/default/common/compcert", "compcert.lib",
      "-R", "_build/default/implementations/nginx/bridge", "FvNgxBridge"]


def run(cmds, may_fail=False):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Freeze.v"
        f.write_text("From FvNgxBridge Require PESFinal.\n"
                     "Set Printing All.\nSet Printing Width 1000000.\nSet Printing Depth 100000000.\n"
                     + "".join(f"{c}\nCheck (I : True).\n" for c in cmds))
        r = subprocess.run(["rocq", "c", *RP, str(f)], cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            if may_fail:
                return None
            sys.stderr.write(r.stdout + r.stderr)
            sys.exit(2)
    chunks = re.split(r"^I : True\n\s*: True\n", r.stdout, flags=re.M)
    if len(chunks) != len(cmds) + 1:
        sys.exit(f"error: {len(chunks) - 1} outputs for {len(cmds)} commands")
    return [" ".join(c.split("\nArguments")[0].split()) for c in chunks[:-1]]


# Each Rocq process loads the whole entry (about 9 GB), so one process prints
# the statements and every name the committed manifest has a text for.  This
# only saves processes: which names are entries, and what is compared, is
# decided below from the statements down; a name the manifest lacks is printed
# then, and one that no longer exists makes this fall back to the statements.
known = [k for k, (label, h) in entries(FROZEN.read_text())[0].items() if h and k not in THMS] if FROZEN.exists() else []
first = run([f"Check @{k}." for k in THMS] + [f"Print {k}." for k in known], may_fail=True) if known else None
if first is None:
    known, first = [], run([f"Check @{k}." for k in THMS])
texts = dict(zip(THMS, first))
printed = dict(zip(known, first[len(THMS):]))
kinds = {k: "statement" for k in THMS}
libs = set()


def refs(t):
    return {q for q in QNAME.findall(t)}


todo = set(DEFS) | set().union(*(refs(t) for t in texts.values()))
while todo:
    want = []
    for q in sorted(todo - set(kinds)):
        c = classify(q)
        if c is None:
            libs.add(q.split(".")[0])
            continue
        kinds[q] = c if q not in DEFS else "core definition"
        if c in ("versioned", "versioned-file"):
            continue
        want.append(q)
    new = [k for k in want if k not in printed]
    if new:
        printed.update(zip(new, run([f"Print {k}." for k in new])))
    got = {k: printed[k] for k in want}
    texts.update(got)
    todo = set()
    for q, t in got.items():
        if kinds[q] != "instance":
            todo |= refs(t) - set(kinds)

counts = collections.Counter(kinds.values())
out = ["# PES 1.0 — Frozen (PES157): main statements, core definitions and their dependency boundary",
       "# Generated by scripts/pes-freeze.py --write; do not edit.  Checked by scripts/pes-audit.sh (CI).",
       "# Summary: docs/pes-final.md.  Proofs are not frozen; statements and definitions are.",
       f"# {counts['statement']} statements, {counts['core definition']} core definitions, "
       f"{counts['internal']} PES definitions in their closure; external: {counts['pinned']} pinned, "
       f"{counts['instance']} PC instances (one level), {counts['versioned'] + counts['versioned-file']} versioned by "
       "their own line's manifest.",
       "# Library modules (versioned by flake.lock): " + " ".join(sorted(libs)), ""]
for k in sorted(kinds):
    c = kinds[k]
    if c == "versioned":
        out += [f"## {k}  [external: versioned by {owned[k]}]", ""]
    elif c == "versioned-file":
        out += [f"## {k}  [external: versioned by {owned_mod[k.split('.')[0]]} (whole file)]", ""]
    else:
        label = {"internal": "closure", "pinned": "external: pinned, followed",
                 "instance": "external: PC instance, one level, not frozen as PES"}.get(c, c)
        out += [f"## {k}  [{label}]", "sha256 " + hashlib.sha256(texts[k].encode()).hexdigest(), texts[k], ""]
gen = "\n".join(out)


if args == ["--check"]:
    old = FROZEN.read_text() if FROZEN.exists() else ""
    errors += compare(old, gen)
    if errors:
        sys.stderr.write("".join(f"error: {e}\n" for e in errors))
        sys.stderr.write("PES 1.0 is frozen: revert the change, or regenerate with scripts/pes-freeze.py --write "
                         "as a deliberate, documented unfreeze (docs/pes-final.md, version rules).\n")
        sys.exit(1)
    print(f"pes-freeze: {len(kinds)} frozen entries unchanged ({dict(sorted(counts.items()))})")
elif args == ["--write"]:
    if errors:
        sys.exit("".join(f"error: {e}\n" for e in errors))
    FROZEN.write_text(gen)
    print(f"wrote {FROZEN}: {dict(sorted(counts.items()))}")
else:
    sys.stdout.write(gen)
