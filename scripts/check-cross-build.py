#!/usr/bin/env python3
"""IV-F03: the boundary between the dune build and the one-kernel build.

docs/pc-cross-build.tsv lists the results that need a theorem of each build:
the one-kernel build (implementations/nginx/e2e, Rocq 9.1.1, VST) proves an
interface for the real program, and a theorem of the dune build assumes that
interface.  Nobody checks the application in one kernel.  This script checks
what can be checked without it, for every row:

- the interface is defined once, in interface_file, and that file and every
  fv-http file it needs, transitively, are in e2e/closure.txt or model/:
  both builds compile the same file of this checkout;
- the only change the one-kernel build makes to a staged file is the
  spelling of `Abbreviation` (tools/build-e2e.sh, to91);
- the supplier is a theorem of e2e/ whose statement is supplier_text, the
  consumer's file has consumer_text as a hypothesis, both without comments
  and with module abbreviations as written;
- the module abbreviation in supplier_text names the interface's module;
- the consumer is not in the one-kernel build: once it is, the row has to
  go, because the application can then be a theorem.

What stays unchecked: that the two Rocq versions give the same text the
same meaning, and the application itself (evidence row N8k4, by review).
usage: scripts/check-cross-build.py"""
import importlib.util, os, re, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
NGX = os.path.join(ROOT, "implementations/nginx")
TSV = os.path.join(ROOT, "docs/pc-cross-build.tsv")
COLS = ["id", "interface", "interface_file", "supplier", "supplier_text", "consumer", "consumer_text", "missing"]
TO91 = r"""to91() { sed -E 's/^([[:space:]]*)((Local|Global)[[:space:]]+)?Abbreviation[[:space:]]/\1\2Notation /' "$1" > "$2"; }"""
STAGE = ['theories/*) to91 "$REPO/$f" "$B/fv/${f#theories/}" ;;',
         'implementations/nginx/bridge/*) to91 "$REPO/$f" "$B/br/$(basename "$f")" ;;',
         'for f in "$ROOT"/model/*.v; do to91 "$f" "$B/md/$(basename "$f")"; done']


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def rows():
    ls = [l.rstrip("\n").split("\t") for l in open(TSV) if l.strip() and not l.startswith("#")]
    if ls[0] != COLS or any(len(r) != len(COLS) for r in ls):
        sys.exit(f"{TSV}: every row must have the columns {COLS}")
    return [dict(zip(COLS, r)) for r in ls[1:]]


def main():
    ce = load("check_e2e", os.path.join(NGX, "tools/check-e2e.py"))
    text = lambda p: " ".join(ce.strip_comments(open(p).read()).split())
    mods = ce.modules()
    closure = {l.strip() for l in open(os.path.join(NGX, "e2e/closure.txt")) if l.strip() and not l.startswith("#")}
    err, rs = [], rows()
    build = open(os.path.join(NGX, "tools/build-e2e.sh")).read()
    err += [f"tools/build-e2e.sh no longer stages sources as this script expects: {s}" for s in [TO91] + STAGE if s not in build]
    seen = set()
    for r in rs:
        at, f = r["id"] + ": ", r["interface_file"]
        defs = [p for p in set(mods.values()) if re.search(r"\b(?:Definition|Record|Inductive) %s\b" % re.escape(r["interface"]), text(os.path.join(ROOT, p)))]
        if defs != [f]:
            err.append(at + f"{r['interface']} is defined in {sorted(defs)}, not only in {f}")
            continue
        need, todo = set(), [f]
        while todo:
            p = todo.pop()
            if p not in need:
                need.add(p)
                todo += [q for q in ce.deps(p, mods)]
        seen |= need
        err += [at + f"{p} is needed by the interface and not staged for the one-kernel build" for p in sorted(need - closure)]
        smod, sthm = r["supplier"].split(".")
        s = text(os.path.join(NGX, "e2e", smod + ".v"))
        if not re.search(r"\b(?:Theorem|Definition|Lemma) %s [^:]*: %s\." % (re.escape(sthm), re.escape(r["supplier_text"])), s):
            err.append(at + f"{r['supplier']} does not state {r['supplier_text']}")
        imod = os.path.basename(f)[:-2]
        m = re.search(r"\b(\w+)\.%s\b" % re.escape(r["interface"]), r["supplier_text"])
        ab = m[1] if m else "(no module)"
        if ab != imod and f"Module {ab} := FvNgxBridge.{imod}." not in s:
            err.append(at + f"in {smod}.v, {ab} is not {imod}")
        cmod, cthm = r["consumer"].split(".")
        cf = f"implementations/nginx/bridge/{cmod}.v"
        c = text(os.path.join(ROOT, cf))
        if not re.search(r"\bHypothesis \w+ : %s\." % re.escape(r["consumer_text"]), c) or not re.search(r"\bTheorem %s\b" % re.escape(cthm), c):
            err.append(at + f"{cf} has no theorem {cthm} under the hypothesis {r['consumer_text']}")
        if cf in closure:
            err.append(at + f"{cf} is in the one-kernel build now: prove the application there and delete the row")
    for e in err:
        print("cross-build: " + e, file=sys.stderr)
    if err:
        return 1
    print(f"cross-build: {len(rs)} boundaries, the {len(seen)} source files of their interfaces are the same in both builds")
    return 0


if __name__ == "__main__":
    sys.exit(main())
