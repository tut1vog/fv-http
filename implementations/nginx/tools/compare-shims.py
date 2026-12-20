#!/usr/bin/env python3
"""CL02: compare the struct layouts of caller and callee shims on each linked
call edge (contract-links.tsv).

For every struct both C files define, prints `same`, `prefix` (the callee's
fields are the caller's first fields, same names and types, so the callee's
fields sit at the same offsets) or `different` (some field the callee uses
sits elsewhere in the caller's struct: the two units do not describe the same
memory: the existing definitions differ, and no layout-compatibility proof
links the two contracts).  This is a regex comparison of C declarations, a CI
consistency check; it does not compute CompCert's sizeof, alignof,
field_offset or composite_env.  With --check, fails when a row of
contract-links.tsv at level L1, L2 or L3 (link levels: L1 the callee's body
meets the caller's contract, L2 in the caller's composite environment or in
the shim's whole one, ShimEnv, which contains the caller's, L3
program-level linking) has a struct that is `different` or a theorem that is
not an audited statement of the caller's or the callee's unit, when an L2/L3
theorem is not a semax_body in the caller's environment (column caller_env),
or when a row at level A does not match its reason (column a_reason: `layout`,
some shared struct differs; `contract`, every shared struct agrees and the
contracts are not linked yet), or when the column prog_link (CL2-02: a lemma
that CompCert's linker accepts the caller's and the callee's Clight programs,
`exists p, link ... = Some p`) is missing at level L1 or above, or names no
audited statement of that form; or when an edge at level L2 or L3 has no row
in sat-matrix.tsv (CL2-03), or the row's global_witness names no audited
statement of the form `semax ... (globvars2pred ...) Sskip ...` (the linked
program's initial global variables give the precondition's global part);
`-` is allowed only with globals_covered saying the precondition holds no
global; or (CL2-09) when an edge at level L2 or L3 does not name, in columns
shared_callee and shared_caller, two audited semax_body statements in the
shim's whole environment ShimEnv.CompSpecs, the callee's body meeting the
caller's contract and the caller's own body, so that every linked edge holds
in one composite environment; or (CL2-10) when contract-matrix.tsv is not what
tools/contract-matrix.py computes.  A shim's `#include "x.h"` is read from clight/_shared.
usage: tools/compare-shims.py [--check]"""
import csv, json, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
MACROS = {"NGX_HTTP_LC_HEADER_LEN": "32"}


def read_c(path):
    """The file's text with each `#include "x.h"` replaced by x.h, looked up
    next to the file and in clight/_shared (the shared shims, UL02)."""
    s = open(path).read()
    def sub(m):
        for d in (os.path.dirname(path), os.path.join(ROOT, "clight", "_shared")):
            p = os.path.join(d, m.group(1))
            if os.path.exists(p):
                return read_c(p)
        return m.group(0)
    return re.sub(r'^\s*#\s*include\s+"([^"]+)"', sub, s, flags=re.M)


def structs(path):
    s = read_c(path)
    s = re.sub(r"/\*.*?\*/", "", s, flags=re.S)
    s = re.sub(r"//[^\n]*", "", s)
    for k, v in MACROS.items():
        s = s.replace(k, v)
    out = {}
    for m in re.finditer(r"struct\s+(\w+)\s*\{(.*?)\}\s*\w*\s*;", s, flags=re.S):
        fields = []
        for decl in m.group(2).split(";"):
            decl = " ".join(decl.split())
            fm = re.match(r"(.*?)(\**)\s*(\w+)\s*(\[[^\]]*\])?$", decl)
            if fm:
                fields.append((fm.group(3), (fm.group(1) + fm.group(2) + (fm.group(4) or "")).strip()))
        out[m.group(1)] = fields
    return out


def unit_structs(unit, files):
    d = {}
    for f in files.split(","):
        d.update(structs(os.path.join(ROOT, "clight", unit, f)))
    return d


bad = 0
for row in csv.DictReader(open(os.path.join(ROOT, "contract-links.tsv")), delimiter="\t"):
    if row["caller"].startswith("#"):
        continue
    cs = unit_structs(row["caller"], row["caller_c"])
    es = unit_structs(row["callee"], row["callee_c"])
    diff = []
    print(f"{row['edge']}: {row['caller']} -> {row['callee']} [{row['level']}]")
    for n, fl in sorted(es.items()):
        if n not in cs:
            continue
        c = cs[n]
        kind = "same" if c == fl else "prefix" if c[: len(fl)] == fl else "different"
        if kind == "different":
            diff.append(n)
            moved = [f for i, f in enumerate(fl) if f not in c or c.index(f) != i]
            print(f"  {n}: different ({len(fl)} callee / {len(c)} caller fields; first moved: {moved[0][0]})")
        else:
            print(f"  {n}: {kind} ({len(fl)}/{len(c)})")
    if "--check" in sys.argv:
        lv = row["level"]
        if lv not in ("A", "L1", "L2", "L3"):
            bad += 1; print(f"  error: level {lv} is not A, L1, L2 or L3")
        if lv != "A":
            st = {}
            for u in (row["caller"], row["callee"]):
                j = json.load(open(os.path.join(ROOT, "proofs", u, "result.json")))
                st.update({x["name"]: x.get("text", "") for x in j.get("statements", [])})
            if row["theorem"] not in st:
                bad += 1; print(f"  error: {row['theorem']} is not an audited statement of the caller or the callee")
            elif lv in ("L2", "L3") and not ("semax_body" in st[row["theorem"]] and row["caller_env"] in st[row["theorem"]]):
                bad += 1; print(f"  error: {lv} needs a semax_body in the caller's environment {row['caller_env']}")
            if diff:
                bad += 1; print(f"  error: level {lv} but {diff} differ")
        pl = row.get("prog_link", "-")
        if pl != "-" or lv != "A":
            st2 = {}
            for u in (row["caller"], row["callee"]):
                j = json.load(open(os.path.join(ROOT, "proofs", u, "result.json")))
                st2.update({x["name"]: x.get("text", "") for x in j.get("statements", [])})
            t = st2.get(pl, "")
            if not re.search(r"exists p, link .* = Some p", t):
                bad += 1; print(f"  error: prog_link {pl} is not an audited `exists p, link ... = Some p` statement")
        if lv == "A":
            why = row.get("a_reason", "-")
            if why == "layout" and not diff:
                bad += 1; print("  error: level A for the layout, but every shared struct agrees")
            elif why == "contract" and diff:
                bad += 1; print(f"  error: level A for the contract, but {diff} differ")
            elif why not in ("layout", "contract"):
                bad += 1; print(f"  error: level A needs a_reason layout or contract, not {why}")
        elif row.get("a_reason", "-") != "-":
            bad += 1; print("  error: a_reason is only for level A")
        if lv in ("L2", "L3"):
            st3 = {}
            for u in (row["caller"], row["callee"]):
                j = json.load(open(os.path.join(ROOT, "proofs", u, "result.json")))
                st3.update({x["name"]: x.get("text", "") for x in j.get("statements", [])})
            for col in ("shared_callee", "shared_caller"):
                t = st3.get(row.get(col, "-"), "")
                if not ("semax_body" in t and "ShimEnv.CompSpecs" in t):
                    bad += 1; print(f"  error: {col} {row.get(col, '-')} is not an audited semax_body in ShimEnv.CompSpecs")
        elif row.get("shared_callee", "-") != "-" or row.get("shared_caller", "-") != "-":
            bad += 1; print("  error: shared_callee/shared_caller are only for L2 and L3")
if "--check" in sys.argv:
    sat = {r["edge"]: r for r in csv.DictReader(open(os.path.join(ROOT, "sat-matrix.tsv")), delimiter="\t")}
    for row in csv.DictReader(open(os.path.join(ROOT, "contract-links.tsv")), delimiter="\t"):
        if row["level"] not in ("L2", "L3"):
            r = sat.get(row["edge"])
            if r is not None and not (r["global_witness"] == "-" and r["globals_covered"].startswith("assumption")):
                bad += 1; print(f"{row['edge']}: error: a level-A edge's sat-matrix row must have no witness and say assumption")
            continue
        r = sat.get(row["edge"])
        if r is None:
            bad += 1; print(f"{row['edge']}: error: no row in sat-matrix.tsv"); continue
        if r["global_witness"] == "-":
            if not r["globals_covered"].startswith("none"):
                bad += 1; print(f"{row['edge']}: error: no global witness, but globals_covered does not say none")
            continue
        j = json.load(open(os.path.join(ROOT, "proofs", r["unit"], "result.json")))
        t = {x["name"]: x.get("text", "") for x in j.get("statements", [])}.get(r["global_witness"], "")
        if not ("globvars2pred" in t and "Sskip" in t):
            bad += 1; print(f"{row['edge']}: error: {r['global_witness']} is not an audited global witness of {r['unit']}")
        else:
            print(f"{row['edge']}: global witness {r['global_witness']}")
if "--check" in sys.argv:
    import subprocess
    r = subprocess.run([sys.executable, os.path.join(ROOT, "tools", "contract-matrix.py"), "--check"],
                       capture_output=True, text=True)
    print(r.stdout, end=""); print(r.stderr, end="")
    if r.returncode:
        bad += 1; print("error: contract-matrix.tsv (CL2-10) is out of date")
sys.exit(1 if bad else 0)
