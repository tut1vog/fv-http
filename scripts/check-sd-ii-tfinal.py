#!/usr/bin/env python3
"""HCC-X v0.1 freeze register (docs/sd-ii-t-final.md, F237): evidence/sd-ii-t/hccx-v01.json.

  python3 scripts/check-sd-ii-tfinal.py

Checked: the anchor names the defining commit (the last reviewed commit of #823) and the freeze PR
(#827), both in the report, and, once recorded, the merge commit too; the five candidate files still
have the SHA-256 recorded at the defining commit; every entry definition and anchor theorem is defined
in its file and named in the report; the history baseline is the frozen one (47, 14, 20, 12, 8, 3, 0);
every limit appears in the report.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-t-final.md"
J = "evidence/sd-ii-t/hccx-v01.json"
DEFINED = "2494446529067c4531731587461e05545a0016df"
FROZEN = ("XOne", "XOneView", "XOneDec", "XOneH1B", "XTwo")
BASELINE = {"in_scope": 47, "strict": 14, "working_set": 20, "working_strict": 12, "working_conditional": 8,
            "new_conditional_cross_protocol": 3, "new_strict": 0}
FILES = {m: f"theories/{m}.v" for m in FROZEN + ("XFinal",)}


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    p = FILES.get(mod)
    if not p: return False
    txt = open(os.path.join(root, p), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = json.load(open(os.path.join(root, J), encoding="utf-8"))
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if o.get("candidate") != "HCC-X v0.1": err("candidate is not HCC-X v0.1")
    an = o.get("anchor", {})
    if an.get("defined") != DEFINED or an.get("defined_pr") != 823 or an.get("freeze_pr") != 827:
        err("anchor is not the HCC-X v0.1 freeze")
    if DEFINED not in doc: err(f"{DOC}: {DEFINED} not mentioned")
    m = an.get("merge")
    if m is not None and (not re.fullmatch(r"[0-9a-f]{40}", m) or m not in doc): err("merge commit malformed or not in the report")
    fs = an.get("files", {})
    if set(fs) != {f"theories/{x}.v" for x in FROZEN}: err("anchor files are not the frozen candidate files")
    for p, h in fs.items():
        q = os.path.join(root, p)
        if not os.path.exists(q) or hashlib.sha256(open(q, "rb").read()).hexdigest() != h: err(f"frozen file changed: {p}")
    names = [n for k in ("two_hop", "one_hop") for n in o.get("entry", {}).get(k, [])] + o.get("anchors", [])
    if not names: err("no entry")
    for n in names:
        if not defined(root, n): err(f"{n} not defined")
        if n not in doc: err(f"{DOC}: {n} not mentioned")
    if o.get("baseline") != BASELINE: err("baseline is not the frozen history baseline")
    for l in o.get("limits", []):
        if l not in doc: err(f"{DOC}: limit {l} not mentioned")
    if not o.get("limits"): err("no limits")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("check-sd-ii-tfinal:", m, file=sys.stderr)
    if e: sys.exit(1)
    print("check-sd-ii-tfinal: ok")
