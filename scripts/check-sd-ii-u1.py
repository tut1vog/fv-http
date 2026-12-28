#!/usr/bin/env python3
"""SD-II-U first-round register (docs/sd-ii-u1.md): evidence/sd-ii-u/u1.json.

  python3 scripts/check-sd-ii-u1.py

Checked: the object is the frozen HCC-X v0.1 (the files of its register, unchanged); the units are
exactly the 16 conditional units of the frozen 47-unit table (evidence/sd-ii-s/s3.json), each with a
class; every cited fact is a frozen fact; a unit judged violated from its facts names a predicate and a
derivation, a unit judged short of evidence names a predicate and a safe witness, all defined in UHist1
and named in the report; the general theorems, the defect and the 042 theorem are defined and named;
the registered counts follow from the approved strict units and the frozen baseline; only units the review approved are registered strict; every limit is in the report.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-u1.md"
J = "evidence/sd-ii-u/u1.json"
REG = "evidence/sd-ii-t/hccx-v01.json"
S3 = "evidence/sd-ii-s/s3.json"
EV = "evidence/eval/evidence.json"
CLASSES = {"strict_registered", "facts_entail_viol", "safe_history", "safe_history_observation", "expressive_gap", "conditional"}
APPROVED = {"PH-20", "PH-33"}  # the review of #832 (F238, F239)
MODS = ("UHist1", "UHist1F")


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    if mod not in MODS: return False
    txt = open(os.path.join(root, f"theories/{mod}.v"), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    ld = lambda p: json.load(open(os.path.join(root, p), encoding="utf-8"))
    o, reg, s3 = ld(J), ld(REG), ld(S3)
    facts = {f["id"] for f in ld(EV)["facts"]}
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    def named(t, where):
        if not defined(root, t): err(f"{where}: {t} not defined")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    if o.get("report") != DOC: err(f"report is not {DOC}")
    ob = o.get("object", {})
    if ob.get("candidate") != "HCC-X v0.1" or ob.get("files") != reg["anchor"]["files"]: err("object is not the frozen HCC-X v0.1")
    for p, h in ob.get("files", {}).items():
        q = os.path.join(root, p)
        if not os.path.exists(q) or hashlib.sha256(open(q, "rb").read()).hexdigest() != h: err(f"frozen file changed: {p}")
    cond = {r["id"] for r in s3["table47"] if r["hcc"] == "conditional"}
    T = {r["id"]: r for r in s3["table47"]}
    us = o.get("units", [])
    if {u["id"] for u in us} != cond or len(us) != len(cond): err("units are not the 16 conditional units")
    for u in us:
        c = u.get("class")
        if c not in CLASSES: err(f"{u['id']}: class {c}")
        if not u.get("facts") or any(f not in facts for f in u["facts"]): err(f"{u['id']}: a fact is not a frozen fact")
        if u["id"] not in doc: err(f"{DOC}: {u['id']} not mentioned")
        if c in ("strict_registered", "facts_entail_viol"):
            named(u.get("predicate"), u["id"]); named(u.get("derivation"), u["id"])
            if not u.get("scope"): err(f"{u['id']}: no scope")
        if c == "strict_registered" and u["id"] not in APPROVED: err(f"{u['id']}: strict without the user's approval")
        if c in ("safe_history", "safe_history_observation", "expressive_gap"):
            named(u.get("predicate"), u["id"]); named(u.get("witness"), u["id"])
        if c == "conditional" and not u.get("reason"): err(f"{u['id']}: no reason")
    if any(u.get("id") == "PH-33" and u.get("overlap") != "PH-08" for u in us): err("PH-33: the evidence overlap with PH-08 is not disclosed")
    for t in o.get("general", []) + o.get("hs042", []) + [t for d in o.get("defects", []) for t in d["theorems"]]:
        named(t, "register")
    for d in o.get("defects", []):
        if d["id"] not in doc: err(f"{DOC}: {d['id']} not mentioned")
    b = o.get("baseline", {})
    if b != {"strict": 14, "conditional": 16, "kettle_strict": 9, "kettle_conditional": 8}: err("baseline is not the frozen one")
    up = [u for u in us if u.get("class") == "strict_registered"]
    ku = [u for u in up if T[u["id"]]["kettle"]]
    want = {"strict": 14 + len(up), "conditional": 16 - len(up), "kettle_strict": 9 + len(ku), "kettle_conditional": 8 - len(ku)}
    if o.get("registered") != want: err(f"registered counts are not {want}")
    if "待用户验收" not in doc: err("pending items not marked as pending the user's review")
    for x in o.get("corrections", []) + o.get("interface", []):
        if x not in doc: err(f"{DOC}: {x} not mentioned")
    for l in o.get("limits", []):
        if l not in doc: err(f"{DOC}: limit {l} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("check-sd-ii-u1:", m, file=sys.stderr)
    if e: sys.exit(1)
    print("check-sd-ii-u1: ok")
