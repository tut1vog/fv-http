#!/usr/bin/env python3
"""SD-II-U second-round register (docs/sd-ii-u2.md): evidence/sd-ii-u/u2.json.

  python3 scripts/check-sd-ii-u2.py

Checked: the units are exactly the 24 Kettle units of the frozen 47-unit table; each has a known class;
the strict units are exactly the strict units of the table plus those registered by U-I; every cited
fact is a frozen fact; every class that needs a theorem names one, each named theorem is defined in its
module and named in the report; the new theorems of UHist2 are defined and named; every unit and every
limit appears in the report.
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-u2.md"
J = "evidence/sd-ii-u/u2.json"
U1 = "evidence/sd-ii-u/u1.json"
S3 = "evidence/sd-ii-s/s3.json"
EV = "evidence/eval/evidence.json"
CLASSES = {"strict", "facts_suffice", "evidence_short", "not_desync", "definition", "observation", "open"}
NEEDS = {"strict", "facts_suffice", "evidence_short", "not_desync"}


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    p = os.path.join(root, f"theories/{mod}.v")
    if not mod or not os.path.exists(p): return False
    txt = open(p, encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition|Example)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    ld = lambda p: json.load(open(os.path.join(root, p), encoding="utf-8"))
    o, u1, s3 = ld(J), ld(U1), ld(S3)
    facts = {f["id"] for f in ld(EV)["facts"]}
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    def named(t, where):
        if not defined(root, t): err(f"{where}: {t} not defined")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    kettle = {r["id"] for r in s3["table47"] if r["kettle"]}
    us = o.get("units", [])
    if {u["id"] for u in us} != kettle or len(us) != len(kettle): err("units are not the 24 Kettle units")
    strict = {r["id"] for r in s3["table47"] if r["kettle"] and r["hcc"] == "strict"} | \
             {u["id"] for u in u1["units"] if u.get("class") == "strict_registered"} & kettle
    if {u["id"] for u in us if u.get("class") == "strict"} != strict: err(f"strict units are not {sorted(strict)}")
    for u in us:
        c = u.get("class")
        if c not in CLASSES: err(f"{u['id']}: class {c}")
        if any(f not in facts for f in u.get("facts", [])): err(f"{u['id']}: a fact is not a frozen fact")
        if c in NEEDS and not u.get("names"): err(f"{u['id']}: no theorem")
        for t in u.get("names", []): named(t, u["id"])
        if u["id"] not in doc: err(f"{DOC}: {u['id']} not mentioned")
    for t in o.get("new", []): named(t, "register")
    if o.get("status") != "pending_review" or "待用户验收" not in doc: err("not marked as pending the user's review")
    for l in o.get("limits", []):
        if l not in doc: err(f"{DOC}: limit {l} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("check-sd-ii-u2:", m, file=sys.stderr)
    if e: sys.exit(1)
    print("check-sd-ii-u2: ok")
