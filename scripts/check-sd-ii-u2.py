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
SUP = "evidence/sd-ii-u/supplement-u2.json"
CLASSES = {"strict", "conditional", "facts_suffice", "evidence_short", "not_desync", "definition", "observation", "open"}
NEEDS = {"strict", "conditional", "facts_suffice", "evidence_short", "not_desync"}
# F244, F245 (PR #839 review): approved strict; PH-03 on Watchfire facts, not counted for Kettle
APPROVED = {"PH-06": True, "PH-32": True, "PH-03": False}
BASIS = {"rocq", "rocq_premise", "manual", "hypothetical", "none"}
NO_MECH = {"PH-11", "PH-12", "PH-27"}
SUP_IDS = {"F-271": "client_sent", "F-272": "server_sent", "F-273": "source_interpretation"}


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
    sup = ld(SUP); sf = {f["id"]: f for f in sup.get("facts", [])}
    if set(sf) & facts: err("supplement reuses a frozen fact id")
    if {k: f.get("kind") for k, f in sf.items()} != SUP_IDS: err("supplement does not keep the client, server and source facts apart")
    for f in sf.values():
        if f.get("source") != sup.get("source", {}).get("id"): err(f"{f['id']}: not the same source")
        for k in ("locator", "quote", "statement", "position"):
            if not f.get(k): err(f"{f['id']}: no {k}")
    if sup.get("kind") != "post_freeze_same_source_supplement": err("supplement is not a post-freeze same-source supplement")
    if sup.get("denominators_unchanged") != {"table47": 47, "kettle24": 24}: err("supplement changes a denominator")
    if not sup.get("source", {}).get("html_sha256") or not sup.get("verification"): err("supplement without fingerprint or verification")
    facts = facts | set(sf)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    def named(t, where):
        if not defined(root, t): err(f"{where}: {t} not defined")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    kettle = {r["id"] for r in s3["table47"] if r["kettle"]}
    us = o.get("units", [])
    if {u["id"] for u in us} != kettle or len(us) != len(kettle): err("units are not the 24 Kettle units")
    before = {r["id"] for r in s3["table47"] if r["hcc"] == "strict"} | {u["id"] for u in u1["units"] if u.get("class") == "strict_registered"}
    strict = (before & kettle) | set(APPROVED)
    if {u["id"] for u in us if u.get("class") == "strict"} != strict: err(f"strict units are not {sorted(strict)}")
    for u in us:
        if u["id"] in APPROVED and u.get("kettle_own") is not APPROVED[u["id"]]: err(f"{u['id']}: kettle_own is not {APPROVED[u['id']]}")
    ph32 = next((u for u in us if u["id"] == "PH-32"), {})
    if not set(SUP_IDS) <= set(ph32.get("facts", [])): err("PH-32: strict without the F244 supplement")
    ph02 = next((u for u in us if u["id"] == "PH-02"), {})
    if ph02.get("class") != "conditional" or not ph02.get("withdrawn"): err("PH-02: not withdrawn to conditional (F245)")
    ks = lambda xs: {x for x in xs if x in kettle}
    reg = o.get("registered", {})
    after = before | set(APPROVED)
    kown = lambda xs: {x for x in ks(xs) if APPROVED.get(x, True)}
    want = {"before": (len(before), len(kown(before))), "after_review": (len(after - {"PH-32"}), len(kown(after - {"PH-32"}))),
            "after_ph32": (len(after), len(kown(after)))}
    for k, (a, b) in want.items():
        if reg.get(k) != {"strict": a, "kettle_strict": b}: err(f"registered {k} is not {a}/47, Kettle {b}/24")
    mech = [u for u in us if u.get("mechanism_basis") != "none"]
    if any(u.get("mechanism_basis") not in BASIS for u in us): err("a unit without a known mechanism basis")
    if {u["id"] for u in us if u.get("mechanism_basis") == "none"} != NO_MECH: err("the units without a mechanism are not PH-11, PH-12, PH-27")
    if any(u.get("mechanism_basis", "").startswith("rocq") and not u.get("names") for u in us): err("a Rocq basis without a theorem")
    m = o.get("mechanism", {})
    if m.get("count") != len(mech) or m.get("status") != "research_judgement" or \
       any(m.get(b) != sum(u.get("mechanism_basis") == b for u in us) for b in BASIS - {"none"}): err("mechanism counts do not match the units, or are not marked as a research judgement")
    for u in us:
        c = u.get("class")
        if c not in CLASSES: err(f"{u['id']}: class {c}")
        if any(f not in facts for f in u.get("facts", [])): err(f"{u['id']}: a fact is not a frozen fact")
        if c in NEEDS and not u.get("names"): err(f"{u['id']}: no theorem")
        for t in u.get("names", []): named(t, u["id"])
        if u["id"] not in doc: err(f"{DOC}: {u['id']} not mentioned")
    for t in o.get("new", []): named(t, "register")
    for x in o.get("interface", []) + o.get("next_version", []):
        if x["id"] not in doc: err(f"{DOC}: {x['id']} not mentioned")
    for c in o.get("corrections", []):
        if c not in doc: err(f"{DOC}: {c} not mentioned")
    if o.get("status") != "pending_review" or "待用户验收" not in doc: err("not marked as pending the user's review")
    for l in o.get("limits", []):
        if l not in doc: err(f"{DOC}: limit {l} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("check-sd-ii-u2:", m, file=sys.stderr)
    if e: sys.exit(1)
    print("check-sd-ii-u2: ok")
