#!/usr/bin/env python3
"""SD-II-U third round, L1/L2/L3 (docs/sd-ii-u3.md): evidence/sd-ii-u/u3.json.

  python3 scripts/check-sd-ii-u3.py

Checked: the units are the 24 Kettle units; L1 units are exactly the Kettle units registered strict
on Kettle's own facts in u2.json, the L2 unit is the strict unit on other researchers' facts; every
L3 unit names a verdict theorem, a mechanism fact and a control, each defined and named in the report,
cites frozen or supplementary facts, and gives premises each with a kind (source, protocol, supplied)
and a basis; the answers are recomputed from the units; the frozen HCC-X v0.1 files keep the hashes
of the freeze register; the evidence principle, the references and the limits are in the report.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-u3.md"
J = "evidence/sd-ii-u/u3.json"
U2 = "evidence/sd-ii-u/u2.json"
SUP = "evidence/sd-ii-u/supplement-u2.json"
EV = "evidence/eval/evidence.json"
FREEZE = "evidence/sd-ii-t/hccx-v01.json"
KINDS = {"source", "protocol", "supplied"}


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    p = os.path.join(root, f"theories/{mod}.v")
    if not mod or not os.path.exists(p): return False
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition|Example)\s+{re.escape(n)}\b",
                     open(p, encoding="utf-8").read(), re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    ld = lambda p: json.load(open(os.path.join(root, p), encoding="utf-8"))
    o, u2 = ld(J), ld(U2)
    facts = {f["id"] for f in ld(EV)["facts"]} | {f["id"] for f in ld(SUP)["facts"]}
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    def named(t, where):
        if not defined(root, t): err(f"{where}: {t} not defined")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    us = o.get("units", []); by = {u["id"]: u for u in us}
    kettle = {u["id"] for u in u2["units"]}
    if set(by) != kettle or len(us) != len(kettle): err("units are not the 24 Kettle units")
    s2 = {u["id"]: u for u in u2["units"] if u.get("class") == "strict"}
    l1 = {i for i, u in s2.items() if u.get("kettle_own", True)}
    l2 = set(s2) - l1
    if {i for i, u in by.items() if u.get("level") == "L1"} != l1: err(f"L1 units are not {sorted(l1)}")
    if {i for i, u in by.items() if u.get("level") == "L2"} != l2: err(f"L2 units are not {sorted(l2)}")
    for u in us:
        lv = u.get("level")
        if lv not in {"L1", "L2", "L3", "not_desync"}: err(f"{u['id']}: level {lv}")
        if any(f not in facts for f in u.get("facts", []) + u.get("l2_facts", [])): err(f"{u['id']}: a fact is neither frozen nor supplementary")
        for t in u.get("names", []): named(t, u["id"])
        if lv == "L3":
            for k in ("verdict", "mechanism", "control"):
                if not u.get(k): err(f"{u['id']}: L3 without {k}")
                for t in u.get(k, []): named(t, f"{u['id']} {k}")
            ps = u.get("premises", [])
            if not ps or any(p.get("kind") not in KINDS or not p.get("basis") or not p.get("what") for p in ps):
                err(f"{u['id']}: premises without kind, basis or statement")
            if not u.get("facts"): err(f"{u['id']}: L3 without the source's facts")
        if lv == "not_desync" and not u.get("ruling"): err(f"{u['id']}: no ruling")
        if u["id"] not in doc: err(f"{DOC}: {u['id']} not mentioned")
    cnt = lambda lv: sum(u.get("level") == lv for u in us)
    a = o.get("answers", {})
    if (a.get("l1"), a.get("l2"), a.get("l3"), a.get("not_desync")) != (cnt("L1"), cnt("L2"), cnt("L3"), cnt("not_desync")):
        err("answers do not match the units")
    if o.get("registered") != u2.get("registered", {}).get("after_ph32"): err("registered counts differ from U-II's")
    fr = ld(FREEZE)["anchor"]["files"]
    for p, h in fr.items():
        q = os.path.join(root, p)
        if not os.path.exists(q) or hashlib.sha256(open(q, "rb").read()).hexdigest() != h: err(f"frozen file changed: {p}")
    if o.get("candidate_changed") is not False: err("the candidate is not the frozen HCC-X v0.1")
    if o.get("rules", {}).get("evidence_principle", "") not in doc: err("the evidence principle is not in the report")
    for r in o.get("references", []):
        if r["id"] not in doc: err(f"{DOC}: reference {r['id']} not mentioned")
    for x in o.get("uncovered", []) + o.get("limits", []):
        if x not in doc: err(f"{DOC}: {x} not mentioned")
    if o.get("l3_form") != "instance" or "具体抽象实例" not in doc: err("L3 results are not stated as concrete abstract instances (F253)")
    p02 = by.get("PH-02", {}).get("premises", [])
    if not any(p.get("kind") == "supplied" and "Content-Length" in p.get("what", "") for p in p02): err("PH-02: forwarding the original bytes is not registered as supplied (F250)")
    h = by.get("PH-28", {}).get("host_case", {})
    if not h.get("names"): err("PH-28: Host case not registered apart (F252)")
    for t in h.get("names", []): named(t, "PH-28 host")
    for x in o.get("next_version", []) + [{"id": c} for c in o.get("corrections", [])]:
        if x["id"] not in doc: err(f"{DOC}: {x['id']} not mentioned")
    if o.get("status") != "pending_review" or "待用户验收" not in doc: err("not marked as pending the user's review")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("check-sd-ii-u3:", m, file=sys.stderr)
    if e: sys.exit(1)
    print("check-sd-ii-u3: ok")
