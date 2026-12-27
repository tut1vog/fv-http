#!/usr/bin/env python3
"""SD-II-R third-round register (docs/sd-ii-r-v3.md): evidence/sd-ii-r/r3.json.

  python3 scripts/check-sd-ii-r3.py

Checked: the anchor is the frozen one and in the report; every theorem and witness is defined in its
theory file and named in the report; the F158 cases are the five of the review (plus the claimed
complete variant) with the expected verdicts, and the F161 cases are the five normal behaviours of
the review, all Safe; the units are the protocol-level working set of evidence/sd-ii-r/r1.json; the
strict units are exactly the Q-stage strict units, all kept, none added; the six questions are
answered, questions 4 and 5 by defined witnesses; HCC is not frozen and no fifth clause is added;
every limit appears in the report.
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-r-v3.md"
J = "evidence/sd-ii-r/r3.json"
R1 = "evidence/sd-ii-r/r1.json"
QREG = ("evidence/sd-ii-q/q1.json", "evidence/sd-ii-q/q2.json")
ANCHOR = "1915812dfedd118acce46729529300ff8c9f02be"
FILES = {"RHop3": "theories/RHop3.v", "RHop3Ex": "theories/RHop3Ex.v", "RHccIEx": "theories/RHccIEx.v"}
F158 = {"local": "Safe", "forward_relay": "Safe", "mismatch": "Viol", "unknown": "Gap", "unknown_claimed": "Ill", "partial_conflict": "Viol",
        "unforwarded": "Gap", "unforwarded_claimed": "Ill"}
QPRED = {"start_inside": "StartInside", "StartInside": "StartInside", "Straddles": "Straddles"}
SHAPES = {"StartInside", "Straddles", "TwoInOne", "semantic"}
F161 = {"retry", "shared_fetch", "revalidation", "local_error", "early_after_forward"}
VS = {"same", "new", "less_state", "potential"}
STATUS = {"OPEN", "PARTIAL", "DONE"}


def load(root, p):
    with open(os.path.join(root, p), encoding="utf-8") as h: return json.load(h)


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    p = FILES.get(mod)
    if not p: return False
    txt = open(os.path.join(root, p), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition|Record)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = load(root, J); doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    def named(t, where):
        if not defined(root, t): err(f"{where}: {t} not defined")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if o.get("anchor") != ANCHOR or ANCHOR not in doc: err("anchor is not the frozen one or not in the report")
    for t in o.get("theorems", []): named(t, "theorems")
    f8 = {c["case"]: c for c in o.get("f158", [])}
    if set(f8) != set(F158): err("F158 cases are not those of the review")
    for k, c in f8.items():
        if c.get("verdict") != F158.get(k): err(f"F158 {k}: verdict {c.get('verdict')}")
        named(c.get("witness"), f"F158 {k}")
    f1 = {c["case"]: c for c in o.get("f161", [])}
    if not F161 <= set(f1): err("F161 cases are not those of the review")
    for k in F161 & set(f1):
        if f1[k].get("verdict") != "Safe": err(f"F161 {k}: a normal behaviour judged {f1[k].get('verdict')}")
    for c in f1.values(): named(c.get("witness"), f"F161 {c['case']}")
    for t in o.get("f162", []): named(t, "F162")
    hp = set(load(root, R1).get("h_proto", []))
    us = {u["id"]: u for u in o.get("units", [])}
    if set(us) != hp: err("units are not the protocol-level working set")
    qs = set(); qp = {}
    for f in QREG:
        for u in load(root, f).get("units", []):
            if u.get("predicate") in QPRED: qp[u["id"]] = QPRED[u["predicate"]]
        qs |= {u["id"] for u in load(root, f).get("units", []) if u.get("verdict") == "strict"}
        qs |= {u["id"] for u in load(root, f).get("prior_strict", []) or []}
    for i, u in us.items():
        if u.get("vs_dcore") not in VS: err(f"{i}: comparison {u.get('vs_dcore')}")
        if u.get("strict") != (i in qs): err(f"{i}: strict {u.get('strict')} differs from the Q stage")
        if u.get("witness"): named(u["witness"], i)
        elif u.get("vs_dcore") != "potential": err(f"{i}: no witness")
        if i in qp and u.get("predicate") != qp[i]: err(f"{i}: predicate {u.get('predicate')} differs from the Q stage ({qp[i]})")
        if u.get("predicate") not in SHAPES | {None}: err(f"{i}: predicate {u.get('predicate')}")
        if i not in doc: err(f"{DOC}: {i} not mentioned")
    c = o.get("counts", {})
    shp = sum(1 for u in us.values() if u.get("predicate")); con = sum(1 for u in us.values() if u.get("concrete"))
    eit = sum(1 for u in us.values() if u.get("predicate") or u.get("concrete"))
    if c != {"shape": shp, "concrete": con, "strict": len(qs), "either": eit}: err(f"counts {c} differ from the units")
    if o.get("strict_level") != "event_predicate": err("strict level is not limited to the event predicates")
    if sorted(o.get("dcore_strict", [])) != sorted(qs): err("DCore strict units are not the Q-stage strict units")
    if sorted(o.get("dcore_strict_kept", [])) != sorted(qs): err("a DCore strict unit is not kept")
    if o.get("strict_new") != 0: err("strict correspondences added")
    q = o.get("questions", {})
    if set(q) != {f"q{i}" for i in range(1, 7)} or not all(q.values()): err("the six questions are not all answered")
    for k in ("q4", "q5"):
        if q.get(k): named(q[k], k)
    if o.get("hcc_frozen") is not False: err("HCC marked frozen")
    if o.get("fifth_clause") is not False: err("a fifth clause is added")
    for ob in o.get("limits", []):
        if ob.get("status") not in STATUS: err(f"{ob['id']}: status {ob.get('status')}")
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-R-III register consistent")
