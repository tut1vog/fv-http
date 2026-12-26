#!/usr/bin/env python3
"""SD-II-Q-I register (docs/sd-ii-q-i.md): evidence/sd-ii-q/q1.json.

  python3 scripts/check-sd-ii-q-i.py

Checked: the units are exactly the nine of SD-II-Q-I, each a definition-level unit of
evidence/sd-ii-p/summary47.json; every cited fact and claim exists, the core facts come from a source
of the unit, and every fact and claim of a unit is named in the report; the theorem for OViol matches
the event predicate; the non-emptiness theorem and the QHist theorems are defined in theories/QHist.v;
a conditional unit lists what is missing and a unit whose grade is pending review is not strict; the
basis sources of a strict unit are the sources of its core facts, and the Kettle counts are taken both
by unit (Kettle subset) and by source (Kettle's own facts); the totals match the units and the frozen strict count; the anchor is that of
SD-II-P; every limit appears in the report; the five questions are answered.
"""
import importlib.util, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-q-i.md"
J = "evidence/sd-ii-q/q1.json"
SUM = "evidence/sd-ii-p/summary47.json"
EV = "evidence/eval/evidence.json"
CL = "evidence/eval/claims.json"
HIST = "evidence/sd-ii-k/history.json"
QV = "theories/QHist.v"
NINE = {"PH-03", "PH-04", "PH-05", "PH-07", "PH-18", "PH-19", "PH-20", "PH-21", "PH-06"}
VERDICTS = {"strict", "conditional", "definition", "unconfirmable"}
OVIOL = {"StartInside": "RCB.ph01_03", "Straddles": "RCB.boundary_03"}
INHAB = {"StartInside": "QHist.start_inside_inhabited", "Straddles": "QHist.straddles_inhabited"}
QUESTIONS = ["improved", "new_meaning", "historical", "blocking", "next"]
STATUS = {"OPEN", "PARTIAL", "DONE"}


def items(x, key): return x[key] if isinstance(x, dict) else x


def check(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, J); s = A.load(root, SUM); h = A.load(root, HIST)
    ev = {f["id"]: f for f in items(A.load(root, EV), "facts")}
    cl = {c["id"]: c for c in items(A.load(root, CL), "claims")}
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    qv = open(os.path.join(root, QV), encoding="utf-8").read()
    defined = set(re.findall(r"^(?:Theorem|Lemma)\s+(\w+)", qv, re.M))
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if o.get("anchor") != s.get("anchor") or o.get("anchor") not in doc: err("anchor differs from SD-II-P or is not in the report")
    for t in o.get("theorems", []):
        if not t.startswith("QHist.") or t.split(".", 1)[1] not in defined: err(f"{t}: not defined in {QV}")
    su = {u["id"]: u for u in s.get("units", [])}
    hu = {u["id"]: u for u in h.get("units", [])}
    units = {u["id"]: u for u in o.get("units", [])}
    if len(o.get("units", [])) != len(units): err("duplicate units")
    for i in sorted(NINE - set(units)): err(f"{i}: unit missing")
    for i in sorted(set(units) - NINE): err(f"{i}: not a unit of SD-II-Q-I")
    for i, u in units.items():
        if su.get(i, {}).get("v03") != "definition": err(f"{i}: not a definition-level unit of SD-II-P")
        if u.get("verdict") not in VERDICTS: err(f"{i}: verdict {u.get('verdict')}")
        p = u.get("predicate")
        if OVIOL.get(p) != u.get("oviol"): err(f"{i}: OViol theorem does not match {p}")
        if INHAB.get(p) != u.get("inhabited") or u.get("inhabited", ".").split(".", 1)[1] not in defined: err(f"{i}: non-emptiness theorem")
        if u.get("control") != "RCB.req_aligned": err(f"{i}: normal control")
        if not u.get("core"): err(f"{i}: no core fact")
        srcs = set(hu.get(i, {}).get("sources", []))
        for f in u.get("core", []):
            if f in ev and ev[f]["source"] not in srcs: err(f"{i}: core fact {f} not from a source of the unit")
        basis = sorted({ev[f]["source"] for f in u.get("core", []) if f in ev}) if u.get("verdict") == "strict" else []
        if u.get("basis_sources") != basis: err(f"{i}: basis sources are not the sources of its core facts")
        if u.get("review") in ("pending", "ruled_conditional") and u.get("verdict") == "strict": err(f"{i}: strict while its grade is pending review or ruled conditional")
        for f in u.get("core", []) + u.get("mechanism", []) + u.get("supporting", []) + u.get("rejected", []):
            if f not in ev: err(f"{i}: fact {f} not in the register")
            if f not in doc: err(f"{DOC}: {f} not mentioned")
        for c in u.get("claims", []):
            if c not in cl: err(f"{i}: claim {c} not in the register")
            if c not in doc: err(f"{DOC}: {c} not mentioned")
        if u.get("verdict") == "conditional" and not u.get("missing"): err(f"{i}: conditional without missing facts")
        if i not in doc: err(f"{DOC}: {i} not mentioned")
    ks = set(o.get("kettle_sources", []))
    prior = {u["id"]: u for u in o.get("prior_strict", [])}
    if set(prior) != {i for i, u in su.items() if u.get("v03") == "strict"}: err("prior strict units differ from SD-II-P")
    strict0 = len(prior)
    k0 = sum(1 for i in prior if su.get(i, {}).get("kettle"))
    ko0 = sum(1 for u in prior.values() if ks & set(u.get("basis_sources", [])))
    new = [i for i, u in units.items() if u.get("verdict") == "strict"]
    nk = sum(1 for i in new if su.get(i, {}).get("kettle"))
    nko = sum(1 for i in new if ks & set(units[i].get("basis_sources", [])))
    t = o.get("totals", {})
    if t.get("before") != {"strict": strict0, "kettle": k0, "kettle_own": ko0}: err("totals before do not match SD-II-P")
    a = t.get("after", {})
    if [a.get("strict"), a.get("kettle"), a.get("kettle_own"), a.get("conditional")] != [strict0 + len(new), k0 + nk, ko0 + nko, sum(1 for u in units.values() if u.get("verdict") == "conditional")]:
        err("totals after do not match the units")
    for r in o.get("review_743", []):
        if r.get("status") != "DONE" or r["id"] not in doc: err(f"{r['id']}: review item not done or not in the report")
    for ob in o.get("limits", []):
        if ob.get("status") not in STATUS: err(f"{ob['id']}: status {ob.get('status')}")
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    for q in QUESTIONS:
        if not o.get("questions", {}).get(q): err(f"question {q} not answered")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-Q-I register consistent")
