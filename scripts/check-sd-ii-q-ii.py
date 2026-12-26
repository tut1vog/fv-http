#!/usr/bin/env python3
"""SD-II-Q-II register (docs/sd-ii-q-ii.md): evidence/sd-ii-q/q2.json.

  python3 scripts/check-sd-ii-q-ii.py

Checked: the units are exactly the eight of SD-II-Q-II, each a definition-level unit of
evidence/sd-ii-p/summary47.json; every cited fact and claim exists, the core facts come from a source
of the unit, and every fact and claim of a unit is named in the report; the theorem for OViol, the
non-emptiness member and the normal control match the event predicate, and the members are defined in
their files; a conditional unit lists what is missing; the basis sources of a strict unit are the
sources of its core facts; the totals start from SD-II-Q-I's and match the units, by unit and by
source, and for the units new over SD 1.0; the anchor is that of SD-II-Q-I; every limit appears in the
report; the five questions are answered.
"""
import importlib.util, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-q-ii.md"
J = "evidence/sd-ii-q/q2.json"
Q1 = "evidence/sd-ii-q/q1.json"
SUM = "evidence/sd-ii-p/summary47.json"
EV = "evidence/eval/evidence.json"
CL = "evidence/eval/claims.json"
HIST = "evidence/sd-ii-k/history.json"
FILES = {"QHist": "theories/QHist.v", "QHist2": "theories/QHist2.v", "RCReg": "theories/RCReg.v", "RCB": "theories/RCB.v"}
EIGHT = {"PH-10", "PH-24", "PH-29", "PH-30", "PH-39", "PH-08", "PH-32", "PH-33"}
VERDICTS = {"strict", "conditional", "definition", "unconfirmable"}
PRED = {
    "content": ("RCB.content_differs_03", "QHist2.content_inhabited", "RCReg.reg_t_safe"),
    "method": ("RCB.method_differs_03", "QHist2.method_inhabited", "RCReg.reg_t_safe"),
    "field": ("RCB.wire_field_differs_03", "RCReg.reg_f_viol", "RCReg.reg_t_safe"),
    "cross_group": ("RCB.cross_group_03", "QHist2.cross_group_inhabited", "RCB.steady_no_resp_viol"),
    "start_inside": ("RCB.ph01_03", "QHist.start_inside_inhabited", "RCB.req_aligned"),
}
QUESTIONS = ["improved", "new_meaning", "historical", "blocking", "next"]
STATUS = {"OPEN", "PARTIAL", "DONE"}


def items(x, key): return x[key] if isinstance(x, dict) else x


def defined(root, name):
    mod, _, n = name.partition(".")
    p = FILES.get(mod)
    if not p: return False
    txt = open(os.path.join(root, p), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Definition|Example)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, J); q1 = A.load(root, Q1); s = A.load(root, SUM); h = A.load(root, HIST)
    ev = {f["id"]: f for f in items(A.load(root, EV), "facts")}
    cl = {c["id"]: c for c in items(A.load(root, CL), "claims")}
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if o.get("anchor") != q1.get("anchor") or o.get("anchor") not in doc: err("anchor differs from SD-II-Q-I or is not in the report")
    for t in o.get("theorems", []):
        if not t.startswith("QHist2.") or not defined(root, t): err(f"{t}: not defined in theories/QHist2.v")
    su = {u["id"]: u for u in s.get("units", [])}
    hu = {u["id"]: u for u in h.get("units", [])}
    units = {u["id"]: u for u in o.get("units", [])}
    if len(o.get("units", [])) != len(units): err("duplicate units")
    for i in sorted(EIGHT - set(units)): err(f"{i}: unit missing")
    for i in sorted(set(units) - EIGHT): err(f"{i}: not a unit of SD-II-Q-II")
    for i, u in units.items():
        if su.get(i, {}).get("v03") != "definition": err(f"{i}: not a definition-level unit of SD-II-P")
        if u.get("verdict") not in VERDICTS: err(f"{i}: verdict {u.get('verdict')}")
        p = PRED.get(u.get("predicate"))
        if not p: err(f"{i}: predicate {u.get('predicate')}"); continue
        if su.get(i, {}).get("theorem") != p[0] and not (p[0] == "RCB.ph01_03" and su.get(i, {}).get("theorem") == "RCB.boundary_03"):
            err(f"{i}: OViol theorem {p[0]} is not the one of SD-II-P")
        for t in p:
            if not defined(root, t): err(f"{i}: {t} not defined")
            if t not in doc: err(f"{DOC}: {t} not mentioned")
        if u.get("verdict") == "strict" and not u.get("core"): err(f"{i}: strict without a core fact")
        srcs = set(hu.get(i, {}).get("sources", []))
        for f in u.get("core", []):
            if f in ev and ev[f]["source"] not in srcs: err(f"{i}: core fact {f} not from a source of the unit")
        basis = sorted({ev[f]["source"] for f in u.get("core", []) if f in ev}) if u.get("verdict") == "strict" else []
        if u.get("basis_sources") != basis: err(f"{i}: basis sources are not the sources of its core facts")
        for f in u.get("core", []) + u.get("mechanism", []) + u.get("other", []):
            if f not in ev: err(f"{i}: fact {f} not in the register")
            if f not in doc: err(f"{DOC}: {f} not mentioned")
        for c in u.get("claims", []):
            if c not in cl: err(f"{i}: claim {c} not in the register")
            if c not in doc: err(f"{DOC}: {c} not mentioned")
        if u.get("verdict") == "conditional" and not u.get("missing"): err(f"{i}: conditional without missing facts")
        if i not in doc: err(f"{DOC}: {i} not mentioned")
    ks = set(o.get("kettle_sources", []))
    if ks != set(q1.get("kettle_sources", [])): err("Kettle sources differ from SD-II-Q-I")
    nov = set(o.get("new_over_sd10", []))
    if nov != {i for i, u in su.items() if u.get("sd10") != "ENTAILED" and u.get("v03") in ("strict", "definition")}: err("units new over SD 1.0 differ from SD-II-P")
    b = dict(q1.get("totals", {}).get("after", {})); b["new_over_sd10"] = 0
    t = o.get("totals", {})
    if t.get("before") != b: err("totals before are not SD-II-Q-I's")
    new = [i for i, u in units.items() if u.get("verdict") == "strict"]
    want = {"strict": b.get("strict", 0) + len(new),
            "kettle": b.get("kettle", 0) + sum(1 for i in new if su.get(i, {}).get("kettle")),
            "kettle_own": b.get("kettle_own", 0) + sum(1 for i in new if ks & set(units[i].get("basis_sources", []))),
            "new_over_sd10": sum(1 for i in new if i in nov),
            "conditional": b.get("conditional", 0) + sum(1 for u in units.values() if u.get("verdict") == "conditional")}
    if t.get("after") != want: err("totals after do not match the units")
    for r in o.get("review_744", []):
        if r.get("status") != "DONE" or r["id"] not in doc: err(f"{r['id']}: review item not done or not in the report")
    for i, u in units.items():
        if u.get("review") in ("F149", "F150", "ruled_conditional") and u.get("verdict") == "strict": err(f"{i}: strict against the review ruling")
    for r in o.get("register_issues", []):
        if r.get("fact") not in ev or r.get("fact") not in doc: err(f"register issue {r.get('fact')}")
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
    print("ok: SD-II-Q-II register consistent")
