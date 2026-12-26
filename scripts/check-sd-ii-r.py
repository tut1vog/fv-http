#!/usr/bin/env python3
"""SD-II-R first-round register (docs/sd-ii-r-v1.md): evidence/sd-ii-r/r1.json.

  python3 scripts/check-sd-ii-r.py

Checked: the units are the 47 of evidence/sd-ii-p/summary47.json and their v0.3 verdicts are those of
SD-II-P; each has a class A, B, C or U, and a fact sufficiency that fits it (C is n/a, U is no, A and B
are yes or partial); every basis fact exists, comes from a source of the unit and is named in the
report; the counts and the confirmed protocol-level subset (A with sufficient facts) match the units,
as does the part of it DCore v0.3 reaches; the nine representative units are those of the review and
each witness, normal check and too-weak check is a theorem of theories/RHccEx.v, each listed theorem
of theories/RHcc.v is defined; the anchor is the frozen one; every limit appears in the report.
The units of section 4 of the SD-II-Q cross review (PH-03, 07, 24, 33, 39) each carry the grade the
SD-II-Q registers give them, witnesses defined in theories/RHccEx.v and named in section 9, and an
answer whether the dependence on unrecorded state is reduced; the three questions are answered.
"""
import importlib.util, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-r-v1.md"
J = "evidence/sd-ii-r/r1.json"
SUM = "evidence/sd-ii-p/summary47.json"
EV = "evidence/eval/evidence.json"
HIST = "evidence/sd-ii-k/history.json"
FILES = {"RHcc": "theories/RHcc.v", "RHccEx": "theories/RHccEx.v", "RHccI": "theories/RHccI.v", "RHccIEx": "theories/RHccIEx.v"}
WIT = ("RHccEx.", "RHccIEx.")
GAIN = {"PH-02", "PH-13", "PH-22", "PH-40", "PH-54"}
CATS = {"a", "b", "c", "d"}
REVIEW2 = {"F152", "F153", "F154", "F155", "F156", "F157"}
SUF = {"A": {"yes", "partial"}, "B": {"yes", "partial"}, "C": {"n/a"}, "U": {"no"}}
REP = {"PH-01", "PH-05", "PH-09", "PH-13", "PH-19", "PH-24", "PH-39", "PH-40", "PH-42"}
STATUS = {"OPEN", "PARTIAL", "DONE"}
QU = {"PH-03", "PH-07", "PH-24", "PH-33", "PH-39"}
QREG = ("evidence/sd-ii-q/q1.json", "evidence/sd-ii-q/q2.json")
QUESTIONS = {"division_role_attribution", "less_internal_state", "normal_behaviour"}
REDUCED = {"yes", "partial", "no"}


def items(x, key): return x[key] if isinstance(x, dict) else x


def defined(root, name):
    mod, _, n = name.partition(".")
    p = FILES.get(mod)
    if not p: return False
    txt = open(os.path.join(root, p), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Definition|Record)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, J); s = A.load(root, SUM); h = A.load(root, HIST)
    ev = {f["id"]: f for f in items(A.load(root, EV), "facts")}
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if o.get("anchor") != s.get("anchor") or o.get("anchor") not in doc: err("anchor differs from SD-II-P or is not in the report")
    su = {u["id"]: u for u in s.get("units", [])}
    hu = {u["id"]: u for u in h.get("units", [])}
    units = {u["id"]: u for u in o.get("units", [])}
    if len(o.get("units", [])) != len(units): err("duplicate units")
    for i in sorted(set(su) - set(units)): err(f"{i}: unit missing")
    for i in sorted(set(units) - set(su)): err(f"{i}: not a unit of the 47")
    counts = {"A_yes": 0, "A_partial": 0, "B": 0, "C": 0, "U": 0}
    for i, u in units.items():
        c = u.get("cls")
        if c not in SUF: err(f"{i}: class {c}"); continue
        if u.get("facts_sufficient") not in SUF[c]: err(f"{i}: fact sufficiency {u.get('facts_sufficient')} does not fit class {c}")
        if u.get("v03") != su.get(i, {}).get("v03"): err(f"{i}: v0.3 verdict differs from SD-II-P")
        if not u.get("basis") or not u.get("reason"): err(f"{i}: no basis or reason")
        srcs = set(hu.get(i, {}).get("sources", []))
        for f in u.get("basis", []):
            if f not in ev: err(f"{i}: fact {f} not in the register"); continue
            if ev[f]["source"] not in srcs: err(f"{i}: fact {f} not from a source of the unit")
            if f not in doc: err(f"{DOC}: {f} not mentioned")
        if i not in doc: err(f"{DOC}: {i} not mentioned")
        counts["A_yes" if c == "A" and u.get("facts_sufficient") == "yes" else "A_partial" if c == "A" else c] += 1
    if o.get("counts") != counts: err("counts do not match the units")
    hp = sorted(i for i, u in units.items() if u.get("cls") == "A" and u.get("facts_sufficient") == "yes")
    if o.get("h_proto") != hp: err("protocol-level subset does not match the units")
    if o.get("h_proto_v03") != sorted(i for i in hp if su.get(i, {}).get("v03") in ("strict", "definition")): err("v0.3 part of the subset does not match")
    rep = {r["id"]: r for r in o.get("representative", [])}
    if set(rep) != REP: err("representative units are not the nine of the review")
    for r in rep.values():
        for t in r.get("witnesses", []):
            if not t.startswith(WIT) or not defined(root, t): err(f"{r['id']}: witness {t} not defined")
            if t not in doc: err(f"{DOC}: {t} not mentioned")
    for key in ("normal", "too_weak"):
        for t in o.get(key, []):
            if not t.startswith(WIT) or not defined(root, t): err(f"{key}: {t} not defined")
            if t not in doc: err(f"{DOC}: {t} not mentioned")
    for t in o.get("theorems", []):
        if not t.startswith("RHcc.") or not defined(root, t): err(f"{t}: not defined in theories/RHcc.v")
    qg = {}
    for f in QREG:
        for u in A.load(root, f).get("units", []): qg[u["id"]] = u.get("verdict")
    sec9 = doc.split("## 9.", 1)[1] if "## 9." in doc else ""
    if not sec9: err(f"{DOC}: no section 9 on the cross review")
    qu = {u["id"]: u for u in o.get("q_units", [])}
    if set(qu) != QU: err("cross-review units are not PH-03, 07, 24, 33, 39")
    for i, u in qu.items():
        if u.get("q_grade") != qg.get(i): err(f"{i}: grade {u.get('q_grade')} differs from the SD-II-Q register ({qg.get(i)})")
        if u.get("reduced") not in REDUCED: err(f"{i}: reduced {u.get('reduced')}")
        if not u.get("v03_needs") or not u.get("remains"): err(f"{i}: no v0.3 need or remaining dependence")
        if not u.get("witnesses"): err(f"{i}: no witness")
        for t in u.get("witnesses", []):
            if not t.startswith(WIT) or not defined(root, t): err(f"{i}: witness {t} not defined")
            if t not in sec9: err(f"{DOC}: {t} not in section 9")
        if i not in sec9: err(f"{DOC}: {i} not in section 9")
    if set(o.get("questions", {})) != QUESTIONS or not all(o.get("questions", {}).values()): err("the three questions are not all answered")
    sec10 = doc.split("## 10.", 1)[1] if "## 10." in doc else ""
    if not sec10: err(f"{DOC}: no section 10 on the second review")
    if o.get("h_proto_frozen") is not False: err("the protocol-level working set is marked frozen")
    gn = {g["id"]: g for g in o.get("gain", [])}
    if set(gn) != GAIN: err("expressiveness units are not PH-02, 13, 22, 40, 54")
    for i, g in gn.items():
        if g.get("cat") not in CATS: err(f"{i}: gain category {g.get('cat')}")
        if g.get("cat") == "a" and units.get(i, {}).get("v03") in ("strict", "definition"): err(f"{i}: category a but v0.3 reaches it")
        if g.get("cat") == "d" and qg.get(i) != "strict": err(f"{i}: category d without a strict correspondence")
        if i not in sec10: err(f"{DOC}: {i} not in section 10")
    rv = {f["id"]: f for f in o.get("review_747_2", [])}
    if set(rv) != REVIEW2: err("second-review fixes are not F152-F157")
    for i, f in rv.items():
        if f.get("status") not in ("done", "open"): err(f"{i}: status {f.get('status')}")
        if i not in sec10: err(f"{DOC}: {i} not in section 10")
        for t in f.get("witnesses", []):
            if not t.startswith(WIT) or not defined(root, t): err(f"{i}: witness {t} not defined")
            if t not in sec10: err(f"{DOC}: {t} not in section 10")
    for t in o.get("theorems_i", []):
        if not t.startswith("RHccI.") or not defined(root, t): err(f"{t}: not defined in theories/RHccI.v")
    for ob in o.get("limits", []):
        if ob.get("status") not in STATUS: err(f"{ob['id']}: status {ob.get('status')}")
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-R register consistent")
