#!/usr/bin/env python3
"""SD-II-R fourth-round register (docs/sd-ii-r-v4.md): evidence/sd-ii-r/r4.json.

  python3 scripts/check-sd-ii-r4.py

Checked: the anchor is the frozen one and in the report; every theorem, witness and lemma is
defined in its theory file and named in the report; the F166 cases are the four of the review,
all Ill; the F169 rows are the five of the review (plus two omission rows) with the expected
verdicts; the core-observation rows include the coarse case judged Gap, never Safe; the 408 rows
are the review's regression controls (idle Safe, the others Viol); the normal behaviours are all
Safe; the counts match the third round's units plus PH-54; HCC is not frozen, the candidate is not
declared ready to freeze, no fifth clause is added; every limit appears in the report.
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-r-v4.md"
J = "evidence/sd-ii-r/r4.json"
R3 = "evidence/sd-ii-r/r3.json"
ANCHOR = "1915812dfedd118acce46729529300ff8c9f02be"
FILES = {"RHop4": "theories/RHop4.v", "RHop4Ex": "theories/RHop4Ex.v", "RResolve": "theories/RResolve.v"}
F169 = {"relay_both": "Safe", "own_100": "Safe", "merge": "Viol", "next": "Viol", "missing": "Gap", "not_own": "Viol", "final": "Viol",
        "pending": "Safe"}
F170 = {"complete_drop": "Viol", "partial_missing": "Gap", "partial_merge": "Viol", "partial_mismatch": "Viol", "complete_normal": "Safe"}
F166 = {"conn", "req", "fo", "fo_fq"}
RES = {"idle": "Safe", "lax": "Viol", "status_200": "Viol", "span": "Viol", "read": "Viol",
       "status_missing": "Gap", "status_conflict": "Ill", "not_ended": "Viol", "pipe_ok": "Safe", "pipe_pending": "Viol"}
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
    f6 = {c["case"]: c for c in o.get("f166", [])}
    if set(f6) != F166: err("F166 cases are not those of the review")
    for k, c in f6.items():
        if c.get("verdict") != "Ill": err(f"F166 {k}: verdict {c.get('verdict')}")
        named(c.get("witness"), f"F166 {k}"); named(c.get("via"), f"F166 {k}")
    f9 = {c["case"]: c for c in o.get("f169", [])}
    if set(f9) != set(F169): err("F169 rows are not those of the review")
    for k, c in f9.items():
        if c.get("verdict") != F169.get(k): err(f"F169 {k}: verdict {c.get('verdict')}")
        named(c.get("witness"), f"F169 {k}")
    f0 = {c["case"]: c for c in o.get("f170", [])}
    if set(f0) != set(F170): err("F170 rows are not those of the review")
    for k, c in f0.items():
        if c.get("verdict") != F170.get(k): err(f"F170 {k}: verdict {c.get('verdict')}")
        named(c.get("witness"), f"F170 {k}")
    co = {c["case"]: c for c in o.get("core", [])}
    if co.get("coarse", {}).get("verdict") != "Gap": err("the coarse case is not a gap")
    for k, c in co.items(): named(c.get("witness"), f"core {k}")
    rs = {c["case"]: c for c in o.get("resolve", [])}
    if set(rs) != set(RES): err("408 rows are not the review's controls")
    for k, c in rs.items():
        if c.get("verdict") != RES.get(k): err(f"408 {k}: verdict {c.get('verdict')}")
        named(c.get("witness"), f"408 {k}")
    for c in o.get("normal", []):
        if c.get("verdict") != "Safe": err(f"normal {c['case']}: judged {c.get('verdict')}")
        named(c.get("witness"), f"normal {c['case']}")
    r3 = load(root, R3)
    shp = sum(1 for u in r3["units"] if u.get("predicate"))
    con = sum(1 for u in r3["units"] if u.get("concrete")) + (0 if any(u["id"] == "PH-54" and u.get("concrete") for u in r3["units"]) else 1)
    if o.get("counts") != {"shape": shp, "concrete": con, "strict": r3["counts"]["strict"]}: err(f"counts {o.get('counts')} differ from the third round plus PH-54")
    for u, w in o.get("new_witness", {}).items():
        named(w, u)
        if u not in doc: err(f"{DOC}: {u} not mentioned")
    if o.get("hcc_frozen") is not False: err("HCC marked frozen")
    if o.get("freeze_ready") is not False: err("the candidate is declared ready to freeze")
    if o.get("fifth_clause") is not False: err("a fifth clause is added")
    for ob in o.get("limits", []):
        if ob.get("status") not in STATUS: err(f"{ob['id']}: status {ob.get('status')}")
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-R-IV register consistent")
