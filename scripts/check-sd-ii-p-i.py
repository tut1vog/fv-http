#!/usr/bin/env python3
"""SD-II-P-I register (docs/sd-ii-p-i.md): evidence/sd-ii-p/kettle24.json.

  python3 scripts/check-sd-ii-p-i.py

Checked: the units are exactly the 24 Kettle main-paper units of the frozen SD-II-K register; each
has a v0.3 verdict; a unit judged strict or at the definition level names a declared theorem that is
mentioned in the report, every other unit gives a reason; a strict unit was strict (historical) in
the RC-B register; the counts match the units; the anchor is the freeze commit named in the report;
every fact a unit cites is in the evidence register with the
source it names, and only facts of Kettle main papers explain; the reverse-direction table is there
and names declared theorems; every limit has a status and appears in the report; the five questions are answered.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-p-i.md"
J = "evidence/sd-ii-p/kettle24.json"
HIST = "evidence/sd-ii-k/history.json"
RCB = "evidence/sd-ii-rc/rc-b.json"
EV = "evidence/eval/evidence.json"
MAIN = {"SRC-K2019", "SRC-K2021", "SRC-K2022", "SRC-K2025"}
NOT_MAIN = {"HOLDS", "OUTSIDE", "PARTIAL", "OUT_OF_SCOPE"}
PROVED = {"strict", "definition"}
VERDICTS = PROVED | {"gap", "evidence_open", "no_consequence", "outside_core"}
QUESTIONS = ["improved", "new_meaning", "historical", "blocking", "next"]
STATUS = {"OPEN", "PARTIAL", "DONE"}


def check(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, J); h = A.load(root, HIST); rb = A.load(root, RCB)
    facts = {f["id"]: f for f in A.load(root, EV).get("facts", [])}
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if not o.get("anchor") or o["anchor"] not in doc: err("anchor not named in the report")
    if o.get("frozen") != "RCCore.DCore03": err("frozen core is not RCCore.DCore03")
    want = {u["id"] for u in h.get("units", []) if set(u.get("kettle", [])) & MAIN and u.get("core") not in NOT_MAIN}
    units = {u["id"]: u for u in o.get("units", [])}
    for i in sorted(want - set(units)): err(f"{i}: unit missing")
    for i in sorted(set(units) - want): err(f"{i}: not a Kettle main-paper unit")
    strict_rcb = {u["id"] for u in rb.get("units", []) if u.get("v03_level") == "historical"}
    counts = {}
    for i, u in units.items():
        v = u.get("v03")
        if v not in VERDICTS: err(f"{i}: verdict {v}"); continue
        counts[v] = counts.get(v, 0) + 1
        if v in PROVED:
            t = u.get("theorem")
            if not t: err(f"{i}: {v} without a theorem")
            else:
                if not ctx.declared(t): err(f"{t} is not declared")
                if t.split(".")[-1] not in doc: err(f"{DOC}: {t} not mentioned")
        elif not u.get("reason"): err(f"{i}: {v} without a reason")
        if v == "strict" and i not in strict_rcb: err(f"{i}: strict but not strict in RC-B")
        for f in u.get("facts", []):
            g = facts.get(f["id"])
            if not g: err(f"{i}: fact {f['id']} not in {EV}"); continue
            if g.get("source") != f.get("source"): err(f"{i}: fact {f['id']} is from {g.get('source')}, not {f.get('source')}")
            if f.get("use") == "explained" and g.get("source") not in MAIN: err(f"{i}: fact {f['id']} explains but is not from a Kettle main paper")
            if f["id"] not in doc: err(f"{DOC}: {f['id']} not mentioned")
        if v in PROVED and u.get("facts") and not any(f.get("use") == "explained" for f in u["facts"]): err(f"{i}: {v} but no fact explained")
        if i not in doc: err(f"{DOC}: {i} not mentioned")
    for r in o.get("reverse", []):
        for x in r.get("guarantee", []) + [r.get("structural", "")] + r.get("limits", []):
            if "." in x and x.split(".")[0][0].isupper() and not x.startswith("SDII") and not ctx.declared(x): err(f"reverse {r.get('kind')}: {x} is not declared")
    if len(o.get("reverse", [])) < 6: err("reverse table incomplete")
    c = o.get("counts", {})
    for v in VERDICTS:
        if c.get(v, 0) != counts.get(v, 0): err(f"count {v} is {c.get(v)}, units give {counts.get(v, 0)}")
    if c.get("total") != len(units): err("total does not match the units")
    for ob in o.get("limits", []):
        if ob.get("status") not in STATUS: err(f"{ob['id']}: status {ob.get('status')}")
        if not isinstance(ob.get("blocking"), bool): err(f"{ob['id']}: blocking not stated")
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    for q in QUESTIONS:
        if not o.get("questions", {}).get(q): err(f"question {q} not answered")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-P-I register consistent")
