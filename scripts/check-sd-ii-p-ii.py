#!/usr/bin/env python3
"""SD-II-P-II register (docs/sd-ii-p-ii.md): evidence/sd-ii-p/rest23.json.

  python3 scripts/check-sd-ii-p-ii.py

Checked: the units are exactly the 47 units of the frozen SD-II-K research scope less the 24 of
SD-II-P-I; the anchor is the SD-II-P-I anchor and is named in the report; each unit has a verdict; a
strict or definition-level unit names a declared theorem mentioned in the report, every other unit
gives a reason; a strict unit is strict in RC-B and a not-migrated unit is not migrated in RC-B;
every fact a unit cites is in the evidence register with the source it names; the counts match the
units and the cumulative counts are the sum of both rounds; every limit appears in the report; the
five questions are answered.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-p-ii.md"
J = "evidence/sd-ii-p/rest23.json"
P1 = "evidence/sd-ii-p/kettle24.json"
HIST = "evidence/sd-ii-k/history.json"
RCB = "evidence/sd-ii-rc/rc-b.json"
EV = "evidence/eval/evidence.json"
NOT_MAIN = {"HOLDS", "OUTSIDE", "PARTIAL", "OUT_OF_SCOPE"}
PROVED = {"strict", "definition"}
VERDICTS = PROVED | {"not_migrated", "gap", "evidence_open", "no_consequence", "outside_core"}
QUESTIONS = ["improved", "new_meaning", "historical", "blocking", "next"]
STATUS = {"OPEN", "PARTIAL", "DONE"}


def check(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, J); p1 = A.load(root, P1); h = A.load(root, HIST); rb = A.load(root, RCB)
    facts = {f["id"]: f for f in A.load(root, EV).get("facts", [])}
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if o.get("anchor") != p1.get("anchor"): err("anchor differs from SD-II-P-I")
    if not o.get("anchor") or o["anchor"] not in doc: err("anchor not named in the report")
    if o.get("frozen") != "RCCore.DCore03": err("frozen core is not RCCore.DCore03")
    main = {u["id"] for u in h.get("units", []) if u.get("core") not in NOT_MAIN}
    if len(main) != h.get("summary", {}).get("main"): err("research scope does not match summary.main")
    want = main - {u["id"] for u in p1.get("units", [])}
    units = {u["id"]: u for u in o.get("units", [])}
    for i in sorted(want - set(units)): err(f"{i}: unit missing")
    for i in sorted(set(units) - want): err(f"{i}: not a remaining unit")
    rbu = {u["id"]: u for u in rb.get("units", [])}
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
        if v == "strict" and (rbu.get(i) or {}).get("v03_level") != "historical": err(f"{i}: strict but not strict in RC-B")
        if v == "not_migrated" and (rbu.get(i) or {}).get("migration") != "not_migrated": err(f"{i}: not migrated but RC-B says otherwise")
        for f in u.get("facts", []):
            g = facts.get(f["id"])
            if not g: err(f"{i}: fact {f['id']} not in {EV}"); continue
            if g.get("source") != f.get("source"): err(f"{i}: fact {f['id']} is from {g.get('source')}, not {f.get('source')}")
            if f["id"] not in doc: err(f"{DOC}: {f['id']} not mentioned")
        if i not in doc: err(f"{DOC}: {i} not mentioned")
    c = o.get("counts", {})
    for v in VERDICTS:
        if c.get(v, 0) != counts.get(v, 0): err(f"count {v} is {c.get(v)}, units give {counts.get(v, 0)}")
    if c.get("total") != len(units): err("total does not match the units")
    cum = o.get("cumulative", {}); c1 = p1.get("counts", {})
    for v in VERDICTS:
        if cum.get(v, 0) != c1.get(v, 0) + counts.get(v, 0): err(f"cumulative {v} is not the sum of both rounds")
    if cum.get("total") != len(main): err("cumulative total is not the research scope")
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
    print("ok: SD-II-P-II register consistent")
