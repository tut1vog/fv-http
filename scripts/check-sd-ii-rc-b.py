#!/usr/bin/env python3
"""SD-II-RC-B register (docs/sd-ii-rc-b.md): evidence/sd-ii-rc/rc-b.json.

  python3 scripts/check-sd-ii-rc-b.py

Checked: every Rocq name of the register is declared and named in the report; the items RC19-RC38
each have a status and appear in the report; the 21 historical units of SD-II-M are all there, each
with a v0.3 theorem unless it is conditional, and the level counts match the units; no unit is
raised above its SD-II-M level; the frozen core is RCCore.DCore03; every limit has a status, says
whether it blocks, and appears in the report; the five questions are answered.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-rc-b.md"
J = "evidence/sd-ii-rc/rc-b.json"
CORE = "evidence/sd-ii-m/core.json"
QUESTIONS = ["improved", "new_meaning", "historical", "blocking", "next"]
STATUS = {"OPEN", "PARTIAL", "DONE"}
RANK = {"conditional": 0, "definition": 1, "historical": 2}
PREFIX = ("RCCore.", "RCWit.", "RCReg.", "RCB.", "SNTarget.", "SNField.", "SOWrite.", "SOEvent.", "SOResp.", "HFConn.")


def names_of(x):
    if isinstance(x, str): return [x] if x.startswith(PREFIX) else []
    if isinstance(x, list): return [n for y in x for n in names_of(y)]
    if isinstance(x, dict): return [n for y in x.values() for n in names_of(y)]
    return []


def check(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, J)
    core = A.load(root, CORE)
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    if o.get("report") != DOC: err(f"report is not {DOC}")
    for x in sorted(set(names_of({k: v for k, v in o.items() if k not in ("limits", "questions")}))):
        if not ctx.declared(x): err(f"{x} is not declared")
        if x.split(".")[-1] not in doc: err(f"{DOC}: {x} not mentioned")
    items = o.get("rc_items", {})
    for n in range(19, 39):
        k = f"RC{n}"
        if items.get(k) not in STATUS: err(f"{k}: no status")
        if k not in doc: err(f"{DOC}: {k} not mentioned")
    if o.get("frozen", {}).get("core") != "RCCore.DCore03": err("frozen core is not RCCore.DCore03")
    old = {u["id"]: u for u in core.get("units", [])}
    units = {u["id"]: u for u in o.get("units", [])}
    for i in sorted(set(old) - set(units)): err(f"{i}: unit missing")
    for i in sorted(set(units) - set(old)): err(f"{i}: not a SD-II-M unit")
    counts = {}
    for i, u in units.items():
        lv = u.get("level")
        if lv not in RANK: err(f"{i}: level {lv}"); continue
        counts[lv] = counts.get(lv, 0) + 1
        if lv != "conditional" and not u.get("v03"): err(f"{i}: no v0.3 theorem")
        if i in old and RANK[lv] > RANK.get(old[i].get("v01_level"), 0): err(f"{i}: level raised")
        if i not in doc: err(f"{DOC}: {i} not mentioned")
    c = o.get("counts", {})
    for lv in RANK:
        if c.get(lv, 0) != counts.get(lv, 0): err(f"count {lv} is {c.get(lv)}, units give {counts.get(lv, 0)}")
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
    print("ok: SD-II-RC-B register consistent")
