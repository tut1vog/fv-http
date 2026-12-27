#!/usr/bin/env python3
"""SD-II-RC-A register (docs/sd-ii-rc-a.md): evidence/sd-ii-rc/rc-a.json.

  python3 scripts/check-sd-ii-rc.py

Checked: every Rocq name of the register is declared and named in the report; the eighteen RC items
each have a status; the core is the conjunction of the three clauses on one unified execution; the
two witnesses are there, with the normal one safe and the violation one judged; every obligation has
a status, says whether it blocks the freeze, and appears in the report; the five questions are
answered.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-rc-a.md"
J = "evidence/sd-ii-rc/rc-a.json"
QUESTIONS = ["improved", "new_meaning", "historical", "blocking", "next"]
STATUS = {"OPEN", "PARTIAL", "DONE"}


def names_of(x):
    if isinstance(x, str): return [x] if x.startswith(("RCCore.", "RCWit.", "RCReg.", "SNTarget.")) else []
    if isinstance(x, list): return [n for y in x for n in names_of(y)]
    if isinstance(x, dict): return [n for y in x.values() for n in names_of(y)]
    return []


def check(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, J)
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    if o.get("report") != DOC: err(f"report is not {DOC}")
    for x in sorted(set(names_of({k: v for k, v in o.items() if k not in ("obligations", "questions")}))):
        if not ctx.declared(x): err(f"{x} is not declared")
        if x.split(".")[-1] not in doc: err(f"{DOC}: {x} not mentioned")
    items = o.get("rc_items", {})
    for n in range(1, 19):
        k = f"RC{n:02d}"
        if items.get(k) not in STATUS: err(f"{k}: no status")
        if k not in doc: err(f"{DOC}: {k} not mentioned")
    if o.get("core") != "RCCore.DCore03": err("core is not RCCore.DCore03")
    cl = o.get("clauses", {})
    for key in ("request", "semantic", "response"):
        if not cl.get(key): err(f"clause {key} missing")
    for key in ("run", "final", "labels", "trace"):
        if not o.get("execution", {}).get(key): err(f"execution {key} missing")
    w = o.get("witnesses", {})
    if not w.get("normal") or not w.get("violation"): err("a witness is missing")
    elif not w["normal"].get("verdict", "").startswith("Safe03"): err("normal witness is not safe")
    elif not w["violation"].get("verdict", "").startswith("Viol03"): err("violation witness is not a violation")
    for ob in o.get("obligations", []):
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
    print("ok: SD-II-RC-A register consistent")
