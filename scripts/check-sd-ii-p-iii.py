#!/usr/bin/env python3
"""SD-II-P-III register (docs/sd-ii-p-iii.md): evidence/sd-ii-p/summary47.json.

  python3 scripts/check-sd-ii-p-iii.py

Checked: the units are exactly those of SD-II-P-I and SD-II-P-II, 47 in all, and every unit appears in
the report; for each unit the SD 1.0 verdict is the frozen SD-II-K one, the v0.2 clause and level are
those of evidence/sd-ii-m/core.json, and the v0.3 verdict and theorem are those of the two rounds;
every definition-level unit has a strict-gap class and no other unit has one; the version totals
match the units; the anchor is the one of both rounds; the five directions are there; every limit
appears in the report; the five questions are answered.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-p-iii.md"
J = "evidence/sd-ii-p/summary47.json"
P1 = "evidence/sd-ii-p/kettle24.json"
P2 = "evidence/sd-ii-p/rest23.json"
HIST = "evidence/sd-ii-k/history.json"
CORE = "evidence/sd-ii-m/core.json"
CLASSES = {"A", "B", "C", "D", "E", "F"}
QUESTIONS = ["improved", "new_meaning", "historical", "blocking", "next"]
STATUS = {"OPEN", "PARTIAL", "DONE"}
PROVED = {"strict", "definition"}


def check(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, J); p1 = A.load(root, P1); p2 = A.load(root, P2); h = A.load(root, HIST); core = A.load(root, CORE)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if not (o.get("anchor") == p1.get("anchor") == p2.get("anchor")): err("anchor differs from the two rounds")
    if not o.get("anchor") or o["anchor"] not in doc: err("anchor not named in the report")
    rounds = {u["id"]: u for u in p1.get("units", []) + p2.get("units", [])}
    hu = {u["id"]: u for u in h.get("units", [])}
    mu = {u["id"]: u for u in core.get("units", [])}
    units = {u["id"]: u for u in o.get("units", [])}
    if len(o.get("units", [])) != len(units): err("duplicate units")
    for i in sorted(set(rounds) - set(units)): err(f"{i}: unit missing")
    for i in sorted(set(units) - set(rounds)): err(f"{i}: not a unit of either round")
    if len(units) != h.get("summary", {}).get("main"): err("not the research scope")
    tot = {"sd10": [0, 0, 0], "v02": [0, 0, 0], "v03": [0, 0, 0]}
    for i, u in units.items():
        r = rounds.get(i, {}); k = 1 if u.get("kettle") else 2
        if u.get("sd10") != hu.get(i, {}).get("sd10_definition"): err(f"{i}: SD 1.0 verdict differs from SD-II-K")
        m = mu.get(i)
        if (m and (u.get("v02") != m.get("v02_clause") or u.get("v02_level") != m.get("v01_level"))) or (not m and u.get("v02")): err(f"{i}: v0.2 differs from SD-II-M")
        if u.get("v03") != r.get("v03") or u.get("theorem") != r.get("theorem"): err(f"{i}: v0.3 differs from the rounds")
        if (u.get("v03") == "definition") != (u.get("strict_gap") in CLASSES): err(f"{i}: strict-gap class")
        if i not in doc: err(f"{DOC}: {i} not mentioned")
        for key, hit in (("sd10", u.get("sd10") == "ENTAILED"), ("v02", bool(u.get("v02"))), ("v03", u.get("v03") in PROVED)):
            if hit: tot[key][0] += 1; tot[key][k] += 1
    v = o.get("versions", {})
    for key in tot:
        got = v.get(key, {})
        if [got.get("all"), got.get("kettle"), got.get("other")] != tot[key]: err(f"version totals of {key} do not match the units")
    if v.get("v03", {}).get("strict") != sum(1 for u in units.values() if u.get("v03") == "strict"): err("strict total does not match")
    if len(o.get("directions", [])) != 5: err("five directions expected")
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
    print("ok: SD-II-P-III register consistent")
