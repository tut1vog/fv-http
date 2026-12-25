#!/usr/bin/env python3
"""SD-II-N second round register (docs/sd-ii-n-v2.md): evidence/sd-ii-n/fields.json.

  python3 scripts/check-sd-ii-n2.py

Checked: every witness has a kind that agrees with its verdicts (misjudged: R3keep fails and
R3h holds; missed: R3keep holds and R3h fails; violation: R3h fails); the regression covers
exactly the units that evidence/sd-ii-m/core.json puts on R3keep, each with a basis and a review
state, and its baseline is the counts of that register and of evidence/sd-ii-l; all five review
questions are answered; every theorem and definition is declared and named in the report;
every task appears in the report; every review finding has a status and its theorems; every
regression unit states its premise and an instance; the pre-defined decision is set apart from the
observational ones.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-n-v2.md"
KIND = {"misjudged": (False, True), "missed": (True, False), "violation": (None, False)}
TASK = {"DONE", "PARTIAL", "OPEN"}
REVIEW = {"SUBMITTED", "ACCEPTED", "ACCEPTED_VARIANT", "LOWERED"}
QUESTIONS = ["improved", "new_meaning", "normal_behaviour", "historical", "hs"]
FINDING = {"ADDRESSED", "PARTIAL", "DEPENDS_HF", "OPEN"}


def check(root=ROOT):
    errs = []; err = errs.append
    n = A.load(root, "evidence/sd-ii-n/fields.json")
    m = A.load(root, "evidence/sd-ii-m/core.json")
    l = A.load(root, "evidence/sd-ii-l/correspondence.json")
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    s = n["semantics"]; names = [s["field"], s["field_v0"], s["presence"], s["covered"], s["e2e"], s["content"]] + s["hf"]
    dc = n["decisions"]; pd = dc["predefined"]
    c = n["candidate"]; names += [c["clause"]] + c["parts"] + c["theorems"] + dc["observational"] + [pd["decision"]] + pd["theorems"]
    if set(dc["observational"]) & set(pd["theorems"]): err("a decision is both observational and pre-defined")
    if not pd.get("basis"): err("pre-defined decision has no basis")
    for f in n["findings"]:
        if f["status"] not in FINDING: err(f"{f['id']}: status {f['status']}")
        if not f["theorems"]: err(f"{f['id']}: no theorem")
        if f["id"].split("-")[-1] not in doc: err(f"{DOC}: {f['id']} not mentioned")
        names += f["theorems"]
    for w in n["witnesses"]:
        k = KIND.get(w["kind"])
        if k is None: err(f"{w['id']}: kind {w['kind']}"); continue
        if (w["r3keep"] if k[0] is not None else None, w["r3h"]) != k: err(f"{w['id']}: verdicts do not fit kind {w['kind']}")
        names.append(w["theorem"])
    if {w["kind"] for w in n["witnesses"]} != set(KIND): err("witnesses do not cover every kind")
    on = [u["id"] for u in m["units"] if u["v02_clause"] == "R3keep"]
    if [r["unit"] for r in n["regression"]["units"]] != on: err("regression does not cover the R3keep units of SD-II-M")
    for r in n["regression"]["units"]:
        names.append(r["basis"])
        if r.get("review") not in REVIEW: err(f"{r['unit']}: review {r.get('review')}")
        if not r.get("part") or not r.get("change"): err(f"{r['unit']}: no part or change")
        if not r.get("premise") or not r.get("instance"): err(f"{r['unit']}: no premise or instance")
        names.append(r["instance"]); names += [r["premise_basis"]] if r.get("premise_basis") else []
    b = n["regression"]["baseline"]; sm = l["summary"]; lv = [u["v01_level"] for u in m["units"]]
    want = {"denominator": sm["denominator"], "definition_cover": len(m["units"]), "kettle_cover": sm["kettle_core_entailed"],
            "kettle_denominator": sm["kettle_denominator"], "historical": lv.count("historical"), "conditional": lv.count("conditional"),
            "kettle_historical_by_kettle_fact": sm["kettle_historical_by_kettle_fact"]}
    for f, v in want.items():
        if b.get(f) != v: err(f"baseline {f}: {b.get(f)} is not {v}")
    for q in QUESTIONS:
        if not n["questions"].get(q): err(f"question {q} not answered")
    for t, st in n["tasks"].items():
        if st not in TASK: err(f"{t}: status {st}")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    for x in sorted(set(names)):
        if not ctx.declared(x): err(f"{x} is not declared")
        if x.split(".")[-1] not in doc: err(f"{DOC}: {x} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for x in e: print("error:", x)
    if e: sys.exit(1)
    print("ok: SD-II-N second round register consistent")
