#!/usr/bin/env python3
"""SD-II-N register (docs/sd-ii-n-v1.md): evidence/sd-ii-n/target.json.

  python3 scripts/check-sd-ii-n.py

Checked: every witness has a declared theorem and a kind that agrees with its R3keep and
identity verdicts (missed: R3keep holds and the identity changes; misjudged: R3keep fails
and the identity is kept; kept: both hold); the two directions of SD347 are answered with a
theorem; the regression covers exactly the units that evidence/sd-ii-m/core.json puts on
R3keep, and its baseline is the counts of that register and of evidence/sd-ii-l; all five
review questions are answered; every witness has a forwarding verdict; a regression unit on a
*_differs theorem names a non-target aspect and has a review state; every fix appears in the report; every theorem and definition is declared and named in the
report; every task appears in the report.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-n-v1.md"
KIND = {"missed": (True, False), "misjudged": (False, True), "kept": (True, True)}
TASK = {"DONE", "PARTIAL", "OPEN"}
REVIEW = {"SUBMITTED", "ACCEPTED", "ACCEPTED_VARIANT", "LOWERED"}
QUESTIONS = ["improved", "new_meaning", "normal_behaviour", "historical", "hs"]


def check(root=ROOT):
    errs = []; err = errs.append
    n = A.load(root, "evidence/sd-ii-n/target.json")
    m = A.load(root, "evidence/sd-ii-m/core.json")
    l = A.load(root, "evidence/sd-ii-l/correspondence.json")
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    i = n["identity"]; names = [i["definition"], i["kept"], i["aspects"], n["prior"]["theorem"]]
    kinds = set()
    for w in n["witnesses"]:
        k = KIND.get(w["kind"])
        if k is None: err(f"{w['id']}: kind {w['kind']}"); continue
        if (w["r3keep"], w["tkept"]) != k: err(f"{w['id']}: verdicts do not fit kind {w['kind']}")
        kinds.add(w["kind"]); names.append(w["theorem"])
    if kinds != set(KIND): err("witnesses do not cover every kind")
    a = n["answer"]
    for d in ("violation_sound", "guarantee_sound"):
        if d not in a or "theorem" not in a[d]: err(f"answer: no {d}")
        else: names.append(a[d]["theorem"])
    names += a["what_holds"]
    if "keep_vs_tc" not in a: err("answer: no keep_vs_tc")
    else: names.append(a["keep_vs_tc"]["theorem"])
    r = i["revised"]; names += [r["definition"], r["domain"], r["classes"], r["components"], r["compliance"], r["judged"]] + r["theorems"]
    names += r["needs"]["identity_only"] + r["needs"]["compliance"]
    for t in r["needs"]["identity_only"]:
        if t in r["needs"]["compliance"]: err(f"{t}: both identity-only and compliance")
    c = n["candidate"]; names += [c["clause"], c["decl"], c["grants"], c["superseded"]] + c["parts"] + c["theorems"]
    fw = n["forwarding"]; names += [fw["definition"], fw["directions"]] + fw["theorems"]
    if {c["expected"] for c in fw["controls"]} != {True, False}: err("forwarding controls need an accepted and a rejected case")
    for w in n["witnesses"]:
        if not w.get("forwarding"): err(f"{w['id']}: no forwarding verdict")
    on = [u["id"] for u in m["units"] if u["v02_clause"] == "R3keep"]
    if [r["unit"] for r in n["regression"]["units"]] != on: err("regression does not cover the R3keep units of SD-II-M")
    for r in n["regression"]["units"]:
        names.append(r["basis"])
        if not r.get("aspects") or not r.get("change"): err(f"{r['unit']}: no aspects or change")
        if r.get("review") not in REVIEW: err(f"{r['unit']}: review {r.get('review')}")
        if r["basis"].endswith("_differs") and "~tgt" not in r["aspects"]: err(f"{r['unit']}: a _differs basis needs a non-target aspect")
        if r["review"] == "ACCEPTED_VARIANT":
            if not r.get("basis_host"): err(f"{r['unit']}: a variant without its Host basis")
            else: names.append(r["basis_host"])
    b = n["regression"]["baseline"]; s = l["summary"]
    lv = [u["v01_level"] for u in m["units"]]
    want = {"denominator": s["denominator"], "definition_cover": len(m["units"]), "kettle_cover": s["kettle_core_entailed"],
            "kettle_denominator": s["kettle_denominator"], "historical": lv.count("historical"), "conditional": lv.count("conditional"),
            "kettle_historical_by_kettle_fact": s["kettle_historical_by_kettle_fact"]}
    for f, v in want.items():
        if b.get(f) != v: err(f"baseline {f}: {b.get(f)} is not {v}")
    for q in QUESTIONS:
        if not n["questions"].get(q): err(f"question {q} not answered")
    for f, st in n["fixes"].items():
        if st not in TASK: err(f"{f}: status {st}")
        if f not in doc: err(f"{DOC}: {f} not mentioned")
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
    print("ok: SD-II-N register consistent")
