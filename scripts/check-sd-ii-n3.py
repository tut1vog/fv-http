#!/usr/bin/env python3
"""SD-II-N third round register (docs/sd-ii-n-v3.md): evidence/sd-ii-n/source.json.

  python3 scripts/check-sd-ii-n3.py

Checked: every spurious record names the well-formedness part it breaks, and that part is one of
[WFrec]; the four kinds of SMCore.r1p_violation are all listed; the response cases are the three of
SMCore.r7p_violation3; every obligation names a task; the regression keeps the strict and
conditional units of evidence/sd-ii-m/core.json, and its baseline is the counts of that register
and of evidence/sd-ii-l; all five review questions are answered; every theorem and definition is
declared and named in the report; every task and obligation appears in the report; every review finding has a status and theorems.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-n-v3.md"
TASK = {"DONE", "PARTIAL", "OPEN"}
KINDS = {"extra", "start", "over", "short"}
CASES = ["orphan", "unattributed", "misdelivered"]
QUESTIONS = ["improved", "new_meaning", "normal_behaviour", "historical", "hs"]
FINDING = {"ADDRESSED", "PARTIAL", "OPEN"}


def check(root=ROOT):
    errs = []; err = errs.append
    n = A.load(root, "evidence/sd-ii-n/source.json")
    m = A.load(root, "evidence/sd-ii-m/core.json")
    l = A.load(root, "evidence/sd-ii-l/correspondence.json")
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    rec = n["record"]; names = [rec["wf"], rec["hf_nonempty"]] + rec["parts"]
    b = n["boundary"]; names += b["theorems"] + [f["fact"] for f in b["facts"]]
    if {k["kind"] for k in n["r1p_kinds"]} != KINDS: err("r1p kinds are not the four of r1p_violation")
    for s in n["spurious"]:
        if s["broken"] not in rec["parts"]: err(f"{s['id']}: {s['broken']} is not a part of the record")
        names.append(s["theorem"])
    lr = n["last_read"]; names += [lr["decision"], lr["hf"], lr["candidate"]] + lr["theorems"]
    rs = n["responses"]; names += [rs["parts"], rs["contrapositive"], rs["premise"], rs["converse_fails"]]
    cn = n["conn"]; names += cn["refusal"]["theorems"] + cn["states"]["theorems"] + cn["states"]["hf"]
    ro = cn["reading_on"]; names += [ro["allowed"], ro["occurred"]] + ro["unsafe_state"]
    for f in n["findings"]:
        if f["status"] not in FINDING: err(f"{f['id']}: status {f['status']}")
        if not f["theorems"]: err(f"{f['id']}: no theorem")
        if f["id"].split("-")[-1] not in doc: err(f"{DOC}: {f['id']} not mentioned")
        names += f["theorems"]
    if [c["case"] for c in rs["cases"]] != CASES: err("response cases are not the three of r7p_violation3")
    for c in rs["cases"]:
        names.append(c["theorem"]); names += [c["control"]] if c.get("control") else []
        if not c.get("verdict"): err(f"{c['case']}: no verdict")
    for o in n["obligations"]:
        if not o.get("task") or not o.get("text"): err(f"{o['id']}: no task or text")
        if o["id"] not in doc: err(f"{DOC}: {o['id']} not mentioned")
    want_units = [u["id"] for u in m["units"] if u["v01_level"] in ("historical", "conditional")]
    got = n["regression"]["units"]
    if [u["unit"] for u in got] != want_units: err("regression does not keep the strict and conditional units of SD-II-M")
    lv = {u["id"]: u["v01_level"] for u in m["units"]}
    for u in got:
        names.append(u["basis"])
        if lv.get(u["unit"]) != u["level"]: err(f"{u['unit']}: level {u['level']} is not {lv.get(u['unit'])}")
    bl = n["regression"]["baseline"]; sm = l["summary"]; lvs = [u["v01_level"] for u in m["units"]]
    want = {"denominator": sm["denominator"], "definition_cover": len(m["units"]), "kettle_cover": sm["kettle_core_entailed"],
            "kettle_denominator": sm["kettle_denominator"], "historical": lvs.count("historical"), "conditional": lvs.count("conditional"),
            "kettle_historical_by_kettle_fact": sm["kettle_historical_by_kettle_fact"]}
    for f, v in want.items():
        if bl.get(f) != v: err(f"baseline {f}: {bl.get(f)} is not {v}")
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
    print("ok: SD-II-N third round register consistent")
