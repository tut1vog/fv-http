#!/usr/bin/env python3
"""SD-II-O first round register (docs/sd-ii-o-v1.md): evidence/sd-ii-o/events.json.

  python3 scripts/check-sd-ii-o.py

Checked: the four entry kinds of HF (Took, Refused, the drain, Idled) each have a theorem; the four
controls the review asked for are all there, each with a theorem; the regression keeps the strict
and conditional units of evidence/sd-ii-m/core.json at their levels, and a unit that is not migrated
says why; every obligation names a task and appears in the report; all five review questions are
answered; every task has a status and appears in the report; every theorem and definition is
declared and named in the report.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-o-v1.md"
TASK = {"DONE", "PARTIAL", "OPEN"}
ENTRIES = ["Took", "Refused", "drain", "Idled"]
CONTROLS = ["pipeline", "refuse_drain", "early_close", "idle_408"]
QUESTIONS = ["improved", "new_meaning", "normal_behaviour", "historical", "hs"]


def check(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, "evidence/sd-ii-o/events.json")
    m = A.load(root, "evidence/sd-ii-m/core.json")
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    rp = o["representation"]
    names = [rp["trace"], rp["label"]] + rp["faithful"] + list(rp["records"].values()) + rp["theorems"]
    if [e["entry"] for e in o["entries"]] != ENTRIES: err("entries are not the four of HF")
    names += [e["theorem"] for e in o["entries"]]
    for c in o["candidates"]:
        names.append(c["definition"]); names += [c["embed"]] if c.get("embed") else []
    if [c["id"] for c in o["controls"]] != CONTROLS: err("controls are not the four the review asked for")
    for c in o["controls"]:
        names.append(c["theorem"]); names += [c["joint"]] if c.get("joint") else []
        if not c.get("verdict"): err(f"{c['id']}: no verdict")
    rs = o["responses"]; names += [rs["order"], rs["after"], rs["judgment"]["theorem"]]
    want = [u["id"] for u in m["units"] if u["v01_level"] in ("historical", "conditional")]
    got = o["regression"]["units"]
    if [u["unit"] for u in got] != want: err("regression does not keep the strict and conditional units of SD-II-M")
    lv = {u["id"]: u["v01_level"] for u in m["units"]}
    for u in got:
        names.append(u["basis"])
        if lv.get(u["unit"]) != u["level"]: err(f"{u['unit']}: level {u['level']} is not {lv.get(u['unit'])}")
        if not u["migrated"] and not u.get("reason"): err(f"{u['unit']}: not migrated and no reason")
    for ob in o["obligations"]:
        if not ob.get("task") or not ob.get("text"): err(f"{ob['id']}: no task or text")
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    for q in QUESTIONS:
        if not o["questions"].get(q): err(f"question {q} not answered")
    for t, st in o["tasks"].items():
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
    print("ok: SD-II-O first round register consistent")
