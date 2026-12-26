#!/usr/bin/env python3
"""SD-II-O first round register (docs/sd-ii-o-v1.md): evidence/sd-ii-o/events.json.

  python3 scripts/check-sd-ii-o.py

Checked: the four entry kinds of HF (Took, Refused, the drain, Idled) each have a theorem; the four
controls the review asked for are all there, each with a theorem; the regression keeps the strict
and conditional units of evidence/sd-ii-m/core.json at their levels, and a unit that is not migrated
says why; every obligation names a task and appears in the report; all five review questions are
answered; every task has a status and appears in the report; every theorem and definition is
declared and named in the report.

The second round's register (docs/sd-ii-o-v2.md, evidence/sd-ii-o/round2.json) is checked the same
way: every theorem and definition is declared and named in its report, every obligation and task
is in the report with a status, and all five questions are answered.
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
        if c.get("run") not in ("server", "joint"): err(f"{c['id']}: run is neither server nor joint")
        if not c.get("level") or not c.get("proved") or "not_proved" not in c: err(f"{c['id']}: proof level not stated")
    rs = o["responses"]; j = rs["judgment"]
    names += [rs["order"], rs["after"], j["theorem"], j["contrast"], j["kind"]] + [rs["instance"][k] for k in ("values", "same", "swap")]
    if j.get("verdict") == "ALLOWED": err("408 judgment not limited to the current candidates")
    for f in o.get("findings", []):
        names += f["theorems"]
        if f["id"] not in doc: err(f"{DOC}: {f['id']} not mentioned")
    want = [u["id"] for u in m["units"] if u["v01_level"] in ("historical", "conditional")]
    got = o["regression"]["units"]
    if [u["unit"] for u in got] != want: err("regression does not keep the strict and conditional units of SD-II-M")
    lv = {u["id"]: u["v01_level"] for u in m["units"]}
    for u in got:
        names.append(u["basis"])
        if lv.get(u["unit"]) != u["level"]: err(f"{u['unit']}: level {u['level']} is not {lv.get(u['unit'])}")
        if not u["migrated"] and not u.get("reason"): err(f"{u['unit']}: not migrated and no reason")
        if u["migrated"] and u.get("hf_correspondence") is not False: err(f"{u['unit']}: migration not marked as mathematical only")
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


DOC2 = "docs/sd-ii-o-v2.md"
DOC3 = "docs/sd-ii-o-v3.md"
J3 = "evidence/sd-ii-o/round2b.json"
DOC4 = "docs/sd-ii-o-v4.md"
J4 = "evidence/sd-ii-o/round3.json"
DOC5 = "docs/sd-ii-o-final.md"
J5 = "evidence/sd-ii-o/final.json"


def names_of(x):
    if isinstance(x, str): return [x] if x.startswith(("SOWrite.", "SORead.", "SOEvent.", "SOCtl.", "SOEarly.", "SOHist.", "SOResp.", "SONs.", "SOFour.")) else []
    if isinstance(x, list): return [n for y in x for n in names_of(y)]
    if isinstance(x, dict): return [n for y in x.values() for n in names_of(y)]
    return []


def check2(root=ROOT):
    errs = []; err = errs.append
    o = A.load(root, "evidence/sd-ii-o/round2.json")
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC2), encoding="utf-8").read()
    for x in sorted(set(names_of(o["writer"]) + names_of(o["responses"]) + names_of(o.get("early", {})) + names_of(o.get("history", {})))):
        if not ctx.declared(x): err(f"{x} is not declared")
        if x.split(".")[-1] not in doc: err(f"{DOC2}: {x} not mentioned")
    for ob in o["obligations"]:
        if ob.get("status") not in ("OPEN", "PARTIAL", "DONE"): err(f"{ob['id']}: status {ob.get('status')}")
        if ob["id"] not in doc: err(f"{DOC2}: {ob['id']} not mentioned")
    for q in QUESTIONS:
        if not o["questions"].get(q): err(f"round 2: question {q} not answered")
    for t, st in o["tasks"].items():
        if st not in TASK: err(f"round 2: {t}: status {st}")
        if t not in doc: err(f"{DOC2}: {t} not mentioned")
    return errs


def check3(root=ROOT):
    """Round 2, part 2: the same rules on round2b.json and its report."""
    errs = []; err = errs.append
    o = A.load(root, J3)
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC3), encoding="utf-8").read()
    if o.get("report") != DOC3: err(f"round 2b: report is not {DOC3}")
    for x in sorted(set(names_of({k: v for k, v in o.items() if k not in ("obligations", "questions", "tasks")}))):
        if not ctx.declared(x): err(f"{x} is not declared")
        if x.split(".")[-1] not in doc: err(f"{DOC3}: {x} not mentioned")
    for ob in o["obligations"]:
        if ob.get("status") not in ("OPEN", "PARTIAL", "DONE"): err(f"{ob['id']}: status {ob.get('status')}")
        if ob.get("priority") not in ("P0", "P1"): err(f"{ob['id']}: priority {ob.get('priority')}")
        if ob["id"] not in doc: err(f"{DOC3}: {ob['id']} not mentioned")
    for q in QUESTIONS:
        if not o["questions"].get(q): err(f"round 2b: question {q} not answered")
    for t, st in o["tasks"].items():
        if st not in TASK: err(f"round 2b: {t}: status {st}")
        if t not in doc: err(f"{DOC3}: {t} not mentioned")
    # F113: the strengthened candidate states what it implies, where it holds and its controls
    sv = o.get("strengthened", {})
    for key in ("definition", "implies", "holds", "controls"):
        if not sv.get(key): err(f"round 2b: strengthened: {key} missing")
    if "SORead.InstAttribV" not in o.get("verdict", {}).get("InstAttribRV", "") and "InstAttribV" not in o.get("verdict", {}):
        err("round 2b: verdict on InstAttribV missing")
    return errs


def check4(root=ROOT):
    """Round 3: O-O2-3 without Steady."""
    errs = []; err = errs.append
    o = A.load(root, J4)
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC4), encoding="utf-8").read()
    if o.get("report") != DOC4: err(f"round 3: report is not {DOC4}")
    for x in sorted(set(names_of({k: v for k, v in o.items() if k not in ("obligations", "questions", "tasks")}))):
        if not ctx.declared(x): err(f"{x} is not declared")
        if x.split(".")[-1] not in doc: err(f"{DOC4}: {x} not mentioned")
    for ob in o["obligations"]:
        if ob.get("status") not in ("OPEN", "PARTIAL", "DONE"): err(f"{ob['id']}: status {ob.get('status')}")
        if ob.get("priority") not in ("P0", "P1"): err(f"{ob['id']}: priority {ob.get('priority')}")
        if ob["id"] not in doc: err(f"{DOC4}: {ob['id']} not mentioned")
    for q in QUESTIONS:
        if not o["questions"].get(q): err(f"round 3: question {q} not answered")
    for t, st in o["tasks"].items():
        if st not in TASK: err(f"round 3: {t}: status {st}")
        if t not in doc: err(f"{DOC4}: {t} not mentioned")
    if any("Steady" in x for x in o["theorem"].get("premises", [])): err("round 3: Steady among the premises")
    if o["theorem"].get("main") != "SONs.local_obligations_rv": err("round 3: the main guarantee is not local_obligations_rv")
    if not o.get("verdict", {}).get("BodyAgrees"): err("round 3: verdict on BodyAgrees missing")
    return errs


def check5(root=ROOT):
    """SD-II-O-FINAL: the candidate on one execution, the obligations and what blocks RC."""
    errs = []; err = errs.append
    o = A.load(root, J5)
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC5), encoding="utf-8").read()
    if o.get("report") != DOC5: err(f"final: report is not {DOC5}")
    for x in sorted(set(names_of({k: v for k, v in o.items() if k not in ("obligations", "questions", "tasks")}))):
        if not ctx.declared(x): err(f"{x} is not declared")
        if x.split(".")[-1] not in doc: err(f"{DOC5}: {x} not mentioned")
    for key in ("request", "semantic", "attribution", "same_execution", "domain", "undecided"):
        if not o["candidate"].get(key): err(f"final: candidate {key} missing")
    for bad in ("Keeps", "BodyAgrees", "Steady"):
        if bad in o["candidate"]["domain"].split(";")[0]: err(f"final: {bad} in the domain")
    for ob in o["obligations"]:
        if ob.get("status") not in ("OPEN", "PARTIAL", "DONE"): err(f"{ob['id']}: status {ob.get('status')}")
        if ob.get("priority") not in ("P0", "P1"): err(f"{ob['id']}: priority {ob.get('priority')}")
        if not isinstance(ob.get("blocking"), bool): err(f"{ob['id']}: blocking not stated")
        if ob["id"] not in doc: err(f"{DOC5}: {ob['id']} not mentioned")
    for q in QUESTIONS:
        if not o["questions"].get(q): err(f"final: question {q} not answered")
    for t, st in o["tasks"].items():
        if st not in TASK: err(f"final: {t}: status {st}")
        if t not in doc: err(f"{DOC5}: {t} not mentioned")
    return errs


if __name__ == "__main__":
    e = check() + check2() + check3() + check4() + check5()
    for x in e: print("error:", x)
    if e: sys.exit(1)
    print("ok: SD-II-O first and second round registers consistent")
