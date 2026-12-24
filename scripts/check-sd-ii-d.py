#!/usr/bin/env python3
"""SD-II-D register (docs/sd-ii-d-v1.md): evidence/sd-ii-d/joint.json.

  python3 scripts/check-sd-ii-d.py

Checked: the clauses are exactly those of H1Integrity, each with a status and theorems;
a clause that is not HOLDS names a registered condition; every theorem and definition is
declared; every witness fails a part of r7_of_parts or none; every condition and every
theorem appears in the report.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii", os.path.join(HERE, "check-sd-ii.py"))
A = importlib.util.module_from_spec(_s); _s.loader.exec_module(A)
DOC = "docs/sd-ii-d-v1.md"
CLAUSES = ["ADMIT", "R1req", "R1resp", "R3plus_live", "R6", "R7"]
STATUS = {"HOLDS", "IFF", "OPEN"}
PARTS = {"WF", "R1req", "R1resp", "ServerOrder", "ClientFinal"}


def check(root=ROOT):
    errs = []; err = errs.append
    j = A.load(root, "evidence/sd-ii-d/joint.json")
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    names = [j["property"], j["domain"]] + j["answer_theorems"]
    if [c["id"] for c in j["clauses"]] != CLAUSES: err("clauses must be " + ", ".join(CLAUSES))
    if j["answer"] not in ("HOLDS", "CONDITIONAL", "FAILS", "OPEN"): err(f"answer {j['answer']}")
    for c in j["clauses"]:
        if c["status"] not in STATUS: err(f"{c['id']}: status {c['status']}")
        if c["status"] != "HOLDS" and c.get("condition") not in j["conditions"]: err(f"{c['id']}: names no registered condition")
        if not c["theorems"]: err(f"{c['id']}: no theorem")
        names += [c["definition"]] + c["theorems"]
    if j["answer"] == "HOLDS" and any(c["status"] != "HOLDS" for c in j["clauses"]): err("answer HOLDS with a clause that is not")
    for w in j["witnesses"]:
        if w["fails"] is not None and w["fails"] not in PARTS: err(f"{w['theorem']}: fails {w['fails']}")
        names.append(w["theorem"])
    for n in names:
        if not ctx.declared(n): err(f"{n} is not declared")
        if n.split(".")[-1] not in doc: err(f"{DOC}: {n} not mentioned")
    for k in j["conditions"]:
        if f"**{k} " not in doc: err(f"{DOC}: condition {k} not listed")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-D register consistent")
