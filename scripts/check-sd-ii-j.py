#!/usr/bin/env python3
"""SD-II-J register (docs/sd-ii-j-v1.md): evidence/sd-ii-j/joint.json.

  python3 scripts/check-sd-ii-j.py

Checked: every definition and theorem is declared and named in the report; the body
of the joint property names each of its parts, and the binding [Bind] ([BindRep], [BindObj]) does not use
the four parts it binds (R1req, R1resp, R3sem, R3int, R6c, R7j), so it is not one of
them renamed; a proposition that is not OPEN names a theorem; task statuses come
from the list and every task appears in the report.
"""
import importlib.util, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-j-v1.md"
BIND_FORBIDDEN = ["R1req", "R1resp", "R3sem", "R3int", "R6c", "R7j", "R1o", "R3s"]
STATUS = {"HOLDS", "CONDITIONAL", "REFUTED", "OPEN"}
TASK = {"DONE", "PARTIAL", "OPEN"}


def check(root=ROOT):
    errs = []; err = errs.append
    j = A.load(root, "evidence/sd-ii-j/joint.json")
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    names = []
    for g in j["guarantees"]:
        for d in [g["definition"]] + g["helpers"]:
            names.append(d)
            m, n = d.split(".", 1)
            t = ctx.vtext(m); b = E.body(t, n) if t else None
            if b is None: err(f"{g['id']}: definition {d} not found"); continue
            if d == g["definition"]:
                for w in g["parts"]:
                    if not re.search(r"\b" + re.escape(w) + r"\b", b): err(f"{g['id']}: {d} lacks part {w}")
            if n in ("Bind", "BindRep", "BindObj"):
                for w in BIND_FORBIDDEN:
                    if re.search(r"\b" + re.escape(w) + r"\b", b): err(f"{g['id']}: {d} mentions {w}")
    for p in j["propositions"]:
        if p["status"] not in STATUS: err(f"proposition {p['id']}: status {p['status']}")
        if p["status"] != "OPEN" and not p["theorems"]: err(f"proposition {p['id']}: no theorem")
        names += p["theorems"]
    for t, s in j["tasks"].items():
        if s not in TASK: err(f"{t}: status {s}")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    names += [c["theorem"] for c in j["normal_controls"]] + [c["theorem"] for c in j["reusable_lemmas"]]
    for n in names:
        if not ctx.declared(n): err(f"{n} is not declared")
        if n.split(".")[-1] not in doc: err(f"{DOC}: {n} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-J register consistent")
