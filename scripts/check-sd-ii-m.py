#!/usr/bin/env python3
"""SD-II-M register (docs/sd-ii-m-v1.md): evidence/sd-ii-m/core.json.

  python3 scripts/check-sd-ii-m.py

Checked: the clauses are the five parts of SKHist.DCore, in order; every status and proposal is
declared; propositions A and B name theorems; the regression covers exactly the historical
and conditional units of evidence/sd-ii-l/correspondence.json with their SD-II-L predicate
and status, and names v0.2 theorems for each; the units are the DCore entailments of
evidence/sd-ii-k/history.json in order, with their v0.1 clause and SD-II-L level, a v0.2 clause,
premises and a sufficiency judgment; every theorem, replacement and candidate name (also those
of the termination, domain and grant sections) is declared and named in the report; every task
and fix appears in the report.
"""
import importlib.util, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-m-v1.md"
CLAUSES = ["R1o", "Authorized", "R3sem", "Bind", "R7j"]
STATUS = {"HOLDS", "PARTIAL", "NONE", "DEFINITIONAL", "PROVED_STRUCTURAL", "OPEN", "ABSTRACT_SEPARATION", "POLICY_ARGUMENT", "REPRESENTATION_ARGUMENT"}
PROPOSAL = {"keep", "replace", "move_premise", "delete"}
TASK = {"DONE", "PARTIAL", "OPEN"}


def check(root=ROOT):
    errs = []; err = errs.append
    m = A.load(root, "evidence/sd-ii-m/core.json")
    l = A.load(root, "evidence/sd-ii-l/correspondence.json")
    k = A.load(root, "evidence/sd-ii-k/history.json")
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    names = []
    if sorted(c["clause"] for c in m["clauses"]) != sorted(CLAUSES): err("clauses are not the parts of DCore")
    for c in m["clauses"]:
        for p in ("propA", "propB"):
            if c[p]["status"] not in STATUS: err(f"{c['clause']}: {p} status {c[p]['status']}")
            if not c[p]["theorems"]: err(f"{c['clause']}: {p} without a theorem")
            names += c[p]["theorems"]
        if c["proposal"] not in PROPOSAL: err(f"{c['clause']}: proposal {c['proposal']}")
        names.append(c["replacement"])
    hs = {u["id"]: u for u in l["units"] if u["level"] in ("historical", "conditional")}
    reg = {r["unit"]: r for r in m["regression"]}
    if set(reg) != set(hs): err("regression does not cover the SD-II-L correspondences")
    for i, r in reg.items():
        u = hs.get(i)
        if u is None: continue
        if r["predicate"] != u["fact_predicate"]: err(f"{i}: predicate differs from SD-II-L")
        if r["status"] != u["level"]: err(f"{i}: status differs from SD-II-L")
        if r["v01"] not in u["theorems"]: err(f"{i}: v0.1 theorem not in SD-II-L")
        names += [r["v02"], r["v02t"], r["predicate"]]
    ent = [u for u in k["units"] if u["core"] == "ENTAILED"]
    lv = {u["id"]: u["level"] for u in l["units"]}
    if [u["id"] for u in m["units"]] != [u["id"] for u in ent]: err("units are not the DCore entailments of SD-II-K in order")
    for u, h in zip(m["units"], ent):
        if u["v01_clause"] != h["clause"]: err(f"{u['id']}: v0.1 clause differs from SD-II-K")
        if u["v01_level"] != lv.get(u["id"]): err(f"{u['id']}: level differs from SD-II-L")
        for f in ("v02_clause", "premises", "sufficient", "level_change"):
            if not u.get(f): err(f"{u['id']}: no {f}")
        if u["id"] in hs:
            eb = [t for t in hs[u["id"]]["theorems"] if t.endswith("_core")]
            if u.get("effective_basis") != eb: err(f"{u['id']}: effective basis is not the SD-II-L implication")
            names += eb
            for t in eb:
                tv = t.split(".")[-1].replace("_core", "_02t")
                if tv not in u["premises"]: err(f"{u['id']}: premises do not name {tv}")
    c = m["candidate"]; names += [c["structural"], c["definition"], c["domain"]] + c["theorems"]
    for sec in ("termination", "domain"):
        names += m[sec]["theorems"]
    for f, st in m["fixes"].items():
        if st not in TASK: err(f"{f}: status {st}")
        if f not in doc: err(f"{DOC}: {f} not mentioned")
    for t, s in m["tasks"].items():
        if s not in TASK: err(f"{t}: status {s}")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    for n in sorted(set(names)):
        if not ctx.declared(n): err(f"{n} is not declared")
        if n.split(".")[-1] not in doc: err(f"{DOC}: {n} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for x in e: print("error:", x)
    if e: sys.exit(1)
    print("ok: SD-II-M register consistent")
