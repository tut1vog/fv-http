#!/usr/bin/env python3
"""SD-II-L register (docs/sd-ii-l-v1.md): evidence/sd-ii-l/correspondence.json.

  python3 scripts/check-sd-ii-l.py

Checked: the units are exactly the units SD-II-K registers as entailed by DCore, in order,
with their Kettle sources and SD-II-K evidence level; every level is declared; a historical
or conditional unit names core and mechanism facts registered in evidence/eval/evidence.json
(the sources of the core facts recomputed, and whether one is a Kettle source), frozen claims
of the same phenomenon, the representation assumptions it uses, a fact predicate, and
theorems that include an implication (*_core), a member (*_inhabited) and the joint-run
control (*_not_h1); a conditional unit lists what is missing; the trusted base, the
consequence register and the normal-behaviour limit are present; the summary is recomputed; every theorem and predicate is declared and named in the report; every task
appears in the report.
"""
import importlib.util, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-l-v1.md"
TASK = {"DONE", "PARTIAL", "OPEN"}


def check(root=ROOT):
    errs = []; err = errs.append
    j = A.load(root, "evidence/sd-ii-l/correspondence.json")
    k = A.load(root, "evidence/sd-ii-k/history.json")
    ev = {f["id"]: f for f in A.load(root, "evidence/eval/evidence.json")["facts"]}
    cl = {c["id"]: c for c in A.load(root, "evidence/eval/claims.json")["claims"]}
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    ent = [u for u in k["units"] if u["core"] == "ENTAILED"]
    if [u["id"] for u in j["units"]] != [u["id"] for u in ent]: err("units are not the DCore entailments of SD-II-K in order")
    names = []
    for u, p in zip(j["units"], ent):
        i = u["id"]
        if u["kettle"] != p["kettle"]: err(f"{i}: kettle sources differ from SD-II-K")
        if u["sd_ii_k_level"] != p["evidence_level"]: err(f"{i}: SD-II-K level differs")
        if u["level"] not in j["levels"]: err(f"{i}: level {u['level']}")
        names += u.get("theorems", [])
        if u["level"] not in ("historical", "conditional"): continue
        fs = u.get("core_facts") or []
        if not fs: err(f"{i}: {u['level']} without core facts")
        if any(f not in ev for f in fs + u.get("mechanism_facts", [])): err(f"{i}: unregistered fact"); continue
        for c in u.get("claims", []):
            if cl.get(c, {}).get("phenomenon") != i: err(f"{i}: claim {c} is not a frozen claim of the unit")
        if not u.get("representation"): err(f"{i}: no representation assumptions")
        if u["level"] == "conditional" and not u.get("missing"): err(f"{i}: conditional without what is missing")
        src = sorted({ev[f]["source"] for f in fs})
        if u["fact_sources"] != src: err(f"{i}: fact sources differ from evidence.json")
        if u["kettle_fact"] != any(s in u["kettle"] for s in src): err(f"{i}: kettle_fact differs")
        th = [t.split(".")[-1] for t in u["theorems"]]
        for suf in ("_core", "_inhabited", "_not_h1"):
            if not any(t.endswith(suf) for t in th): err(f"{i}: historical without a {suf} theorem")
        names.append(u["fact_predicate"])
    for k in ("trusted_base", "consequences", "normal_behaviour"):
        if not j.get(k): err(f"no {k}")
    hs = [u for u in j["units"] if u["level"] in ("historical", "conditional")]
    if {c["unit"] for c in j["consequences"]["items"]} != {u["id"] for u in hs}: err("consequences do not cover the historical and conditional units")
    ku = [u for u in j["units"] if u["kettle"]]
    L = lambda us, v: sum(1 for u in us if u["level"] == v)
    want = {"core_entailed": len(j["units"]), "kettle_core_entailed": len(ku),
            "event_types": len({u["fact_predicate"] for u in hs}), "general_implication_units": len(hs),
            "kettle_historical_by_kettle_fact": sum(1 for u in ku if u["level"] == "historical" and u["kettle_fact"])}
    for v in j["levels"]: want[v] = L(j["units"], v); want["kettle_" + v] = L(ku, v)
    for x, v in want.items():
        if j["summary"].get(x) != v: err(f"summary {x}: {j['summary'].get(x)} != {v}")
    names += [a["witness"] for a in j["audit"]]
    for t, s in j["tasks"].items():
        if s not in TASK: err(f"{t}: status {s}")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    for n in sorted(set(names)):
        if not ctx.declared(n): err(f"{n} is not declared")
        if n.split(".")[-1] not in doc: err(f"{DOC}: {n} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-L register consistent")
