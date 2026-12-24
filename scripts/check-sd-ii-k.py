#!/usr/bin/env python3
"""SD-II-K register (docs/sd-ii-k-v1.md): evidence/sd-ii-k/history.json.

  python3 scripts/check-sd-ii-k.py

Checked: the units are the 54 of the frozen benchmark, in order; their SD 1.0 status and
definition level are those of evidence/sd-ii/coverage.json; their sources and Kettle
sources are recomputed from the frozen claims; every status comes from the declared
levels; the summary counts are recomputed from the units; every theorem is declared and
named in the report; an entailment carries its evidence level and premises and is not
claimed as a historical entailment; no source published before the freeze is held out; every task appears in the report.
"""
import importlib.util, json, os, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii_e", os.path.join(HERE, "check-sd-ii-e.py"))
E = importlib.util.module_from_spec(_s); _s.loader.exec_module(E)
A = E.A
DOC = "docs/sd-ii-k-v1.md"
TASK = {"DONE", "PARTIAL", "OPEN"}


def check(root=ROOT):
    errs = []; err = errs.append
    j = A.load(root, "evidence/sd-ii-k/history.json")
    b = A.load(root, "evidence/eval/benchmark.json")
    cl = {c["id"]: c for c in A.load(root, "evidence/eval/claims.json")["claims"]}
    cov = {u["id"]: u for u in A.load(root, "evidence/sd-ii/coverage.json")["units"]}
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    ket = {s["id"] for s in j["kettle_sources"] if s["in_benchmark"]}
    levels = set(j["levels"]) | {"OUT_OF_SCOPE"}
    ids = [p["id"] for p in b["phenomena"]]
    if [u["id"] for u in j["units"]] != ids: err("units are not the frozen phenomena in order")
    names = []
    for p, u in zip(b["phenomena"], j["units"]):
        i = p["id"]; c = cov.get(i)
        if c is None: err(f"{i}: not in coverage.json"); continue
        if u["sd10_status"] != c["sd10"]["status"]: err(f"{i}: sd10_status differs from coverage.json")
        if u.get("sd10_definition") != c["sd10"].get("definition"): err(f"{i}: sd10_definition differs from coverage.json")
        ss = sorted({cl[x]["source"] for x in p["claims"] if x in cl})
        if u["sources"] != ss: err(f"{i}: sources differ from the frozen claims")
        if u["kettle"] != sorted(ket & set(ss)): err(f"{i}: kettle sources differ")
        for k in ("sh1", "core"):
            if u[k] not in levels: err(f"{i}: {k} {u[k]}")
        if u.get("deficiency") is not None and u["deficiency"] not in j["deficiency_kinds"]: err(f"{i}: deficiency {u['deficiency']}")
        if u["sh1"] == "ENTAILED":
            if not u["theorems"]: err(f"{i}: ENTAILED without a theorem")
            if u.get("evidence_level") not in j["evidence_levels"]: err(f"{i}: ENTAILED without an evidence level")
            if u.get("evidence_level") == "historical": err(f"{i}: historical entailment is not claimed in this round")
            if not u.get("premises"): err(f"{i}: ENTAILED without premises")
        names += u["theorems"]
    main = [u for u in j["units"] if u["sd10_status"] not in ("OUT_OF_SCOPE", "CONTROL")]
    km = [u for u in main if u["kettle"]]
    cnt = lambda L, k: dict(Counter(x[k] for x in L))
    want = {"main": len(main), "kettle_main": len(km), "sd10_definition": cnt(main, "sd10_definition"), "sh1": cnt(main, "sh1"),
            "core": cnt(main, "core"),
            "sh1_entailed_by_evidence_level": cnt([u for u in main if u["sh1"] == "ENTAILED"], "evidence_level"), "kettle_sd10_definition": cnt(km, "sd10_definition"), "kettle_sh1": cnt(km, "sh1"), "kettle_core": cnt(km, "core")}
    for k, v in want.items():
        if j["summary"].get(k) != v: err(f"summary {k}: {j['summary'].get(k)} != {v}")
    for s in j["kettle_sources"]:
        if s.get("material") == "held_out" and s["published"] < "2026-12-22": err(f"{s['id']}: published before the freeze, not held out")
    names += [t["theorem"] for t in j["third_class"]] + [c["theorem"] for c in j["controls"]]
    names += [j["core_candidate"]["definition"]] + j["core_candidate"]["theorems"]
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
    print("ok: SD-II-K register consistent")
