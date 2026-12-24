#!/usr/bin/env python3
"""SD-II-B registers (docs/sd-ii-b-v1.md): evidence/sd-ii-b/{norms,applicability}.json.

  python3 scripts/check-sd-ii-b.py            check
  python3 scripts/check-sd-ii-b.py --write    rewrite the unit table and the numbers of the report
  python3 scripts/check-sd-ii-b.py --rfc DIR  also check every quotation against DIR/rfcNNNN.txt

Checked: the 54 units of SD-II-A, once each, with their titles; HOLDS exactly for the
controls; a unit out of scope is OUTSIDE; VIOLATED and CONDITIONAL only where SD-II-A
registers a fact supporting that kind of violation, and only for a requirement the unit
carries there; CONDITIONAL names the semantic parameters it assumes, OPEN the missing fact; norms and Rocq names exist; the report's table and numbers.
"""
import argparse, importlib.util, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii", os.path.join(HERE, "check-sd-ii.py"))
A = importlib.util.module_from_spec(_s); _s.loader.exec_module(A)
DOC = "docs/sd-ii-b-v1.md"
CLAUSES = {"R3": ["R3sem", "R3int", "R3dec_strict", "R3dec_live"], "R6": ["Gated"], "R7": ["Right"]}
RESULTS = ["VIOLATED", "CONDITIONAL", "OPEN", "OUTSIDE", "HOLDS"]
ROLES = ["PRESERVE", "PERMIT", "AUTHORITY", "INVALID", "DECISION"]
ASPECTS = ["R3-T", "R3-F", "R3-B", "R7"]


def table(units):
    rows = ["<!-- sd-ii-b-units:begin -->", "", "| 单元 | 要求与条款 | 方面 | 结果 | 理由 |", "| --- | --- | --- | --- | --- |"]
    for u in units:
        if u["result"] == "OUTSIDE": continue
        req = u["requirement"] if u["clause"] is None else f"{u['requirement']}：`{u['clause']}`"
        why = u["why"] + (f"（缺：{u['needs']}）" if u.get("needs") else "") + (f"（给定：{'、'.join(u['conditions'])}）" if u.get("conditions") else "")
        rows.append(f"| {u['id']} | {req} | {'、'.join(u['aspects']) or '—'} | `{u['result']}` | {why} |")
    return "\n".join(rows + ["", "<!-- sd-ii-b-units:end -->"])


def numbers(ap, norms):
    n = {r: sum(1 for u in ap["units"] if u["result"] == r) for r in RESULTS}
    for q in CLAUSES:
        for r in ("VIOLATED", "CONDITIONAL", "OPEN"):
            n[f"{q}.{r}"] = sum(1 for u in ap["units"] if u["requirement"] == q and u["result"] == r)
    n["norms"] = len(norms["norms"])
    return n


def check(root=ROOT, rfc=None):
    errs = []; err = errs.append
    norms = A.load(root, "evidence/sd-ii-b/norms.json")
    ap = A.load(root, "evidence/sd-ii-b/applicability.json")
    cov = {u["id"]: u for u in A.load(root, "evidence/sd-ii/coverage.json")["units"]}
    ctx = A.Ctx(root)
    ids = [x["id"] for x in norms["norms"]]
    if len(ids) != len(set(ids)): err("norms: duplicate id")
    texts = {}
    for x in norms["norms"]:
        if x["role"] not in ROLES: err(f"{x['id']}: role {x['role']}")
        if not x["aspects"] or not set(x["aspects"]) <= set(ASPECTS): err(f"{x['id']}: aspects")
        if rfc:
            if x["rfc"] not in texts:
                t = open(os.path.join(rfc, f"rfc{x['rfc']}.txt"), encoding="utf-8").read()
                texts[x["rfc"]] = " ".join(t.split())
            if " ".join(x["quote"].split()) not in texts[x["rfc"]]: err(f"{x['id']}: quotation not found in RFC {x['rfc']}")
    units = ap["units"]
    if [u["id"] for u in units] != list(cov): err("applicability: the units must be the 54 of SD-II-A, in order")
    for u in units:
        i = u["id"]; c = cov.get(i)
        if c is None: continue
        s = c["sd10"]["status"]; r = u["result"]; q = u["requirement"]
        if u["title"] != c["title"]: err(f"{i}: title differs")
        if r not in RESULTS: err(f"{i}: result {r}")
        if not u["why"]: err(f"{i}: no reason")
        if (r == "HOLDS") != (s == "CONTROL"): err(f"{i}: HOLDS exactly for the controls")
        if s == "OUT_OF_SCOPE" and r != "OUTSIDE": err(f"{i}: out of scope")
        if r in ("VIOLATED", "CONDITIONAL", "OPEN"):
            if u["clause"] not in CLAUSES.get(q, []): err(f"{i}: clause {u['clause']} is not one of {q}")
            if q not in c["requirements"]: err(f"{i}: SD-II-A does not register {q}")
        if r == "OUTSIDE" and set(c["requirements"]) & set(CLAUSES): err(f"{i}: SD-II-A registers R3, R6 or R7, so not OUTSIDE")
        if r in ("VIOLATED", "CONDITIONAL") and not c["facts"]["by_requirement"].get(q): err(f"{i}: {r} needs a fact supporting that violation")
        if (r == "OPEN") != bool(u.get("needs")): err(f"{i}: OPEN, and only OPEN, says what is needed")
        if (r == "CONDITIONAL") != bool(u.get("conditions")): err(f"{i}: CONDITIONAL, and only CONDITIONAL, names its parameters")
        for k in u.get("conditions", []):
            if k not in ap["conditions"]: err(f"{i}: no condition {k}")
        for k in u["norms"]:
            if k not in ids: err(f"{i}: no norm {k}")
    for k, ref in ap["witnesses"].items():
        if not ctx.declared(ref): err(f"witness {k}: {ref} is not declared")
    n = numbers(ap, norms)
    t = open(os.path.join(root, DOC), encoding="utf-8").read()
    if table(units) not in t: err(f"{DOC}: the unit table is stale (run --write)")
    for k, v in re.findall(r"<!-- n:([\w.\-]+) -->(\d+)<!-- /n -->", t):
        if n.get(k) != int(v): err(f"{DOC}: n:{k} is {v}, computed {n.get(k)}")
    return errs, n


def write(root=ROOT):
    ap = A.load(root, "evidence/sd-ii-b/applicability.json")
    n = numbers(ap, A.load(root, "evidence/sd-ii-b/norms.json"))
    p = os.path.join(root, DOC); t = open(p, encoding="utf-8").read()
    t = re.sub(r"<!-- sd-ii-b-units:begin -->.*?<!-- sd-ii-b-units:end -->", lambda _: table(ap["units"]), t, flags=re.S)
    t = re.sub(r"<!-- n:([\w.\-]+) -->\d+<!-- /n -->", lambda m: f"<!-- n:{m.group(1)} -->{n[m.group(1)]}<!-- /n -->", t)
    open(p, "w", encoding="utf-8").write(t)


if __name__ == "__main__":
    a = argparse.ArgumentParser(); a.add_argument("--write", action="store_true"); a.add_argument("--rfc")
    a = a.parse_args()
    if a.write: write()
    errs, n = check(rfc=a.rfc)
    for e in errs: print("error:", e)
    if errs: sys.exit(1)
    print("ok: SD-II-B registers consistent", n)
