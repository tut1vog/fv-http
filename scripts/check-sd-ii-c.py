#!/usr/bin/env python3
"""SD-II-C register (docs/sd-ii-c-v1.md): evidence/sd-ii-c/reeval.json.

  python3 scripts/check-sd-ii-c.py          check
  python3 scripts/check-sd-ii-c.py --write  rewrite the table and the numbers of the report

Checked: every unit is a unit of SD-II-B, once, and `before` is its SD-II-B result;
`after` is a registered result; HOLDS exactly for the controls; VIOLATED has no
remaining parameter, CONDITIONAL has one; resolved and remaining parameters are
SD-II-B's or P-ADMIT, P-CANON (SDII-F11, F12), and a parameter is not both; a VIOLATED or CONDITIONAL unit has a fact
supporting that violation in SD-II-A; every theorem is declared; the report.
"""
import argparse, importlib.util, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii", os.path.join(HERE, "check-sd-ii.py"))
A = importlib.util.module_from_spec(_s); _s.loader.exec_module(A)
DOC = "docs/sd-ii-c-v1.md"
RESULTS = ["VIOLATED", "CONDITIONAL", "OPEN", "HOLDS"]
NEW = {"P-ADMIT", "P-CANON"}       # parameters introduced after the review of PR #625 (SDII-F11, F12)


def table(units):
    rows = ["<!-- sd-ii-c-units:begin -->", "", "| 单元 | SD-II-B | SD-II-C | 条款 | 已固定 | 仍待给定 | 理由 |", "| --- | --- | --- | --- | --- | --- | --- |"]
    for u in units:
        rows.append(f"| {u['id']} | `{u['before']}` | `{u['after']}` | {'`'+u['clause']+'`' if u['clause'] else '—'} | "
                    f"{'、'.join(u['resolved']) or '—'} | {'、'.join(u['remaining']) or '—'} | {u['why']} |")
    return "\n".join(rows + ["", "<!-- sd-ii-c-units:end -->"])


def numbers(rv):
    n = {r: sum(1 for u in rv["units"] if u["after"] == r) for r in RESULTS}
    n["units"] = len(rv["units"])
    n["freed"] = sum(1 for u in rv["units"] if u["before"] == "CONDITIONAL" and u["after"] == "VIOLATED")
    return n


def check(root=ROOT):
    errs = []; err = errs.append
    rv = A.load(root, "evidence/sd-ii-c/reeval.json")
    ap = {u["id"]: u for u in A.load(root, "evidence/sd-ii-b/applicability.json")["units"]}
    conds = set(A.load(root, "evidence/sd-ii-b/applicability.json")["conditions"]) | NEW
    cov = {u["id"]: u for u in A.load(root, "evidence/sd-ii/coverage.json")["units"]}
    ctx = A.Ctx(root)
    ids = [u["id"] for u in rv["units"]]
    if len(ids) != len(set(ids)): err("reeval: a unit twice")
    if set(rv["parameters"]) != conds: err("reeval: parameters must be SD-II-B's conditions and P-ADMIT, P-CANON")
    for u in rv["units"]:
        i = u["id"]; b = ap.get(i)
        if b is None: err(f"{i}: not a unit of SD-II-B"); continue
        if u["before"] != b["result"]: err(f"{i}: before must be {b['result']}")
        r = u["after"]
        if r not in RESULTS: err(f"{i}: after {r}")
        if (r == "HOLDS") != (cov[i]["sd10"]["status"] == "CONTROL"): err(f"{i}: HOLDS exactly for the controls")
        if r == "VIOLATED" and u["remaining"]: err(f"{i}: VIOLATED leaves no parameter")
        if r == "CONDITIONAL" and not u["remaining"]: err(f"{i}: CONDITIONAL names a remaining parameter")
        for k in u["resolved"] + u["remaining"]:
            if k not in conds: err(f"{i}: no parameter {k}")
        if set(u["resolved"]) & set(u["remaining"]): err(f"{i}: a parameter both resolved and remaining")
        if r in ("VIOLATED", "CONDITIONAL"):
            q = b["requirement"]
            if not cov[i]["facts"]["by_requirement"].get(q): err(f"{i}: {r} needs a fact supporting that violation")
        if r in ("VIOLATED", "HOLDS") and not u["theorems"]: err(f"{i}: {r} names its theorems")
        for t in u["theorems"]:
            if not ctx.declared(t): err(f"{i}: {t} is not declared")
        if not u["why"]: err(f"{i}: no reason")
    n = numbers(rv)
    t = open(os.path.join(root, DOC), encoding="utf-8").read()
    if table(rv["units"]) not in t: err(f"{DOC}: the table is stale (run --write)")
    for k, v in re.findall(r"<!-- n:([\w.\-]+) -->(\d+)<!-- /n -->", t):
        if n.get(k) != int(v): err(f"{DOC}: n:{k} is {v}, computed {n.get(k)}")
    return errs, n


def write(root=ROOT):
    rv = A.load(root, "evidence/sd-ii-c/reeval.json"); n = numbers(rv)
    p = os.path.join(root, DOC); t = open(p, encoding="utf-8").read()
    t = re.sub(r"<!-- sd-ii-c-units:begin -->.*?<!-- sd-ii-c-units:end -->", lambda _: table(rv["units"]), t, flags=re.S)
    t = re.sub(r"<!-- n:([\w.\-]+) -->\d+<!-- /n -->", lambda m: f"<!-- n:{m.group(1)} -->{n[m.group(1)]}<!-- /n -->", t)
    open(p, "w", encoding="utf-8").write(t)


if __name__ == "__main__":
    a = argparse.ArgumentParser(); a.add_argument("--write", action="store_true"); a = a.parse_args()
    if a.write: write()
    errs, n = check()
    for e in errs: print("error:", e)
    if errs: sys.exit(1)
    print("ok: SD-II-C register consistent", n)
