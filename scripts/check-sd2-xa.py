#!/usr/bin/env python3
"""SD-2.0-X-A: the register of past mechanisms (evidence/sd2-xa/units.json).

Checks that the 47 units and the 24 of Kettle's are the ones of the frozen
benchmark, that every fact exists there and belongs to its unit, that each
category agrees with what is recorded of the unit, that every theorem named
is in theories/, and that docs/sd2-x-a.md has the counts and a row for each
unit.  Without arguments it checks; nothing is written."""
import json, re, sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = {"PH-45", "PH-47", "PH-48"}          # out of scope
CONTROLS = {"PH-49", "PH-50", "PH-51", "PH-52"}
KEYS = {"id", "title", "kettle", "category", "also", "history", "desync", "expressibility", "core", "note"}


def load(p):
    return json.loads((ROOT / p).read_text(encoding="utf-8"))


def check(reg, bench, evid, hist, doc, has):
    bad = []
    say = bad.append
    main = [p["id"] for p in bench["phenomena"] if p["id"] not in OUT | CONTROLS]
    title = {p["id"]: p["title"] for p in bench["phenomena"]}
    kettle = {u["id"] for u in hist["units"] if u["kettle"] and u["id"] in set(main)}
    facts = {f["id"] for f in evid["facts"]}
    slot = {}
    for s in evid["slots"]:
        slot[s["phenomenon"]] = {f for v in s.values() if isinstance(v, dict) for f in v.get("facts", [])}
    for p in bench["phenomena"]:
        slot.setdefault(p["id"], set()).update(f for v in p["external"].values() for f in v["facts"])
    ids = [u["id"] for u in reg["units"]]
    if ids != main:
        say(f"units differ from the benchmark: {sorted(set(ids) ^ set(main))}")
    cats, gaps = reg["categories"], reg["gaps"]
    for u in reg["units"]:
        i, c = u["id"], u["category"]
        if set(u) != KEYS:
            say(f"{i}: keys {sorted(set(u) ^ KEYS)}")
            continue
        if u["title"] != title.get(i):
            say(f"{i}: title differs from the benchmark")
        if u["kettle"] != (i in kettle):
            say(f"{i}: kettle flag")
        if c not in cats or any(x not in cats or x == c for x in u["also"]):
            say(f"{i}: category")
            continue
        for f in u["history"]["facts"]:
            if f not in facts:
                say(f"{i}: no fact {f}")
            elif f not in slot.get(i, set()):
                say(f"{i}: fact {f} is not recorded for this unit")
        d, x, v = u["desync"]["verdict"], u["expressibility"], u["core"]
        for g in x["gaps"]:
            if g not in gaps:
                say(f"{i}: no gap {g}")
        for t in v["theorems"]:
            if not has(t):
                say(f"{i}: no theorem {t}")
        want = {
            "strict": d == "yes" and x["trigger"] == "yes" and v["verdict"] == "violated" and v["theorems"],
            "supplement": d == "yes" and x["trigger"] in ("yes", "partial") and v["verdict"] == "violated" and v["theorems"] and u["note"],
            "abstract": d == "yes" and x["trigger"] == "no" and x["skeleton"] == "yes" and v["verdict"] == "violated" and v["theorems"] and x["gaps"],
            "missed": d == "yes" and v["verdict"] == "holds" and v["theorems"],
            "evidence": d == "undetermined",
            "inexpressible": d == "yes" and x["skeleton"] == "no" and x["gaps"],
            "not_desync": d == "no" and v["verdict"] == "holds",
        }[c]
        if not want:
            say(f"{i}: the record does not support {c}")
        if x["trigger"] == "no" and not x["gaps"]:
            say(f"{i}: a trigger that can not be written, and no gap")
        if not re.search(rf"^\| {i} \|.*\| {re.escape(cats[c])}", doc, re.M):
            say(f"{i}: no row in the report with its category")
    for g, x in gaps.items():
        for t in x["theorems"]:
            if not has(t):
                say(f"{g}: no theorem {t}")
        if f"| {g} |" not in doc:
            say(f"{g}: not in the report")
    for name, l in (("main", reg["units"]), ("kettle", [u for u in reg["units"] if u["kettle"]])):
        n = Counter(u["category"] for u in l)
        if reg["summary"][name] != {k: n[k] for k in cats}:
            say(f"summary of {name}")
    for k, t in cats.items():
        if not re.search(rf"^\| {re.escape(t)} \| {reg['summary']['main'][k]} \| {reg['summary']['kettle'][k]} \|", doc, re.M):
            say(f"the report has another count for {t}")
    return bad


def theorems():
    memo = {}

    def has(t):
        m, n = t.split(".")
        if m not in memo:
            p = ROOT / "theories" / f"{m}.v"
            memo[m] = set(re.findall(r"^\s*(?:Theorem|Lemma|Corollary)\s+([\w']+)", p.read_text(encoding="utf-8"), re.M)) if p.exists() else set()
        return n in memo[m]
    return has


def inputs():
    return [load("evidence/sd2-xa/units.json"), load("evidence/eval/benchmark.json"), load("evidence/eval/evidence.json"),
            load("evidence/sd-ii-k/history.json"), (ROOT / "docs/sd2-x-a.md").read_text(encoding="utf-8"), theorems()]


if __name__ == "__main__":
    bad = check(*inputs())
    for b in bad:
        print("check-sd2-xa:", b, file=sys.stderr)
    if bad:
        sys.exit(1)
    print("check-sd2-xa: 47 units, 24 of Kettle's, records and counts agree")
