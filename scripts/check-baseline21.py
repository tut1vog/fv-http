#!/usr/bin/env python3
"""F288 (docs/sd-ii-vi.md, section 十一): the 21 frozen historical violations as a standing regression.

  python3 scripts/check-baseline21.py

Checked against evidence/sd-ii-vi/baseline21.json: exactly 21 distinct units; every unit names its
observation, its v0.1 evidence and either its v0.2 theorems or a stated reason it is unchanged; every
named theorem is defined in its module; the proof files hold no Admitted, admit or Axiom; each unit and
each v0.2 or two-hop theorem is named in the report.
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
J = "evidence/sd-ii-vi/baseline21.json"
DOC = "docs/sd-ii-vi.md"
N = 21


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    p = os.path.join(root, f"theories/{mod}.v")
    if not mod or not n or not os.path.exists(p): return False
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition|Example)\s+{re.escape(n)}\b",
                     open(p, encoding="utf-8").read(), re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = json.load(open(os.path.join(root, J), encoding="utf-8"))
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    items = o.get("items", [])
    units = [i.get("unit") for i in items]
    if len(items) != N: err(f"{len(items)} units, expected {N}")
    if len(set(units)) != len(units): err("duplicate unit")
    for f in o.get("proof_files", []):
        p = os.path.join(root, f)
        if not os.path.exists(p): err(f"{f}: missing"); continue
        s = re.sub(r"\(\*.*?\*\)", "", open(p, encoding="utf-8").read(), flags=re.S)
        if re.search(r"\b(Admitted|admit|Axiom|Parameter)\b", s): err(f"{f}: unfinished proof or axiom")
    for i in items:
        u = i.get("unit")
        if not i.get("observation"): err(f"{u}: no observation")
        if not i.get("v01"): err(f"{u}: no v0.1 evidence")
        if not i.get("v02") and not i.get("unchanged"): err(f"{u}: neither a v0.2 theorem nor a reason it is unchanged")
        if u not in doc: err(f"{DOC}: {u} not mentioned")
        for t in i.get("v01", []) + i.get("v02", []) + i.get("two_hop", []):
            if not defined(root, t): err(f"{u}: {t} not defined")
        for t in i.get("v02", []) + i.get("two_hop", []):
            if t not in doc: err(f"{DOC}: {t} not mentioned")
            if f"theories/{t.partition('.')[0]}.v" not in o.get("proof_files", []): err(f"{u}: {t} outside the proof files")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("check-baseline21:", m, file=sys.stderr)
    if e: sys.exit(1)
    print("check-baseline21: ok")
