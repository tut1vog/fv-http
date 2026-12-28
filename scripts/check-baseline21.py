#!/usr/bin/env python3
"""F288 (docs/sd-ii-vi.md, section 十一): the 21 frozen historical violations as a standing regression.

  python3 scripts/check-baseline21.py

Checked against evidence/sd-ii-vi/baseline21.json: exactly 21 distinct units; every unit names its
observation, its v0.1 evidence and either its v0.2 theorems or a stated reason it is unchanged; every
named theorem is defined in its module; the proof files hold no Admitted, admit or Axiom; each unit and
each v0.2 or two-hop theorem is named in the report; the unit set is the frozen one and every unit has
an evidence level; every v0.2 and two-hop theorem has its type fixed in the frozen module
theories/UBaseline21.v (F300), whose hash is in the register.  The Rocq build checks the types.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
J = "evidence/sd-ii-vi/baseline21.json"
DOC = "docs/sd-ii-vi.md"
N = 21
UNITS = ("PH-01", "PH-02", "PH-03", "PH-05", "PH-06", "PH-08", "PH-10", "PH-19", "PH-20", "PH-21", "PH-23", "PH-24",
         "PH-25", "PH-26", "PH-28", "PH-29", "PH-30", "PH-32", "PH-33", "PH-39", "PH-40")
EVIDENCE = {"general", "concrete", "mechanism_and_faithful", "unchanged_view"}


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
    if set(units) != set(UNITS): err(f"unit set changed: {sorted(set(units) ^ set(UNITS))}")
    fm = o.get("frozen_module") or {}
    fp = os.path.join(root, fm.get("path", ""))
    mod = open(fp, encoding="utf-8").read() if fm.get("path") and os.path.exists(fp) else None
    if mod is None: err("frozen module missing")
    elif hashlib.sha256(open(fp, "rb").read()).hexdigest() != fm.get("sha256"): err(f"frozen module changed: {fm['path']}")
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
        if i.get("evidence") not in EVIDENCE: err(f"{u}: evidence {i.get('evidence')}")
        for t in i.get("v02", []) + i.get("two_hop", []):
            if mod is not None and f"exact {t}." not in mod: err(f"{u}: {t} has no frozen type in the module")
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
