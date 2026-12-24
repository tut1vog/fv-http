#!/usr/bin/env python3
"""SD-II-E register (docs/sd-ii-e-v1.md): evidence/sd-ii-e/soundness.json.

  python3 scripts/check-sd-ii-e.py

Checked: every definition and theorem is declared and named in the report; the bodies
of the independent guarantees do not mention SD 1.0's vocabulary (Owns, HopSI,
Exclusive, StructIntegrity, pi, BoundaryViolation), so a guarantee is not SD 1.0
renamed; a reading refuted without a condition names a witness; a CONDITIONAL
proposition names the registered condition; the ruling is a proposal from the list.
"""
import importlib.util, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location("check_sd_ii", os.path.join(HERE, "check-sd-ii.py"))
A = importlib.util.module_from_spec(_s); _s.loader.exec_module(A)
DOC = "docs/sd-ii-e-v1.md"
FORBIDDEN = ["Owns", "HopSI", "Exclusive", "StructIntegrity", "pi", "pi_ends", "BoundaryViolation", "SD10", "SD10pos"]
STATUS = {"HOLDS", "CONDITIONAL", "REFUTED", "OPEN"}
RULINGS = {"KEEP", "RESTRICT", "SPLIT", "MODIFY", "RESTRICT_SPLIT"}


def body(text, name):
    """The text of the Definition [name], up to its closing period."""
    m = re.search(r"^\s*Definition " + re.escape(name) + r"\b(.*?)\.\s*$", text, re.M | re.S)
    return m.group(1) if m else None


def check(root=ROOT):
    errs = []; err = errs.append
    j = A.load(root, "evidence/sd-ii-e/soundness.json")
    ctx = A.Ctx(root)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    names = [j["violation"], j["observation"], j["condition"]["definition"]] + j["condition"]["theorems"]
    for g in j["guarantees"]:
        names += [g["definition"]] + g.get("theorems", [])
        m, n = g["definition"].split(".", 1)
        t = ctx.vtext(m); b = body(t, n) if t else None
        if b is None: err(f"{g['id']}: definition {g['definition']} not found"); continue
        for w in FORBIDDEN:
            if re.search(r"\b" + re.escape(w) + r"\b", b): err(f"{g['id']}: the definition mentions {w}")
    for r in j["readings"]:
        names += [r["reading"]] + r["theorems"]
        if r["unconditional"] not in STATUS or r["conditional"] not in STATUS: err(f"{r['reading']}: status")
        if r["unconditional"] == "REFUTED":
            if not r.get("witness"): err(f"{r['reading']}: REFUTED names no witness")
            else: names.append(r["witness"])
    for p in j["propositions"]:
        names += p["theorems"]
        if p["status"] not in STATUS: err(f"proposition {p['id']}: status {p['status']}")
        if p["status"] == "CONDITIONAL" and p.get("condition") != j["condition"]["id"]: err(f"proposition {p['id']}: names no registered condition")
    if j["ruling"]["proposal"] not in RULINGS: err(f"ruling {j['ruling']['proposal']}")
    if j["ruling"]["status"] not in ("PROPOSED", "ACCEPTED"): err(f"ruling status {j['ruling']['status']}")
    for n in names:
        if not ctx.declared(n): err(f"{n} is not declared")
        if n.split(".")[-1] not in doc: err(f"{DOC}: {n} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-E register consistent")
