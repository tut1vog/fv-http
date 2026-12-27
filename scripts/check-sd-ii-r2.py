#!/usr/bin/env python3
"""SD-II-R second-round register (docs/sd-ii-r-v2.md): evidence/sd-ii-r/r2.json.

  python3 scripts/check-sd-ii-r2.py

Checked: the anchor is the frozen one and is in the report; the verdict is one of the review's two
results and the answer agrees with it (result B: per-hop consistency is not sufficient, with the
forwarding association it is equivalent); every listed theorem and witness is defined in its theory
file and named in the report; the historical units are the eight of the review, each with a witness,
a gain that is none, joint or definition_only, and every basis fact in the evidence register and the
report; no strict correspondence is added and HCC is not frozen; every limit appears in the report.
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-r-v2.md"
J = "evidence/sd-ii-r/r2.json"
EV = "evidence/eval/evidence.json"
ANCHOR = "1915812dfedd118acce46729529300ff8c9f02be"
FILES = {"RHop2": "theories/RHop2.v", "RHop2Ex": "theories/RHop2Ex.v", "RHccI": "theories/RHccI.v", "RHccEx": "theories/RHccEx.v"}
UNITS = {"PH-13", "PH-19", "PH-22", "PH-23", "PH-24", "PH-39", "PH-40", "PH-42"}
GAIN = {"none", "joint", "definition_only"}
STATUS = {"OPEN", "PARTIAL", "DONE"}


def load(root, p):
    with open(os.path.join(root, p), encoding="utf-8") as h: return json.load(h)


def defined(root, name):
    mod, _, n = name.partition(".")
    p = FILES.get(mod)
    if not p: return False
    txt = open(os.path.join(root, p), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition|Record)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = load(root, J); doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    ev = load(root, EV); ev = {f["id"] for f in (ev["facts"] if isinstance(ev, dict) else ev)}
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if o.get("anchor") != ANCHOR or ANCHOR not in doc: err("anchor is not the frozen one or not in the report")
    v, a = o.get("verdict"), o.get("answer", {})
    if v not in ("result_A", "result_B"): err(f"verdict {v}")
    if v == "result_B" and not (a.get("per_hop_sufficient") is False and a.get("with_forwarding_equivalent") is True): err("answer does not match result B")
    if not a.get("explains"): err("result explains no phenomenon")
    for f in a.get("explains", []):
        if f not in ev or f not in doc: err(f"{f}: not in the register or the report")
    for key in ("theorems", "normal", "too_weak", "result_a"):
        for t in o.get(key, []):
            if not defined(root, t): err(f"{key}: {t} not defined")
            if t not in doc: err(f"{DOC}: {t} not mentioned")
    if not o.get("result_a"): err("no witness that per-hop consistency is not sufficient")
    us = {u["id"]: u for u in o.get("units", [])}
    if set(us) != UNITS: err("units are not the eight of the review")
    for i, u in us.items():
        if u.get("gain") not in GAIN: err(f"{i}: gain {u.get('gain')}")
        if not defined(root, u.get("witness", "")): err(f"{i}: witness {u.get('witness')} not defined")
        for f in u.get("facts", []):
            if f not in ev or f not in doc: err(f"{i}: fact {f} not in the register or the report")
        if i not in doc: err(f"{DOC}: {i} not mentioned")
    if o.get("strict_new") != 0: err("strict correspondences added")
    if o.get("hcc_frozen") is not False: err("HCC marked frozen")
    for ob in o.get("limits", []):
        if ob.get("status") not in STATUS: err(f"{ob['id']}: status {ob.get('status')}")
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-R-II register consistent")
