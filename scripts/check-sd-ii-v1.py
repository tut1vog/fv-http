#!/usr/bin/env python3
"""SD-II-V first round (docs/sd-ii-v1.md): evidence/sd-ii-v/v1.json.

  python3 scripts/check-sd-ii-v1.py

Checked: every named error, faithfulness condition, theorem, instance and counterexample is defined
in its module and named in the report; every clause has a known result and a sound clause names a
theorem; the error definitions in UErr.v do not mention the HCC-X conflict definitions; the frozen
HCC-X v0.1 files keep the hashes of the freeze register; completeness items and limits are in the report; a
registered candidate (next version only) changes no v0.1 file, names its definitions and theorems and has a
regression.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-v1.md"
J = "evidence/sd-ii-v/v1.json"
FREEZE = "evidence/sd-ii-t/hccx-v01.json"
RESULTS = {"sound", "sound_cited", "over_strict_candidate", "record_check", "reader_fact", "open"}
HCCX = ("Misattr", "Changed", "Dup", "Unwritten", "Unmatched", "DirConflict", "Orphan", "Conflict", "Viol")


def body(root, name):
    mod, _, n = (name or "").partition(".")
    p = os.path.join(root, f"theories/{mod}.v")
    if not mod or not os.path.exists(p): return None
    m = re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition|Example|Record)\s+{re.escape(n)}\b(.*?)\.\s*$",
                  open(p, encoding="utf-8").read(), re.M | re.S)
    return m and m.group(1)


def check(root=ROOT):
    errs = []; err = errs.append
    o = json.load(open(os.path.join(root, J), encoding="utf-8"))
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    def named(t, where):
        if body(root, t) is None: err(f"{where}: {t} not defined")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    for t in o.get("errors", []):
        named(t, "error")
        b = body(root, t) or ""
        if any(re.search(rf"\b{h}\b", b) for h in HCCX): err(f"{t}: the error mentions an HCC-X definition")
    for t in o.get("faithful", []) + o.get("nonvacuous", []) + o.get("necessity", []): named(t, "register")
    for c in o.get("clauses", []):
        if c.get("result") not in RESULTS: err(f"{c['clause']}: result {c.get('result')}")
        if c.get("result") in ("sound", "record_check", "reader_fact") and not c.get("names"): err(f"{c['clause']}: {c.get('result')} without a theorem")
        for t in c.get("names", []): named(t, c["clause"])
        if c.get("cite") and c["cite"] not in doc: err(f"{DOC}: {c['cite']} not mentioned")
    for p, h in json.load(open(os.path.join(root, FREEZE), encoding="utf-8"))["anchor"]["files"].items():
        q = os.path.join(root, p)
        if not os.path.exists(q) or hashlib.sha256(open(q, "rb").read()).hexdigest() != h: err(f"frozen file changed: {p}")
    for c in o.get("candidates", []):
        if c.get("changes_v01") is not False: err(f"{c.get('id')}: a candidate must not change v0.1")
        if c.get("id") not in doc: err(f"{DOC}: {c.get('id')} not mentioned")
        if not c.get("regression"): err(f"{c.get('id')}: a candidate without regression")
        if c.get("relaxes_conflict") is not False and not (c.get("status") == "pending_ruling" or (c.get("status") == "approved_v02_candidate" and c.get("ruling"))):
            err(f"{c.get('id')}: a candidate that relaxes a conflict must wait for the user's ruling")
        for t in c.get("names", []) + c.get("regression", []): named(t, c.get("id"))
    for x in o.get("submitted", []):
        if x.get("id") not in doc or x.get("item") not in doc: err(f"{DOC}: {x.get('id')} / {x.get('item')} not mentioned")
    for x in o.get("deferred", []):
        if x.get("id") not in doc: err(f"{DOC}: deferred {x.get('id')} not mentioned")
    for t in (o.get("faithful_recheck") or {}).get("names", []): named(t, "F264")
    for t in (o.get("faithful_recheck_l3") or {}).get("names", []): named(t, "L3 recheck")
    for t in (o.get("changed_split") or {}).get("names", []): named(t, "F265")
    for t in (o.get("faithful_recheck_l1l2") or {}).get("names", []): named(t, "L1/L2 recheck")
    if o.get("principle") and o["principle"] not in doc: err(f"{DOC}: the principle is not stated")
    if o.get("candidate_changed") is not False: err("the candidate is not the frozen HCC-X v0.1")
    for x in o.get("completeness", []) + o.get("limits", []):
        if x not in doc: err(f"{DOC}: {x} not mentioned")
    if o.get("status") != "pending_review" or "待用户验收" not in doc: err("not marked as pending the user's review")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("check-sd-ii-v1:", m, file=sys.stderr)
    if e: sys.exit(1)
    print("check-sd-ii-v1: ok")
