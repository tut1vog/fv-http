#!/usr/bin/env python3
"""SD-II-S second-round register (docs/sd-ii-s2.md): evidence/sd-ii-s/s2.json.

  python3 scripts/check-sd-ii-s2.py

Checked: HCC v1 is the frozen one (the same anchor as the first round, every candidate file still has
its recorded SHA-256); the thirteen second-round units together with the units kept from earlier
rounds are exactly the protocol-level working set of twenty; each unit cites frozen facts of
evidence/eval/evidence.json, with its predicate, derivation, inhabitation and targeted control defined
in SHist1/SHist2/SHist2Ex and named in the report; no unit is strict (strict needs the user's review),
every conditional unit names its premise; the counts and statistics follow from the units; every limit
appears in the report.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-s2.md"
J = "evidence/sd-ii-s/s2.json"
S1 = "evidence/sd-ii-s/s1.json"
EV = "evidence/eval/evidence.json"
FROZEN = ("HCCv1", "RField5", "RResp5", "RHop5", "RHop4", "RResolve", "RCore5", "RHccI")
WORKING = {"PH-01", "PH-03", "PH-05", "PH-06", "PH-07", "PH-09", "PH-10", "PH-13", "PH-18", "PH-19",
           "PH-20", "PH-21", "PH-22", "PH-23", "PH-24", "PH-32", "PH-33", "PH-39", "PH-40", "PH-54"}
FILES = {m: f"theories/{m}.v" for m in ("SHist1", "SHist2", "SHist2Ex", "HCCv1")}
LEVELS = {"strict_pending", "conditional"}


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    p = FILES.get(mod)
    if not p: return False
    txt = open(os.path.join(root, p), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = json.load(open(os.path.join(root, J), encoding="utf-8"))
    s1 = json.load(open(os.path.join(root, S1), encoding="utf-8"))
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    facts = {f["id"] for f in json.load(open(os.path.join(root, EV), encoding="utf-8"))["facts"]}
    def named(t, where):
        if not defined(root, t): err(f"{where}: {t} not defined")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    if o.get("report") != DOC: err(f"report is not {DOC}")
    an = o.get("anchor", {})
    if an != s1.get("anchor"): err("anchor differs from the first round's")
    for c in (an.get("merge", "?"), an.get("reviewed", "?")):
        if c not in doc: err(f"{DOC}: {c} not mentioned")
    fs = an.get("files", {})
    if set(fs) != {f"theories/{m}.v" for m in FROZEN}: err("anchor files are not the frozen candidate files")
    for p, h in fs.items():
        q = os.path.join(root, p)
        if not os.path.exists(q) or hashlib.sha256(open(q, "rb").read()).hexdigest() != h: err(f"frozen file changed: {p}")
    if o.get("entry") != "HCCv1" or o.get("candidate_changed") is not False: err("the candidate is not the frozen HCCv1")
    us = o.get("units", [])
    ids = [u["id"] for u in us]
    kept = o.get("kept", {})
    allu = ids + kept.get("strict", []) + kept.get("first_round", [])
    if len(allu) != len(set(allu)) or set(allu) != WORKING: err("units and kept units are not the working set")
    for u in us:
        if u.get("level") not in LEVELS: err(f"{u['id']}: level {u.get('level')}")
        if not u.get("facts") or any(f not in facts for f in u["facts"]): err(f"{u['id']}: a fact is not a frozen fact")
        for k in ("predicate", "derivation", "inhabited"): named(u.get(k), f"{u['id']} {k}")
        if u.get("control"): named(u["control"], f"{u['id']} control")
        else: err(f"{u['id']}: no targeted control")
        if u.get("level") == "conditional" and not u.get("premise"): err(f"{u['id']}: conditional without its premise")
        if u.get("client"): named(u["client"], f"{u['id']} client")
        if u["id"] not in doc: err(f"{DOC}: {u['id']} not mentioned")
    named(o.get("controls"), "controls")
    for t in o.get("lemmas", []): named(t, "lemmas")
    cnt = {"evaluated": len(us), "strict_pending": sum(u.get("level") == "strict_pending" for u in us),
           "conditional": sum(u.get("level") == "conditional" for u in us)}
    if o.get("counts") != cnt: err(f"counts {o.get('counts')} differ from the units {cnt}")
    exp = {"baseline": 47, "working_set": len(WORKING), "on_hcc_v1": len(set(allu)),
           "approved_strict": s1["statistics"]["rechecked_strict"], "strict_pending": cnt["strict_pending"]}
    if o.get("statistics") != exp: err(f"statistics {o.get('statistics')} differ from {exp}")
    for ob in o.get("limits", []):
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-S-2 register consistent")
