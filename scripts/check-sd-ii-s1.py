#!/usr/bin/env python3
"""SD-II-S first-round register (docs/sd-ii-s1.md): evidence/sd-ii-s/s1.json.

  python3 scripts/check-sd-ii-s1.py

Checked: HCC v1 is the frozen one (the anchor names the #762 merge and the reviewed commit, both in
the report, and the entry and every candidate file it rests on still has the SHA-256 recorded at the
anchor); the five first-round units are exactly PH-24, PH-39, PH-23-F026, PH-13, PH-40, each citing
frozen facts of evidence/eval/evidence.json, with its predicate, derivation, inhabitation and targeted
control defined in SHist1/SHist1Ex and named in the report; only units the review approved are strict,
every conditional unit names its premise (the F-026 unit is conditional); the counts and the history
statistics follow from the units; every limit appears in the report.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-s1.md"
J = "evidence/sd-ii-s/s1.json"
EV = "evidence/eval/evidence.json"
MERGE = "2a69a5a54c4176b9418e89d1a96b7df80cf93d5f"
REVIEWED = "0bd617f5718b2e6ee2dda0e9a19eb24073121613"
FROZEN = ("HCCv1", "RField5", "RResp5", "RHop5", "RHop4", "RResolve", "RCore5", "RHccI")
UNITS = {"PH-24", "PH-39", "PH-23-F026", "PH-13", "PH-40"}
FILES = {m: f"theories/{m}.v" for m in ("SHist1", "SHist1Ex", "HCCv1", "HCCv1Ex", "RHccI", "RResp5", "RHist5", "RHop3Ex", "RHop4Ex")}
LEVELS = {"strict", "strict_pending", "conditional"}
STRICT = {"PH-24"}  # approved by the review of #776


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    p = FILES.get(mod)
    if not p: return False
    txt = open(os.path.join(root, p), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = json.load(open(os.path.join(root, J), encoding="utf-8"))
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    facts = {f["id"] for f in json.load(open(os.path.join(root, EV), encoding="utf-8"))["facts"]}
    def named(t, where):
        if not defined(root, t): err(f"{where}: {t} not defined")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    if o.get("report") != DOC: err(f"report is not {DOC}")
    an = o.get("anchor", {})
    if an.get("merge") != MERGE or an.get("reviewed") != REVIEWED: err("anchor is not the HCC v1 freeze")
    for c in (MERGE, REVIEWED):
        if c not in doc: err(f"{DOC}: {c} not mentioned")
    fs = an.get("files", {})
    if set(fs) != {f"theories/{m}.v" for m in FROZEN}: err("anchor files are not the frozen candidate files")
    for p, h in fs.items():
        q = os.path.join(root, p)
        if not os.path.exists(q) or hashlib.sha256(open(q, "rb").read()).hexdigest() != h: err(f"frozen file changed: {p}")
    if o.get("entry") != "HCCv1" or o.get("candidate_changed") is not False: err("the candidate is not the frozen HCCv1")
    us = o.get("units", [])
    if {u["id"] for u in us} != UNITS: err("units are not the five of the first round")
    for u in us:
        if u.get("level") not in LEVELS: err(f"{u['id']}: level {u.get('level')}")
        if not u.get("facts") or any(f not in facts for f in u["facts"]): err(f"{u['id']}: a fact is not a frozen fact")
        for k in ("predicate", "derivation", "inhabited"): named(u.get(k), f"{u['id']} {k}")
        if u["id"] == "PH-23-F026" and (u.get("level") != "conditional" or not u.get("premise")): err("PH-23-F026: not conditional with its premise")
        if u.get("level") == "strict" and u["id"] not in STRICT: err(f"{u['id']}: strict without the review's approval")
        if u.get("level") == "conditional" and not u.get("premise"): err(f"{u['id']}: conditional without its premise")
        if u.get("control"): named(u["control"], f"{u['id']} control")
        else: err(f"{u['id']}: no targeted control")
        if u.get("upstream"): named(u["upstream"], f"{u['id']} upstream")
    named(o.get("controls"), "controls")
    for t in o.get("lemmas", []): named(t, "lemmas")
    cnt = {"evaluated": len(us), "strict": sum(u.get("level") == "strict" for u in us), "strict_pending": sum(u.get("level") == "strict_pending" for u in us),
           "conditional": sum(u.get("level") == "conditional" for u in us)}
    if o.get("counts") != cnt: err(f"counts {o.get('counts')} differ from the units {cnt}")
    st = o.get("statistics", {})
    exp = {"baseline": 47, "working_set": 20, "rechecked_strict": 3 + cnt["strict"], "strict_non_boundary": cnt["strict"], "new_vs_sd1": cnt["strict"]}
    if st != exp: err(f"statistics {st} differ from {exp}")
    for ob in o.get("limits", []):
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-S-1 register consistent")
