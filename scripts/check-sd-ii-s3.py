#!/usr/bin/env python3
"""SD-II-S third-round register (docs/sd-ii-s3.md): evidence/sd-ii-s/s3.json.

  python3 scripts/check-sd-ii-s3.py

Checked: HCC v1 is the frozen one (same anchor as the first round, candidate files unchanged) and no
HCC v2; every unit cites frozen facts, with predicate, derivation, inhabitation and targeted control
defined and named in the report; no unit of this round is strict (proposals await review) and every
conditional unit names its premise; the approved strict units are the eight of the previous review;
the 47-unit table has exactly the units of SD-II-P (Kettle 24 and the other 23), carries the SD 1.0
and DCore v0.3 levels of those registers unchanged, marks strict exactly the approved units, and every
theorem it names is defined; every limit appears in the report.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-s3.md"
J = "evidence/sd-ii-s/s3.json"
S1 = "evidence/sd-ii-s/s1.json"
EV = "evidence/eval/evidence.json"
K24 = "evidence/sd-ii-p/kettle24.json"
R23 = "evidence/sd-ii-p/rest23.json"
HIST = "evidence/sd-ii-k/history.json"
FROZEN = ("HCCv1", "RField5", "RResp5", "RHop5", "RHop4", "RResolve", "RCore5", "RHccI")
FILES = {m: f"theories/{m}.v" for m in ("SHist1", "SHist1Ex", "SHist2", "SHist3", "SHist3Ex", "HCCv1", "RHccI")}
APPROVED = {"PH-01", "PH-05", "PH-09", "PH-10", "PH-18", "PH-19", "PH-23", "PH-24"}
HCC = {"strict", "conditional", "conditional_proposed", "shape", "evidence_open", "no_consequence", "outside_core", "not_expressed"}


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    p = FILES.get(mod)
    if not p: return False
    txt = open(os.path.join(root, p), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition)\s+{re.escape(n)}\b", txt, re.M) is not None


def load(root, p): return json.load(open(os.path.join(root, p), encoding="utf-8"))


def check(root=ROOT):
    errs = []; err = errs.append
    o = load(root, J); s1 = load(root, S1)
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    facts = {f["id"] for f in load(root, EV)["facts"]}
    def named(t, where, need_doc=True):
        if not defined(root, t): err(f"{where}: {t} not defined")
        if need_doc and t not in doc: err(f"{DOC}: {t} not mentioned")
    if o.get("report") != DOC: err(f"report is not {DOC}")
    an = o.get("anchor", {})
    if an != s1.get("anchor"): err("anchor differs from the first round's")
    for p, h in an.get("files", {}).items():
        q = os.path.join(root, p)
        if not os.path.exists(q) or hashlib.sha256(open(q, "rb").read()).hexdigest() != h: err(f"frozen file changed: {p}")
    if set(an.get("files", {})) != {f"theories/{m}.v" for m in FROZEN}: err("anchor files are not the frozen candidate files")
    if o.get("entry") != "HCCv1" or o.get("candidate_changed") is not False or o.get("hcc_v2") is not False: err("the candidate is not the frozen HCCv1")
    for u in o.get("units", []):
        if u.get("level") != "conditional": err(f"{u['id']}: level {u.get('level')} (strict needs the review)")
        if not u.get("premise"): err(f"{u['id']}: conditional without its premise")
        if not u.get("facts") or any(f not in facts for f in u["facts"]): err(f"{u['id']}: a fact is not a frozen fact")
        for k in ("predicate", "derivation", "inhabited", "control"): named(u.get(k), f"{u['id']} {k}")
    named(o.get("controls"), "controls")
    for t in o.get("lemmas", []): named(t, "lemmas")
    if set(o.get("approved_strict", [])) != APPROVED: err("approved strict units are not the eight approved")
    k24 = {u["id"]: u for u in load(root, K24)["units"]}; r23 = {u["id"]: u for u in load(root, R23)["units"]}
    hist = {u["id"]: u for u in load(root, HIST)["units"]}
    rows = o.get("table47", [])
    ids = [r["id"] for r in rows]
    if len(ids) != len(set(ids)) or set(ids) != set(k24) | set(r23) or len(ids) != 47: err("table47 is not the 47 units")
    for r in rows:
        i = r["id"]; src = k24.get(i) or r23.get(i) or {}
        if r.get("kettle") != (i in k24): err(f"{i}: kettle flag")
        if r.get("v03") != src.get("v03"): err(f"{i}: DCore v0.3 level differs from SD-II-P")
        if r.get("sd10") != hist.get(i, {}).get("sd10_definition"): err(f"{i}: SD 1.0 level differs from SD-II-K")
        if r.get("hcc") not in HCC: err(f"{i}: HCC level {r.get('hcc')}")
        if (r.get("hcc") == "strict") != (i in APPROVED): err(f"{i}: strict does not match the approved units")
        if r.get("theorem"): named(r["theorem"], f"{i} theorem", need_doc=False)
        if i not in doc: err(f"{DOC}: {i} not mentioned")
    for ob in o.get("limits", []):
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-S-3 register consistent")
