#!/usr/bin/env python3
"""SD-II-S third-round register (docs/sd-ii-s3.md): evidence/sd-ii-s/s3.json.

  python3 scripts/check-sd-ii-s3.py

Checked: HCC v1 is the frozen one (same anchor as the first round, candidate files unchanged) and no
HCC v2; every unit cites frozen facts, with predicate, derivation, inhabitation and targeted control
defined and named in the report; a unit is strict only if the review approved it (SD-II-S-III: PH-22,
PH-39, PH-40 cross-group only, PH-14, PH-08, PH-13 after the F194 supplement, and the scope extension
of PH-05/PH-19, which adds no unit); no PH-33 instance is strict, and every conditional unit names its
premise; facts are frozen facts or the F194 supplement (new ids, same source, frozen files untouched);
the approved strict set grows S-II 8 -> S-III 13 -> after PH-13 14 and the statistics of each stage are
recomputed from the sets (47 table, Kettle 24, working set 20, non-boundary), counted by distinct unit;
the DCore v0.3 baseline keeps both the P (3) and the Q (6) stage; the 47-unit table has exactly the units
of SD-II-P, carries the SD 1.0 and DCore v0.3 levels unchanged, marks strict exactly the approved units,
and every theorem it names is defined; the F196 cases name defined theorems; every limit appears in the
report.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-s3.md"
J = "evidence/sd-ii-s/s3.json"
SUP = "evidence/sd-ii-s/supplement.json"
S1 = "evidence/sd-ii-s/s1.json"
EV = "evidence/eval/evidence.json"
K24 = "evidence/sd-ii-p/kettle24.json"
R23 = "evidence/sd-ii-p/rest23.json"
HIST = "evidence/sd-ii-k/history.json"
FROZEN = ("HCCv1", "RField5", "RResp5", "RHop5", "RHop4", "RResolve", "RCore5", "RHccI")
FILES = {m: f"theories/{m}.v" for m in ("SHist1", "SHist1Ex", "SHist2", "SHist3", "SHist3Ex", "HCCv1", "RHccI")}
S2 = {"PH-01", "PH-05", "PH-09", "PH-10", "PH-18", "PH-19", "PH-23", "PH-24"}
S3_NEW = {"PH-22", "PH-39", "PH-40", "PH-14", "PH-08"}
APPROVED_S3 = S2 | S3_NEW
APPROVED = APPROVED_S3 | {"PH-13"}
DCORE = {"P": {"PH-01", "PH-09", "PH-23"}, "Q": {"PH-01", "PH-09", "PH-23", "PH-05", "PH-18", "PH-19"}}
BOUNDARY_FREE = {"PH-24", "PH-10", "PH-13", "PH-14", "PH-39", "PH-40"}
HCC = {"strict", "conditional", "shape", "evidence_open", "no_consequence", "outside_core", "not_expressed"}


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
    sup = load(root, SUP)
    sfacts = {f["id"]: f for f in sup.get("facts", [])}
    if set(sfacts) & facts: err("supplement reuses a frozen fact id")
    for f in sfacts.values():
        if f.get("source") != sup.get("source", {}).get("id"): err(f"{f['id']}: not the same source")
        for k in ("locator", "page", "quote", "statement"):
            if not f.get(k): err(f"{f['id']}: no {k}")
    if sup.get("kind") != "post_freeze_same_source_supplement": err("supplement is not marked as a post-freeze same-source supplement")
    if sup.get("denominators_unchanged") != {"table47": 47, "kettle24": 24}: err("supplement changes a denominator")
    if not sup.get("source", {}).get("pdf_sha256") or not sup.get("verification"): err("supplement without fingerprint or verification")
    for u in o.get("units", []):
        unit = u.get("unit", u["id"])
        if u.get("level") == "strict":
            for x in u.get("units", [unit]):
                if x not in APPROVED: err(f"{u['id']}: level strict without the review's approval")
            if unit == "PH-13" and not set(sfacts) <= set(u.get("facts", [])): err("PH-13: strict without the F194 supplement")
            if unit == "PH-40" and not u.get("not_covered"): err("PH-40: strict without the variants it does not cover")
        elif u.get("level") != "conditional": err(f"{u['id']}: level {u.get('level')}")
        elif not u.get("premise"): err(f"{u['id']}: conditional without its premise")
        if unit == "PH-33" and u.get("level") == "strict": err(f"{u['id']}: PH-33 stays conditional (F195)")
        if not u.get("facts") or any(f not in facts and f not in sfacts for f in u["facts"]): err(f"{u['id']}: a fact is not a frozen fact")
        for k in ("predicate", "derivation", "inhabited", "control"): named(u.get(k), f"{u['id']} {k}")
    strict_units = {x for u in o.get("units", []) if u.get("level") == "strict" for x in u.get("units", [u.get("unit", u["id"])])}
    if not S3_NEW | {"PH-13"} <= strict_units: err("a unit approved in this round is not registered strict")
    ph08 = next((u for u in o.get("units", []) if u["id"] == "PH-08"), {})
    if not set(ph08.get("facts", [])) - {"F-073"}: err("PH-08: no fact of its own besides F-073")
    hist = o.get("approved_history", {})
    if set(hist.get("s2", [])) != S2 or set(hist.get("s3", [])) != APPROVED_S3 or set(hist.get("s3_ph13", [])) != APPROVED: err("approved history is not S-II 8, S-III 13, after PH-13 14")
    for stage in ("s2", "s3", "s3_ph13"):
        if len(hist.get(stage, [])) != len(set(hist.get(stage, []))): err(f"{stage}: a unit counted twice")
    dc = o.get("dcore_baseline", {})
    if {k: set(v.get("strict", [])) for k, v in dc.items() if k in ("P", "Q")} != DCORE or dc.get("main") != "Q": err("DCore v0.3 baseline is not P 3 and Q 6 with Q as the main comparison")
    inc = {x["id"] for x in o.get("increments", [])}
    if inc != APPROVED - DCORE["Q"] or any(x.get("cause") not in ("expressiveness", "proof", "evidence") for x in o.get("increments", [])): err("increments over DCore v0.3 Q are not the new strict units, each with its cause")
    if set(o.get("non_boundary", [])) != BOUNDARY_FREE: err("non-boundary strict units")
    hp = set(o.get("h_proto", []))
    if len(hp) != 20: err("working set is not 20 units")
    f196 = o.get("f196", {})
    named(f196.get("general"), "f196 general")
    named(f196.get("collapse"), "f196 collapse")
    if [c.get("verdict") for c in f196.get("cases", [])] != ["Viol", "Viol", "Gap"]: err("F196 verdicts")
    for c in f196.get("cases", []): named(c.get("theorem"), "f196")
    if f196.get("hcc_changed") is not False: err("F196 changed HCC v1")
    named(o.get("controls"), "controls")
    for t in o.get("lemmas", []): named(t, "lemmas")
    if set(o.get("approved_strict", [])) != APPROVED or len(o.get("approved_strict", [])) != len(APPROVED): err("approved strict units are not the ones approved")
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
    for stage, a in (("s2", S2), ("s3", APPROVED_S3), ("s3_ph13", APPROVED)):
        want = {"table47": len(a & set(ids)), "kettle24": len(a & set(k24)), "h_proto": len(a & hp), "non_boundary": len(a & BOUNDARY_FREE)}
        if o.get("statistics", {}).get(stage) != want: err(f"statistics {stage}: {o.get('statistics', {}).get(stage)} != {want}")
    for ob in o.get("limits", []):
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-S-3 register consistent")
