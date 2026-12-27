#!/usr/bin/env python3
"""SD-II-R fifth-round register (docs/sd-ii-r-v5.md): evidence/sd-ii-r/r5.json.

  python3 scripts/check-sd-ii-r5.py

Checked: the anchor is the frozen one and in the report; every theorem and witness is defined in
its theory file and named in the report; the 408 rows keep Proc for ordinary responses (the idle
upstream 408 Safe, the plain unread response Viol) and the lifted fourth-round verdicts; the
response rows have the expected verdicts (a missing view is a gap, never safe); the field rows
include the legal combination judged the same and the quoted-space compression judged different;
the normal behaviours are all Safe; every full chain names a theorem of RHist5 and only units whose
historical fact SD-II-L registers on jexec (PH-01, PH-09, PH-23) carry one, each of them strict;
the counts are derived from the units; HCC is marked frozen only with the user's ruling on the reviewed commit recorded, the candidate is declared ready to freeze
only when no limit marked blocks_freeze is open, no fifth clause is added; the integrated and race rows
have the expected verdicts; the entry is HCCv1 with its eight names, the SD-II-R-FINAL rows are
witnessed on HCCv1 with the expected verdicts, the history statistics are the reviewed ones; every limit appears in the report.
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-r-v5.md"
J = "evidence/sd-ii-r/r5.json"
ANCHOR = "1915812dfedd118acce46729529300ff8c9f02be"
REVIEWED = "0bd617f5718b2e6ee2dda0e9a19eb24073121613"
FILES = {m: f"theories/{m}.v" for m in
         ("RHop5", "RHop5Ex", "RResp5", "RResp5Ex", "RField5", "RCore5", "RPrefix5", "RHist5", "RHop4Ex", "RHop3Ex", "RHccIEx", "RResolve", "RFreeze5", "RInteg5", "HCCv1", "HCCv1Ex")}
RES5 = {"up408_relayed": "Safe", "plain_unread": "Viol", "lift_relay": "Safe", "lift_merge": "Viol"}
INTEG = {"normal": "Safe", "field_value": "Viol", "status_relay": "Viol"}
RACE = {"idle_crosses": "Safe", "hs274": "Viol", "no_end": "Ill", "ph39": "Viol"}
F175 = {"final_200": "Safe", "final_100_200": "Safe", "only_100": "Viol", "none": "Viol", "unknown": "Gap"}
RESP = {"agree": "Safe", "bare": "Gap", "boundary": "Viol", "role": "Viol", "reframe": "Safe", "method": "Ill", "close": "Ill"}
FIELDS = {"combine": "same", "quote": "differs"}
FINAL = {"pipeline": "Safe", "proxy_fields": "Safe", "field_value": "Viol", "status_relay": "Viol", "own_100": "Safe",
         "expect_unowned": "Viol", "idle_crosses": "Safe", "hs274": "Viol", "ph24_same": "Safe", "ph24_role": "Viol", "ph39": "Viol",
         "ph23": "Viol", "ph01": "Viol", "status_missing": "Gap", "status_same_component": "Ill", "final_as_100": "Ill",
         "status_components": "Viol", "target_undetermined": "Gap"}
ENTRY = ["HCCv1." + n for n in ("Observation", "WF", "Complete", "Consistent", "Safe", "Viol", "Gap", "Ill")]
HISTORY = {"baseline": 47, "working_set": 20, "local_strict": 6, "to_fifth_judgement": 3, "new_strict_non_boundary": 0}
CHAIN = {"PH-01", "PH-09", "PH-23"}
STATUS = {"OPEN", "PARTIAL", "DONE"}


def load(root, p):
    with open(os.path.join(root, p), encoding="utf-8") as h: return json.load(h)


def defined(root, name):
    mod, _, n = (name or "").partition(".")
    p = FILES.get(mod)
    if not p: return False
    txt = open(os.path.join(root, p), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition|Record)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = load(root, J); doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    def named(t, where):
        if not defined(root, t): err(f"{where}: {t} not defined")
        if t not in doc: err(f"{DOC}: {t} not mentioned")
    if o.get("report") != DOC: err(f"report is not {DOC}")
    if o.get("anchor") != ANCHOR or ANCHOR not in doc: err("anchor is not the frozen one or not in the report")
    for t in o.get("theorems", []): named(t, "theorems")
    def rows(key, exp, field="verdict", exact=True):
        rs = {c["case"]: c for c in o.get(key, [])}
        if exact and set(rs) != set(exp): err(f"{key} rows are not the expected ones")
        for k, v in exp.items():
            if k not in rs: err(f"{key} {k}: missing"); continue
            if rs[k].get(field) != v: err(f"{key} {k}: {field} {rs[k].get(field)}")
        for k, c in rs.items(): named(c.get("witness"), f"{key} {k}")
    rows("final", FINAL)
    for c in o.get("final", []):
        if not (c.get("witness") or "").startswith("HCCv1Ex."): err(f"final {c['case']}: witness not on HCCv1")
    en = o.get("entry", {})
    if en.get("module") != "HCCv1" or en.get("names") != ENTRY: err("entry is not HCCv1 with the eight names")
    for t in en.get("names", []) + [en.get("disjoint")]: named(t, "entry")
    hi = o.get("history", {})
    for k, v in HISTORY.items():
        if hi.get(k) != v: err(f"history {k}: {hi.get(k)}, not {v}")
    if hi.get("rechecked_on_entry") != len([u for u in o.get("units", []) if u.get("full_chain")]): err("history rechecked_on_entry differs from the full chains")
    for t in hi.get("rechecked", []): named(t, "history")
    if hi.get("consequence_round") != 3: err("history: the F-026 consequence is not the third round's")
    rows("integrated", INTEG); rows("race", RACE); rows("f175", F175); rows("resolve5", RES5); rows("response", RESP); rows("fields", FIELDS, "result", exact=False)
    rows("target", {"scheme": "differs", "forms": "same"}, "result", exact=False)
    for c in o.get("prefix", []): named(c.get("witness"), f"prefix {c['case']}")
    for c in o.get("normal", []):
        if c.get("verdict") != "Safe": err(f"normal {c['case']}: judged {c.get('verdict')}")
        named(c.get("witness"), f"normal {c['case']}")
    fc = o.get("full_chain", {})
    for t in fc.get("inhabited", []) + [fc.get("consequence")]: named(t, "full_chain")
    us = o.get("units", [])
    if len(us) != 20: err(f"{len(us)} units, not 20")
    for u in us:
        ch = u.get("full_chain")
        if ch:
            if u["id"] not in CHAIN: err(f"{u['id']}: full chain without an SD-II-L fact on jexec")
            if not u.get("strict"): err(f"{u['id']}: full chain on a unit that is not strict")
            if not ch.startswith("RHist5."): err(f"{u['id']}: full chain {ch} not in RHist5")
            named(ch, u["id"])
        if u.get("shape_r5"): named(u["shape_r5"], u["id"])
    cnt = {"shape": sum(1 for u in us if u.get("predicate")), "concrete": sum(1 for u in us if u.get("concrete")),
           "strict": sum(1 for u in us if u.get("strict")), "full_chain": sum(1 for u in us if u.get("full_chain"))}
    if o.get("counts") != cnt: err(f"counts {o.get('counts')} differ from the units {cnt}")
    fz = o.get("hcc_frozen")
    if fz not in (True, False): err("hcc_frozen is not a boolean")
    ru = o.get("ruling") or {}
    if fz and (ru.get("reviewed_commit") != REVIEWED or ru.get("entry") != "HCCv1" or REVIEWED not in doc or not o.get("freeze_ready")):
        err("HCC marked frozen without the recorded ruling on the reviewed commit")
    fr = o.get("freeze_ready")
    if fr not in (True, False): err("freeze_ready is not a boolean")
    if fr and any(ob.get("blocks_freeze") and ob.get("status") != "DONE" for ob in o.get("limits", [])):
        err("the candidate is declared ready to freeze with a blocking limit open")
    if o.get("fifth_clause") is not False: err("a fifth clause is added")
    for ob in o.get("limits", []):
        if ob.get("status") not in STATUS: err(f"{ob['id']}: status {ob.get('status')}")
        if ob["id"] not in doc: err(f"{DOC}: {ob['id']} not mentioned")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-R-V register consistent")
