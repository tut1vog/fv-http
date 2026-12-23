"""Unit by unit edits of the first coding (EB42-EB44), on top of the mechanical
conversion of build.py.  Each unit's notes are in notes.md beside this file."""
import copy, json

def drop_refs(x, gone):
    """x with every reference to a removed fact or excerpt taken out."""
    if isinstance(x, list):
        return [drop_refs(v, gone) for v in x if not (isinstance(v, str) and v in gone)]
    if isinstance(x, dict):
        return {k: drop_refs(v, gone) for k, v in x.items() if k not in gone}
    return x

def unread_both(u, why):
    """A unit none of whose reports can be read: nothing is concluded and nothing is inferred about the text."""
    u.update(premises=[], background=[], encoding=None, coverage=None)
    u["unknown"] = []
    for q in ("Q-CROSS", "Q-END"):
        u["conclusions"][q] = {"value": "UNDETERMINED", "was": None, "basis": [], "exhaustive": None, "existence": None,
                               "reason": {"reason": "NOT_READ", "also": [], "evidence": [], "rule": None, "why": why},
                               "term": None, "sufficiency": None, "conditions": []}

def apply(b, F, B):
    r = b["raw"]
    m = F.materials()
    text = {t["id"]: t for t in r["texts"]}
    for t in r["texts"]:
        if m[t["source"]]["state"] == "NOT_OBTAINED":
            t.update(version="没有取得", reading="not_obtained", sha256=None, extraction=None, range="NONE")
    # excerpts inside a section that was read, located by the finer heading of EVAL: the section is the place
    section = {"5.3.4 Response Forgery": "5.3.4", "CVE-2022-32213 bypass via obs-fold mechanic": "CVE-2022-32213 bypass via obs-fold mechanic 节"}
    for x in r["excerpts"]:
        x["locator"] = section.get(x["locator"], x["locator"])
    report = {x["id"]: x for x in r["reports"]}
    ok = lambda tid, loc: F.readable(m, text[tid]["source"], loc)
    gone = {f["id"] for f in r["facts"] if f["report"] and not ok(report[f["report"]]["text"], report[f["report"]]["locator"])}
    gone |= {x["id"] for x in r["excerpts"] if not ok(x["text"], x["locator"])}
    r["facts"] = [f for f in r["facts"] if f["id"] not in gone]
    r["excerpts"] = [x for x in r["excerpts"] if x["id"] not in gone]
    r["units"] = [drop_refs(u, gone) for u in r["units"]]
    r["facts"] = [drop_refs(f, gone) for f in r["facts"]]
    cover = F.coverage()
    ph = {p["id"]: p["dev_overlap"][0] for p in r["phenomena"]}
    for u in r["units"]:
        if cover[ph[u["phenomenon"]]] == "NONE":
            unread_both(u, "报告该现象的位置都不在 materials.json 的可读范围内；不推断原文有没有相应陈述")
    import units
    for u in r["units"]:
        units.edit(ph[u["phenomenon"]], u, b, F, B)
    return b
