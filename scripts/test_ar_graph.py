#!/usr/bin/env python3
"""Regression tests for scripts/ar-graph.py (AR20; docs/ar-ii.md).

The unmodified graph must validate and answer the eight questions for every
asset.  Each mutation breaks the semantic layer, the registry, the machine
evidence or the CI records on purpose, in a temporary copy of the
repository, and must be rejected with the expected message.  The property
cases check that trust does not propagate (docs/ar-ii.md section 3).
Exits 1 if any case behaves otherwise."""
import copy, importlib.util, json, os, shutil, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def _load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


T = _load("test_ar_check", "test_ar_check.py")       # setup(), load(), save(), entry()
G = _load("ar_graph", "ar-graph.py")
SEM = "registry/graph/semantic.json"
X = "registry/evidence/external.json"
QUESTIONS = ["statement", "dependencies", "axioms", "premises", "unproved_assumptions",
             "assumption_evidence", "versions", "unknown"]


def graph(d):
    g = G.Graph(d).build().validate()
    sums = g.summaries()
    return g, sums


def check_files(d):
    """The errors of `ar-graph.py check` (trust-base.json and docs regions)."""
    g, sums = graph(d)
    tb = G.trust_base(g, sums)
    with open(os.path.join(d, G.TRUST_BASE), encoding="utf-8") as f:
        if json.load(f) != tb:
            g.err(G.TRUST_BASE, "is not what the inputs give")
    region = G.stats_md(g.stats(sums), sums)
    for doc in G.STATS_DOCS:
        p = os.path.join(d, doc)
        if os.path.exists(p):
            t = open(p, encoding="utf-8").read()
            n = G.replace_region(t, region)
            if n is None or n != t:
                g.err(doc, "statistics region is out of date")
    return g


def sem(fn):
    def apply(d):
        s = T.load(d, SEM)
        fn(s)
        T.save(d, s, SEM)
    return apply


def node(s, nid):
    return next(n for n in s["nodes"] if n["id"] == nid)


def sedge(s, frm, typ):
    return next(e for e in s["edges"] if e["from"] == frm and e["type"] == typ)


def add_edge(**e):
    return sem(lambda s: s["edges"].append(dict({"source": {"path": "docs/theorems.md", "key": "ngx_reqline"}}, **e)))


def refines(s, by):
    return next(e for e in s["edges"] if e["type"] == "REFINES" and e.get("proved_by") == by)


ERROR_CASES = [
    # AR-F03: necessary conditions of a refinement
    ("refinement condition omitted", sem(lambda s: refines(s, "AR-IMPL-0002")["conditional_on"].remove("A:NGX-SHIM-LAYOUT")),
     "omits the necessary condition A:NGX-SHIM-LAYOUT"),
    ("refinement conditions deleted", sem(lambda s: refines(s, "AR-IMPL-0002").pop("conditional_on")),
     "omits the necessary condition A:NGX-BRIDGE-SHARED-SOURCE"),
    ("refinement condition replaced", sem(lambda s: refines(s, "AR-IMPL-0002").__setitem__("conditional_on", ["A:O9", "A:NGX-SHIM-LAYOUT"])),
     "condition A:O9 has no basis in AR-IMPL-0002's trust items"),
    ("refinement condition set reduced (C to parse)", sem(lambda s: refines(s, "AR-IMPL-0004").__setitem__("conditional_on", ["A:NGX-CALLEE-CONTRACTS"])),
     "omits the necessary condition A:COMPCERT-ABI"),
    ("semantic layer gives a proof dependency", add_edge(**{"from": "FvHttp.Spec.Req", "to": "FvHttp.Exec.spec", "type": "PROOF_DEPENDS_ON"}),
     "may not give them"),
    ("semantic layer gives a premise", add_edge(**{"from": "FvHttp.Spec.Req", "to": "A:O9", "type": "REQUIRES_PREMISE"}), "may not give them"),
    ("assumption marked proved", sem(lambda s: node(s, "A:RFC-FIDELITY").__setitem__("status", "PROVED")), "an assumption is ASSUMED"),
    ("level written on a semantic node", sem(lambda s: node(s, "A:O9").__setitem__("level", "L4")), "unknown key 'level'"),
    ("evidence node in the semantic layer", sem(lambda s: s["nodes"].append({"id": "E:VALIDATION", "kind": "EVIDENCE", "label": "x", "ekind": "VALIDATION",
                                                                           "source": {"path": "docs/validation.md", "key": "RFC"}})),
     "evidence is registered in registry/evidence/external.json"),
    ("SUPPORTED_BY written in the semantic layer", add_edge(**{"from": "A:O9", "to": "E:AR-LOCAL", "type": "SUPPORTED_BY"}),
     "SUPPORTED_BY edges come only from the evidence registry"),
    ("unknown edge type", add_edge(**{"from": "FvHttp.Spec.Req", "to": "X:RFC9112", "type": "IMPLIES"}), "is not an edge type"),
    ("model anchor missing from the machine evidence", add_edge(**{"from": "FvHttp.Nowhere.parser", "to": "X:RFC9112", "type": "MODELS"}),
     "a constant must appear in the machine evidence"),
    ("MODELS into an assumption", add_edge(**{"from": "FvHttp.Spec.Req", "to": "A:O9", "type": "MODELS"}), "MODELS needs ['ARTIFACT']"),
    ("evidence registry cannot be read", lambda d: open(os.path.join(d, X), "w").write("{"), "registry/evidence/external.json: cannot be read"),
    ("refinement without a proof", sem(lambda s: next(e for e in s["edges"] if e.get("proved_by") == "AR-IMPL-0001").__setitem__("proved_by", "AR-IMPL-0999")),
     "an unproved refinement is an ASSUMPTION"),
    ("refinement credited to an unrelated theorem", sem(lambda s: next(e for e in s["edges"] if e.get("proved_by") == "AR-IMPL-0001").__setitem__("proved_by", "AR-HTTP-0002")),
     "does not state this refinement"),
    ("refinement condition that is not an assumption", sem(lambda s: next(e for e in s["edges"] if e.get("proved_by") == "AR-IMPL-0002").__setitem__("conditional_on", ["E:AR-LOCAL"])),
     "is not an ASSUMPTION"),
    ("refinement cycle", add_edge(**{"from": "FvHttp.NgxReqLine.NgxRL", "to": "FvHttp.NgxReqLine.ngx_reqline", "type": "REFINES", "proved_by": "AR-IMPL-0001"}),
     "REFINES cycle"),
    ("version that is not the object's", sem(lambda s: sedge(s, "A:PINGORA-SCOPE", "VALID_FOR_VERSION").__setitem__("version", "Pingora 0.10.0")),
     "is not the version of X:pingora-0.9.1"),
    ("node source that does not say it", sem(lambda s: node(s, "A:O9").__setitem__("source", {"path": "evidence/ev/theorems.json", "key": "外部义务 O99"})),
     "does not contain '外部义务 O99'"),
    ("duplicate semantic node", sem(lambda s: s["nodes"].append(copy.deepcopy(node(s, "A:O9")))), "duplicate node id"),
    ("assumption id in the wrong namespace", sem(lambda s: node(s, "A:O9").__setitem__("id", "X:O9")), "a ASSUMPTION id starts with A:"),
    ("trust ref to a missing assumption", lambda d: (lambda r: (T.set_("AR-HTTP-0002", ["trust", 2, "ref"], ["A:O10"])(r), T.save(d, r)))(T.load(d)),
     "'A:O10' is not an ASSUMPTION"),
    ("kernel-checked asset without dependency data", lambda d: (lambda ev: (ev["entries"]["FvHttp.Ambiguity.req_unique"].pop("deps"),
                                                                            T.save(d, ev, "registry/evidence/ar-local.json")))(T.load(d, "registry/evidence/ar-local.json")),
     "kernel CHECKED but no dependency data"),
    ("unresolved name in the definition graph", lambda d: (lambda ev: (ev["definitions"]["FvHttp.Spec.Req"].__setitem__("kind", "UNRESOLVED"),
                                                                       T.save(d, ev, "registry/evidence/ar-local.json")))(T.load(d, "registry/evidence/ar-local.json")),
     "could not resolve this name"),
    ("trust-base.json edited by hand", lambda d: (lambda tb: (tb["assets"]["AR-HTTP-0002"]["axioms"].__setitem__("status", "AXIOMS"),
                                                              T.save(d, tb, G.TRUST_BASE)))(T.load(d, G.TRUST_BASE)),
     "is not what the inputs give"),
    ("statistics edited by hand", lambda d: (lambda p: open(p, "w", encoding="utf-8").write(
        open(p, encoding="utf-8").read().replace("| 登记条目 | 31 |", "| 登记条目 | 32 |")))(os.path.join(d, "docs/ar-ii.md")),
     "statistics region is out of date"),
]


def prop_levels_not_inherited(g, sums):
    for aid, s in sums.items():
        own = [[l["system"], l["value"]] for l in g.by_id[aid].get("evidence_levels", [])]
        if s["evidence_levels"]["own"] != own:
            return f"{aid} shows levels {s['evidence_levels']['own']}, its own are {own}"
    # an asset that reaches a leveled asset gains nothing
    s = sums["AR-IMPL-0003"]
    if "AR-IMPL-0001" not in s["dependencies"]["registered_assets_reached"]:
        return "AR-IMPL-0003 should reach AR-IMPL-0001 (fixture)"
    return None


def prop_closed_keeps_model_assumptions(g, sums):
    s = sums["AR-HTTP-0001"]
    if s["axioms"]["status"] != "CLOSED":
        return "fixture: AR-HTTP-0001 is CLOSED"
    if "A:RFC-FIDELITY" not in [v["assumption"] for v in s["unproved_assumptions"]["via_statement"]]:
        return "AR-HTTP-0001 is CLOSED, yet its statement's RFC-fidelity assumption is not listed"
    return None


def prop_evidence_does_not_upgrade(g, sums):
    for s in sums.values():
        for a in s["assumption_evidence"]:
            if a["status"] != "ASSUMED":
                return f"{a['assumption']} became {a['status']}"
    if not any(a["evidence"] for s in sums.values() for a in s["assumption_evidence"]):
        return "fixture: some assumption has evidence"
    return None


def prop_missing_deps_unknown(g, sums):
    s = sums["AR-IMPL-0004"]
    if s["dependencies"]["status"] != "UNKNOWN" or "proof_direct_repository" in s["dependencies"]:
        return "AR-IMPL-0004 dependencies should be UNKNOWN, not a (possibly empty) list"
    if not any(u["item"] == "dependencies" for u in s["unknown"]):
        return "AR-IMPL-0004 does not list its dependencies as UNKNOWN"
    if not any(u["item"] == "unproved_assumptions.via_statement" for u in s["unknown"]):
        return "AR-IMPL-0004 does not list its statement-level assumptions as UNKNOWN"
    return None


def prop_all_questions(g, sums):
    if len(sums) != len([e for e in g.reg["entries"] if not e.get("withdrawn")]):
        return "not every asset has a summary"
    for aid, s in sums.items():
        miss = [q for q in QUESTIONS if q not in s]
        if miss:
            return f"{aid} lacks {miss}"
    return None


def prop_refinement_status(g, sums):
    st = {(e["from"], e["to"]): e["status"] for e in g.edges if e["type"] == "REFINES"}
    want = {("FvHttp.NgxReqLine.ngx_reqline", "FvHttp.NgxReqLine.NgxRL"): "PROVED",
            ("NginxFV.SpecRequestLine.parse", "FvHttp.NgxReqLine.ngx_reqline"): "CONDITIONAL",
            ("X:nginx-1.31.10:parse_request_line", "NginxFV.SpecRequestLine.parse"): "UNKNOWN"}
    for k, v in want.items():
        if st.get(k) != v:
            return f"REFINES {k} is {st.get(k)}, expected {v}"
    return None


def stale_local(d):
    ev = T.load(d, "registry/evidence/ar-local.json")
    ev["entries"]["FvHttp.NgxReqLine.ngx_reqline_refines"]["deps"]["inputs_fingerprint"] = "0" * 64
    T.save(d, ev, "registry/evidence/ar-local.json")


def prop_stale_is_history(g, sums):
    s = sums["AR-IMPL-0001"]
    if s["dependencies"]["freshness"] != "STALE" or s["dependencies"]["citable_now"]:
        return "STALE evidence is presented as citable"
    st = {(e["from"], e["to"]): e for e in g.edges if e["type"] == "REFINES"}
    e = st[("FvHttp.NgxReqLine.ngx_reqline", "FvHttp.NgxReqLine.NgxRL")]
    if e["status"] != "UNKNOWN" or "machine evidence STALE" not in e.get("why", []):
        return f"a refinement proved on other sources is still {e['status']}"
    return None


def stale_ci(d):
    ci = T.load(d, "registry/evidence/ci-runs.json")
    for r in ci["runs"]:
        r["object"]["files"][0][1] = "0" * 64
    T.save(d, ci, "registry/evidence/ci-runs.json")


def prop_stale_ci_not_citable(g, sums):
    for m in sums["AR-IMPL-0004"]["versions"]["machine_evidence"]:
        if m["citable_now"]:
            return f"{m['evidence']} on changed content is citable"
    return None


def xev(d, eid):
    x = T.load(d, X)
    return x, next(e for e in x["evidence"] if e["id"] == eid)


def evidence_added(d):
    x, e = xev(d, "AREV-VAL-RFC-EXAMPLES")
    e["relations"].append({"claim": "ARCL-O9", "relation": "SUPPORTS", "basis": "test"})
    T.save(d, x, X)


def prop_new_evidence_keeps_assumed(g, sums):
    a = next(a for a in sums["AR-HTTP-0002"]["assumption_evidence"] if a["assumption"] == "A:O9")
    if not any(e["relation"] == "SUPPORTS" for e in a["evidence"]) or a["status"] != "ASSUMED" or g.nodes["A:O9"]["status"] != "ASSUMED":
        return "evidence for O9 changed its status"
    return None


def old_version_support(d):
    x, e = xev(d, "AREV-PG-CF-ADVISORY")
    next(r for r in e["relations"] if r["claim"] == "ARCL-PINGORA-SCOPE")["relation"] = "SUPPORTS"
    T.save(d, x, X)


def supersede_scope_support(d):
    x, e = xev(d, "AREV-PG-MODEL-SCOPE")
    e["lifecycle"] = {"status": "SUPERSEDED", "superseded_by": "AREV-PG-FDA3317",
                      "history": e["lifecycle"]["history"] + [{"date": "2026-12-21", "to": "SUPERSEDED", "reason": "test"}]}
    T.save(d, x, X)


def prop_superseded_is_history(g, sums):
    a = next(a for a in sums["AR-EV-0001"]["assumption_evidence"] if a["assumption"] == "A:PINGORA-SCOPE")
    if not any(x["evidence"] == "E:AREV-PG-MODEL-SCOPE" and x["lifecycle"] == "SUPERSEDED" for x in a["evidence"]):
        return "the superseded record is not listed as history"
    if not any(u["item"] == "A:PINGORA-SCOPE" and "no valid supporting evidence" in u["why"] for u in sums["AR-EV-0001"]["unknown"]):
        return "an assumption whose only support is superseded is not listed as unknown"
    return None


def prop_old_version_evidence(g, sums):
    ev = {e["evidence"]: e["same_version"] for a in sums["AR-EV-0001"]["assumption_evidence"] if a["assumption"] == "A:PINGORA-SCOPE"
          for e in a["evidence"]}
    if ev.get("E:AREV-PG-CF-ADVISORY") != "NO":
        return f"evidence about Pingora < 0.5.0 is not marked as another version ({ev})"
    if not any("<- E:AREV-PG-CF-ADVISORY" in u["item"] for u in sums["AR-EV-0001"]["unknown"]):
        return "evidence about another version is not listed as not carried over"
    return None


def drop_conditions(d):
    s = T.load(d, SEM)
    refines(s, "AR-IMPL-0002").pop("conditional_on")
    T.save(d, s, SEM)


def prop_dropped_conditions_not_proved(g, sums):
    e = next(x for x in g.edges if x["type"] == "REFINES" and x.get("proved_by") == "AR-IMPL-0002")
    if e["status"] == "PROVED" or e["conditions_complete"] != "NO":
        return f"a refinement whose conditions were deleted is {e['status']} (complete: {e['conditions_complete']})"
    return None


def unresolve_basis(d):
    r = T.load(d)
    t = T.entry(r, "AR-IMPL-0002")["trust"][1]
    t.pop("ref")
    t["disposition"] = "UNRESOLVED"
    T.save(d, r)
    s = T.load(d, SEM)
    refines(s, "AR-IMPL-0002")["conditional_on"] = ["A:NGX-BRIDGE-SHARED-SOURCE"]
    T.save(d, s, SEM)


def prop_incomplete_basis_not_proved(g, sums):
    e = next(x for x in g.edges if x["type"] == "REFINES" and x.get("proved_by") == "AR-IMPL-0002")
    if e["status"] != "UNKNOWN" or e["conditions_complete"] != "UNKNOWN":
        return f"conditions of unknown completeness gave {e['status']} (complete: {e['conditions_complete']})"
    return None


def prop_weak_discharge_stays(g, sums):
    s = sums["AR-IMPL-0001"]
    o = [x for x in s["unproved_assumptions"]["own"] if x["node"] == "AR-IMPL-0001#t0"]
    if not o or o[0].get("discharge") != "UNKNOWN" or not any(u["item"] == "AR-IMPL-0001#t0" for u in s["unknown"]):
        return "a premise discharged by an UNKNOWN proof disappeared from the open items"
    return None


def prop_no_item_disappears(g, sums):
    g.errors.clear()
    s = copy.deepcopy(sums)
    s["AR-IMPL-0003"]["unproved_assumptions"]["own"].pop()
    g.trust_items_accounted(s)
    if not any("missing from the summary" in m for m in g.errors):
        return "a trust item dropped from a summary went unnoticed"
    return None


def prop_dispositions_cover(g, sums):
    n = sum(len(s["unproved_assumptions"]["own"]) + len(s["scope_notes"]) + len(s["discharged"]) for s in sums.values())
    unlinked = [o["node"] for s in sums.values() for o in s["unproved_assumptions"]["own"]
                if not o["assumptions"] and o["disposition"] not in ("UNRESOLVED", "DISCHARGED")]
    if unlinked:
        return f"items without assumption and without UNRESOLVED/DISCHARGED: {unlinked}"
    return None if n else "fixture: no correspondence items"


PROPERTY_CASES = [
    ("deleted refinement conditions never give PROVED", drop_conditions, prop_dropped_conditions_not_proved),
    ("refinement with an unresolved basis is UNKNOWN", unresolve_basis, prop_incomplete_basis_not_proved),
    ("premise discharged by an UNKNOWN proof stays open", None, prop_weak_discharge_stays),
    ("a trust item cannot disappear from a summary", None, prop_no_item_disappears),
    ("every correspondence item is classified", None, prop_dispositions_cover),
    ("evidence about another version is not carried over", old_version_support, prop_old_version_evidence),
    ("superseded evidence is history, not support", supersede_scope_support, prop_superseded_is_history),
    ("every asset answers the eight questions", None, prop_all_questions),
    ("levels are not inherited", None, prop_levels_not_inherited),
    ("CLOSED keeps model assumptions", None, prop_closed_keeps_model_assumptions),
    ("evidence does not upgrade an assumption", None, prop_evidence_does_not_upgrade),
    ("missing dependency data is UNKNOWN, not empty", None, prop_missing_deps_unknown),
    ("refinement status computed from the proving asset", None, prop_refinement_status),
    ("STALE local evidence is history", stale_local, prop_stale_is_history),
    ("STALE CI evidence is not citable", stale_ci, prop_stale_ci_not_citable),
    ("added evidence keeps the assumption ASSUMED", evidence_added, prop_new_evidence_keeps_assumed),
]


def main():
    bad = 0
    d = T.setup()
    try:
        g = check_files(d)
        if g.errors:
            print("FAIL unmodified graph:\n  " + "\n  ".join(g.errors[:10]))
            bad += 1
        else:
            print(f"ok   unmodified graph validates ({len(g.nodes)} nodes, {len(g.edges)} edges, {len(g.warnings)} warnings)")
    finally:
        shutil.rmtree(d)
    for name, mut, want in ERROR_CASES:
        d = T.setup()
        try:
            mut(d)
            g = check_files(d)
            hit = [m for m in g.errors if want in m]
            if not hit:
                print(f"FAIL {name}: expected an error containing {want!r}, got:\n  " + "\n  ".join(g.errors[:6] or ["(no error)"]))
                bad += 1
            else:
                print(f"ok   {name}: {hit[0][:110]}")
        finally:
            shutil.rmtree(d)
    for name, mut, prop in PROPERTY_CASES:
        d = T.setup()
        try:
            if mut:
                mut(d)
            g, sums = graph(d)
            why = prop(g, sums)
            if why:
                print(f"FAIL {name}: {why}")
                bad += 1
            else:
                print(f"ok   {name}")
        finally:
            shutil.rmtree(d)
    n = 1 + len(ERROR_CASES) + len(PROPERTY_CASES)
    print(f"{n} cases, {bad} failed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
