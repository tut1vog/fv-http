#!/usr/bin/env python3
"""Regression tests for scripts/ar-evidence.py (AR30; docs/ar-iii.md).

The unmodified registry must validate.  Each error case breaks the evidence
registry, or the material it cites, on purpose in a temporary copy of the
repository and must be rejected with the expected message.  The property
cases check the computed claim status and independence (docs/ar-iii.md
sections 4-7).  Exits 1 if any case behaves otherwise."""
import copy, importlib.util, os, shutil, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def _load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


T = _load("test_ar_check", "test_ar_check.py")       # setup(), load(), save()
E = _load("ar_evidence", "ar-evidence.py")
X = E.EXTERNAL
TODAY = "2026-12-21"


def check(d):
    R = E.Registry(d, today=TODAY).check()
    region = R.region()
    t = open(os.path.join(d, E.REPORT), encoding="utf-8").read()
    if E.replace_region(t, region) != t:
        R.err(E.REPORT, "generated region is out of date")
    return R


def mut(fn):
    def apply(d):
        x = T.load(d, X)
        fn(x)
        T.save(d, x, X)
    return apply


def ev(x, eid):
    return next(e for e in x["evidence"] if e["id"] == eid)


def cl(x, cid):
    return next(c for c in x["claims"] if c["id"] == cid)


def rel(x, eid, cid):
    return next(r for r in ev(x, eid)["relations"] if r["claim"] == cid)


def add_rel(eid, cid, relation, **kw):
    return mut(lambda x: ev(x, eid)["relations"].append(dict({"claim": cid, "relation": relation, "basis": "test"}, **kw)))


def setv(eid, keys, value):
    def f(x):
        o = ev(x, eid)
        for k in keys[:-1]:
            o = o[k]
        o[keys[-1]] = value
    return mut(f)


def edit_file(rel_path, old, new):
    def apply(d):
        p = os.path.join(d, rel_path)
        t = open(p, encoding="utf-8").read()
        assert old in t, old
        os.remove(p) if os.path.islink(p) else None
        open(p, "w", encoding="utf-8").write(t.replace(old, new, 1))
    return apply


def life(status, extra=(), **kw):
    return dict({"status": status, "history": [{"date": "2026-12-20", "to": "VALID", "reason": "test"}] + list(extra)}, **kw)


ERROR_CASES = [
    # AR22 schema and references
    ("unknown evidence type", setv("AREV-VAL-ABNF", ["type"], "BLOG_POST"), "type 'BLOG_POST' is not one of"),
    ("unregistered origin", setv("AREV-VAL-ABNF", ["origin"], "ORIG-NOWHERE"), "origin 'ORIG-NOWHERE' is not registered"),
    ("EV source that does not exist", setv("AREV-PG-CF-ADVISORY", ["sources"], ["SRC-NOWHERE"]), "'SRC-NOWHERE' is not in evidence/ev/sources.json"),
    ("reference to text that is not there", setv("AREV-VAL-ABNF", ["ref", "key"], "73 个报文示例"), "does not contain '73 个报文示例'"),
    ("reference to a missing EV record", setv("AREV-NODE-2022-09", ["ref", "id"], "F-ND-99"), "has no object with id 'F-ND-99'"),
    ("fingerprint missing", setv("AREV-VAL-ABNF", ["fingerprint"], None), "fingerprint missing"),
    ("referenced content changed while VALID", edit_file("evidence/ev/facts.json", "2022-09-23 的公告称 CVE-2022-32213", "2022-09-24 的公告称 CVE-2022-32213"),
     "AREV-NODE-2022-09: the referenced content changed since it was registered"),
    ("unregistered interpretation", setv("AREV-VAL-GARDEN", ["interpretation"], "INT-NOWHERE"), "interpretation 'INT-NOWHERE' is not registered"),
    ("graph node for non-machine evidence", setv("AREV-VAL-ABNF", ["graph_node"], "E:VALIDATION"), "graph_node is only for machine evidence"),
    # AR23 relations
    ("published case supports a formal claim", add_rel("AREV-PG-CF-ADVISORY", "ARCL-F-NGX-VST", "SUPPORTS"),
     "PUBLISHED_CASE cannot support a FORMAL claim"),
    ("formal proof supports a system claim", add_rel("AREV-WRITER-PROOFS", "ARCL-SYS-DEPLOYMENT-INCREMENT", "SUPPORTS"),
     "FORMAL_PROOF cannot support a SYSTEM claim"),
    ("model discrepancy used as support", mut(lambda x: rel(x, "AREV-NGX-BRIDGE-DIFFTEST", "ARCL-F-BRIDGE").__setitem__("relation", "SUPPORTS")),
     "MODEL_DISCREPANCY cannot support"),
    ("system claim without deployment evidence", add_rel("AREV-PG-CF-ADVISORY", "ARCL-SYS-DEPLOYMENT-INCREMENT", "SUPPORTS"),
     "a SYSTEM claim needs deployment evidence"),
    ("unknown relation", mut(lambda x: rel(x, "AREV-VAL-ABNF", "ARCL-RFC-FIDELITY").__setitem__("relation", "PROVES")), "relation 'PROVES' is not one of"),
    ("two relations to one claim", add_rel("AREV-VAL-ABNF", "ARCL-RFC-FIDELITY", "UNKNOWN"), "two relations to ARCL-RFC-FIDELITY"),
    ("evidence with no relation", setv("AREV-VAL-ABNF", ["relations"], []), "relations is empty"),
    # AR24 applicability
    ("support across versions", setv("AREV-PG-CF-ADVISORY", ["applicability", "versions"], ["Pingora 0.4.0"]), "SUPPORTS across versions"),
    ("refutation across versions", setv("AREV-NODE-2022-09", ["applicability", "versions"], ["Node.js 20.0.0"]), "REFUTES across versions"),
    ("support with no versions", setv("AREV-VAL-ABNF", ["applicability", "versions"], []), "applicability.versions is empty"),
    ("artifact that is not in the graph", setv("AREV-VAL-ABNF", ["applicability", "artifact"], "X:RFC9999"), "'X:RFC9999' is not an ARTIFACT"),
    # EV frozen results
    ("relation disagrees with EV's verdict", mut(lambda x: rel(x, "AREV-EV-RES-06", "ARCL-PG-FIX").__setitem__("relation", "SUPPORTS")),
     "RES-06 (EV-I-r1) is UNKNOWN; the relation must be UNKNOWN"),
    ("EV result cited for another claim", mut(lambda x: rel(x, "AREV-EV-RES-06", "ARCL-PG-FIX").__setitem__("ev_result", "RES-12")),
     "RES-12 judges CLM-12, but ARCL-PG-FIX is EV's CLM-06"),
    ("registry overrules a frozen EV result", mut(lambda x: (ev(x, "AREV-EV-TERM-DEPS")["relations"].pop(0), ev(x, "AREV-EV-RES-49")["relations"].clear())),
     "disagrees with EV's frozen verdict REFUTED on CLM-47"),
    # AR23 claim layering
    ("layer crossed without conditions", mut(lambda x: cl(x, "ARCL-NGX-C-REFINES-SPEC")["derived_from"][0].__setitem__("conditions", [])),
     "crosses from FORMAL to IMPLEMENTATION without a basis and conditions"),
    ("derivation down the layers", mut(lambda x: cl(x, "ARCL-F-BRIDGE").__setitem__("derived_from", [{"from": "ARCL-RFC-FIDELITY", "basis": "b", "conditions": ["c"]}])),
     "a FORMAL claim cannot be derived from a MODEL claim"),
    ("condition that is not an assumption", mut(lambda x: cl(x, "ARCL-NGX-C-REFINES-SPEC")["derived_from"][0]["conditions"].append("A:NOWHERE")),
     "condition 'A:NOWHERE' is not an ASSUMPTION"),
    ("claim derivation cycle", mut(lambda x: cl(x, "ARCL-WRITER-MODELS-IN-QW").__setitem__("derived_from", [{"from": "ARCL-WRITER-CLASS", "basis": "b", "conditions": ["c"]}])),
     "claim derivation cycle"),
    # AR26 independence
    ("circular derivation of evidence", setv("AREV-PG-CF-ADVISORY", ["derived_from"], ["AREV-EV-RES-01"]), "derived_from cycle"),
    ("replication that shares the origin", setv("AREV-VAL-LEAN", ["origin"], "ORIG-FVHTTP"),
     "replicates AREV-VAL-GENERATED but shares its origin"),
    ("replication that names nothing", mut(lambda x: ev(x, "AREV-VAL-LEAN").pop("replicates")), "an INDEPENDENT_REPLICATION names what it replicates"),
    # AR25 reproducibility
    ("material that does not exist", mut(lambda x: ev(x, "AREV-NGX-REQLINE-DIFFTEST")["reproducibility"]["materials"].append("implementations/nginx/difftest/none.sh")),
     "material 'implementations/nginx/difftest/none.sh' does not exist"),
    ("re-run that CI does not do", mut(lambda x: ev(x, "AREV-VAL-ABNF")["reproducibility"]["rerun"].__setitem__("command", "python3 validation/abnf/never.py")),
     "does not run 'python3 validation/abnf/never.py'"),
    ("REPRODUCIBLE without a re-run", mut(lambda x: ev(x, "AREV-VAL-ABNF")["reproducibility"].pop("rerun")), "REPRODUCIBLE needs rerun"),
    # AR27 lifecycle
    ("superseded record brought back", setv("AREV-NODE-2022-07", ["lifecycle"], life("VALID", [{"date": "2022-09-23", "to": "SUPERSEDED", "reason": "x"},
                                                                                           {"date": "2026-12-21", "to": "VALID", "reason": "x"}])),
     "SUPERSEDED -> VALID is not an allowed transition"),
    ("SUPERSEDED without a successor", mut(lambda x: ev(x, "AREV-NODE-2022-07")["lifecycle"].pop("superseded_by")), "SUPERSEDED needs superseded_by"),
    ("status that is not where the history ends", mut(lambda x: ev(x, "AREV-VAL-ABNF")["lifecycle"].__setitem__("status", "EXPIRED")),
     "lifecycle.status EXPIRED is not where its history ends (VALID)"),
    ("transition without a reason", mut(lambda x: ev(x, "AREV-VAL-ABNF")["lifecycle"]["history"][0].__setitem__("reason", "")), "needs date, to and reason"),
    ("STALE machine evidence kept VALID", setv("AREV-CI-156393054984", ["lifecycle"], life("VALID")), "machine evidence is STALE"),
    ("validity period passed", setv("AREV-VAL-ABNF", ["applicability", "valid_until"], "2020-01-01"), "valid_until 2020-01-01 has passed"),
    # AR28 conflicts
    ("conflict not recorded", mut(lambda x: x["conflicts"].pop(0)), "supporting and refuting evidence coexist; no conflict record lists"),
    ("conflicting evidence deleted", mut(lambda x: x["evidence"].remove(ev(x, "AREV-NODE-2022-07"))),
     "'AREV-NODE-2022-07' is not registered: conflicting evidence is kept, never deleted"),
    ("explained conflict without a reading", mut(lambda x: x["conflicts"][0].pop("reading")), "an EXPLAINED conflict states its reading"),
    # AR29 link to the dependency graph
    ("assumption with no claim", mut(lambda x: (x["claims"].remove(cl(x, "ARCL-EXTRACTION-TCB")))),
     "A:EXTRACTION-TCB: no claim of the evidence registry states this assumption"),
    ("claim for an assumption that is not in the graph", mut(lambda x: cl(x, "ARCL-O9").__setitem__("assumption", "A:O10")), "'A:O10' is not an ASSUMPTION"),
    ("generated region edited by hand", edit_file("docs/ar-iii.md", "| ARCL-PG-FIX | IMPLEMENTATION | — | CLM-06 | SINGLE_SOURCE",
                                                  "| ARCL-PG-FIX | IMPLEMENTATION | — | CLM-06 | SUPPORTED"), "generated region is out of date"),
]


def status(R, cid):
    return R.statuses()[cid]


def prop_single_origin(R):
    s = status(R, "ARCL-PG-FIX")
    if s["status"] != "SINGLE_SOURCE" or s["support"]["independent_groups"] != [["ORIG-CLOUDFLARE"]]:
        return f"three Cloudflare records count as {s['support']['independent_groups']} ({s['status']})"
    return None


def cve_derived_from_advisory(d):
    x = T.load(d, X)
    e = ev(x, "AREV-PG-CVE-2025-4366")
    e["origin"], e["derived_from"] = "ORIG-CVE-HACKERONE", ["AREV-PG-CF-ADVISORY"]
    T.save(d, x, X)


def prop_derived_not_independent(R):
    s = status(R, "ARCL-PG-FIX")
    if len(s["support"]["independent_groups"]) != 1 or s["status"] != "SINGLE_SOURCE":
        return f"a record derived from the advisory became a second independent source ({s['support']['independent_groups']})"
    return None


def prop_shared_interpretation(R):
    s = status(R, "ARCL-K3-IS-SMUGGLING")
    if s["status"] != "NOT_INDEPENDENT" or any(x["counted"] for x in s["support"]["records"]):
        return f"support built on the same human coding counted as independent ({s['status']})"
    return None


def prop_self_generated(R):
    s = status(R, "ARCL-RFC-FIDELITY")
    x = next(x for x in s["support"]["records"] if x["evidence"] == "AREV-VAL-WITNESS-RECHECK")
    if x["counted"] or "SELF_GENERATED" not in x["flags"]:
        return "the model checking its own witnesses counted as independent support"
    return None


def shared_premise(d):
    x = T.load(d, X)
    e = ev(x, "AREV-NGX-REQLINE-DIFFTEST")
    e["assumes"] = ["A:NGX-SHIM-LAYOUT"]
    e["relations"].append({"claim": "ARCL-NGX-C-REFINES-SPEC", "relation": "SUPPORTS", "basis": "test"})
    T.save(d, x, X)


def prop_shared_premise(R):
    s = status(R, "ARCL-NGX-C-REFINES-SPEC")
    x = next(x for x in s["support"]["records"] if x["evidence"] == "AREV-NGX-REQLINE-DIFFTEST")
    if x["counted"] or "CIRCULAR_PREMISE" not in x["flags"] or s["status"] != "NOT_INDEPENDENT":
        return f"evidence resting on the derivation's own unproved condition counted ({s['status']}, {x['flags']})"
    return None


def withdraw_lean(d):
    x = T.load(d, X)
    e = ev(x, "AREV-VAL-LEAN")
    e["lifecycle"] = life("WITHDRAWN", [{"date": "2026-12-21", "to": "WITHDRAWN", "reason": "test"}])
    T.save(d, x, X)


def prop_withdrawn_not_counted(R):
    s = status(R, "ARCL-RFC-FIDELITY")
    if s["status"] != "SINGLE_SOURCE":
        return f"withdrawing the only external replication left the claim {s['status']}"
    return None


def prop_conflict_keeps_history(R):
    s = status(R, "ARCL-NODE-FIX-2022-07")
    if s["status"] != "REFUTED" or s["relations"].get("SUPPORTS") != 1:
        return f"the superseded vendor claim is not kept next to the refutation ({s['status']}, {dict(s['relations'])})"
    return None


def unresolve_conflict(d):
    x = T.load(d, X)
    k = x["conflicts"][0]
    k["resolution"] = "UNRESOLVED"
    k.pop("reading")
    T.save(d, x, X)


def prop_unresolved_contested(R):
    s = status(R, "ARCL-NODE-FIX-2022-07")
    return None if s["status"] == "CONTESTED" else f"an unresolved conflict reads {s['status']}"


def expire_changed(d):
    edit_file("evidence/ev/facts.json", "2022-09-23 的公告称 CVE-2022-32213", "2022-09-24 的公告称 CVE-2022-32213")(d)
    x = T.load(d, X)
    ev(x, "AREV-NODE-2022-09")["lifecycle"] = life("EXPIRED", [{"date": "2026-12-21", "to": "EXPIRED", "reason": "test"}])
    T.save(d, x, X)


def prop_expired_change_is_warning(R):
    if any("AREV-NODE-2022-09" in m for m in R.errors):
        return "a changed reference of an EXPIRED record is an error: " + next(m for m in R.errors if "AREV-NODE-2022-09" in m)
    if not any("AREV-NODE-2022-09" in m and "changed" in m for m in R.warnings):
        return "the change is not reported"
    return None


def prop_no_proved(R):
    st = {s["status"] for s in R.statuses().values()}
    bad = st - set(E.STATUSES)
    return f"statuses outside the scale: {bad}" if bad else None


def prop_eight_answers(R):
    for eid in R.evidence:
        t = R.explain(eid)
        miss = [str(i) for i in range(1, 9) if f"\n{i}. " not in "\n" + t]
        if miss:
            return f"{eid} does not answer {', '.join(miss)}"
    return None


def prop_system_claims_unsupported(R):
    st = R.statuses()
    bad = [c for c, s in st.items() if R.claims[c]["layer"] == "SYSTEM" and s["status"] in E.SUPPORTISH]
    return f"system claims supported without deployment evidence: {bad}" if bad else None


PROPERTY_CASES = [
    ("a common source counts once", None, prop_single_origin),
    ("a derived record adds no independent source", cve_derived_from_advisory, prop_derived_not_independent),
    ("one human reading for model and yardstick is not independent", None, prop_shared_interpretation),
    ("model-generated checks of the model are not independent", None, prop_self_generated),
    ("proof and evidence sharing an unproved premise", shared_premise, prop_shared_premise),
    ("withdrawn evidence does not count", withdraw_lean, prop_withdrawn_not_counted),
    ("conflicting evidence is kept, not overwritten", None, prop_conflict_keeps_history),
    ("unresolved conflict is CONTESTED", unresolve_conflict, prop_unresolved_contested),
    ("changed content of an EXPIRED record is a warning", expire_changed, prop_expired_change_is_warning),
    ("no claim status means proved", None, prop_no_proved),
    ("every record answers the eight questions", None, prop_eight_answers),
    ("system claims have no deployment support", None, prop_system_claims_unsupported),
]


def main():
    bad = 0
    d = T.setup()
    try:
        R = check(d)
        if R.errors:
            print("FAIL unmodified registry:\n  " + "\n  ".join(R.errors[:10]))
            bad += 1
        else:
            print(f"ok   unmodified registry validates ({len(R.claims)} claims, {len(R.evidence)} evidence, {len(R.warnings)} warnings)")
    finally:
        shutil.rmtree(d)
    for name, m, want in ERROR_CASES:
        d = T.setup()
        try:
            m(d)
            R = check(d)
            hit = [x for x in R.errors if want in x]
            if not hit:
                print(f"FAIL {name}: expected an error containing {want!r}, got:\n  " + "\n  ".join(R.errors[:6] or ["(no error)"]))
                bad += 1
            else:
                print(f"ok   {name}: {hit[0][:110]}")
        finally:
            shutil.rmtree(d)
    for name, m, prop in PROPERTY_CASES:
        d = T.setup()
        try:
            if m:
                m(d)
            R = E.Registry(d, today=TODAY).check()
            why = prop(R)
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
