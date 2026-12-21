#!/usr/bin/env python3
"""Regression tests for scripts/ar-delta.py (AR39; docs/ar-iv.md).

Each case changes a temporary copy of the repository (often several things
at once), compares it with an unchanged copy, and checks the gate class,
the findings, the impact categories and the re-run plan.  Exits 1 if any
case behaves otherwise."""
import copy, importlib.util, os, shutil, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def _load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


T = _load("test_ar_check", "test_ar_check.py")
D = _load("ar_delta", "ar-delta.py")
X = "registry/evidence/external.json"


def _n_evidence():
    import json
    with open(os.path.join(HERE, "..", X), encoding="utf-8") as f:
        return len(json.load(f)["evidence"])


def _current_ci():
    """The VALID CI record that AR-IMPL-0004's compile status cites now
    (it changes whenever the nginx unit is rebuilt and re-recorded)."""
    import json
    with open(os.path.join(HERE, "..", X), encoding="utf-8") as f:
        x = json.load(f)
    return next(e for e in x["evidence"]
                if e["id"].startswith("AREV-CI-") and e["lifecycle"]["status"] == "VALID")


CI = _current_ci()["id"]
N_EV = _n_evidence()
CI_JOB = CI[len("AREV-CI-"):]


def ev(x, eid):
    return next(e for e in x["evidence"] if e["id"] == eid)


def ext(fn):
    def apply(d):
        x = T.load(d, X)
        fn(x)
        T.save(d, x, X)
    return apply


def lifecycle(eid, state, **kw):
    def f(x):
        e = ev(x, eid)
        e["lifecycle"] = dict({"status": state, "history": [{"date": "2026-12-20", "to": "VALID", "reason": "test"},
                                                            {"date": "2026-12-21", "to": state, "reason": "test"}]}, **kw)
    return ext(f)


def both(*fs):
    def apply(d):
        for f in fs:
            f(d)
    return apply


def registry(fn):
    def apply(d):
        r = T.load(d)
        fn(r)
        T.save(d, r)
    return apply


def semantic(fn):
    def apply(d):
        s = T.load(d, "registry/graph/semantic.json")
        fn(s)
        T.save(d, s, "registry/graph/semantic.json")
    return apply


def refines(s, by):
    return next(e for e in s["edges"] if e["type"] == "REFINES" and e.get("proved_by") == by)


def edit(rel, old, new, append=False):
    def apply(d):
        p = os.path.join(d, rel)
        t = open(p, encoding="utf-8").read()
        if os.path.islink(p):
            os.remove(p)
        open(p, "w", encoding="utf-8").write(t + new if append else t.replace(old, new, 1))
    return apply


def drop_trust(aid, idx):
    def f(r):
        e = T.entry(r, aid)
        for i in sorted(idx, reverse=True):
            e["trust"].pop(i)
    return registry(f)


def unresolve(aid, i):
    def f(r):
        t = T.entry(r, aid)["trust"][i]
        t["disposition"] = "UNRESOLVED"
        t.pop("ref", None)
    return registry(f)


def claim(x, cid):
    return next(c for c in x["claims"] if c["id"] == cid)


def conds(cid, fn, discharged=None):
    """Edit the conditions of a claim's (first) derivation."""
    def f(x):
        d = claim(x, cid)["derived_from"][0]
        d["conditions"] = fn(d["conditions"])
        if discharged:
            d["discharged"] = discharged
    return ext(f)


def second_source(x):
    """A second, independent VALID record for the nginx source version (so its claim becomes SUPPORTED)."""
    e = copy.deepcopy(ev(x, "AREV-NGX-SRC-HASH"))
    e["id"], e["origin"], e["sources"] = "AREV-NGX-SRC-HASH-2", "ORIG-HTTP-GARDEN", []
    x["evidence"].append(e)


WRITER_COND = "每个写出器模型就是对应 profile 写明版本与配置的真实写出器（docs/trusted-base.md：nginx 默认配置 L4，其余 L1）"


def new_evidence(x):
    e = copy.deepcopy(ev(x, "AREV-VAL-RFC-EXAMPLES"))
    e["id"] = "AREV-VAL-RFC-EXAMPLES-2"
    e["relations"] = [{"claim": "ARCL-O9", "relation": "IRRELEVANT", "basis": "test"}]
    x["evidence"].append(e)


def has(r, sev, rule, obj=None, text=None):
    return any(f["severity"] == sev and f["rule"] == rule and (obj is None or f["object"] == obj)
               and (text is None or text in f["message"]) for f in r["findings"])


def want(*conds):
    def check(r, imp):
        for ok, why in conds:
            if not ok(r, imp):
                return why
        return None
    return check


CASES = [
    ("nothing changed", None, [],
     want((lambda r, i: r["gate"] == "PASS", "gate is not PASS"),
          (lambda r, i: all(x["categories"] == ["UNAFFECTED"] for x in i["assets"].values()), "an asset is affected"),
          (lambda r, i: i["plan"][0]["check"] == "none", "a re-run is planned"))),
    ("CI expired and local evidence withdrawn together", both(lifecycle(CI, "EXPIRED"), lifecycle("AREV-AR-LOCAL", "WITHDRAWN")), [],
     want((lambda r, i: r["gate"] == "FAIL", "gate is not FAIL"),
          (lambda r, i: has(r, "FAIL", "G02", "AR-IMPL-0004", CI_JOB), "the asset status still resting on the expired CI job is not FAIL"),
          (lambda r, i: has(r, "FAIL", "G02", text="WITHDRAWN"), "kernel status resting on withdrawn local evidence is not FAIL"),
          (lambda r, i: has(r, "REVIEW", "C11", "ARCL-F-NGX-VST"), "the formal claim's loss of support is not reported"),
          (lambda r, i: has(r, "REVIEW", "C11", "ARCL-NGX-C-REFINES-SPEC", "主张本身未被反驳"), "the implementation claim is not suspended (or is said refuted)"),
          (lambda r, i: i["assets"]["AR-HTTP-0002"]["layers"]["proof_fact"] == "kept", "a kernel-checked theorem lost its proof fact"))),
    ("conditions deleted to make a refinement unconditional",
     both(drop_trust("AR-IMPL-0002", [0, 1]), semantic(lambda s: refines(s, "AR-IMPL-0002").pop("conditional_on"))), [],
     want((lambda r, i: r["gate"] == "FAIL", "gate is not FAIL"),
          (lambda r, i: has(r, "FAIL", "C03", text="condition was deleted"), "deleted trust items are not FAIL"),
          (lambda r, i: has(r, "FAIL", "C07", text="CONDITIONAL -> PROVED"), "the unconditional promotion is not FAIL"))),
    ("honest downgrade to UNKNOWN",
     both(unresolve("AR-IMPL-0002", 1), semantic(lambda s: refines(s, "AR-IMPL-0002")["conditional_on"].remove("A:NGX-SHIM-LAYOUT"))), [],
     want((lambda r, i: r["gate"] == "REVIEW", f"gate is not REVIEW"),
          (lambda r, i: has(r, "REVIEW", "C08", text="CONDITIONAL -> UNKNOWN"), "the downgrade is not REVIEW"),
          (lambda r, i: has(r, "REVIEW", "C04", "AR-IMPL-0002#t1"), "the newly unresolved item is not REVIEW"),
          (lambda r, i: any(x["implementation_guarantee"] == "suspended" for x in i["refines"].values()), "the implementation guarantee is not suspended"))),
    # the entry fragment names the counts as placeholders: new evidence edits no document
    ("new independent evidence", ext(new_evidence), [],
     want((lambda r, i: r["gate"] == "PASS", "gate is not PASS"),
          (lambda r, i: has(r, "INFO", "C12", "AREV-VAL-RFC-EXAMPLES-2"), "the new evidence is not INFO"),
          (lambda r, i: has(r, "INFO", "D01", "docs/ar-iii.md"), "the stage report's own count is not noted"))),
    ("broken registry id in a document", edit("docs/ar-iii.md", None, "\n见 AR-HTTP-0999 与 `A:NOWHERE`。\n", append=True), [],
     want((lambda r, i: has(r, "FAIL", "R01", text="AR-HTTP-0999"), "a missing asset id is not FAIL"),
          (lambda r, i: has(r, "FAIL", "R01", text="A:NOWHERE"), "a missing assumption is not FAIL"))),
    ("broken link in a document", edit("docs/ar-ii.md", None, "\n[x](nowhere.md)\n", append=True), [],
     want((lambda r, i: has(r, "FAIL", "R02", text="nowhere.md"), "a broken link is not FAIL"),)),
    ("declaration disagrees with the machine", edit("docs/entry/ar.md", "{{ar.evidence}} 条证据、{{ar.claims}}", f"{N_EV + 1} 条证据、27"), [],
     want((lambda r, i: has(r, "FAIL", "D01", text=f"({N_EV + 1}, 27)"), "a wrong count is not FAIL"),)),
    ("entry fragment states a correct count by hand", edit("docs/entry/ar.md", "{{ar.evidence}} 条证据、{{ar.claims}}", f"{N_EV} 条证据、27"), [],
     want((lambda r, i: has(r, "FAIL", "D01", text="{{ar.evidence}}"), "a hand-written count, even a correct one, is not FAIL"),)),
    ("source file changed", None, ["theories/Spec.v"],
     want((lambda r, i: "PROOF" in i["assets"]["AR-HTTP-0002"]["categories"], "a theorem whose proof reads Spec.v is not PROOF"),
          (lambda r, i: any("Spec.v" in c for x in i["assets"].values() for c in x["cause"]), "the cause does not name the file"),
          (lambda r, i: any("ar-collect.py --check" in p["check"] for p in i["plan"]), "the proof re-check is not planned"),
          (lambda r, i: i["assets"]["AR-HTTP-0002"]["layers"]["correspondence"] == "kept", "a proof change marked the correspondence for re-verification"))),
    ("evidence material changed", None, ["validation/examples/rfc-examples.json"],
     want((lambda r, i: "AREV-VAL-RFC-EXAMPLES" in i["evidence"], "the evidence citing the file is not reached"),
          (lambda r, i: "ARCL-RFC-FIDELITY" in i["claims"], "its claim is not reached"),
          (lambda r, i: any("EVIDENCE" in x["categories"] and x["layers"]["proof_fact"] == "kept" and x["layers"]["correspondence"] == "reverify"
                            for x in i["assets"].values()), "no asset relying on RFC fidelity is marked for re-verification with its proof kept"))),
    ("nginx unit file changed", None, ["implementations/nginx/clight/_shared/ngx_http_shim.h"],
     want((lambda r, i: "DIRECT" in i["assets"]["AR-IMPL-0004"]["categories"], "the VST asset is not DIRECT"),
          (lambda r, i: CI in i["evidence"], "the CI evidence is not reached"),
          (lambda r, i: any(p["check"].startswith("nginx-unit") for p in i["plan"]), "the nginx-unit job is not planned"))),
    ("expired local evidence and an extra explained conflict",
     both(lifecycle("AREV-AR-LOCAL", "EXPIRED"), ext(lambda x: x["conflicts"].insert(0, {
         "id": "CONF-03", "claim": "ARCL-F-BRIDGE", "evidence": ["AREV-NGX-BRIDGE-DIFFTEST", "AREV-AR-LOCAL"], "explanation": "test",
         "resolution": "EXPLAINED", "reading": "SUPPORTED", "source": {"path": "docs/nginx-bridge.md", "key": "改掉之后差分测试不再有分歧"}}))), [],
     want((lambda r, i: has(r, "REVIEW", "C11", "ARCL-F-BRIDGE", "SUPPORTED -> UNSUPPORTED"), "the explanation kept the bridge claim supported"),
          (lambda r, i: has(r, "REVIEW", "G06", "CONF-03"), "the stale explanation is not flagged"),
          (lambda r, i: not has(r, "FAIL", "G02"), "an expired (not withdrawn) local record is FAIL"))),
    ("source change, withdrawn evidence and a new assumption at once",
     both(lifecycle("AREV-VAL-LEAN", "WITHDRAWN"), semantic(lambda s: s["nodes"].append({
         "id": "A:NEW", "kind": "ASSUMPTION", "label": "x", "cls": "MODEL_SEMANTICS", "status": "ASSUMED",
         "source": {"path": "docs/assurance.md", "key": "规约忠实于 RFC"}}))), ["theories/Ambiguity.v"],
     want((lambda r, i: set(i["assets"]["AR-HTTP-0002"]["categories"]) >= {"DIRECT", "EVIDENCE"}, "categories are not combined"),
          (lambda r, i: has(r, "REVIEW", "C11", "ARCL-RFC-FIDELITY", "SUPPORTED -> SINGLE_SOURCE"), "losing the external replication is not REVIEW"),
          (lambda r, i: has(r, "REVIEW", "C15", "A:NEW"), "the new assumption is not disclosed"),
          (lambda r, i: has(r, "FAIL", "G01", text="A:NEW"), "an assumption without a claim passes"))),
    # AR-F07: condition sets are compared even when status and grade stay the same
    ("necessary condition deleted, status and grade unchanged",
     conds("ARCL-NGX-C-REFINES-SPEC", lambda c: [x for x in c if x != "A:NGX-SHIM-LAYOUT"]), [],
     want((lambda r, i: r["gate"] == "FAIL", "gate is not FAIL"),
          (lambda r, i: has(r, "FAIL", "C16", "ARCL-NGX-C-REFINES-SPEC", "A:NGX-SHIM-LAYOUT"), "the deleted condition is not FAIL"),
          (lambda r, i: not has(r, "FAIL", "C10"), "reported as a status change, but status and grade did not change"))),
    ("necessary condition replaced by a narrower one",
     conds("ARCL-NGX-C-REFINES-SPEC", lambda c: [x for x in c if x != "A:COMPCERT-ABI"] + ["CompCert 只用于 arm64 构建"]), [],
     want((lambda r, i: has(r, "FAIL", "C16", "ARCL-NGX-C-REFINES-SPEC", "replaced"), "the replacement is not FAIL"),
          (lambda r, i: has(r, "REVIEW", "C17", "ARCL-NGX-C-REFINES-SPEC", "CompCert 只用于"), "the new condition is not disclosed"))),
    ("condition discharged by a claim that is SUPPORTED now",
     both(ext(second_source), conds("ARCL-NGX-C-REFINES-SPEC", lambda c: [x for x in c if x != "A:NGX-SOURCE-VERSION"],
                                    [{"condition": "A:NGX-SOURCE-VERSION", "by": "ARCL-NGX-SOURCE-VERSION", "basis": "两条独立的版本记录"}])), [],
     want((lambda r, i: has(r, "INFO", "C16", "ARCL-NGX-C-REFINES-SPEC", "discharged by ARCL-NGX-SOURCE-VERSION"), "the discharge is not recognised"),
          (lambda r, i: not has(r, "FAIL", "C16"), "a discharged condition is FAIL"),
          (lambda r, i: not [f for f in r["findings"] if f["severity"] == "FAIL" and f["rule"] != "D01"],
           "a FAIL other than the (expected) entry-document count"))),
    ("condition discharged on a basis that is not SUPPORTED",
     conds("ARCL-NGX-C-REFINES-SPEC", lambda c: [x for x in c if x != "A:NGX-SOURCE-VERSION"],
           [{"condition": "A:NGX-SOURCE-VERSION", "by": "ARCL-NGX-SOURCE-VERSION", "basis": "单一来源"}]), [],
     want((lambda r, i: not has(r, "INFO", "C16", "ARCL-NGX-C-REFINES-SPEC"), "a single-source discharge passes the comparison (AR-F15: the condition still counts)"),
          (lambda r, i: has(r, "FAIL", "G01", text="SINGLE_SOURCE"), "the registry accepts a single-source discharge"))),
    ("condition discharged by the wrong claim",
     conds("ARCL-NGX-C-REFINES-SPEC", lambda c: [x for x in c if x != "A:NGX-SHIM-LAYOUT"],
           [{"condition": "A:NGX-SHIM-LAYOUT", "by": "ARCL-RFC-FIDELITY", "basis": "无关"}]), [],
     want((lambda r, i: not has(r, "INFO", "C16", "ARCL-NGX-C-REFINES-SPEC"), "an unrelated discharge passes (AR-F15: the condition still counts)"),
          (lambda r, i: has(r, "FAIL", "G01", text="discharged by 'ARCL-RFC-FIDELITY'"), "the registry accepts an unrelated discharge"))),
    # AR-F15: one discharge judgement for C10 and C16; free text needs a stated correspondence; the path counts
    ("free-text condition discharged by an unrelated SUPPORTED claim",
     both(ext(second_source), conds("ARCL-WRITER-CLASS", lambda c: [],
                                    [{"condition": WRITER_COND, "by": "ARCL-NGX-SOURCE-VERSION", "basis": "无关"}])), [],
     want((lambda r, i: has(r, "REVIEW", "G06", text="does not state that it establishes"), "the unrelated basis is not flagged for review"),
          (lambda r, i: not has(r, "FAIL", "C10") and not has(r, "FAIL", "C16", "ARCL-WRITER-CLASS"), "the kept condition is reported as dropped"),
          (lambda r, i: not has(r, "INFO", "C10") and not has(r, "INFO", "C11", "ARCL-WRITER-CLASS"), "the claim was upgraded on an unreviewed discharge"))),
    ("last free-text condition discharged by a claim that establishes it",
     both(ext(second_source), ext(lambda x: claim(x, "ARCL-NGX-SOURCE-VERSION").__setitem__("establishes", [WRITER_COND])),
          conds("ARCL-WRITER-CLASS", lambda c: [], [{"condition": WRITER_COND, "by": "ARCL-NGX-SOURCE-VERSION", "basis": "测试：声明了对应"}])), [],
     want((lambda r, i: has(r, "INFO", "C10", "ARCL-WRITER-CLASS", "discharged"), "C10 does not use the discharge"),
          (lambda r, i: not [f for f in r["findings"] if f["severity"] == "FAIL" and f["rule"] != "D01"],
           "a FAIL other than the (expected) entry-document counts"))),
    ("cross-layer derivation discharged on a model-layer claim",
     both(ext(lambda x: claim(x, "ARCL-RFC-FIDELITY").__setitem__("establishes", [WRITER_COND])),
          conds("ARCL-WRITER-CLASS", lambda c: [], [{"condition": WRITER_COND, "by": "ARCL-RFC-FIDELITY", "basis": "模型层"}])), [],
     want((lambda r, i: has(r, "FAIL", "G01", text="implementation-layer claim"), "a model-layer basis for a crossing derivation passes"),
          (lambda r, i: not has(r, "INFO", "C10"), "the condition left on an invalid discharge"))),
    ("limitation disclosed: a condition added",
     conds("ARCL-WRITER-CLASS", lambda c: c + ["只适用于默认配置"]), [],
     want((lambda r, i: r["gate"] == "REVIEW", "gate is not REVIEW"),
          (lambda r, i: has(r, "REVIEW", "C17", "ARCL-WRITER-CLASS", "只适用于默认配置"), "the added condition is not REVIEW"))),
    ("applicable versions changed, status unchanged",
     ext(lambda x: claim(x, "ARCL-NGX-C-REFINES-SPEC").__setitem__("versions", ["nginx 1.31.10", "nginx 1.27"])), [],
     want((lambda r, i: has(r, "REVIEW", "C19", "ARCL-NGX-C-REFINES-SPEC", "1.27"), "the version change is not REVIEW"),)),
    ("evidence record deleted", ext(lambda x: x["evidence"].remove(ev(x, "AREV-VAL-WITNESS-RECHECK"))), [],
     want((lambda r, i: has(r, "REVIEW", "C14", "AREV-VAL-WITNESS-RECHECK"), "deleting evidence is not reported"),
          (lambda r, i: has(r, "FAIL", "R01", text="AREV-VAL-WITNESS-RECHECK"), "documents still naming the deleted record pass"))),
]


def unit_cases(base):
    """Comparisons on hand-edited snapshots (rules that real data reach only through several files)."""
    out = []
    h = copy.deepcopy(base)
    c = h["claims"]["ARCL-WRITER-CLASS"]
    c["status"], c["grade"], c["conditions"], c["derivation_conditions"] = "SUPPORTED", "SUPPORTED", [], []
    c["direct_conditions"], c["inherited_conditions"] = [], []
    F = D.compare(base, h, {"assets": {}, "claims": {}, "refines": {}, "evidence": {}})
    out.append(("conditional claim made unconditional by dropping conditions",
                None if any(f["rule"] == "C10" and f["severity"] == "FAIL" for f in F) else "not FAIL"))
    h = copy.deepcopy(base)
    h["claims"]["ARCL-NGX-C-REFINES-SPEC"]["status"] = "SUPPORTED"
    h["claims"]["ARCL-F-NGX-VST"]["status"] = "UNSUPPORTED"
    F = D.consistency(h)
    out.append(("supported claim on an unsupported premise",
                None if any(f["rule"] == "G03" and f["severity"] == "FAIL" for f in F) else "not FAIL"))
    h = copy.deepcopy(base)
    h["assumptions"]["A:RFC-FIDELITY"]["claim_status"] = "REFUTED"
    F = D.consistency(h)
    out.append(("theorem relying on a refuted assumption is REVIEW, not FAIL",
                None if any(f["rule"] == "G04" and f["severity"] == "REVIEW" for f in F) and not any(f["rule"] == "G04" and f["severity"] == "FAIL" for f in F)
                else "wrong severity"))
    h = copy.deepcopy(base)
    c = h["claims"]["ARCL-NGX-C-REFINES-SPEC"]
    b = copy.deepcopy(base)
    b["claims"]["ARCL-NGX-C-REFINES-SPEC"]["inherited_conditions"] = ["上游条件"]
    F = D.compare(b, h, {"assets": {}, "claims": {}, "refines": {}, "evidence": {}})
    out.append(("inherited condition lost, status and grade unchanged",
                None if any(f["rule"] == "C16" and f["severity"] == "FAIL" and "inherited" in f["message"] for f in F) else "not FAIL"))
    # AR-F15: an inherited condition is discharged only on its own dependency path
    for who, ok in (("ARCL-PG-FIX", False), ("ARCL-F-NGX-VST", True)):
        h2 = copy.deepcopy(h)
        h2["discharges"] = [{"claim": who, "from": "x", "condition": "上游条件", "by": "y", "verdict": "VALID"}]
        F = D.compare(b, h2, {"assets": {}, "claims": {}, "refines": {}, "evidence": {}})
        hit = {f["severity"] for f in F if f["rule"] == "C16" and "上游条件" in f["message"]}
        out.append((f"inherited condition discharged on {'its path' if ok else 'another claim (same text)'}",
                    None if hit == ({"INFO"} if ok else {"FAIL"}) else f"got {hit}"))
    h = copy.deepcopy(base)
    k = next(iter(h["refines"]))
    h["refines"][k]["required"] = h["refines"][k]["required"][1:]
    h["refines"][k]["conditional_on"] = h["refines"][k]["conditional_on"][1:]
    F = D.compare(base, h, {"assets": {}, "claims": {}, "refines": {}, "evidence": {}})
    out.append(("refinement condition removed with the status unchanged",
                None if any(f["rule"] == "C18" and f["severity"] == "FAIL" for f in F) else "not FAIL"))
    return out


def main():
    bad = 0
    d0 = T.setup()
    try:
        base = D.snapshot(d0)
    finally:
        shutil.rmtree(d0)
    for name, why in unit_cases(base):
        print(("ok   " if not why else "FAIL ") + name + ("" if not why else f": {why}"))
        bad += bool(why)
    for name, mut, files, check in CASES:
        d = T.setup()
        try:
            if mut:
                mut(d)
            head = D.snapshot(d)
            imp = D.impact(head, base, files)
            F = D.compare(base, head, imp)
            r = D.report(base, head, imp, F)
            D.report_md(r)
            why = check(r, imp)
            if why:
                print(f"FAIL {name}: {why}\n  " + "\n  ".join(f"{f['severity']} {f['rule']} {f['object']}: {f['message'][:100]}"
                                                         for f in F if f["severity"] != "INFO" or f["rule"] != "G05")[:1500])
                bad += 1
            else:
                print(f"ok   {name} ({r['gate']})")
        finally:
            shutil.rmtree(d)
    n = len(CASES) + 3
    print(f"{n} cases, {bad} failed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
