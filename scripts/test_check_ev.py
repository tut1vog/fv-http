#!/usr/bin/env python3
"""Regression tests for scripts/check-ev.py: each mutation of the EV data
must be rejected, and the unmodified data must pass."""

import json
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))


def setup():
    d = tempfile.mkdtemp(prefix="check-ev-")
    os.makedirs(os.path.join(d, "scripts"))
    os.makedirs(os.path.join(d, "docs"))
    shutil.copy(os.path.join(ROOT, "scripts", "check-ev.py"), os.path.join(d, "scripts"))
    # final-6.json names other scripts in its check commands (EV58); they only need to exist
    for f in os.listdir(os.path.join(ROOT, "scripts")):
        if f != "check-ev.py" and os.path.isfile(os.path.join(ROOT, "scripts", f)):
            open(os.path.join(d, "scripts", f), "w").close()
    shutil.copytree(os.path.join(ROOT, "evidence"), os.path.join(d, "evidence"))
    for f in os.listdir(os.path.join(ROOT, "docs")):
        if f.startswith("ev-") and f.endswith(".md"):
            shutil.copy(os.path.join(ROOT, "docs", f), os.path.join(d, "docs"))
    os.symlink(os.path.join(ROOT, "theories"), os.path.join(d, "theories"))
    os.symlink(os.path.join(ROOT, "implementations"), os.path.join(d, "implementations"))
    return d


def run(d, freeze_first=False):
    script = os.path.join(d, "scripts", "check-ev.py")
    if freeze_first:
        # Register new entries first (existing hashes are never overwritten),
        # so that the rule under test, not the freeze, has to reject them.
        subprocess.run([sys.executable, "-I", script, "--freeze", "--write-summary"], capture_output=True, text=True)
    p = subprocess.run([sys.executable, "-I", script], capture_output=True, text=True)
    return p.returncode, p.stdout


def edit(d, name, fn):
    path = os.path.join(d, "evidence", "ev", name)
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
    fn(data)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)


def result(data, rid):
    return next(r for rd in data["rounds"] for r in rd["results"] if r["id"] == rid)


def claim(data, cid):
    return next(c for c in data["claims"] if c["id"] == cid)


def m_forbidden(d):
    edit(d, "facts.json", lambda x: x["facts"][0].__setitem__("statement", x["facts"][0]["statement"] + " Hidden"))


def m_internal(d):
    edit(d, "facts.json", lambda x: x["facts"][0]["evidence"].append({"source": "SRC-DA78", "locator": "§8", "quote": "x"}))


def m_unknown_theorem(d):
    edit(d, "claims.json", lambda x: claim(x, "CLM-02")["formal_refs"].append("Kettle.no_such_theorem"))


def m_hist_supported(d):
    def f(x):
        r = result(x, "RES-05")
        r["verdict"] = "SUPPORTED"
    edit(d, "results.json", f)


def m_unknown_no_question(d):
    edit(d, "results.json", lambda x: result(x, "RES-05").pop("open_question"))


def m_empirical(d):
    edit(d, "results.json", lambda x: result(x, "RES-01").__setitem__("novelty", "EMPIRICAL"))


def m_theoretical(d):
    edit(d, "results.json", lambda x: result(x, "RES-07").__setitem__("novelty", "THEORETICAL"))


def m_unconditional(d):
    edit(d, "claims.json", lambda x: claim(x, "CLM-10").__setitem__("guarantee", "unconditional_impl"))


def m_drop_round(d):
    edit(d, "results.json", lambda x: x.__setitem__("rounds", []))


def m_frozen_result(d):
    edit(d, "results.json", lambda x: result(x, "RES-06").__setitem__("verdict", "SUPPORTED"))


def m_prior_sample(d):
    edit(d, "controls.json", lambda x: next(c for c in x["controls"] if c["origin"] == "DA78").__setitem__("prior_sample", False))


def m_no_evidence(d):
    edit(d, "results.json", lambda x: result(x, "RES-12").__setitem__("evidence", {"facts": [], "controls": [], "formal": []}))


def m_dup(d):
    edit(d, "facts.json", lambda x: x["facts"].append(dict(x["facts"][0])))


def m_summary(d):
    path = os.path.join(d, "docs", "ev-v1.md")
    with open(path, encoding="utf-8") as f:
        s = f.read()
    with open(path, "w", encoding="utf-8") as f:
        f.write(s.replace("| `SUPPORTED` |", "| `SUPPORTED` | 9 |", 1))


def m_claim_text(d):
    # EV-F01: a frozen claim cannot be reworded under the same id.
    edit(d, "claims.json", lambda x: claim(x, "CLM-01").__setitem__("text", claim(x, "CLM-01")["text"] + "（改写）"))


def m_source_changed(d):
    edit(d, "sources.json", lambda x: x["sources"][1].__setitem__("version_scope", "Pingora < 0.6.0"))


def m_source_removed(d):
    edit(d, "sources.json", lambda x: x["sources"].pop())


def m_claim_removed(d):
    edit(d, "claims.json", lambda x: x["claims"].pop(0))


def m_bad_supersedes(d):
    edit(d, "claims.json", lambda x: x["claims"].append(dict(claim(x, "CLM-01"), id="CLM-01.9", supersedes="CLM-99")))


def m_no_independence(d):
    edit(d, "results.json", lambda x: x.__setitem__("independence", {}))


def m_empirical_dependent(d):
    def f(x):
        r = result(x, "RES-01")
        r["novelty"] = "EMPIRICAL"
        r["independent_confirmation"] = ["SRC-CF-PINGORA"]
    edit(d, "results.json", f)


def rem(data, mid):
    return next(m for m in data["items"] if m["id"] == mid)


def new_rem(d, mid, fn):
    """A new remediation entry that supersedes mid (EV-F03), changed by fn."""
    def f(x):
        m = json.loads(json.dumps(rem(x, mid)))
        m["id"], m["supersedes"] = mid + ".9", mid
        fn(m)
        x["items"].append(m)
    edit(d, "remediation.json", f)


def fresh(fn):
    fn.freeze_first = True
    return fn


# EV-F03: frozen theorem audits and remediation entries cannot be rewritten.
def m_theorem_changed(d):
    edit(d, "theorems.json", lambda x: next(t for t in x["theorems"] if t["ref"] == "ExpectTiming.expect_timing_safe")
         .__setitem__("conclusion", "服务器读出的就是发送方发出的全部请求"))


def m_theorem_removed(d):
    edit(d, "theorems.json", lambda x: x["theorems"].pop())


def m_sufficiency_any(d):
    edit(d, "remediation.json", lambda x: rem(x, "RM-PG-01")["sufficiency"].__setitem__("conditions", ["任意服务器，无前提"]))


def m_remediation_emptied(d):
    edit(d, "remediation.json", lambda x: x.__setitem__("items", []))


@fresh
def m_theorem_bad_supersedes(d):
    def f(x):
        t = dict(x["theorems"][0], rev=2, supersedes="Ambiguity.req_unique@7")
        x["theorems"].append(t)
    edit(d, "theorems.json", f)


# Rules on new entries (registered first, so the rule itself must reject them).
@fresh
def m_r2_established(d):
    new_rem(d, "RM-PG-01", lambda m: m["layers"]["R2"].__setitem__("status", "ESTABLISHED"))


@fresh
def m_r1_implies_r2(d):
    # A vendor "fixed" claim alone does not give R2.
    new_rem(d, "RM-ND-02", lambda m: m["layers"]["R2"].update(status="CONDITIONAL", evidence=["Ambiguity.req_unique"]))


@fresh
def m_witness_sufficiency(d):
    # Sufficiency must rest on general theorems, not witnesses or instances.
    new_rem(d, "RM-PG-01", lambda m: m["sufficiency"].__setitem__("formal_refs", ["ExpectTiming.expect_skip_smuggles"]))


@fresh
def m_no_nonvacuity(d):
    new_rem(d, "RM-RFC-02", lambda m: m["nonvacuity"].pop("normal_accepted"))


@fresh
def m_r3_version_mismatch(d):
    def f(m):
        m["layers"]["R3"].update(status="CONDITIONAL", evidence=["PingoraReq.pg_req_agree"])
        m["impl_evidence"]["model_satisfies"] = {"status": "Supported", "note": "x"}
        m["r3_parts"] = parts()
    new_rem(d, "RM-PG-01", f)


@fresh
def m_r3_no_impl_evidence(d):
    def f(m):
        m["layers"]["R3"].update(status="CONDITIONAL", evidence=["LlhttpReq.node_req_agree"])
        m["impl_evidence"]["version_alignment"] = "same"
    new_rem(d, "RM-ND-01", f)


@fresh
def m_r4_no_deployment(d):
    new_rem(d, "RM-RFC-02", lambda m: m["layers"]["R4"].update(status="CONDITIONAL", evidence=["Refine.compose"]))


@fresh
def m_r1_no_vendor(d):
    new_rem(d, "RM-ND-02", lambda m: m["layers"]["R1"].__setitem__("evidence", ["F-RFC-02"]))


TYPED = {"R3a": ("LlhttpReq.node_req_agree", "model_theorem", "llhttp 模型"),
         "R3b": ("Src.llhttp_refines", "source_proof", "llhttp.c"),
         "R3c": ("SRC-LLHTTP-4B9B57D", "version_record", "llhttp 版本"),
         "R3d": ("Env.llhttp_contracts", "contract_proof", "被调函数")}


def parts(**st):
    out = {}
    for k in ("R3a", "R3b", "R3c", "R3d"):
        v = st.get(k, "CONDITIONAL")
        ref, ty, obj = TYPED[k]
        out[k] = {"status": v, "evidence": [{"ref": ref, "type": ty, "object": obj}],
                  "evidence_status": "Established" if v == "ESTABLISHED" else "Supported",
                  "open_assumptions": [] if v == "ESTABLISHED" else ["x"]}
    return out


def r3_base(m):
    """A consistent CONDITIONAL R3 record (EV-F07)."""
    m["layers"]["R3"].update(status="CONDITIONAL", evidence=["LlhttpReq.node_req_agree"])
    m["impl_evidence"]["version_alignment"] = "same"
    m["impl_evidence"]["model_satisfies"] = {"status": "Supported", "note": "x"}
    m["impl_evidence"]["source_refinement"] = {"status": "Supported", "note": "x"}
    m["impl_evidence"]["contracts"] = {"status": "Supported", "note": "x"}
    m["r3_parts"] = parts()


# EV-F04: R3 may be decided while R2 is open; this must be accepted.
@fresh
def p_r3_without_r2(d):
    new_rem(d, "RM-ND-01", r3_base)


# EV-F06: the reviewer's case -- same version, model Supported, source
# refinement OpenS, R3 ESTABLISHED -- must be rejected.
@fresh
def m_r3_established_loose(d):
    def f(m):
        m["layers"]["R3"].update(status="ESTABLISHED", evidence=["LlhttpReq.node_req_agree"])
        m["impl_evidence"]["version_alignment"] = "same"
        m["impl_evidence"]["model_satisfies"] = {"status": "Supported", "note": "x"}
        m["impl_evidence"]["source_refinement"] = {"status": "OpenS", "note": ""}
    new_rem(d, "RM-ND-01", f)


@fresh
def m_r3_above_parts(d):
    def f(m):
        m["layers"]["R3"].update(status="ESTABLISHED", evidence=["LlhttpReq.node_req_agree"])
        m["impl_evidence"]["version_alignment"] = "same"
        m["impl_evidence"]["model_satisfies"] = {"status": "Established", "note": "x"}
        m["r3_parts"] = parts(R3a="ESTABLISHED", R3b="ESTABLISHED", R3c="ESTABLISHED")
    new_rem(d, "RM-ND-01", f)


@fresh
def m_r3_part_established_open(d):
    def f(m):
        r3_base(m)
        m["r3_parts"]["R3b"].update(status="ESTABLISHED", evidence_status="Supported")
    new_rem(d, "RM-ND-01", f)


def m_unaudited_theorem(d):
    # v2 rounds may cite only theorems whose scope is recorded in theorems.json.
    edit(d, "theorems.json", lambda x: x["theorems"].pop(0))


def m_summary2(d):
    path = os.path.join(d, "docs", "ev-v2.md")
    with open(path, encoding="utf-8") as f:
        s = f.read()
    with open(path, "w", encoding="utf-8") as f:
        pre, post = s.split("<!-- ev2-summary:begin -->", 1)
        f.write(pre + "<!-- ev2-summary:begin -->" + post.replace("`NONE`", "`UNKNOWN`", 1))


def ctr(data, cid):
    return next(c for c in data["contributions"] if c["id"] == cid)


def new_ct(d, cid, fn):
    """A new contribution entry that supersedes cid (EV-F03), changed by fn."""
    def f(x):
        c = json.loads(json.dumps(ctr(x, cid)))
        c["id"], c["supersedes"] = cid + ".9", cid
        fn(c)
        x["contributions"].append(c)
    edit(d, "contributions.json", f)


# EV-III: contributions and novelty levels.
def m_contribution_changed(d):
    edit(d, "contributions.json", lambda x: ctr(x, "CT-07").__setitem__("novelty_n", "N3"))


def m_lit_forbidden(d):
    edit(d, "facts-3.json", lambda x: x["facts"][2].__setitem__("statement", x["facts"][2]["statement"] + " BoundaryViolation"))


@fresh
def m_n3_to_n4(d):
    # N3 is never promoted to N4 without external review evidence.
    new_ct(d, "CT-12", lambda c: c.__setitem__("novelty_n", "N4"))


@fresh
def m_n4_self_review(d):
    def f(c):
        c["novelty_n"] = "N4"
        c["external_review"] = [{"reviewer": "the same agent", "independent": False, "source": "SRC-LIT-TREQS"}]
    new_ct(d, "CT-12", f)


@fresh
def m_n3_no_prior_art(d):
    new_ct(d, "CT-07", lambda c: c.__setitem__("novelty_n", "N3"))


@fresh
def m_n3_thin_search(d):
    new_ct(d, "CT-12", lambda c: c["prior_art"].__setitem__("keywords", ["HTTP smuggling proof"]))


@fresh
def m_n3_witness_only(d):
    def f(c):
        c["formal_refs"] = ["SDConsolidate.corruption_strict"]
    new_ct(d, "CT-12", f)


@fresh
def m_n0_without_math(d):
    new_ct(d, "CT-08", lambda c: c.__setitem__("novelty_n", "N0"))


@fresh
def m_n2_single_item(d):
    new_ct(d, "CT-08", lambda c: c.__setitem__("novelty_n", "N2"))


@fresh
def m_ct_unaudited_ref(d):
    new_ct(d, "CT-10", lambda c: c["formal_refs"].append("ILResource.frame_bits"))


@fresh
def m_ct_non_lit_fact(d):
    new_ct(d, "CT-08", lambda c: c["principles"].append("F-PG-01"))


@fresh
def m_novelty_mismatch(d):
    def f(x):
        rd = json.loads(json.dumps(next(r for r in x["rounds"] if r["round"] == "EV-III-r3")))
        rd["round"], rd["frozen"] = "EV-T", False
        rd["results"] = [dict(rd["results"][5], id="RES-T1", novelty="THEORETICAL")]
        x["rounds"].append(rd)
        x["independence"]["EV-T"] = x["independence"]["EV-III-r3"]
    edit(d, "results.json", f)


# --- EV-IV (implementation assurance) ---

def impl_edit(d, fn, unfreeze=True):
    """Edit implementation.json; with unfreeze, drop its whole-file hash so that
    --freeze re-registers it and the rule under test has to reject the edit."""
    edit(d, "implementation.json", fn)
    if unfreeze:
        def u(fz):
            fz["files"].pop("evidence/ev/implementation.json", None)
        edit(d, "freeze.json", u)


def layer(x, lid):
    return next(L for L in x["layers"] if L["id"] == lid)


def m_impl_changed(d):
    impl_edit(d, lambda x: x["r3"].update(R3="CONDITIONAL"), unfreeze=False)


@fresh
def m_impl_composed_established(d):
    def f(x):
        L = layer(x, "IA-L6")
        L.update(rating="ESTABLISHED", external_assumptions=[])
        L["machine_check"]["status"] = "Established"
    impl_edit(d, f)


@fresh
def m_impl_contract_count(d):
    impl_edit(d, lambda x: x["contracts"].update(unproved=0))


@fresh
def m_impl_r3_established(d):
    impl_edit(d, lambda x: x["r3"].update(R3="ESTABLISHED"))


@fresh
def m_impl_r3_part_loose(d):
    def f(x):
        x["r3"]["r3_parts"]["R3d"].update(status="ESTABLISHED", evidence=["ImplSecure.impl_sat"])
    impl_edit(d, f)


@fresh
def m_impl_bad_edge_kind(d):
    impl_edit(d, lambda x: x["chain"][4].update(kind="trusted"))


@fresh
def m_impl_conditional_no_assumption(d):
    impl_edit(d, lambda x: layer(x, "IA-L5").update(external_assumptions=[]))


@fresh
def m_impl_unknown_ref(d):
    impl_edit(d, lambda x: layer(x, "IA-L3").update(refs=["Verif_nonexistent.body_ngx_magic"]))


def m_impl_audit_unknown(d):
    def f(x):
        r = result(x, "RES-48")
        r.setdefault("evidence", {})["audit"] = ["IA-E99"]
    edit(d, "results.json", f)


# --- EV-F07: implementation evidence consistency ---

# The reviewer's EV-IV case: model Supported, source refinement OpenS,
# R3a-R3d all ESTABLISHED on one model theorem, R3 ESTABLISHED.
@fresh
def m_f07_reviewer_case(d):
    def f(m):
        m["layers"]["R3"].update(status="ESTABLISHED", evidence=["LlhttpReq.node_req_agree"])
        m["impl_evidence"]["version_alignment"] = "same"
        m["impl_evidence"]["model_satisfies"] = {"status": "Supported", "note": "x"}
        m["impl_evidence"]["source_refinement"] = {"status": "OpenS", "note": ""}
        m["r3_parts"] = {k: {"status": "ESTABLISHED", "evidence_status": "Established", "open_assumptions": [],
                             "evidence": [{"ref": "LlhttpReq.node_req_agree", "type": t, "object": "x"}]}
                         for k, t in (("R3a", "model_theorem"), ("R3b", "source_proof"),
                                      ("R3c", "version_record"), ("R3d", "contract_proof"))}
    new_rem(d, "RM-ND-01", f)


@fresh
def m_f07_untyped(d):
    def f(m):
        r3_base(m)
        m["r3_parts"]["R3b"]["evidence"] = ["Src.llhttp_refines"]
    new_rem(d, "RM-ND-01", f)


@fresh
def m_f07_shared_ref(d):
    def f(m):
        r3_base(m)
        m["r3_parts"]["R3c"]["evidence"] = [{"ref": "LlhttpReq.node_req_agree", "type": "version_record", "object": "x"}]
    new_rem(d, "RM-ND-01", f)


@fresh
def m_f07_wrong_type(d):
    def f(m):
        r3_base(m)
        m["r3_parts"]["R3b"]["evidence"][0]["type"] = "model_theorem"
    new_rem(d, "RM-ND-01", f)


@fresh
def m_f07_above_source(d):
    def f(m):
        r3_base(m)
        m["impl_evidence"]["source_refinement"] = {"status": "OpenS", "note": ""}
        m["layers"]["R3"]["status"] = "UNKNOWN"
    new_rem(d, "RM-ND-01", f)


@fresh
def m_f07_evidence_status(d):
    def f(m):
        r3_base(m)
        m["r3_parts"]["R3b"]["evidence_status"] = "Established"
    new_rem(d, "RM-ND-01", f)


@fresh
def m_f07_r3c_incomplete(d):
    def f(m):
        r3_base(m)
        m["r3_parts"]["R3c"].update(status="ESTABLISHED", evidence_status="Established", open_assumptions=[])
    new_rem(d, "RM-ND-01", f)


@fresh
def m_f07_no_contracts(d):
    def f(m):
        r3_base(m)
        del m["impl_evidence"]["contracts"]
    new_rem(d, "RM-ND-01", f)


# --- EV-V (comparison, EV-F08) ---

# Protocol v7 rule 37: the v6 rules apply to the latest version of each file, so a
# mutation that tests a v6 rule (and re-freezes the file) edits the latest version.
LATEST = {"comparison-2.json": "comparison-3.json", "final-6.json": "final-7.json"}


def frozen_edit(d, name, fn, unfreeze=True):
    if unfreeze and name in LATEST and os.path.exists(os.path.join(d, "evidence", "ev", LATEST[name])):
        name = LATEST[name]
    edit(d, name, fn)
    if unfreeze:
        def u(fz):
            fz["files"].pop("evidence/ev/" + name, None)
        edit(d, "freeze.json", u)


def ans(x, q, g):
    return next(a for a in x["answers"] if a["question"] == q and a["group"] == g)


def inc(x, q):
    return next(i for i in x["increments"] if i["question"] == q)


def m_cmp_changed(d):
    frozen_edit(d, "comparison.json", lambda x: ans(x, "Q06", "B2").update(strength="STATED"), unfreeze=False)


@fresh
def m_cmp_questions(d):
    frozen_edit(d, "comparison.json", lambda x: x["questions"].pop())


@fresh
def m_cmp_b0_formal(d):
    frozen_edit(d, "comparison.json", lambda x: ans(x, "Q01", "B0")["evidence"]["formal"].append("Ambiguity.req_unique"))


@fresh
def m_cmp_b1_internal(d):
    frozen_edit(d, "comparison.json", lambda x: ans(x, "Q02", "B1")["evidence"]["sources"].append("SRC-DA78"))


@fresh
def m_cmp_b1_eng_in_b0(d):
    frozen_edit(d, "comparison.json", lambda x: ans(x, "Q04", "B0").update(strength="TESTED", evidence={"facts": ["F-ENG-01"]}))


@fresh
def m_cmp_b1_proof(d):
    frozen_edit(d, "comparison.json", lambda x: ans(x, "Q04", "B1").update(strength="CONDITIONAL_PROOF"))


@fresh
def m_cmp_not_monotone(d):
    frozen_edit(d, "comparison.json", lambda x: ans(x, "Q07", "B1").update(strength="NONE"))


@fresh
def m_cmp_none_but_stronger(d):
    def f(x):
        i = inc(x, "Q04")
        i.update(type="NONE")
    frozen_edit(d, "comparison.json", f)


@fresh
def m_cmp_theory_superseded(d):
    def f(x):
        i = inc(x, "Q01")
        i["contributions"] = ["CT-12"]
        i["evidence"]["contributions"] = ["CT-12"]
    frozen_edit(d, "comparison.json", f)


@fresh
def m_cmp_explanatory_n1(d):
    def f(x):
        i = inc(x, "Q02")
        i["contributions"] = ["CT-02"]
    frozen_edit(d, "comparison.json", f)


@fresh
def m_cmp_assurance_not_stronger(d):
    frozen_edit(d, "comparison.json", lambda x: inc(x, "Q06").update(type="ASSURANCE"))


@fresh
def m_cmp_no_own_evidence(d):
    def f(x):
        i = inc(x, "Q01")
        i["evidence"] = {"facts": ["F-ENG-01"], "formal": [], "audit": [], "sources": [], "contributions": []}
        i["contributions"] = ["CT-12.2"]
    frozen_edit(d, "comparison.json", f)


@fresh
def m_cmp_same_evidence(d):
    def f(x):
        inc(x, "Q08")["evidence"] = dict(inc(x, "Q07")["evidence"])
        inc(x, "Q08")["contributions"] = ["CT-09"]
    frozen_edit(d, "comparison.json", f)


@fresh
def m_cmp_negative_not_refuted(d):
    frozen_edit(d, "comparison.json", lambda x: x["negatives"][1]["evidence"].update(results=["RES-47"]))


@fresh
def m_cmp_cost_no_commit(d):
    frozen_edit(d, "comparison.json", lambda x: x["costs"][0].pop("commit"))


@fresh
def m_cmp_cost_unknown_no_reason(d):
    frozen_edit(d, "comparison.json", lambda x: x["costs"][-1].pop("reason"))


@fresh
def m_v5_forbidden_claim(d):
    def f(x):
        c = claim(x, "CLM-63")
        c["text"] = c["text"] + "这是受控实验的结论。"
    edit(d, "claims.json", f)

    def g(fz):
        fz["entries"]["claims"].pop("CLM-63", None)
        fz["round_claims"].pop("EV-V-r5", None)
    edit(d, "freeze.json", g)


def chain(x, eid):
    return next(e for e in x["chain"] if e["id"] == eid)


@fresh
def m_f08_kernel_no_term(d):
    frozen_edit(d, "implementation-2.json", lambda x: chain(x, "IA2-E03").pop("verified_by"))


@fresh
def m_f08_target_not_reached(d):
    frozen_edit(d, "implementation-2.json", lambda x: chain(x, "IA2-E03")["term_targets"].append("line_caller"))


@fresh
def m_f08_bridge_scan(d):
    frozen_edit(d, "implementation-2.json", lambda x: chain(x, "IA2-E04c").update(verified_by="dune-build"))


def m_f08_term_deps_changed(d):
    frozen_edit(d, "term-deps.json", lambda x: x["roots"]["ImplSecure.impl_no_smuggle"]["watched_reached"].append("line_caller"), unfreeze=False)


@fresh
def m_f07_impl_shared_ref(d):
    def f(x):
        x["r3"]["r3_parts"]["R3c"]["evidence"].append({"ref": "ImplSecure.impl_no_smuggle", "type": "version_record", "object": "x"})
    frozen_edit(d, "implementation-2.json", f)


@fresh
def m_f07_impl_r3b_above_layers(d):
    def f(x):
        x["r3"]["r3_parts"]["R3b"].update(status="CONDITIONAL")
    frozen_edit(d, "implementation-2.json", f)


def own_links(d, fn):
    """Give the test copy its own contract-links.tsv (the rest of implementations/ stays linked)."""
    impl = os.path.join(d, "implementations")
    os.unlink(impl)
    os.makedirs(os.path.join(impl, "nginx"))
    src = os.path.join(ROOT, "implementations")
    for f in os.listdir(src):
        if f != "nginx":
            os.symlink(os.path.join(src, f), os.path.join(impl, f))
    for f in os.listdir(os.path.join(src, "nginx")):
        if f != "contract-links.tsv":
            os.symlink(os.path.join(src, "nginx", f), os.path.join(impl, "nginx", f))
    with open(os.path.join(src, "nginx", "contract-links.tsv"), encoding="utf-8") as f:
        lines = f.read().splitlines()
    with open(os.path.join(impl, "nginx", "contract-links.tsv"), "w", encoding="utf-8") as f:
        f.write("\n".join(fn(lines)) + "\n")


def m_links_demoted(d):
    # a frozen record is a snapshot; the register may become stronger, never weaker than it
    own_links(d, lambda ls: [l.replace("\tL2\t", "\tA\t") if l.startswith("CL03\t") else l for l in ls])


def m_links_edge_dropped(d):
    own_links(d, lambda ls: [l for l in ls if not l.startswith("CL04\t")])


def p_links_promoted(d):
    # promoting an A edge to L2 after the record was frozen must not invalidate the frozen evaluation
    own_links(d, lambda ls: [l.replace("\tA\t", "\tL2\t") if l.startswith("CL08a\t") else l for l in ls])


# --- EV-VI (protocol v6) ---
def a2(x, q, g):
    return next(a for a in x["answers"] if a["question"] == q and a["group"] == g)


def row6(x, target):
    return next(r for r in x["rows"] if r["target"] == target)


def pc(x, i):
    return next(p for p in x["public_claims"] if p["id"] == i)


def fq(x, i):
    return next(q for q in x["closure"]["final_questions"] if q["id"] == i)


def nr(x, c):
    return next(r for r in x["novelty_review"] if r["contribution"] == c)


@fresh
def m6_q08_explanatory(d):
    # EV-F09: a name is not a proved property; Q08's increment must stay UNKNOWN
    frozen_edit(d, "comparison-2.json", lambda x: inc(x, "Q08").update(type="EXPLANATORY"))


@fresh
def m6_term_witness_for_all(d):
    def f(x):
        t = next(t for t in a2(x, "Q08", "B2")["terms"] if not t["basis"])
        t["basis"] = ["DAExternal.hidden_only"]
    frozen_edit(d, "comparison-2.json", f)


@fresh
def m6_term_fake_definition(d):
    frozen_edit(d, "comparison-2.json", lambda x: a2(x, "Q07", "B2")["terms"][0]["basis"].append("def:ILCode.Observable"))


@fresh
def m6_total_score(d):
    frozen_edit(d, "comparison-2.json", lambda x: a2(x, "Q01", "B2").update(total=8))


@fresh
def m6_machine_without_formal(d):
    frozen_edit(d, "comparison-2.json", lambda x: a2(x, "Q04", "B1").update(form="MACHINE"))


@fresh
def m6_low_correctness_no_errors(d):
    frozen_edit(d, "comparison-2.json", lambda x: a2(x, "Q06", "B0").update(factual_correctness=1))


@fresh
def m6_unsupported_but_precise(d):
    frozen_edit(d, "comparison-2.json", lambda x: a2(x, "Q08", "B2").update(semantic_precision=2))


@fresh
def m6_rescoring_missing(d):
    frozen_edit(d, "comparison-2.json", lambda x: x.__setitem__(
        "rescoring", [r for r in x["rescoring"] if not (r["answer"] == "A2-Q08-B2" and r["dimension"] == "strength")]))


@fresh
def m6_rescoring_mismatch(d):
    frozen_edit(d, "comparison-2.json", lambda x: a2(x, "Q07", "B2")["v5_rescored"].update(semantic_precision=0))


@fresh
def m6_cmp2_superseded_ct(d):
    def f(x):
        i = inc(x, "Q07")
        i["contributions"] = ["CT-09"]
        i["evidence"]["contributions"] = ["CT-09"]
    frozen_edit(d, "comparison-2.json", f)


def m6_cmp2_changed(d):
    frozen_edit(d, "comparison-2.json", lambda x: a2(x, "Q03", "B0").update(answer="改动"), unfreeze=False)


@fresh
def m6_misstated_no_correction(d):
    frozen_edit(d, "statements-6.json", lambda x: row6(x, "ILCode.rel_char").pop("correction"))


@fresh
def m6_wrong_correction(d):
    frozen_edit(d, "statements-6.json", lambda x: row6(x, "ILCode.rel_char").update(correction="ILCode.layer_witnesses@2"))


@fresh
def m6_accurate_with_issue(d):
    frozen_edit(d, "statements-6.json", lambda x: row6(x, "Ambiguity.req_unique")["checks"].update(premises="ISSUE"))


@fresh
def m6_statement_unaudited(d):
    frozen_edit(d, "statements-6.json", lambda x: x["rows"].remove(row6(x, "Refine.compose")))


def m6_statements_changed(d):
    frozen_edit(d, "statements-6.json", lambda x: row6(x, "CT-09").update(verdict="ACCURATE"), unfreeze=False)


@fresh
def m6_novelty_raised(d):
    frozen_edit(d, "final-6.json", lambda x: nr(x, "CT-02").update(n_after="N2"))


@fresh
def m6_novelty_n4(d):
    frozen_edit(d, "final-6.json", lambda x: nr(x, "CT-12.3").update(n_after="N4"))


@fresh
def m6_n3_no_limits(d):
    frozen_edit(d, "final-6.json", lambda x: nr(x, "CT-12.3").update(priority_limits=""))


@fresh
def m6_negative_wrong_class(d):
    frozen_edit(d, "final-6.json", lambda x: next(n for n in x["negatives"] if n["ref"] == "RES-60").update({"class": "insufficient_evidence"}))


@fresh
def m6_negative_missing(d):
    frozen_edit(d, "final-6.json", lambda x: x.__setitem__("negatives", [n for n in x["negatives"] if n["ref"] != "INC2-Q08"]))


@fresh
def m6_validity_missing(d):
    frozen_edit(d, "final-6.json", lambda x: x.__setitem__("validity", [v for v in x["validity"] if v["type"] != "evaluator_bias"]))


@fresh
def m6_index_missing(d):
    frozen_edit(d, "final-6.json", lambda x: x["reproducibility"]["evidence_index"].pop(0))


@fresh
def m6_command_no_script(d):
    frozen_edit(d, "final-6.json", lambda x: x["reproducibility"]["commands"].append({"cmd": "python3 scripts/no-such-check.py", "checks": "x"}))


@fresh
def m6_review_performed(d):
    frozen_edit(d, "final-6.json", lambda x: x["reproducibility"]["external_review"].update(status="PERFORMED"))


@fresh
def m6_public_on_refuted(d):
    frozen_edit(d, "final-6.json", lambda x: pc(x, "PC-01")["basis"].append("RES-60"))


@fresh
def m6_public_on_superseded(d):
    frozen_edit(d, "final-6.json", lambda x: pc(x, "PC-03").update(basis=["RES-34"]))


@fresh
def m6_public_forbidden_words(d):
    frozen_edit(d, "final-6.json", lambda x: pc(x, "PC-06").update(text=pc(x, "PC-06")["text"] + "这是首次证明。"))


@fresh
def m6_not_yet_missing(d):
    frozen_edit(d, "final-6.json", lambda x: x["public_claims"].remove(pc(x, "PC-10")))


@fresh
def m6_conditional_no_conditions(d):
    frozen_edit(d, "final-6.json", lambda x: pc(x, "PC-07").update(conditions=[]))


@fresh
def m6_fq3_yes(d):
    frozen_edit(d, "final-6.json", lambda x: fq(x, "FQ3").update(answer="YES"))


@fresh
def m6_fq4_yes(d):
    frozen_edit(d, "final-6.json", lambda x: fq(x, "FQ4").update(answer="YES"))


@fresh
def m6_no_obligations(d):
    frozen_edit(d, "final-6.json", lambda x: x["closure"].update(obligations=[]))


@fresh
def m6_not_closed(d):
    frozen_edit(d, "final-6.json", lambda x: x["closure"].update(status="OPEN"))


@fresh
def m6_scope_round_missing(d):
    frozen_edit(d, "final-6.json", lambda x: x["scope"]["rounds"].remove("EV-I-r1"))


@fresh
def m6_scope_hash(d):
    frozen_edit(d, "final-6.json", lambda x: x["scope"]["protocols"][0].update(sha256="0" * 64))


@fresh
def m6_result_on_superseded_ct(d):
    edit(d, "results.json", lambda x: result(x, "RES-75").update(contribution="CT-09"))
    edit(d, "freeze.json", lambda fz: (fz["rounds"].pop("EV-VI-r6", None), fz["round_claims"].pop("EV-VI-r6", None)))


# Protocol v7 (EV-FINAL errata), rules 37-40.
@fresh
def m7_amends_wrong_target(d):
    frozen_edit(d, "statements-7.json", lambda x: x["rows"][0].update(amends="ST-058"))


@fresh
def m7_amends_unknown(d):
    frozen_edit(d, "statements-7.json", lambda x: x["rows"][0].update(amends="ST-999"))


@fresh
def m7_erratum_no_correction(d):
    frozen_edit(d, "statements-7.json", lambda x: x["rows"][0].pop("correction"))


@fresh
def m7_cmp3_not_superseding(d):
    frozen_edit(d, "comparison-3.json", lambda x: x.update(supersedes="comparison.json"))


@fresh
def m7_final7_not_superseding(d):
    frozen_edit(d, "final-7.json", lambda x: x.update(supersedes="final-5.json"))


@fresh
def m7_scope_missing_r6(d):
    frozen_edit(d, "final-7.json", lambda x: x["scope"]["rounds"].remove("EV-VI-r6"))


@fresh
def m7_negative_r6_missing(d):
    frozen_edit(d, "final-7.json", lambda x: x.__setitem__("negatives", [n for n in x["negatives"] if n["ref"] != "RES-79"]))


@fresh
def m7_erratum_negative_missing(d):
    frozen_edit(d, "final-7.json", lambda x: x.__setitem__("negatives", [n for n in x["negatives"] if n["ref"] != "ST7-001"]))


@fresh
def m7_restart_other_branch(d):
    frozen_edit(d, "final-7.json", lambda x: x["closure"]["restart_conditions"].append("其他分支新增定理"))


@fresh
def m7_reopened(d):
    frozen_edit(d, "final-7.json", lambda x: x["closure"].update(version="EV v1.1"))


@fresh
def m7_public_on_superseded_ct(d):
    frozen_edit(d, "final-7.json", lambda x: pc(x, "PC-03").update(basis=["RES-68"]))


def m7_statements7_changed(d):
    frozen_edit(d, "statements-7.json", lambda x: x["rows"][0].update(verdict="IMPRECISE"), unfreeze=False)


MUTATIONS_V7 = [m7_amends_wrong_target, m7_amends_unknown, m7_erratum_no_correction, m7_cmp3_not_superseding,
                m7_final7_not_superseding, m7_scope_missing_r6, m7_negative_r6_missing, m7_erratum_negative_missing,
                m7_restart_other_branch, m7_reopened, m7_public_on_superseded_ct, m7_statements7_changed]


MUTATIONS_V6 = [m6_q08_explanatory, m6_term_witness_for_all, m6_term_fake_definition, m6_total_score,
                m6_machine_without_formal, m6_low_correctness_no_errors, m6_unsupported_but_precise,
                m6_rescoring_missing, m6_rescoring_mismatch, m6_cmp2_superseded_ct, m6_cmp2_changed,
                m6_misstated_no_correction, m6_wrong_correction, m6_accurate_with_issue, m6_statement_unaudited,
                m6_statements_changed, m6_novelty_raised, m6_novelty_n4, m6_n3_no_limits, m6_negative_wrong_class,
                m6_negative_missing, m6_validity_missing, m6_index_missing, m6_command_no_script, m6_review_performed,
                m6_public_on_refuted, m6_public_on_superseded, m6_public_forbidden_words, m6_not_yet_missing,
                m6_conditional_no_conditions, m6_fq3_yes, m6_fq4_yes, m6_no_obligations, m6_not_closed,
                m6_scope_round_missing, m6_scope_hash, m6_result_on_superseded_ct]


MUTATIONS = MUTATIONS_V7 + MUTATIONS_V6 + [m_links_demoted, m_links_edge_dropped, m_cmp_changed, m_cmp_questions, m_cmp_b0_formal, m_cmp_b1_internal, m_cmp_b1_eng_in_b0, m_cmp_b1_proof,
             m_cmp_not_monotone, m_cmp_none_but_stronger, m_cmp_theory_superseded, m_cmp_explanatory_n1,
             m_cmp_assurance_not_stronger, m_cmp_no_own_evidence, m_cmp_same_evidence, m_cmp_negative_not_refuted,
             m_cmp_cost_no_commit, m_cmp_cost_unknown_no_reason, m_v5_forbidden_claim,
             m_f08_kernel_no_term, m_f08_target_not_reached, m_f08_bridge_scan, m_f08_term_deps_changed,
             m_f07_impl_shared_ref, m_f07_impl_r3b_above_layers,
             m_f07_reviewer_case, m_f07_untyped, m_f07_shared_ref, m_f07_wrong_type, m_f07_above_source,
             m_f07_evidence_status, m_f07_r3c_incomplete, m_f07_no_contracts,
             m_impl_changed, m_impl_composed_established, m_impl_contract_count, m_impl_r3_established,
             m_impl_r3_part_loose, m_impl_bad_edge_kind, m_impl_conditional_no_assumption, m_impl_unknown_ref,
             m_impl_audit_unknown,
             m_claim_text, m_source_changed, m_source_removed, m_claim_removed, m_bad_supersedes,
             m_no_independence, m_empirical_dependent,
             m_theorem_changed, m_theorem_removed, m_sufficiency_any, m_remediation_emptied, m_theorem_bad_supersedes,
             m_r2_established, m_r1_implies_r2, m_witness_sufficiency, m_no_nonvacuity,
             m_r3_version_mismatch, m_r3_no_impl_evidence, m_r4_no_deployment, m_r1_no_vendor,
             m_r3_established_loose, m_r3_above_parts, m_r3_part_established_open,
             m_unaudited_theorem, m_summary2,
             m_contribution_changed, m_lit_forbidden, m_n3_to_n4, m_n4_self_review, m_n3_no_prior_art,
             m_n3_thin_search, m_n3_witness_only, m_n0_without_math, m_n2_single_item, m_ct_unaudited_ref,
             m_ct_non_lit_fact, m_novelty_mismatch,
             m_forbidden, m_internal, m_unknown_theorem, m_hist_supported, m_unknown_no_question,
             m_empirical, m_theoretical, m_unconditional, m_drop_round, m_frozen_result,
             m_prior_sample, m_no_evidence, m_dup, m_summary]

ACCEPT = [p_r3_without_r2, p_links_promoted]


def test_frozen():
    """--frozen (the blocking part, docs/ci.md section 11): a changed, removed or
    unregistered frozen item fails; a mismatch outside the freeze does not."""
    path = lambda d, n: os.path.join(d, "evidence", "ev", n)
    cases = {
        "unchanged": (lambda d: None, 0),
        "report_outdated": (lambda d: open(os.path.join(d, "docs", "ev-v1.md"), "w").close(), 0),
        "claim_changed": (lambda d: edit(d, "claims.json", lambda x: x["claims"][0].update(origin="x")), 1),
        "claim_removed": (lambda d: edit(d, "claims.json", lambda x: x["claims"].pop(0)), 1),
        "registration_removed": (lambda d: edit(d, "freeze.json", lambda x: x["entries"]["claims"].popitem()), 1),
        "freeze_file_removed": (lambda d: os.remove(path(d, "freeze.json")), 1),
        "round_removed": (lambda d: edit(d, "results.json", lambda x: x["rounds"].pop(0)), 1),
    }
    fails = 0
    for name, (change, want) in cases.items():
        d = setup()
        try:
            change(d)
            p = subprocess.run([sys.executable, "-I", os.path.join(d, "scripts", "check-ev.py"), "--frozen"],
                               capture_output=True, text=True)
            ok = p.returncode == want and "Traceback" not in p.stderr
            print(f"{'ok  ' if ok else 'FAIL'} frozen {name}: exit {p.returncode}" + ("" if ok else p.stdout + p.stderr))
            fails += not ok
        finally:
            shutil.rmtree(d)
    return fails


def main():
    fails = 0
    d = setup()
    try:
        rc, out = run(d)
        if rc != 0:
            print("baseline fails:\n" + out)
            return 1
    finally:
        shutil.rmtree(d)
    for p in ACCEPT:
        d = setup()
        try:
            p(d)
            rc, out = run(d, getattr(p, "freeze_first", False))
            if rc != 0:
                print(f"FAIL {p.__name__}: rejected\n{out}")
                fails += 1
            else:
                print(f"ok   {p.__name__}: accepted")
        finally:
            shutil.rmtree(d)
    for m in MUTATIONS:
        d = setup()
        try:
            m(d)
            rc, out = run(d, getattr(m, "freeze_first", False))
            if rc == 0:
                print(f"FAIL {m.__name__}: accepted")
                fails += 1
            else:
                print(f"ok   {m.__name__}: {out.splitlines()[0]}")
        finally:
            shutil.rmtree(d)
    fails += test_frozen()
    print(f"test_check_ev: {len(ACCEPT)} acceptance checks, {len(MUTATIONS)} mutations; {fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
