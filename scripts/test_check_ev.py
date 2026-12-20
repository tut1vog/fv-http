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
    shutil.copytree(os.path.join(ROOT, "evidence"), os.path.join(d, "evidence"))
    for f in os.listdir(os.path.join(ROOT, "docs")):
        if f.startswith("ev-") and f.endswith(".md"):
            shutil.copy(os.path.join(ROOT, "docs", f), os.path.join(d, "docs"))
    os.symlink(os.path.join(ROOT, "theories"), os.path.join(d, "theories"))
    return d


def run(d):
    p = subprocess.run([sys.executable, "-I", os.path.join(d, "scripts", "check-ev.py")],
                       capture_output=True, text=True)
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


def m_r3_above_r2(d):
    # EV-II: layers never escalate; R3 cannot exceed R2.
    edit(d, "remediation.json", lambda x: rem(x, "RM-ND-01")["layers"]["R3"].update(status="CONDITIONAL", evidence=["LlhttpReq.node_req_agree"]))


def m_r2_established(d):
    edit(d, "remediation.json", lambda x: rem(x, "RM-PG-01")["layers"]["R2"].__setitem__("status", "ESTABLISHED"))


def m_r1_implies_r2(d):
    # A vendor "fixed" claim alone does not give R2.
    def f(x):
        m = rem(x, "RM-ND-02")
        m["layers"]["R2"].update(status="CONDITIONAL", evidence=["Ambiguity.req_unique"])
    edit(d, "remediation.json", f)


def m_witness_sufficiency(d):
    # Sufficiency must rest on general theorems, not witnesses or instances.
    edit(d, "remediation.json", lambda x: rem(x, "RM-PG-01")["sufficiency"].__setitem__("formal_refs", ["ExpectTiming.expect_skip_smuggles"]))


def m_no_nonvacuity(d):
    edit(d, "remediation.json", lambda x: rem(x, "RM-RFC-02")["nonvacuity"].pop("normal_accepted"))


def m_r3_version_mismatch(d):
    edit(d, "remediation.json", lambda x: rem(x, "RM-PG-01")["layers"]["R3"].update(status="CONDITIONAL", evidence=["PingoraReq.pg_req_agree"]))


def m_r1_no_vendor(d):
    edit(d, "remediation.json", lambda x: rem(x, "RM-ND-02")["layers"]["R1"].__setitem__("evidence", ["F-RFC-02"]))


def m_unaudited_theorem(d):
    # v2 rounds may cite only theorems whose scope is recorded in theorems.json.
    edit(d, "theorems.json", lambda x: x["theorems"].pop(0))


def m_summary2(d):
    path = os.path.join(d, "docs", "ev-v2.md")
    with open(path, encoding="utf-8") as f:
        s = f.read()
    with open(path, "w", encoding="utf-8") as f:
        f.write(s.replace("`NONE`", "`UNKNOWN`", 1))


MUTATIONS = [m_claim_text, m_source_changed, m_source_removed, m_claim_removed, m_bad_supersedes,
             m_no_independence, m_empirical_dependent,
             m_r3_above_r2, m_r2_established, m_r1_implies_r2, m_witness_sufficiency, m_no_nonvacuity,
             m_r3_version_mismatch, m_r1_no_vendor, m_unaudited_theorem, m_summary2,
             m_forbidden, m_internal, m_unknown_theorem, m_hist_supported, m_unknown_no_question,
             m_empirical, m_theoretical, m_unconditional, m_drop_round, m_frozen_result,
             m_prior_sample, m_no_evidence, m_dup, m_summary]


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
    for m in MUTATIONS:
        d = setup()
        try:
            m(d)
            rc, out = run(d)
            if rc == 0:
                print(f"FAIL {m.__name__}: accepted")
                fails += 1
            else:
                print(f"ok   {m.__name__}: {out.splitlines()[0]}")
        finally:
            shutil.rmtree(d)
    print(f"test_check_ev: {len(MUTATIONS) - fails}/{len(MUTATIONS)} mutations rejected")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
