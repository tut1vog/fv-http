#!/usr/bin/env python3
"""Regression tests for scripts/ar-check.py (AR10; docs/asset-registry.md).

The unmodified registry must pass.  Every mutation below breaks the
registry data, the machine evidence or a source file on purpose, in a
temporary copy of the repository, and must be rejected with the expected
message.  Run from anywhere; exits 1 if any case behaves otherwise."""
import copy, importlib.util, json, os, re, shutil, sys, tempfile

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
spec = importlib.util.spec_from_file_location("ar_check", os.path.join(ROOT, "scripts", "ar-check.py"))
ar_check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ar_check)

COPY = ["registry", "evidence", "scripts", "docs"]
LINK_DIRS = ["theories", "implementations/nginx/bridge", "implementations/nginx/model"]


def setup():
    d = tempfile.mkdtemp(prefix="ar-check-")
    for x in COPY:
        shutil.copytree(os.path.join(ROOT, x), os.path.join(d, x), symlinks=True)
    # one symlink per source file, so that a test can replace one file
    for x in LINK_DIRS:
        os.makedirs(os.path.join(d, x))
        for f in os.listdir(os.path.join(ROOT, x)):
            os.symlink(os.path.join(ROOT, x, f), os.path.join(d, x, f))
    for x in ("proofs", "clight", "tools", "Makefile", "units.tsv"):
        os.symlink(os.path.join(ROOT, "implementations", "nginx", x), os.path.join(d, "implementations", "nginx", x))
    # inputs of the freshness fingerprints (AR-F02)
    os.symlink(os.path.join(ROOT, "flake.lock"), os.path.join(d, "flake.lock"))
    os.symlink(os.path.join(ROOT, "common"), os.path.join(d, "common"))
    # materials and re-run files named by the evidence registry (AR-III)
    for x in ("validation", ".github"):
        os.symlink(os.path.join(ROOT, x), os.path.join(d, x))
    for x in ("README.md", "difftest", "bridge-difftest"):
        os.symlink(os.path.join(ROOT, "implementations", "nginx", x), os.path.join(d, "implementations", "nginx", x))
    return d


def run(d):
    c = ar_check.Checker(d)
    c.run()
    return c


def load(d, rel="registry/assets.json"):
    with open(os.path.join(d, rel), encoding="utf-8") as f:
        return json.load(f)


def save(d, obj, rel="registry/assets.json"):
    with open(os.path.join(d, rel), "w", encoding="utf-8") as f:
        json.dump(obj, f, ensure_ascii=False, indent=1)


def entry(reg, eid):
    return next(e for e in reg["entries"] if e["id"] == eid)


def mutate_registry(fn):
    def apply(d):
        reg = load(d)
        fn(reg)
        save(d, reg)
    return apply


def mutate_evidence(fn):
    def apply(d):
        ev = load(d, "registry/evidence/ar-local.json")
        fn(ev)
        save(d, ev, "registry/evidence/ar-local.json")
    return apply


def replace_source(rel, old, new):
    def apply(d):
        p = os.path.join(d, rel)
        with open(os.path.realpath(p), encoding="utf-8") as f:
            t = f.read()
        assert old in t, (rel, old)
        os.unlink(p)
        with open(p, "w", encoding="utf-8") as f:
            f.write(t.replace(old, new, 1))
    return apply


def mutate_ci(fn):
    def apply(d):
        ci = load(d, "registry/evidence/ci-runs.json")
        fn(ci)
        save(d, ci, "registry/evidence/ci-runs.json")
    return apply


def ci_ref(reg, i=0):
    return entry(reg, "AR-IMPL-0004")["proof_status"]["compile"]["evidence"][i]


def all_ci_refs(fn):
    def apply(reg):
        for r in entry(reg, "AR-IMPL-0004")["proof_status"]["compile"]["evidence"]:
            fn(r)
    return apply


def other_unit_job(d):
    """Cite, for the request-line unit, a successful job that checked another unit."""
    ci = load(d, "registry/evidence/ci-runs.json")
    rec = copy.deepcopy(ci["runs"][0])
    rec.update(job_id=1, job="nginx-unit (ngx_http_validate_host-proof)",
               url="https://github.com/tut1vog/fv-http/actions/runs/1/job/1")
    rec["object"] = {"paths": ["implementations/nginx/proofs/ngx_http_validate_host-proof"], "content_sha256": "0", "files": []}
    ci["runs"].append(rec)
    save(d, ci, "registry/evidence/ci-runs.json")
    reg = load(d)
    for r in entry(reg, "AR-IMPL-0004")["proof_status"]["compile"]["evidence"]:
        r.update(job_id=1, job=rec["job"], url=rec["url"], commit=rec["commit"][:7], object=rec["object"]["paths"])
    save(d, reg)


def stale_ci_object(ci):
    for r in ci["runs"]:
        r["object"]["files"][0][1] = "0" * 64


def raw(text):
    def apply(d):
        with open(os.path.join(d, "registry/assets.json"), "w", encoding="utf-8") as f:
            f.write(text)
    return apply


def set_(eid, path, value):
    def fn(reg):
        o = entry(reg, eid)
        for k in path[:-1]:
            o = o[k]
        o[path[-1]] = value
    return fn


def dup_entry(reg):
    e = copy.deepcopy(entry(reg, "AR-HTTP-0002"))
    e["id"] = "AR-HTTP-0099"
    reg["entries"].append(e)


def dup_id(reg):
    e = copy.deepcopy(entry(reg, "AR-HTTP-0003"))
    e["id"] = "AR-HTTP-0002"
    reg["entries"].append(e)


def no_eval_witness(reg):
    # a theorem whose proof has no evaluation tactic, claimed as COMPUTED_WITNESS
    import ar_rocq
    for e in reg["entries"]:
        d = ar_rocq.find(ROOT, e["source"]["file"], e["qualified_name"].rsplit(".", 1)[-1])
        if not isinstance(d, str) and not ar_check.EVAL_RE.search(d.proof) and e["proof_status"]["assumptions"]["status"] == "CLOSED":
            e["computability"] = {"class": "COMPUTED_WITNESS", "basis": "x", "checks": ["assumptions-closed", "evaluation-tactic"]}
            return
    raise AssertionError("no entry without an evaluation tactic")


CASES = [
    # (name, mutation, expected message part)
    ("registry is not JSON", raw('{"schema": "ar-schema/1", "entries": [}'), "cannot be parsed"),
    ("unknown key", mutate_registry(set_("AR-SD-0001", ["confidence"], "high")), "unknown key 'confidence'"),
    ("unknown key in a nested object", mutate_registry(set_("AR-SD-0001", ["statement", "quantifiers"], [])), "unknown key 'quantifiers'"),
    ("malformed id", mutate_registry(set_("AR-SD-0001", ["id"], "SD-1")), "id does not match"),
    ("id prefix names another line", mutate_registry(set_("AR-SD-0001", ["id"], "AR-DA-0099")), "id prefix does not name its line"),
    ("unknown research line", mutate_registry(set_("AR-SD-0001", ["line"], "XX")), "line 'XX' is not one of"),
    ("duplicate id", mutate_registry(dup_id), "duplicate id"),
    ("duplicate qualified name", mutate_registry(dup_entry), "duplicate qualified_name"),
    ("wrong source file", mutate_registry(set_("AR-HTTP-0002", ["source", "file"], "theories/Stream.v")), "is not declared in theories/Stream.v"),
    ("missing source file", mutate_registry(set_("AR-HTTP-0002", ["source", "file"], "theories/Nope.v")), "does not exist"),
    ("wrong qualified name", mutate_registry(set_("AR-HTTP-0002", ["qualified_name"], "FvHttp.Stream.req_unique")), "the source gives FvHttp.Ambiguity.req_unique"),
    ("wrong library", mutate_registry(set_("AR-HTTP-0002", ["source", "library"], "FvNgxBridge")), "is compiled as FvHttp"),
    ("wrong declaration kind", mutate_registry(set_("AR-HTTP-0002", ["kind"], "Lemma")), "declares req_unique with Theorem"),
    ("statement drops a premise", mutate_registry(set_("AR-HTTP-0002", ["statement", "text"],
        "Theorem req_unique p q x r1 rest1 c1 r2 rest2 c2 : Req q x r2 rest2 c2 -> req_sim r1 r2 /\\ rest1 = rest2")), "differs from the source"),
    ("statement hash", mutate_registry(set_("AR-HTTP-0002", ["version", "statement_sha256"], "0" * 64)), "is not the sha256 of statement.text"),
    ("mechanical premises edited", mutate_registry(set_("AR-HTTP-0002", ["statement", "premises"], ["Req p x r1 rest1 c1"])), "differs from the mechanical reading"),
    ("Section form hidden", mutate_registry(set_("AR-ES-0002", ["statement", "form"], "SOURCE")), "must be SOURCE_WITH_SECTION"),
    ("Section hypotheses unclassified", mutate_registry(lambda r: entry(r, "AR-ES-0002").__setitem__("trust",
        [t for t in entry(r, "AR-ES-0002")["trust"] if t["form"] != "SECTION_HYPOTHESIS"])), "classify them (form SECTION_HYPOTHESIS)"),
    ("printed statement tampered", mutate_registry(set_("AR-ES-0001", ["statement", "printed"], "forall X : Type, True")), "differs from the printed statement"),
    ("snapshot commit", mutate_registry(set_("AR-SD-0001", ["version", "as_of"], "1234567")), "is not the registry snapshot"),
    ("source status not the source's", mutate_registry(set_("AR-SD-0001", ["proof_status", "source", "status"], "DEFINED")), "the source shows QED"),
    ("Qed taken as compiled", mutate_registry(set_("AR-SD-0001", ["proof_status", "compile"],
        {"status": "PASSED", "evidence": [{"kind": "doc", "path": "theories/SDSpec.v", "note": "ends with Qed"}]})), "PASSED needs verified, FRESH machine evidence"),
    ("audit script taken as assumption audit", mutate_registry(set_("AR-SD-0001", ["proof_status", "assumptions"],
        {"status": "CLOSED", "evidence": [{"kind": "script", "script": "scripts/check-sd.sh"}]})), "CLOSED needs verified, FRESH machine evidence"),
    ("kernel check claimed without rocqchk", mutate_registry(set_("AR-IMPL-0004", ["proof_status", "kernel"],
        {"status": "CHECKED", "evidence": [{"kind": "ci-run", "url": "https://github.com/tut1vog/fv-http/actions/runs/1", "commit": "abcdef0"}]})), "CHECKED needs verified, FRESH machine evidence (ar-local)"),
    ("assumptions claimed for an unbuilt unit", mutate_registry(set_("AR-IMPL-0004", ["proof_status", "assumptions"],
        {"status": "CLOSED", "evidence": [{"kind": "ar-local", "path": "registry/evidence/ar-local.json"}]})), "is not what registry/evidence/ar-local.json records"),
    ("invented axiom", mutate_registry(set_("AR-SD-0001", ["proof_status", "assumptions"],
        {"status": "AXIOMS", "axioms": ["Classical_Prop.classic"], "evidence": [{"kind": "ar-local", "path": "registry/evidence/ar-local.json"}]})), "is not what registry/evidence/ar-local.json records"),
    ("audit script that does not cover the file", mutate_registry(lambda r: entry(r, "AR-HTTP-0002")["proof_status"]["assumptions"]["evidence"].append(
        {"kind": "script", "script": "scripts/check-sd.sh"})), "audits theories/SD*.v, not theories/Ambiguity.v"),
    ("ci-run without commit", mutate_registry(lambda r: entry(r, "AR-IMPL-0004")["proof_status"]["compile"]["evidence"][0].pop("commit")), "needs a GitHub Actions url"),
    ("unclassified premise", mutate_registry(lambda r: entry(r, "AR-HTTP-0002")["trust"].pop(0)), "premise 0 (Req p x r1 rest1 c1) has no trust item"),
    ("premise classified twice", mutate_registry(lambda r: entry(r, "AR-HTTP-0002")["trust"].append(
        {"class": "UNKNOWN", "form": "PREMISE", "premise": 1, "text": "again"})), "premise 1 is classified twice"),
    ("premise index out of range", mutate_registry(lambda r: entry(r, "AR-HTTP-0002")["trust"].append(
        {"class": "UNKNOWN", "form": "PREMISE", "premise": 7, "text": "x"})), "names no premise"),
    ("excluded middle hidden as a model assumption", mutate_registry(set_("AR-DA-0001", ["trust", 0, "class"], "MODEL_ASSUMPTION")), "must be LOGICAL_AXIOM"),
    ("excluded middle not classified", mutate_registry(lambda r: entry(r, "AR-DA-0001")["trust"].pop(0)), "logical-principle hypothesis without a LOGICAL_AXIOM item"),
    ("unknown trust class", mutate_registry(set_("AR-HTTP-0002", ["trust", 0, "class"], "PROBABLY_FINE")), "is not one of trust_class"),
    ("constructive despite a logical premise", mutate_registry(set_("AR-DA-0001", ["computability"],
        {"class": "CONSTRUCTIVE_PROOF", "basis": "x", "checks": ["assumptions-closed"]})), "is not CONSTRUCTIVE_PROOF without qualification"),
    ("constructive without an assumption audit", mutate_registry(set_("AR-IMPL-0004", ["computability"],
        {"class": "CONSTRUCTIVE_PROOF", "basis": "x", "checks": ["assumptions-closed"]})), "needs assumptions CLOSED"),
    ("computed witness without evaluation", mutate_registry(no_eval_witness), "the proof has no evaluation tactic"),
    ("executable definition that is a theorem", mutate_registry(set_("AR-HTTP-0002", ["computability"],
        {"class": "EXECUTABLE_DEFINITION", "basis": "x", "checks": ["assumptions-closed"]})), "EXECUTABLE_DEFINITION is for definitions"),
    ("computability without basis", mutate_registry(set_("AR-HTTP-0002", ["computability", "basis"], " ")), "must say why"),
    ("implementation model without the correspondence gap", mutate_registry(lambda r: entry(r, "AR-IMPL-0003").__setitem__("trust",
        [t for t in entry(r, "AR-IMPL-0003")["trust"] if t["class"] != "IMPL_CORRESPONDENCE"])), "needs an IMPL_CORRESPONDENCE trust item"),
    ("model result promoted to code level", mutate_registry(set_("AR-HTTP-0002", ["guarantee_scope"], "SOURCE_CODE_CONDITIONAL")), "is for code-level results under implementations/"),
    ("model result promoted to an implementation model", mutate_registry(set_("AR-SD-0001", ["guarantee_scope"], "IMPLEMENTATION_MODEL")), "needs an IMPL_CORRESPONDENCE"),
    ("model result promoted to a real-implementation guarantee", mutate_registry(set_("AR-IMPL-0003", ["guarantee_scope"], "REAL_IMPLEMENTATION")), "is not one of guarantee_scope"),
    ("SD level changed", mutate_registry(set_("AR-SD-0003", ["evidence_levels", 0, "value"], "L5")), "column 'K3 判定的最高等级' of row C9 says"),
    ("SD level of another result in the same cell", mutate_registry(set_("AR-SD-0004", ["evidence_levels", 0, "value"], "L6")), "of row C9 says"),
    ("level outside its system", mutate_registry(set_("AR-SD-0003", ["evidence_levels", 0, "value"], "L9")), "is not a value of SD-L"),
    ("levels of two systems mixed", mutate_registry(set_("AR-SD-0003", ["evidence_levels", 0, "system"], "ASSURE-L")), "ASSURE-L is recorded in docs/assurance.md"),
    ("EV scope changed", mutate_registry(set_("AR-SD-0005", ["evidence_levels", 1, "value"], "general")), "theorems.json gives scope instance"),
    ("EV remediation status changed", mutate_registry(set_("AR-EV-0001", ["evidence_levels", 1, "value"], "ESTABLISHED")), "remediation.json gives CONDITIONAL"),
    ("EV R3 dimension of another result", mutate_registry(set_("AR-IMPL-0003", ["evidence_levels", 2, "locator"], "R3c")), "is not evidence of R3c"),
    ("legacy class changed", mutate_registry(set_("AR-COMP-0002", ["evidence_levels", 0, "value"], "A")), "the manifest gives class C"),
    ("closure map row of another function", mutate_registry(set_("AR-IMPL-0002", ["evidence_levels", 3, "locator"], "M02")), "row M02 is about"),
    ("trusted-base class changed", mutate_registry(set_("AR-COMP-0003", ["trust", 2, "origin", "value"], "Proved")), "says"),
    ("index that does not mention the result", mutate_registry(lambda r: entry(r, "AR-SD-0001").setdefault("indexes", []).append({"path": "docs/es-v1-freeze.txt"})), "does not mention SDSpec.smuggling_iff"),
    ("machine evidence: printed statement changed", mutate_evidence(lambda ev: ev["entries"]["FvHttp.ESSim.es_sim"].__setitem__("printed", "forall X : Type, True")), "differs from the printed statement"),
    ("machine evidence: axiom appears", mutate_evidence(lambda ev: ev["entries"]["FvHttp.SDSpec.smuggling_iff"].update(
        {"assumptions": "axioms", "axioms": ["Classical_Prop.classic"]})), "CLOSED is not what registry/evidence/ar-local.json records"),
    ("machine evidence: rocqchk failed", mutate_evidence(lambda ev: ev["rocqchk"].__setitem__("ok", False)), "CHECKED is not what"),
    ("source: proof admitted", replace_source("theories/Kettle.v", "rest = [] /\\ req_body r = w_prefix.\nProof.", "rest = [] /\\ req_body r = w_prefix.\nAdmitted.\nLemma ar_dummy : True.\nProof."), "the source shows ADMITTED"),
    # AR-F01: CI evidence bound to the status it supports
    ("CI: status reversed on the same job", mutate_registry(set_("AR-IMPL-0004", ["proof_status", "compile", "status"], "FAILED")), "concluded 'success', which does not give FAILED"),
    ("CI: record says failure, status says PASSED", lambda d: (mutate_ci(lambda ci: [r.__setitem__("conclusion", "failure") for r in ci["runs"]])(d),
                                                            mutate_registry(all_ci_refs(lambda r: r.__setitem__("conclusion", "failure")))(d)), "concluded 'failure', which does not give PASSED"),
    ("CI: citation claims another conclusion", mutate_registry(lambda r: ci_ref(r).__setitem__("conclusion", "failure")), "conclusion is 'success' in the record"),
    ("CI: commit mismatch", mutate_registry(lambda r: ci_ref(r).__setitem__("commit", "0000000")), "in the record, citation says 0000000"),
    ("CI: job mismatch", mutate_registry(lambda r: ci_ref(r).__setitem__("job", "nginx-unit (ngx_http_parse_chunked-proof)")), "in the record, citation says 'nginx-unit (ngx_http_parse_chunked-proof)'"),
    ("CI: job of another unit", other_unit_job, "not implementations/nginx/proofs/ngx_http_parse_request_line-proof-1.31.10/Verif_request_line.v"),
    ("CI: verified object misstated", mutate_registry(lambda r: ci_ref(r).__setitem__("object", ["implementations/nginx/proofs"])), "object must be the recorded job's object"),
    ("CI: job not recorded", mutate_registry(lambda r: ci_ref(r).__setitem__("job_id", 42)), "job 42 is not recorded"),
    ("CI: bare references only", mutate_registry(all_ci_refs(lambda r: r.__setitem__("verification", "CI_REFERENCED"))), "a bare CI reference is not evidence of it"),
    ("CI: verification missing", mutate_registry(lambda r: ci_ref(r).pop("verification")), "is not one of ci_verification"),
    ("CI: checked content changed since (STALE)", mutate_ci(stale_ci_object), "PASSED needs verified, FRESH machine evidence"),
    ("CI: a file added to the checked object since (STALE)", mutate_ci(lambda ci: [r["object"]["files"].pop() for r in ci["runs"]]), "PASSED needs verified, FRESH machine evidence"),
    # AR-F02: freshness of the local machine evidence
    ("local evidence: fingerprint of other sources (STALE)", mutate_evidence(lambda ev: ev["entries"]["FvHttp.Ambiguity.req_unique"]["deps"].__setitem__("inputs_fingerprint", "0" * 64)), "req_unique is STALE"),
    ("local evidence: no inputs recorded (UNKNOWN)", mutate_evidence(lambda ev: ev["entries"]["FvHttp.Ambiguity.req_unique"].pop("deps")), "req_unique is UNKNOWN"),
    ("local evidence: a dependency's source changed (STALE)", replace_source("theories/Spec.v", "Inductive Req", "(* edited *)\nInductive Req"), "req_unique is STALE"),
    # AR13: explicit premises
    ("type class item without its binder", mutate_registry(lambda r: entry(r, "AR-HTTP-0002")["trust"].append({"class": "MODEL_ASSUMPTION", "form": "TYPECLASS", "text": "x"})), "names no premise"),
    ("trust ref that is not an assumption id", mutate_registry(set_("AR-HTTP-0002", ["trust", 2, "ref"], ["X:RFC9112"])), "must be a non-empty list of assumption ids"),
    # AR-F04: every correspondence, external or scope item has a disposition
    ("correspondence item without disposition", mutate_registry(lambda r: entry(r, "AR-IMPL-0003")["trust"][4].pop("disposition")), "needs a disposition"),
    ("LINKED without an assumption", mutate_registry(set_("AR-IMPL-0003", ["trust", 4, "disposition"], "LINKED")), "LINKED and ref go together"),
    ("assumption ref on a scope note", mutate_registry(set_("AR-HTTP-0002", ["trust", 2, "disposition"], "SCOPE_NOTE")), "LINKED and ref go together"),
    ("discharged by an unregistered asset", mutate_registry(set_("AR-IMPL-0001", ["trust", 0, "discharged_by"], ["AR-IMPL-0999"])), "'AR-IMPL-0999' is not a registered asset"),
    ("unknown disposition", mutate_registry(set_("AR-IMPL-0003", ["trust", 4, "disposition"], "IGNORED")), "is not one of trust_disposition"),
    ("source: statement weakened", replace_source("theories/Ambiguity.v", "req_sim r1 r2 /\\ rest1 = rest2", "rest1 = rest2"), "differs from the source"),
]


def main():
    bad = 0
    d = setup()
    try:
        c = run(d)
        if c.errors:
            print("FAIL unmodified registry:\n  " + "\n  ".join(c.errors[:10]))
            bad += 1
        else:
            print(f"ok   unmodified registry passes ({len(c.entries)} entries, {len(c.warnings)} warnings)")
        rows, total = c.coverage()
        if not rows or total <= 0:
            print("FAIL coverage report is empty")
            bad += 1
    finally:
        shutil.rmtree(d)
    for name, mut, want in CASES:
        d = setup()
        try:
            mut(d)
            c = run(d)
            hit = [m for m in c.errors if want in m]
            if not hit:
                print(f"FAIL {name}: expected an error containing {want!r}, got:\n  " + "\n  ".join(c.errors[:6] or ["(no error)"]))
                bad += 1
            else:
                print(f"ok   {name}: {hit[0][:110]}")
        finally:
            shutil.rmtree(d)
    print(f"{len(CASES) + 1} cases, {bad} failed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
