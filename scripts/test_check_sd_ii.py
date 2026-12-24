#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii.py: the real registers pass, and each
seeded defect is reported."""
import copy, importlib.util, json, os, shutil, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
spec = importlib.util.spec_from_file_location("check_sd_ii", os.path.join(HERE, "check-sd-ii.py"))
C = importlib.util.module_from_spec(spec); spec.loader.exec_module(C)

FILES = ["evidence/sd-ii/coverage.json", "evidence/sd-ii/requirements.json", "evidence/sd-ii/dependencies.json",
         "evidence/eval/benchmark.json", "evidence/eval/freeze.json", "evidence/eval/evidence.json", "evidence/eval/claims.json",
         "evidence/ev/controls.json", "evidence/td-sigma/historical-correspondence.json",
         "evidence/eb-runs/dev-run-1/first.json", "docs/sd-ii-a-v1.md", "docs/research-goals.md",
         "docs/eval-final.md", "docs/eb-ii-c2-v1.md"]


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in FILES:
            os.makedirs(os.path.dirname(os.path.join(self.d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(self.d, f))
        os.symlink(os.path.join(ROOT, "theories"), os.path.join(self.d, "theories"))

    def tearDown(self):
        shutil.rmtree(self.d)

    def edit(self, f, fn):
        p = os.path.join(self.d, f)
        x = json.load(open(p, encoding="utf-8")); fn(x)
        json.dump(x, open(p, "w", encoding="utf-8"), ensure_ascii=False)

    def unit(self, x, i):
        return next(u for u in x["units"] if u["id"] == i)

    def errs(self):
        return C.check(self.d)[0]

    def expect(self, needle):
        e = self.errs()
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def test_real_registers_pass(self):
        self.assertEqual(self.errs(), [])

    def test_missing_unit(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: x["units"].pop())
        self.expect("units differ from the benchmark")

    def test_duplicate_unit(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: x["units"].append(copy.deepcopy(x["units"][0])))
        self.expect("registered twice")

    def test_benchmark_changed(self):
        p = os.path.join(self.d, "evidence/eval/benchmark.json")
        open(p, "a").write(" ")
        self.expect("not the frozen benchmark")

    def test_title_drift(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-01").__setitem__("title", "x"))
        self.expect("title differs")

    def test_requirement_from_candidate(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-25")["facts"]["confirmed"].append("F-007"))
        self.expect("facts.confirmed must be")

    def test_unknown_status(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-01")["sd10"].__setitem__("status", "SAFE"))
        self.expect("unknown status")

    def test_no_cause(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-01").__setitem__("causes", []))
        self.expect("needs a cause")

    def test_g3_without_argument(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-24").pop("g3"))
        self.expect("G3 needs an independent argument")

    def test_gap_without_g3(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-24").__setitem__("causes", ["G4"]))
        self.expect("GAP is a limitation")

    def test_gap_without_violation(self):
        def f(x):
            u = self.unit(x, "PH-25"); u["sd10"]["status"] = "GAP"; u["causes"] = ["G3"]
            u["g3"] = {"kind": "SCOPE", "argument": "a"}
        self.edit("evidence/sd-ii/coverage.json", f)
        self.expect("GAP needs a fact supporting a violation")

    def test_gap_from_a_negative_fact(self):
        # PH-44's only decided dimension is a "no" (F-126): confirmed, but no violation
        def f(x):
            u = self.unit(x, "PH-44"); u["sd10"]["status"] = "GAP"; u["causes"] = ["G3"]
            u["g3"] = {"kind": "SCOPE", "argument": "a"}
            u["gap"] = {"grade": "CANDIDATE", "missing": "a"}
            self.assertTrue(u["facts"]["confirmed"])
        self.edit("evidence/sd-ii/coverage.json", f)
        self.expect("PH-44: GAP needs a fact supporting a violation")

    def test_gap_from_a_precondition(self):
        # PH-12 only has connection = yes: a precondition, not a violation
        def f(x):
            u = self.unit(x, "PH-12"); u["sd10"]["status"] = "GAP"; u["causes"] = ["G3"]
            self.assertTrue(u["facts"]["confirmed"])
        self.edit("evidence/sd-ii/coverage.json", f)
        self.expect("PH-12: GAP needs a fact supporting a violation")

    def test_gap_of_the_wrong_kind(self):
        # PH-10 has a consequence but no fact on the association of responses
        def f(x):
            u = self.unit(x, "PH-10"); u["requirements"] = ["R7"]; u["facts"]["by_requirement"] = {"R7": []}
        self.edit("evidence/sd-ii/coverage.json", f)
        self.expect("PH-10: GAP needs a fact supporting a violation of one of its requirements")

    def test_negative_fact_as_violating(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-24")["facts"].__setitem__("violating", ["F-035", "F-036"]))
        self.expect("PH-24: facts.violating must be")

    def test_negative_fact_for_requirement(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-24")["facts"].__setitem__("by_requirement", {"R3": ["F-035"]}))
        self.expect("PH-24: facts.by_requirement must be")

    def test_supporting(self):
        e = {"boundary": {"value": "no", "facts": ["F-1"]}, "cardinality": {"value": "yes", "facts": ["F-2"]},
             "association": {"value": "undetermined", "facts": ["F-3"]}}
        self.assertEqual(C.supporting(e, ["boundary", "cardinality", "association"]), ["F-2"])

    def test_gap_without_grade(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-24").pop("gap"))
        self.expect("a gap grade exactly for GAP")

    def test_confirmed_without_execution(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-24")["gap"].__setitem__("grade", "CONFIRMED"))
        self.expect("a CONFIRMED gap needs a compatible execution")

    def test_confirmed_unknown_witness(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-11")["gap"]["witness"].__setitem__("execution", "TwoHop.no_such_thing"))
        self.expect("PH-11 gap: TwoHop.no_such_thing is not declared")

    def test_candidate_without_missing(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-13")["gap"].pop("missing"))
        self.expect("a CANDIDATE gap says what is missing")

    def test_overread_with_hidden_condition(self):
        def f(x):
            u = self.unit(x, "PH-22")["sd10"]
            u["conditions"] = [c for c in u["conditions"] if c != "C-OVERREAD"] + ["C-HIDDEN"]; u["commit"]["form"] = "HIDDEN"
        self.edit("evidence/sd-ii/coverage.json", f)
        self.expect("PH-22: Hidden goes with")

    def test_conditional_without_commit(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-06")["sd10"].pop("commit"))
        self.expect("PH-06: sd10.commit must record")

    def test_definition_without_commit_evidence(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-22")["sd10"].__setitem__("definition", "ENTAILED"))
        self.expect("PH-22: sd10.definition must be OPEN")

    def test_definition_candidate_refuted(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-24")["sd10"].__setitem__("definition", "REFUTED"))
        self.expect("PH-24: sd10.definition must be OPEN")

    def test_cause_closed_early(self):
        self.edit("evidence/sd-ii/requirements.json", lambda x: next(r for r in x["requirements"] if r["id"] == "R5").pop("open"))
        self.expect("requirement R5: PROVISIONAL_CAUSE names an open question")

    def test_conditional_without_conditions(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-01")["sd10"].__setitem__("conditions", []))
        self.expect("CONDITIONAL names its conditions")

    def test_covered_by_argument_only(self):
        def f(x):
            u = self.unit(x, "PH-03"); u["sd10"]["status"] = "COVERED"
            u["sd10"]["basis"] = [b for b in u["sd10"]["basis"] if b["kind"] == "ARG"]
        self.edit("evidence/sd-ii/coverage.json", f)
        self.expect("COVERED needs a faithful representation")

    def test_unknown_theorem(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-01")["sd10"]["basis"].append({"kind": "THM", "ref": "SDAudit.no_such_thing", "note": ""}))
        self.expect("is not declared")

    def test_unregistered_pending_module(self):
        # A theorem of a module that neither exists nor is registered under pending.
        # It does not rely on any pending entry, which goes stale once that PR lands.
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-01")["sd10"]["basis"].append({"kind": "THM", "ref": "NoSuchModule.thing", "note": ""}))
        self.expect("not registered under pending")

    def test_control_status(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-49")["sd10"].__setitem__("status", "GAP"))
        self.expect("CONTROL exactly")

    def test_rescope_flag(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-46")["scope_review"].__setitem__("changed", False))
        self.expect("scope_review.changed must be")

    def test_requirement_cases(self):
        self.edit("evidence/sd-ii/requirements.json", lambda x: x["requirements"][0]["cases"].pop())
        self.expect("cases must be the units citing it")

    def test_cites_merged(self):
        self.edit("evidence/sd-ii/coverage.json", lambda x: self.unit(x, "PH-01")["requirements"].append("R2"))
        self.expect("cites merged requirement")

    def test_dependency_target(self):
        self.edit("evidence/sd-ii/dependencies.json", lambda x: x["dependencies"][0].__setitem__("to", "XX"))
        self.expect("target XX")

    def test_stale_summary(self):
        p = os.path.join(self.d, "docs/sd-ii-a-v1.md")
        t = open(p, encoding="utf-8").read().replace("| GAP | ", "| GAP | 9")
        open(p, "w", encoding="utf-8").write(t)
        self.expect("summary block is stale")


if __name__ == "__main__":
    unittest.main()
