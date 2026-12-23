#!/usr/bin/env python3
"""Tests of scripts/check-td-sigma.py: each defect put into the registries is reported."""
import copy, importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_td_sigma", os.path.join(HERE, "check-td-sigma.py"))
ts = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ts)
REG, TEMPLATE, REPORT = ts.load()


class Defects(unittest.TestCase):
    def setUp(self):
        self.reg = copy.deepcopy(REG)
        self.template, self.report = TEMPLATE, REPORT

    def errors(self):
        return "\n".join(ts.check(self.reg, self.template, self.report))

    def theory(self, i):
        return next(x for x in self.reg["theories"]["theories"] if x["theory_id"] == i)

    def cls(self, i):
        return next(x for x in self.reg["historical-correspondence"]["classes"] if x["id"] == i)

    def rel(self, i):
        return next(x for x in self.reg["relations"]["relations"] if x["id"] == i)

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_missing_field(self):
        del self.theory("TS-RFC")["carrier"]
        self.assertIn("TS-RFC: carrier is missing", self.errors())

    def test_unknown_class(self):
        self.theory("TS-RFC")["asset_class"] = "THEORY"
        self.assertIn("not a registered asset class", self.errors())

    def test_unknown_domain(self):
        self.theory("TS-RFC")["domain"] = ["DM-NONE"]
        self.assertIn("DM-NONE is not a registered domain", self.errors())

    def test_unknown_quantifier(self):
        self.theory("TS-RFC")["quantifiers"].append("ALL")
        self.assertIn("ALL is not a registered quantifier", self.errors())

    def test_duplicate_id(self):
        self.reg["theories"]["theories"].append(copy.deepcopy(self.theory("TS-RFC")))
        self.assertIn("TS-RFC: the id is used twice", self.errors())

    def test_unknown_theorem(self):
        self.theory("TS-RFC")["theorems"][0]["ref"] = "Ambiguity.no_such_theorem"
        self.assertIn("no such theorem", self.errors())

    def test_sealed_reference(self):
        self.theory("TS-RFC")["evidence_status"]["H3"]["refs"].append("evidence/eb/sealed.json")
        self.assertIn("must not read", self.errors())

    def test_missing_level(self):
        del self.theory("TS-RFC")["evidence_status"]["H4"]
        self.assertIn("exactly H1 .. H5", self.errors())

    def test_established_without_refs(self):
        self.theory("TS-RFC")["evidence_status"]["H2"]["refs"] = []
        self.assertIn("TS-RFC H2: no references", self.errors())

    def test_h3_only_rocq(self):
        self.theory("TS-RFC")["evidence_status"]["H3"]["refs"] = ["Ambiguity.req_unique"]
        self.assertIn("(LV-3)", self.errors())

    def test_h5_without_evaluation(self):
        self.theory("TS-RFC")["evidence_status"]["H5"]["status"] = "ESTABLISHED"
        self.assertIn("(LV-4)", self.errors())

    def test_tool_classifies(self):
        self.theory("PT-MT")["evidence_status"]["H1"]["status"] = "OPEN"
        self.assertIn("(LV-5)", self.errors())

    def test_h3_without_h2(self):
        t = self.theory("TS-P3")
        t["evidence_status"]["H3"]["status"] = "ESTABLISHED"
        self.assertIn("(LV-2)", self.errors())

    def test_history_as_theorem(self):
        self.theory("TS-RFC")["theorems"][0]["kind"] = "HISTORICAL_EVALUATION"
        self.assertIn("(LV-6)", self.errors())

    def test_score(self):
        self.theory("TS-RFC")["score"] = 3
        self.assertIn("is a score", self.errors())

    def test_case_id_in_theory(self):
        self.theory("TS-RFC")["limitations"].append("见 PH-01")
        self.assertIn("names the case PH-01", self.errors())

    def test_case_id_in_report(self):
        self.report += "\nCVE-2020-0001\n"
        self.assertIn("names the case CVE-2020-0001", self.errors())

    def test_relation_endpoint(self):
        self.rel("TR-01")["a"] = "TS-NONE"
        self.assertIn("TS-NONE is not a registered theory", self.errors())

    def test_proved_without_theorem(self):
        self.rel("TR-01")["refs"] = ["docs/kettle-mapping.md"]
        self.assertIn("TR-01: PROVED needs a Rocq theorem", self.errors())

    def test_open_without_obligation(self):
        del self.rel("TR-24")["obligation"]
        self.assertIn("TR-24: an open or undetermined relation needs a registered obligation", self.errors())

    def test_theory_relations_out_of_sync(self):
        self.theory("TS-RFC")["relations"].remove("TR-01")
        self.assertIn("differ from relations.json", self.errors())

    def test_obligation_dependency(self):
        self.reg["obligations"]["obligations"][1]["depends_on"].append("SO-99")
        self.assertIn("SO-99 is not a registered obligation", self.errors())

    def test_phenomenon_twice(self):
        self.cls("HC-02")["phenomena"].append(self.cls("HC-01")["phenomena"][0])
        self.assertIn("in both HC-01 and HC-02", self.errors())

    def test_phenomenon_missing(self):
        self.cls("HC-01")["phenomena"].pop()
        self.assertIn("not in any class", self.errors())

    def test_count_differs(self):
        self.cls("HC-01")["eval_counts"]["L1"] += 1
        self.assertIn("HC-01: eval_counts.L1", self.errors())

    def test_h3_without_derivation(self):
        self.cls("HC-01")["levels"]["H3"] = {"status": "PARTIAL", "basis": "x", "refs": ["docs/eval-final.md"]}
        self.assertIn("HC-01 H3: PARTIAL without a joint or conditional derivation", self.errors())

    def test_task_not_done(self):
        self.reg["charter"]["tasks"][3]["status"] = "OPEN"
        self.assertIn("TDS04 is not DONE", self.errors())

    def test_report_misses_id(self):
        self.report = self.report.replace("SO-16", "SO-XX")
        self.assertIn("does not name SO-16", self.errors())

    def test_template_section(self):
        self.template = self.template.replace("## 8. 证据状态", "## 8. 证据")
        self.assertIn("section 证据状态 is missing", self.errors())


if __name__ == "__main__":
    unittest.main()
