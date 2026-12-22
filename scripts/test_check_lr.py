#!/usr/bin/env python3
"""Tests of scripts/check_lr.py: each defect put into the registries is reported."""
import copy, os, sys, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_lr as lr


class Defects(unittest.TestCase):
    def setUp(self):
        reg, self.doc = lr.load()
        self.reg = copy.deepcopy(reg)

    def errors(self):
        return "\n".join(lr.check(self.reg, self.doc))

    def link(self, level):
        return next(k for k in self.reg["correspondence"] if k["level"] == level)

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_missing_field(self):
        self.reg["claims"][0]["quantifiers"] = ""
        self.assertIn("quantifiers is missing", self.errors())

    def test_unknown_theorem(self):
        self.reg["claims"][0]["theorems"].append("MTSufficiency.no_such_theorem")
        self.assertIn("no such theorem", self.errors())

    def test_duplicate(self):
        self.reg["claims"].append(self.reg["claims"][0])
        self.assertIn("LC-01: used twice", self.errors())

    def test_unregistered_source(self):
        self.link("EXACT")["sources"][0]["ref"] = "LB-99"
        self.assertIn("LB-99 is not registered", self.errors())

    def test_exact_without_theorem(self):
        self.link("EXACT")["mechanised"] = []
        self.assertIn("EXACT names no theorem", self.errors())

    def test_separation_without_theorem(self):
        self.link("SEPARATED")["mechanised"] = []
        self.assertIn("SEPARATED names no theorem", self.errors())

    def test_condition_not_stated(self):
        self.link("CONDITIONAL")["missing"] = "无"
        self.assertIn("does not say what is missing", self.errors())

    def test_exact_on_metadata(self):
        k = self.link("EXACT")
        k["sources"], k["missing"] = [{"ref": "LB-03", "at": "—"}], "无"
        self.assertIn("read only as metadata", self.errors())

    def test_level_differs_from_report(self):
        self.link("ANALOGY")["level"] = "OPEN"
        self.assertIn("does not give its level", self.errors())

    def test_novelty_differs_from_report(self):
        self.reg["novelty"]["assessments"][0]["domain"] = "N2"
        self.assertIn("LC-01: docs/lr-v1.md does not give its novelty", self.errors())

    def test_candidate_not_marked(self):
        x = next(x for x in self.reg["novelty"]["assessments"] if "N3" in x.values())
        x["condition"] = "已确认"
        self.assertIn("not marked as a candidate", self.errors())

    def test_mathematics_outside_list(self):
        self.reg["novelty"]["assessments"][0].update(mathematics="N4", condition="候选")
        self.assertIn("not in the list of general mathematics", self.errors())

    def test_claim_without_correspondence(self):
        for k in self.reg["correspondence"]:
            k["claims"] = [c for c in k["claims"] if c != "LC-32"] or ["LC-01"]
        self.assertIn("LC-32: no correspondence", self.errors())

    def test_too_few_originals(self):
        for b in self.reg["bibliography"][5:]:
            b["kind"] = "FOLLOW_UP"
        self.assertIn("original papers", self.errors())

    def test_report_names_unregistered(self):
        self.doc += "\nLK-99\n"
        self.assertIn("LK-99 is not registered", self.errors())


if __name__ == "__main__":
    unittest.main()
