#!/usr/bin/env python3
"""Tests of scripts/check-jdc.py (docs/jdc-final-v1.md, JDC-F17): each defect put into the registry is reported."""
import copy, importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_jdc", os.path.join(HERE, "check-jdc.py"))
jdc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(jdc)
REG = jdc.load(jdc.REG)


class Defects(unittest.TestCase):
    def setUp(self):
        self.reg = copy.deepcopy(REG)
        self.sub = self.reg["submissions"][1]

    def errors(self):
        return "\n".join(jdc.check(self.reg))

    def comparison(self, a, b):
        return next(x for x in self.reg["submission_comparisons"] if (x["a"], x["b"]) == (a, b))

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    # the five inputs of the review
    def test_duplicate_id(self):
        self.reg["submissions"].append(copy.deepcopy(self.sub))
        self.assertIn("duplicate id", self.errors())

    def test_missing_level(self):
        del self.sub["level"]
        self.assertIn("level None", self.errors())

    def test_unknown_level(self):
        self.sub["level"] = "某一层"
        self.assertIn("is not one of", self.errors())

    def test_field_order(self):
        self.sub["fields"] = dict(reversed(list(self.sub["fields"].items())))
        self.assertEqual(self.errors(), "")

    def test_empty_field(self):
        self.sub["fields"]["C1"] = ""
        self.assertIn("C1: empty field", self.errors())

    def test_blank_field(self):
        self.sub["fields"]["C1"] = "   "
        self.assertIn("C1: empty field", self.errors())

    # the same logic on the other parts
    def test_missing_field(self):
        del self.sub["fields"]["C7"]
        self.assertIn("missing ['C7']", self.errors())

    def test_complexity_order_and_blank(self):
        self.sub["complexity"] = dict(reversed(list(self.sub["complexity"].items())))
        self.assertEqual(self.errors(), "")
        self.sub["complexity"]["证明"] = " "
        self.assertIn("complexity 证明: empty field", self.errors())

    def test_independence_order_and_cell(self):
        self.sub["independence"] = dict(reversed(list(self.sub["independence"].items())))
        self.assertEqual(self.errors(), "")
        self.sub["independence"]["参数"] = "OPEN"
        self.assertIn("independence 参数: status and references", self.errors())

    def test_independence_missing(self):
        del self.sub["independence"]["研究域"]
        self.assertIn("the independence kinds", self.errors())

    def test_not_applicable(self):
        self.sub["fields"]["C3"] = {"status": "NOT_APPLICABLE", "reason": "直接对系统建模"}
        self.assertEqual(self.errors(), "")
        self.sub["fields"]["C3"]["reason"] = " "
        self.assertIn("NOT_APPLICABLE only in", self.errors())
        self.sub["fields"]["C4"] = {"status": "NOT_APPLICABLE", "reason": "x"}
        self.assertIn("C4: NOT_APPLICABLE only in", self.errors())

    def test_system_interface(self):
        self.sub["level"] = "系统层"
        self.assertIn("system interface semantics", self.errors())
        self.sub["system"] = {"semantics": "s", "target_relation": "t", "consistency": "c"}
        self.assertNotIn("system interface", self.errors())

    # comparisons
    def test_unknown_relation(self):
        self.comparison("T0", "T1")["relation"] = "证据不足"
        self.assertIn("relation '证据不足'", self.errors())

    def test_strict_needs_outcomes(self):
        x = self.comparison("T0", "T1")
        x["relation"] = "STRICT_A"
        self.assertIn("needs the outcome", self.errors())
        x["outcomes"] = {"观察": "BETTER", "解释能力": "UNKNOWN"}
        self.assertIn("give INSUFFICIENT, not STRICT_A", self.errors())
        x["outcomes"]["解释能力"] = "SAME"
        self.assertEqual(self.errors(), "")

    def test_equal(self):
        x = self.comparison("T0", "T1")
        x["relation"], x["outcomes"] = "EQUAL", {"观察": "SAME", "判定": "SAME"}
        self.assertEqual(self.errors(), "")
        x["outcomes"]["判定"] = "UNKNOWN"
        self.assertIn("give INSUFFICIENT, not EQUAL", self.errors())

    def test_insufficient_names_missing(self):
        self.comparison("T0", "T1")["missing"] = [" "]
        self.assertIn("names what is missing", self.errors())

    def test_levels_differ(self):
        x = self.comparison("T1", "T2")
        x.update(relation="INCOMPARABLE", scope="GLOBAL", outcomes={"观察": "BETTER", "判定": "WORSE"})
        self.assertIn("the levels differ", self.errors())

    def test_not_comparable_same_level(self):
        x = self.comparison("T0", "T1")
        x["relation"] = "NOT_COMPARABLE"
        del x["scope"]
        self.assertIn("different levels", self.errors())

    def test_scope(self):
        x = self.comparison("DS-04", "DS-02")
        x["scope"] = "GLOBAL"
        self.assertIn("GLOBAL is on DOM-D1", self.errors())
        x["scope"] = "CONDITIONAL"
        self.assertIn("names its condition", self.errors())

    def test_revision_kinds(self):
        self.reg["revision_kinds"][1]["protected"] = True
        self.assertIn("only evidence completion is protected", self.errors())


if __name__ == "__main__":
    unittest.main()
