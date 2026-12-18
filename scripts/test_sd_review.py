#!/usr/bin/env python3
"""SD54: unit tests of scripts/sd-review.py, and a reproducibility check.

Covers the cases the review of PR #224 asked for (SD-R22): missing values,
duplicate classes, degenerate label distributions, multi-value order and
spacing, plus known kappa values and the verdict rule.  The last test
re-derives the v5 verdict table from docs/review/coding-v5.csv and checks
it against the K3/K4 judgements stated in docs/smuggling-definition-v5.md
section 3.  Run: python3 scripts/test_sd_review.py
"""
import importlib.util, pathlib, unittest

here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("sdreview", here / "sd-review.py")
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
VEC = R.control_vectors()


def row(c, **kw):
    r = {"class": c, "name": c, "source": "", "a1_hop": "", "a2_direction": "", "a3_effect": "",
         "a4_cause": "", "a5_literature": ""}
    r.update(kw)
    return r


class Kappa(unittest.TestCase):
    def test_perfect(self):
        self.assertAlmostEqual(R.kappa(["a", "b", "a"], ["a", "b", "a"]), 1.0)

    def test_degenerate_is_undefined(self):
        self.assertIsNone(R.kappa(["S", "S", "S"], ["S", "S", "S"]))

    def test_empty_is_undefined(self):
        self.assertIsNone(R.kappa([], []))

    def test_known_value(self):
        # 2x2 table [[20,5],[10,15]]: po = 0.7, pe = 0.5, kappa = 0.4
        xs = ["y"] * 25 + ["n"] * 25
        ys = ["y"] * 20 + ["n"] * 5 + ["y"] * 10 + ["n"] * 15
        self.assertAlmostEqual(R.kappa(xs, ys), 0.4)

    def test_chance_level_is_zero(self):
        self.assertAlmostEqual(R.kappa(["a", "a", "b", "b"], ["a", "b", "a", "b"]), 0.0)


class Sheets(unittest.TestCase):
    def test_duplicate_class(self):
        with self.assertRaises(R.SheetError):
            R.load_rows([row("C1"), row("C1")])

    def test_missing_class_cell(self):
        with self.assertRaises(R.SheetError):
            R.load_rows([row(" ")])

    def test_multivalue_order_and_spaces(self):
        self.assertEqual(R.norm("a3_effect", " L + E_b "), R.norm("a3_effect", "E_b+L"))
        self.assertEqual(R.norm("a4_cause", "b+a"), "a+b")
        self.assertEqual(R.norm("a5_literature", " S "), "S")

    def test_missing_values_are_left_out(self):
        a = R.load_rows([row("C1", a3_effect="E_b", a5_literature="S"), row("C2", a3_effect="N", a5_literature="R")])
        b = R.load_rows([row("C1", a3_effect="E_b", a5_literature=""), row("C2", a3_effect="", a5_literature="R")])
        fields, k5, n5, k3, n3, diff, only = R.agreement(a, b, VEC)
        self.assertEqual(fields["a3_effect"], (1, 1))
        self.assertEqual(fields["a5_literature"], (1, 1))
        self.assertEqual((n5, n3), (1, 1))
        self.assertIsNone(k5)  # one item: expected agreement 1
        self.assertEqual(only, [])

    def test_classes_in_one_sheet(self):
        a = R.load_rows([row("C1", a3_effect="E_b")])
        b = R.load_rows([row("C2", a3_effect="E_b")])
        self.assertEqual(R.agreement(a, b, VEC)[6], ["C1", "C2"])

    def test_same_normalisation_for_agreement_and_kappa(self):
        a = R.load_rows([row("C1", a3_effect="E_b+L"), row("C2", a3_effect="N")])
        b = R.load_rows([row("C1", a3_effect="L + E_b"), row("C2", a3_effect=" N")])
        fields, k5, n5, k3, n3, diff, only = R.agreement(a, b, VEC)
        self.assertEqual(fields["a3_effect"], (2, 2))
        self.assertEqual(diff, [])
        self.assertAlmostEqual(k3, 1.0)


class Verdicts(unittest.TestCase):
    def test_rule(self):
        self.assertEqual(R.verdict("E_b", 2, VEC), "covered")
        self.assertEqual(R.verdict("N", 2, VEC), "not a violation")
        self.assertEqual(R.verdict("E_0+H+F", 2, VEC), "partial")
        self.assertEqual(R.verdict("H", 3, VEC), "covered")
        self.assertEqual(R.verdict("F", 2, VEC), "undecidable")
        self.assertEqual(R.verdict("E_0+X", 4, VEC), "none in model")
        self.assertEqual(R.verdict("", 2, VEC), "-")
        with self.assertRaises(R.SheetError):
            R.verdict("Q", 2, VEC)

    def test_reproduces_v5(self):
        a = R.load(R.ROOT / "docs" / "review" / "coding-v5.csv")
        k3 = {c: R.verdict(r["a3_effect"], 2, VEC) for c, r in a.items()}
        k4 = {c: R.verdict(r["a3_effect"], 3, VEC) for c, r in a.items()}
        covered = [f"C{i}" for i in (1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15)]
        self.assertEqual(sorted(c for c in k3 if k3[c] == "covered"), sorted(covered))
        self.assertEqual(sorted(c for c in k3 if k3[c] == "partial"), ["C16", "C8"])
        self.assertEqual(sorted(c for c in k3 if k3[c] == "not a violation"), ["C12", "C13"])
        self.assertEqual(k4, {**k3})


if __name__ == "__main__":
    unittest.main(verbosity=1)
