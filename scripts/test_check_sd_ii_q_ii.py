#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-q-ii.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-q-ii.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.Q1, C.SUM, C.EV, C.CL, C.HIST) + tuple(C.FILES.values())


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in FILES:
            os.makedirs(os.path.dirname(os.path.join(self.d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(self.d, f))

    def tearDown(self): shutil.rmtree(self.d)

    def bad(self, needle, fn):
        p = os.path.join(self.d, C.J)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def unit(self, x, i): return next(u for u in x["units"] if u["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_missing(self): self.bad("PH-39: unit missing", lambda x: x.update(units=[u for u in x["units"] if u["id"] != "PH-39"]))
    def test_extra(self): self.bad("PH-01: not a unit", lambda x: x["units"].append(dict(self.unit(x, "PH-24"), id="PH-01")))
    def test_dup(self): self.bad("duplicate units", lambda x: x["units"].append(dict(x["units"][0])))
    def test_pred(self): self.bad("PH-24: OViol theorem", lambda x: self.unit(x, "PH-24").update(predicate="method"))
    def test_fact(self): self.bad("fact F-999 not in the register", lambda x: self.unit(x, "PH-33")["mechanism"].append("F-999"))
    def test_source(self): self.bad("core fact F-148 not from a source", lambda x: self.unit(x, "PH-39").update(core=["F-148"]))
    def test_basis(self): self.bad("PH-24: basis sources", lambda x: self.unit(x, "PH-24").update(basis_sources=["SRC-K2021"]))
    def test_ruling(self): self.bad("PH-39: strict against the review", lambda x: self.unit(x, "PH-39").update(verdict="strict", basis_sources=["SRC-K2021"]))
    def test_cond(self): self.bad("PH-30: conditional without", lambda x: self.unit(x, "PH-30").update(missing=[]))
    def test_strict_core(self): self.bad("PH-29: strict without a core fact", lambda x: self.unit(x, "PH-29").update(verdict="strict"))
    def test_before(self): self.bad("totals before", lambda x: x["totals"]["before"].update(strict=3))
    def test_after(self): self.bad("totals after", lambda x: x["totals"]["after"].update(new_over_sd10=2))
    def test_nov(self): self.bad("new over SD 1.0", lambda x: x["new_over_sd10"].pop())
    def test_question(self): self.bad("question next not answered", lambda x: x["questions"].pop("next"))


if __name__ == "__main__":
    unittest.main()
