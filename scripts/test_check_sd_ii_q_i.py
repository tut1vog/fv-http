#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-q-i.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-q-i.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.SUM, C.EV, C.CL, C.HIST, C.QV)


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
    def test_missing(self): self.bad("PH-06: unit missing", lambda x: x.update(units=[u for u in x["units"] if u["id"] != "PH-06"]))
    def test_extra(self): self.bad("PH-01: not a unit", lambda x: x["units"].append(dict(self.unit(x, "PH-03"), id="PH-01")))
    def test_dup(self): self.bad("duplicate units", lambda x: x["units"].append(dict(x["units"][0])))
    def test_oviol(self): self.bad("PH-06: OViol theorem", lambda x: self.unit(x, "PH-06").update(oviol="RCB.ph01_03"))
    def test_inhab(self): self.bad("PH-03: non-emptiness", lambda x: self.unit(x, "PH-03").update(inhabited="QHist.nothing"))
    def test_fact(self): self.bad("fact F-999 not in the register", lambda x: self.unit(x, "PH-05")["mechanism"].append("F-999"))
    def test_source(self): self.bad("core fact F-148 not from a source", lambda x: self.unit(x, "PH-19").update(core=["F-148"]))
    def test_cond(self): self.bad("PH-04: conditional without", lambda x: self.unit(x, "PH-04").update(missing=[]))
    def test_totals(self): self.bad("totals after", lambda x: x["totals"]["after"].update(strict=9))
    def test_basis(self): self.bad("PH-05: basis sources", lambda x: self.unit(x, "PH-05").update(basis_sources=["SRC-WATCHFIRE2005"]))
    def test_pending(self): self.bad("PH-07: strict while its grade is pending", lambda x: self.unit(x, "PH-07").update(verdict="strict", basis_sources=["SRC-WATCHFIRE2005"]))
    def test_kettle_own(self): self.bad("totals after", lambda x: x["totals"]["after"].update(kettle_own=5))
    def test_prior(self): self.bad("prior strict units differ", lambda x: x["prior_strict"].pop())
    def test_question(self): self.bad("question next not answered", lambda x: x["questions"].pop("next"))


if __name__ == "__main__":
    unittest.main()
