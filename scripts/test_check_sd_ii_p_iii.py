#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-p-iii.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-p-iii.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.P1, C.P2, C.HIST, C.CORE)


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
    def test_missing(self): self.bad("PH-22: unit missing", lambda x: x.update(units=[u for u in x["units"] if u["id"] != "PH-22"]))
    def test_dup(self): self.bad("duplicate units", lambda x: x["units"].append(dict(x["units"][0])))
    def test_sd10(self): self.bad("PH-13: SD 1.0 verdict differs", lambda x: self.unit(x, "PH-13").update(sd10="ENTAILED"))
    def test_v02(self): self.bad("PH-39: v0.2 differs", lambda x: self.unit(x, "PH-39").update(v02="R1t（响应）"))
    def test_v03(self): self.bad("PH-40: v0.3 differs", lambda x: self.unit(x, "PH-40").update(v03="strict"))
    def test_class(self): self.bad("PH-03: strict-gap class", lambda x: self.unit(x, "PH-03").pop("strict_gap"))
    def test_totals(self): self.bad("version totals of v03", lambda x: x["versions"]["v03"].update(all=21))
    def test_directions(self): self.bad("five directions", lambda x: x["directions"].pop())
    def test_question(self): self.bad("question next not answered", lambda x: x["questions"].pop("next"))


if __name__ == "__main__":
    unittest.main()
