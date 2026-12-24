#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-c.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-c.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
RV = "evidence/sd-ii-c/reeval.json"


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in (RV, "evidence/sd-ii-b/applicability.json", "evidence/sd-ii/coverage.json", C.DOC):
            os.makedirs(os.path.dirname(os.path.join(self.d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(self.d, f))
        os.symlink(os.path.join(ROOT, "theories"), os.path.join(self.d, "theories"))

    def tearDown(self): shutil.rmtree(self.d)

    def bad(self, needle, fn):
        p = os.path.join(self.d, RV)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check(self.d)[0]
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def u(self, x, i): return next(u for u in x["units"] if u["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d)[0], [])
    def test_before(self): self.bad("PH-14: before must be", lambda x: self.u(x, "PH-14").update(before="OPEN"))
    def test_violated_param(self): self.bad("PH-17: VIOLATED leaves no parameter", lambda x: self.u(x, "PH-17").update(after="VIOLATED"))
    def test_conditional(self): self.bad("PH-10: CONDITIONAL names", lambda x: self.u(x, "PH-10").update(after="CONDITIONAL"))
    def test_control(self): self.bad("PH-52: HOLDS exactly", lambda x: self.u(x, "PH-52").update(after="OPEN"))
    def test_both(self): self.bad("both resolved and remaining", lambda x: self.u(x, "PH-17")["resolved"].append("P-INTERP"))
    def test_theorem(self): self.bad("is not declared", lambda x: self.u(x, "PH-14")["theorems"].append("HIHttp.nothing"))
    def test_no_theorem(self): self.bad("PH-10: VIOLATED names its theorems", lambda x: self.u(x, "PH-10").update(theorems=[]))
    def test_new_param(self): self.bad("parameters must be", lambda x: x["parameters"].pop("P-CANON"))
    def test_canon_violated(self): self.bad("PH-13: VIOLATED leaves no parameter", lambda x: self.u(x, "PH-13").update(after="VIOLATED"))
    def test_unknown(self): self.bad("not a unit of SD-II-B", lambda x: x["units"].append(dict(self.u(x, "PH-14"), id="PH-99")))
    def test_param(self): self.bad("no parameter P-X", lambda x: self.u(x, "PH-14")["resolved"].append("P-X"))


if __name__ == "__main__":
    unittest.main()
