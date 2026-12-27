#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-r3.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-r3.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.R1) + C.QREG + tuple(C.FILES.values())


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
    def test_theorem(self): self.bad("RHop3.nothing not defined", lambda x: x["theorems"].append("RHop3.nothing"))
    def test_f158(self): self.bad("F158 unknown: verdict", lambda x: next(c for c in x["f158"] if c["case"] == "unknown").update(verdict="Safe"))
    def test_f158_set(self): self.bad("F158 cases", lambda x: x["f158"].pop())
    def test_f161(self): self.bad("F161 retry: a normal behaviour", lambda x: next(c for c in x["f161"] if c["case"] == "retry").update(verdict="Viol"))
    def test_units(self): self.bad("working set", lambda x: x["units"].pop())
    def test_strict(self): self.bad("PH-24: strict True", lambda x: self.unit(x, "PH-24").update(strict=True))
    def test_witness(self): self.bad("PH-13: no witness", lambda x: self.unit(x, "PH-13").update(witness=None))
    def test_kept(self): self.bad("not kept", lambda x: x["dcore_strict_kept"].pop())
    def test_new(self): self.bad("strict correspondences added", lambda x: x.update(strict_new=1))
    def test_questions(self): self.bad("six questions", lambda x: x["questions"].pop("q6"))
    def test_pred(self): self.bad("PH-32: predicate TwoInOne differs", lambda x: self.unit(x, "PH-32").update(predicate="TwoInOne"))
    def test_counts(self): self.bad("counts", lambda x: x["counts"].update(either=20))
    def test_f164(self): self.bad("F158 unforwarded: verdict", lambda x: next(c for c in x["f158"] if c["case"] == "unforwarded").update(verdict="Viol"))
    def test_frozen(self): self.bad("HCC marked frozen", lambda x: x.update(hcc_frozen=True))
    def test_fifth(self): self.bad("fifth clause", lambda x: x.update(fifth_clause=True))


if __name__ == "__main__":
    unittest.main()
