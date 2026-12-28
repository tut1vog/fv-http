#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-u1.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-u1.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.REG, C.S3, C.EV, "theories/UHist1.v", "theories/UHist1F.v") + tuple(json.load(open(os.path.join(ROOT, C.REG)))["anchor"]["files"])


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in set(FILES):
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
    def test_units(self): self.bad("units are not", lambda x: x["units"].pop())
    def test_fact(self): self.bad("PH-20: a fact is not", lambda x: self.unit(x, "PH-20")["facts"].append("F-999"))
    def test_derivation(self): self.bad("UHist1.nothing not defined", lambda x: self.unit(x, "PH-06").update(derivation="UHist1.nothing"))
    def test_witness(self): self.bad("UHist1.nope not defined", lambda x: self.unit(x, "PH-29").update(witness="UHist1.nope"))
    def test_counts(self): self.bad("registered counts", lambda x: x["registered"].update(strict=20))
    def test_unapproved(self): self.bad("PH-06: strict without", lambda x: self.unit(x, "PH-06").update({"class": "strict_registered"}))
    def test_overlap(self): self.bad("overlap with PH-08", lambda x: self.unit(x, "PH-33").pop("overlap"))
    def test_frozen(self):
        with open(os.path.join(self.d, "theories/XTwo.v"), "a") as h: h.write("\n")
        self.assertIn("frozen file changed: theories/XTwo.v", C.check(self.d))


if __name__ == "__main__":
    unittest.main()
