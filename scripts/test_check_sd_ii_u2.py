#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-u2.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-u2.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
MODS = ("HCCv1", "SHist1", "SHist2", "SHist3", "UHist1", "UHist1F", "UHist2", "XOneH2", "XTwo")
FILES = (C.J, C.U1, C.DOC, C.S3, C.EV, C.SUP) + tuple(f"theories/{m}.v" for m in MODS)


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
    def test_strict(self): self.bad("strict units are not", lambda x: self.unit(x, "PH-29").update({"class": "strict"}))
    def test_theorem(self): self.bad("UHist2.nope not defined", lambda x: self.unit(x, "PH-11").update(names=["UHist2.nope"]))
    def test_needs(self): self.bad("PH-29: no theorem", lambda x: self.unit(x, "PH-29").update(names=[]))
    def test_ph02(self): self.bad("PH-02: not withdrawn", lambda x: self.unit(x, "PH-02").update({"class": "facts_suffice"}))
    def test_ph32(self): self.bad("PH-32: strict without", lambda x: self.unit(x, "PH-32").update(facts=["F-070"]))
    def test_kettle(self): self.bad("PH-03: kettle_own", lambda x: self.unit(x, "PH-03").update(kettle_own=True))
    def test_counts(self): self.bad("registered after_ph32", lambda x: x["registered"].update(after_ph32={"strict": 20, "kettle_strict": 13}))
    def test_mech(self): self.bad("mechanism counts", lambda x: self.unit(x, "PH-21").update(mechanism_basis="rocq_premise", names=["UHist1.early_end"]))
    def test_fact(self): self.bad("a fact is not", lambda x: self.unit(x, "PH-27")["facts"].append("F-999"))


if __name__ == "__main__":
    unittest.main()
