#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-s1.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-s1.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.EV) + tuple(C.FILES.values()) + tuple(f"theories/{m}.v" for m in C.FROZEN)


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
    def test_anchor(self): self.bad("anchor is not", lambda x: x["anchor"].update(merge="0" * 40))
    def test_frozen_file(self):
        with open(os.path.join(self.d, "theories/HCCv1.v"), "a") as h: h.write("\n")
        self.assertIn("frozen file changed: theories/HCCv1.v", C.check(self.d))
    def test_fact(self): self.bad("PH-24: a fact is not", lambda x: self.unit(x, "PH-24")["facts"].append("F-999"))
    def test_derivation(self): self.bad("SHist1.nothing not defined", lambda x: self.unit(x, "PH-13").update(derivation="SHist1.nothing"))
    def test_strict(self): self.bad("PH-13: strict without", lambda x: self.unit(x, "PH-13").update(level="strict"))
    def test_control(self): self.bad("PH-39: no targeted control", lambda x: self.unit(x, "PH-39").pop("control"))
    def test_stats(self): self.bad("statistics", lambda x: x["statistics"].update(strict_non_boundary=2))
    def test_f026(self): self.bad("PH-23-F026: not conditional", lambda x: self.unit(x, "PH-23-F026").update(level="strict_pending"))
    def test_counts(self): self.bad("counts", lambda x: x["counts"].update(conditional=0))
    def test_units(self): self.bad("units are not", lambda x: x["units"].pop())
    def test_limit(self): self.bad("S1-99 not mentioned", lambda x: x["limits"].append({"id": "S1-99", "status": "OPEN"}))


if __name__ == "__main__":
    unittest.main()
