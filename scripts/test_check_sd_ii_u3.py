#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-u3.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-u3.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
MODS = ("UHist1", "UHist2", "UMech", "XOne", "XOneView", "XOneDec", "XOneH1B", "XTwo")
FILES = (C.J, C.U2, C.SUP, C.EV, C.DOC, C.FREEZE) + tuple(f"theories/{m}.v" for m in MODS)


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
    def test_l1(self): self.bad("L1 units are not", lambda x: self.unit(x, "PH-21").update(level="L1"))
    def test_control(self): self.bad("PH-30: L3 without control", lambda x: self.unit(x, "PH-30").update(control=[]))
    def test_premise(self): self.bad("PH-29: premises", lambda x: self.unit(x, "PH-29")["premises"][0].update(kind="assumed"))
    def test_answers(self): self.bad("answers do not match", lambda x: x["answers"].update(l3=8))
    def test_theorem(self): self.bad("UMech.nope not defined", lambda x: self.unit(x, "PH-02").update(verdict=["UMech.nope"]))

    def test_f250(self): self.bad("PH-02: forwarding", lambda x: self.unit(x, "PH-02")["premises"].pop())
    def test_f252(self): self.bad("PH-28: Host case", lambda x: self.unit(x, "PH-28").pop("host_case"))
    def test_f253(self): self.bad("concrete abstract instances", lambda x: x.update(l3_form="general"))

    def test_frozen(self):
        with open(os.path.join(self.d, "theories/XOne.v"), "a") as h: h.write("\n")
        self.assertTrue(any("frozen file changed" in m for m in C.check(self.d)))


if __name__ == "__main__":
    unittest.main()
