#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-n2.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-n2.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
J = "evidence/sd-ii-n/fields.json"
FILES = (J, C.DOC, "evidence/sd-ii-m/core.json", "evidence/sd-ii-l/correspondence.json")


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in FILES:
            os.makedirs(os.path.dirname(os.path.join(self.d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(self.d, f))
        os.makedirs(os.path.join(self.d, "theories"))
        for f in os.listdir(os.path.join(ROOT, "theories")):
            if f.endswith(".v"): os.symlink(os.path.join(ROOT, "theories", f), os.path.join(self.d, "theories", f))

    def tearDown(self): shutil.rmtree(self.d)

    def bad(self, needle, fn):
        p = os.path.join(self.d, J)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_kind(self): self.bad("quote: verdicts do not fit", lambda x: x["witnesses"][2].update(r3h=True))
    def test_kinds(self): self.bad("every kind", lambda x: x["witnesses"].pop(2))
    def test_regression(self): self.bad("regression does not cover", lambda x: x["regression"]["units"].pop())
    def test_review(self): self.bad("PH-24: review", lambda x: x["regression"]["units"][1].update(review="DONE"))
    def test_baseline(self): self.bad("baseline kettle_cover", lambda x: x["regression"]["baseline"].update(kettle_cover=17))
    def test_question(self): self.bad("question hs", lambda x: x["questions"].update(hs=""))
    def test_declared(self): self.bad("is not declared", lambda x: x["decisions"]["observational"].append("SNField.nothing"))
    def test_finding(self): self.bad("SDII-F95: status", lambda x: x["findings"][1].update(status="DONE"))
    def test_premise(self): self.bad("PH-30: no premise", lambda x: x["regression"]["units"][3].pop("premise"))
    def test_apart(self): self.bad("both observational", lambda x: x["decisions"]["predefined"]["theorems"].append("SNField.content_decision"))
    def test_task(self): self.bad("SD349: status", lambda x: x["tasks"].update(SD349="SOON"))

if __name__ == "__main__":
    unittest.main()
