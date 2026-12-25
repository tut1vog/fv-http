#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-n.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-n.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
J = "evidence/sd-ii-n/target.json"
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
    def test_kind(self): self.bad("scheme: verdicts do not fit", lambda x: x["witnesses"][0].update(r3keep=False))
    def test_kinds(self): self.bad("every kind", lambda x: x["witnesses"].pop())
    def test_answer(self): self.bad("answer: no guarantee_sound", lambda x: x["answer"].pop("guarantee_sound"))
    def test_regression(self): self.bad("regression does not cover", lambda x: x["regression"]["units"].pop())
    def test_baseline(self): self.bad("baseline kettle_cover", lambda x: x["regression"]["baseline"].update(kettle_cover=17))
    def test_question(self): self.bad("question hs", lambda x: x["questions"].update(hs=""))
    def test_declared(self): self.bad("is not declared", lambda x: x["candidate"]["theorems"].append("SNTarget.nothing"))
    def test_forward(self): self.bad("dot: no forwarding verdict", lambda x: x["witnesses"][3].pop("forwarding"))
    def test_review(self): self.bad("PH-24: review", lambda x: x["regression"]["units"][1].update(review="DONE"))
    def test_nontarget(self): self.bad("PH-29: a _differs basis", lambda x: x["regression"]["units"][2].update(aspects="Host 字段"))
    def test_fix(self): self.bad("SDII-F85: status", lambda x: x["fixes"].update({"SDII-F85": "SOON"}))
    def test_keeptc(self): self.bad("answer: no keep_vs_tc", lambda x: x["answer"].pop("keep_vs_tc"))
    def test_controls(self): self.bad("forwarding controls", lambda x: x["forwarding"].update(controls=[c for c in x["forwarding"]["controls"] if c["expected"]]))
    def test_variant(self): self.bad("PH-10: a variant without", lambda x: x["regression"]["units"][0].pop("basis_host"))
    def test_task(self): self.bad("SD344: status", lambda x: x["tasks"].update(SD344="SOON"))

if __name__ == "__main__":
    unittest.main()
