#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-n3.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-n3.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
J = "evidence/sd-ii-n/source.json"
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
    def test_broken(self): self.bad("empty: SNSource.Nothing", lambda x: x["spurious"][0].update(broken="SNSource.Nothing"))
    def test_kinds(self): self.bad("four of r1p_violation", lambda x: x["r1p_kinds"].pop())
    def test_cases(self): self.bad("three of r7p_violation3", lambda x: x["responses"]["cases"].pop())
    def test_obligation(self): self.bad("O-N3-9", lambda x: x["obligations"].append({"id": "O-N3-9", "task": "SD352", "text": "t"}))
    def test_regression(self): self.bad("strict and conditional", lambda x: x["regression"]["units"].pop())
    def test_level(self): self.bad("PH-42: level", lambda x: x["regression"]["units"][4].update(level="historical"))
    def test_baseline(self): self.bad("baseline historical", lambda x: x["regression"]["baseline"].update(historical=5))
    def test_question(self): self.bad("question hs", lambda x: x["questions"].update(hs=""))
    def test_declared(self): self.bad("is not declared", lambda x: x["boundary"]["theorems"].append("SNSource.nothing"))
    def test_finding(self): self.bad("SDII-F101: status", lambda x: x["findings"][2].update(status="DONE"))
    def test_task(self): self.bad("SD353: status", lambda x: x["tasks"].update(SD353="SOON"))

if __name__ == "__main__":
    unittest.main()
