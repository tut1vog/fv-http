#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-j.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-j.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
J = "evidence/sd-ii-j/joint.json"


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in (J, C.DOC):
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
    def test_declared(self): self.bad("is not declared", lambda x: x["propositions"][0]["theorems"].append("SJJoint.nothing"))
    def test_status(self): self.bad("proposition J2: status", lambda x: x["propositions"][1].update(status="MAYBE"))
    def test_no_theorem(self): self.bad("proposition J3: no theorem", lambda x: x["propositions"][2].update(theorems=[]))
    def test_task(self): self.bad("SD297: status", lambda x: x["tasks"].update(SD297="SOON"))

    def test_bind_renamed(self):
        v = os.path.join(self.d, "theories", "SJJoint.v"); t = open(v, encoding="utf-8").read(); os.remove(v)
        t = t.replace("    p_last P = 1 /\\ msgs e 0", "    H1Joint.R7j x /\\ p_last P = 1 /\\ msgs e 0")
        open(v, "w", encoding="utf-8").write(t)
        e = C.check(self.d)
        self.assertTrue(any("mentions R7j" in m for m in e), e)

    def test_part_missing(self): self.bad("lacks part", lambda x: x["guarantees"][0]["parts"].append("R9"))


if __name__ == "__main__":
    unittest.main()
