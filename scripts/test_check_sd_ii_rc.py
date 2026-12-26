#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-rc.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-rc.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC)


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
        p = os.path.join(self.d, C.J)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_undeclared(self): self.bad("RCCore.Nope is not declared", lambda x: x["clauses"].update(extra="RCCore.Nope"))
    def test_item(self): self.bad("RC07: no status", lambda x: x["rc_items"].pop("RC07"))
    def test_core(self): self.bad("core is not", lambda x: x.update(core="RCCore.CReq"))
    def test_witness(self): self.bad("a witness is missing", lambda x: x["witnesses"].pop("violation"))
    def test_safe(self): self.bad("normal witness is not safe", lambda x: x["witnesses"]["normal"].update(verdict="Gap03"))
    def test_blocking(self): self.bad("blocking not stated", lambda x: x["obligations"][0].pop("blocking"))
    def test_obligation(self): self.bad("O-RC-9 not mentioned", lambda x: x["obligations"].append({"id": "O-RC-9", "status": "OPEN", "blocking": False}))
    def test_question(self): self.bad("question next not answered", lambda x: x["questions"].pop("next"))


if __name__ == "__main__":
    unittest.main()
