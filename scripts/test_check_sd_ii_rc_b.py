#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-rc-b.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-rc-b.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.CORE)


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

    def unit(self, x, i): return next(u for u in x["units"] if u["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_undeclared(self): self.bad("RCB.Nope is not declared", lambda x: x["interface"].append("RCB.Nope"))
    def test_item(self): self.bad("RC33: no status", lambda x: x["rc_items"].pop("RC33"))
    def test_core(self): self.bad("frozen core is not", lambda x: x["frozen"].update(core="RCCore.ODCore"))
    def test_missing_unit(self): self.bad("PH-24: unit missing", lambda x: x.update(units=[u for u in x["units"] if u["id"] != "PH-24"]))
    def test_raised(self): self.bad("PH-42: level raised", lambda x: self.unit(x, "PH-42").update(v03_level="historical", migration="migrated", v03="RCB.ph40_03"))
    def test_reason(self): self.bad("PH-40: gap without a reason", lambda x: self.unit(x, "PH-40").pop("reason"))
    def test_unmigrated(self): self.bad("has a v0.3 level but is not migrated", lambda x: self.unit(x, "PH-01").update(migration="gap"))
    def test_gap_count(self): self.bad("count gap", lambda x: x["counts"].update(gap=0))
    def test_theorem(self): self.bad("PH-29: no v0.3 theorem", lambda x: self.unit(x, "PH-29").update(v03=None))
    def test_count(self): self.bad("count historical", lambda x: x["counts"].update(historical=5))
    def test_blocking(self): self.bad("blocking not stated", lambda x: x["limits"][0].pop("blocking"))
    def test_question(self): self.bad("question next not answered", lambda x: x["questions"].pop("next"))


if __name__ == "__main__":
    unittest.main()
