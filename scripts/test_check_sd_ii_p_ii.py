#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-p-ii.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-p-ii.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.P1, C.HIST, C.RCB, C.EV)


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
    def test_missing(self): self.bad("PH-22: unit missing", lambda x: x.update(units=[u for u in x["units"] if u["id"] != "PH-22"]))
    def test_kettle(self): self.bad("PH-01: not a remaining unit", lambda x: x["units"].append({"id": "PH-01", "v03": "strict", "theorem": "RCB.ph01_03"}))
    def test_anchor(self): self.bad("anchor differs", lambda x: x.update(anchor="0000000"))
    def test_strict(self): self.bad("PH-04: strict but not strict in RC-B", lambda x: self.unit(x, "PH-04").update(v03="strict"))
    def test_migrated(self): self.bad("PH-13: not migrated but RC-B", lambda x: self.unit(x, "PH-13").update(v03="not_migrated"))
    def test_reason(self): self.bad("PH-31: gap without a reason", lambda x: self.unit(x, "PH-31").pop("reason"))
    def test_fact(self): self.bad("fact F-216 is from", lambda x: self.unit(x, "PH-13")["facts"][0].update(source="SRC-K2019"))
    def test_count(self): self.bad("count gap", lambda x: x["counts"].update(gap=9))
    def test_cumulative(self): self.bad("cumulative definition", lambda x: x["cumulative"].update(definition=18))
    def test_question(self): self.bad("question next not answered", lambda x: x["questions"].pop("next"))


if __name__ == "__main__":
    unittest.main()
