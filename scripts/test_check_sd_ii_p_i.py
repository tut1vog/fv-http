#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-p-i.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-p-i.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.HIST, C.RCB, C.EV)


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
    def test_missing(self): self.bad("PH-11: unit missing", lambda x: x.update(units=[u for u in x["units"] if u["id"] != "PH-11"]))
    def test_extra(self): self.bad("PH-09: not a Kettle", lambda x: x["units"].append({"id": "PH-09", "v03": "strict", "theorem": "RCB.ph09_03"}))
    def test_theorem(self): self.bad("PH-39: definition without a theorem", lambda x: self.unit(x, "PH-39").pop("theorem"))
    def test_undeclared(self): self.bad("RCB.nope is not declared", lambda x: self.unit(x, "PH-39").update(theorem="RCB.nope"))
    def test_reason(self): self.bad("PH-40: gap without a reason", lambda x: self.unit(x, "PH-40").pop("reason"))
    def test_strict(self): self.bad("PH-40: strict but not strict in RC-B", lambda x: self.unit(x, "PH-40").update(v03="strict", theorem="RCB.ph40_03"))
    def test_count(self): self.bad("count definition", lambda x: x["counts"].update(definition=15))
    def test_anchor(self): self.bad("anchor not named", lambda x: x.update(anchor="0000000"))
    def test_fact_source(self): self.bad("fact F-098 is from SRC-K2025", lambda x: self.unit(x, "PH-39")["facts"][1].update(source="SRC-K2021"))
    def test_fact_kettle(self): self.bad("F-119 explains but is not from a Kettle", lambda x: self.unit(x, "PH-40")["facts"][1].update(use="explained"))
    def test_reverse(self): self.bad("reverse table incomplete", lambda x: x["reverse"].pop())
    def test_question(self): self.bad("question next not answered", lambda x: x["questions"].pop("next"))


if __name__ == "__main__":
    unittest.main()
