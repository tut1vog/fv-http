#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-v1.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-v1.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
MODS = ("UErr", "UErr2", "UErr3", "UClose", "UCand", "UViewC", "UFaith", "UFaith2", "UCand2", "UFaith3", "XOneH1Ex", "XOne", "XOneView", "XOneDec", "XOneH1B", "XTwo")
FILES = (C.J, C.DOC, C.FREEZE) + tuple(f"theories/{m}.v" for m in MODS)


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in FILES:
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

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_theorem(self): self.bad("UErr.nope not defined", lambda x: x["clauses"][0].update(names=["UErr.nope"]))
    def test_result(self): self.bad("result maybe", lambda x: x["clauses"][0].update(result="maybe"))
    def test_sound(self): self.bad("sound without", lambda x: x["clauses"][0].update(names=[]))

    def test_candidate_v01(self): self.bad("must not change v0.1", lambda x: x["candidates"][0].update(changes_v01=True))
    def test_candidate_regression(self): self.bad("without regression", lambda x: x["candidates"][0].update(regression=[]))
    def test_candidate_name(self): self.bad("UClose.nope not defined", lambda x: x["candidates"][0]["regression"].append("UClose.nope"))

    def test_record_check(self): self.bad("record_check without", lambda x: [c.update(names=[]) for c in x["clauses"] if c["clause"] == "Dangling"])
    def test_principle(self): self.bad("principle is not stated", lambda x: x.update(principle="不存在的原则"))

    def test_relaxing(self): self.bad("must wait for the user's ruling", lambda x: [c.pop("status") for c in x["candidates"] if c["id"] == "V-C8"])

    def test_independent(self):
        p = os.path.join(self.d, "theories/UErr.v")
        s = open(p, encoding="utf-8").read().replace("Definition EDup (d : @dir V) (g : gt) : Prop :=", "Definition EDup (d : @dir V) (g : gt) : Prop := Dup d \\/")
        open(p, "w", encoding="utf-8").write(s)
        self.assertTrue(any("mentions an HCC-X" in m for m in C.check(self.d)))


if __name__ == "__main__":
    unittest.main()
