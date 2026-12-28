#!/usr/bin/env python3
"""Regression tests of scripts/check-baseline21.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-baseline21.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        o = json.load(open(os.path.join(ROOT, C.J), encoding="utf-8"))
        mods = {t.partition(".")[0] for i in o["items"] for t in i["v01"] + i["v02"] + i["two_hop"]}
        for f in [C.J, C.DOC, "theories/UBaseline21.v"] + [f"theories/{m}.v" for m in mods]:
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
    def test_count(self): self.bad("20 units", lambda x: x["items"].pop())
    def test_dup(self): self.bad("duplicate unit", lambda x: x["items"][1].update(unit=x["items"][0]["unit"]))
    def test_name(self): self.bad("UV02R.nope not defined", lambda x: x["items"][0]["v02"].append("UV02R.nope"))
    def test_unchanged(self): self.bad("neither a v0.2", lambda x: [i.pop("unchanged") for i in x["items"] if i["unit"] == "PH-25"])
    def test_outside(self): self.bad("outside the proof files", lambda x: x["items"][0]["v02"].append("UMech.m02"))

    def test_unit_set(self): self.bad("unit set changed", lambda x: x["items"][0].update(unit="PH-99"))
    def test_evidence(self): self.bad("evidence maybe", lambda x: x["items"][0].update(evidence="maybe"))

    def test_frozen_changed(self):
        p = os.path.join(self.d, "theories/UBaseline21.v")
        open(p, "a", encoding="utf-8").write("\n")
        self.assertTrue(any("frozen module changed" in m for m in C.check(self.d)))

    def test_frozen_missing_type(self): self.bad("has no frozen type", lambda x: x["items"][0]["v02"].append("UV02R.req_Q"))

    def test_admitted(self):
        p = os.path.join(self.d, "theories/UV02T.v")
        open(p, "a", encoding="utf-8").write("\nLemma x : True.\nAdmitted.\n")
        self.assertTrue(any("unfinished" in m for m in C.check(self.d)))


if __name__ == "__main__": unittest.main()
