#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-k.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-k.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
J = "evidence/sd-ii-k/history.json"
FILES = (J, C.DOC, "evidence/eval/benchmark.json", "evidence/eval/claims.json", "evidence/sd-ii/coverage.json")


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
    def test_sd10(self): self.bad("PH-01: sd10_status differs", lambda x: x["units"][0].update(sd10_status="COVERED"))
    def test_kettle(self): self.bad("PH-09: kettle sources differ", lambda x: x["units"][8].update(kettle=["SRC-CRLF2026"]))
    def test_count(self): self.bad("summary sh1", lambda x: x["summary"]["sh1"].update(ENTAILED=99))
    def test_level(self): self.bad("PH-02: sh1 MAYBE", lambda x: x["units"][1].update(sh1="MAYBE"))
    def test_entailed(self): self.bad("ENTAILED without a theorem", lambda x: x["units"][0].update(theorems=[]))
    def test_declared(self): self.bad("is not declared", lambda x: x["controls"].append({"theorem": "SKHist.nothing"}))
    def test_evlevel(self): self.bad("PH-01: historical entailment", lambda x: x["units"][0].update(evidence_level="historical"))
    def test_heldout(self): self.bad("K-2026-TERM: published before the freeze", lambda x: [s.update(material="held_out") for s in x["kettle_sources"] if s["id"] == "K-2026-TERM"])
    def test_task(self): self.bad("SD306: status", lambda x: x["tasks"].update(SD306="SOON"))


if __name__ == "__main__":
    unittest.main()
