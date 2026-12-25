#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-l.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-l.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
J = "evidence/sd-ii-l/correspondence.json"
FILES = (J, C.DOC, "evidence/sd-ii-k/history.json", "evidence/eval/evidence.json", "evidence/eval/claims.json")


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

    def unit(self, x, i): return next(u for u in x["units"] if u["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_units(self): self.bad("units are not", lambda x: x["units"].pop())
    def test_level(self): self.bad("PH-01: level", lambda x: self.unit(x, "PH-01").update(level="strong"))
    def test_fact(self): self.bad("PH-01: unregistered fact", lambda x: self.unit(x, "PH-01").update(core_facts=["F-999"]))
    def test_source(self): self.bad("PH-40: fact sources", lambda x: self.unit(x, "PH-40").update(fact_sources=["SRC-K2025"]))
    def test_kfact(self): self.bad("PH-40: kettle_fact", lambda x: self.unit(x, "PH-40").update(kettle_fact=True))
    def test_inhabited(self): self.bad("without a _inhabited", lambda x: self.unit(x, "PH-42").update(theorems=["SLHist.ph42_core", "SLHist.ph42_not_h1"]))
    def test_count(self): self.bad("summary historical", lambda x: x["summary"].update(historical=21))
    def test_declared(self): self.bad("is not declared", lambda x: self.unit(x, "PH-01").update(fact_predicate="SLHist.Nothing"))
    def test_claim(self): self.bad("PH-01: claim CL-063", lambda x: self.unit(x, "PH-01")["claims"].append("CL-063"))
    def test_missing(self): self.bad("PH-42: conditional without", lambda x: self.unit(x, "PH-42").pop("missing"))
    def test_repr(self): self.bad("PH-09: no representation", lambda x: self.unit(x, "PH-09").update(representation=[]))
    def test_conseq(self): self.bad("consequences do not cover", lambda x: x["consequences"]["items"].pop())
    def test_task(self): self.bad("SD321: status", lambda x: x["tasks"].update(SD321="SOON"))


if __name__ == "__main__":
    unittest.main()
