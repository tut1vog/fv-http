#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-m.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-m.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
J = "evidence/sd-ii-m/core.json"
FILES = (J, C.DOC, "evidence/sd-ii-l/correspondence.json", "evidence/sd-ii-k/history.json")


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
    def test_clauses(self): self.bad("clauses are not", lambda x: x["clauses"].pop())
    def test_status(self): self.bad("propA status", lambda x: x["clauses"][0]["propA"].update(status="MAYBE"))
    def test_proposal(self): self.bad("proposal", lambda x: x["clauses"][0].update(proposal="later"))
    def test_regression(self): self.bad("regression does not cover", lambda x: x["regression"].pop())
    def test_regstatus(self): self.bad("PH-42: status differs", lambda x: x["regression"][-1].update(status="historical"))
    def test_declared(self): self.bad("is not declared", lambda x: x["regression"][0].update(v02="SMCore.nothing"))
    def test_units(self): self.bad("units are not the DCore", lambda x: x["units"].pop())
    def test_ulevel(self): self.bad("PH-01: level differs", lambda x: x["units"][0].update(v01_level="definition"))
    def test_uclause(self): self.bad("PH-03: v0.1 clause", lambda x: x["units"][1].update(v01_clause="R7j"))
    def test_fix(self): self.bad("SDII-F76: status", lambda x: x["fixes"].update({"SDII-F76": "SOON"}))
    def test_effective(self): self.bad("PH-40: effective basis", lambda x: x["units"][19].update(effective_basis=["H1Joint.j_interim_as_final"]))
    def test_premref(self): self.bad("PH-01: premises do not name ph01_02t", lambda x: x["units"][0].update(premises="ph09_02t 等"))
    def test_task(self): self.bad("SD331: status", lambda x: x["tasks"].update(SD331="SOON"))


if __name__ == "__main__":
    unittest.main()
