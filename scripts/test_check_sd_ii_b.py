#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-b.py: the registers pass, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-b.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
AP, NO = "evidence/sd-ii-b/applicability.json", "evidence/sd-ii-b/norms.json"


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in (AP, NO, "evidence/sd-ii/coverage.json", C.DOC):
            os.makedirs(os.path.dirname(os.path.join(self.d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(self.d, f))
        os.symlink(os.path.join(ROOT, "theories"), os.path.join(self.d, "theories"))

    def tearDown(self): shutil.rmtree(self.d)

    def bad(self, needle, fn, f=AP):
        p = os.path.join(self.d, f)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check(self.d)[0]
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def u(self, x, i): return next(u for u in x["units"] if u["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d)[0], [])
    def test_missing(self): self.bad("the 54 of SD-II-A", lambda x: x["units"].pop())
    def test_control(self): self.bad("PH-49: HOLDS exactly", lambda x: self.u(x, "PH-49").update(result="OPEN", needs="a"))
    def test_no_fact(self): self.bad("PH-25: VIOLATED needs a fact", lambda x: (self.u(x, "PH-25").update(result="VIOLATED"), self.u(x, "PH-25").pop("needs")))
    def test_open(self): self.bad("PH-54: OPEN, and only OPEN", lambda x: self.u(x, "PH-54").pop("needs"))
    def test_clause(self): self.bad("PH-42: clause", lambda x: self.u(x, "PH-42").update(clause="R3sem"))
    def test_requirement(self): self.bad("PH-13: SD-II-A does not register R7", lambda x: self.u(x, "PH-13").update(requirement="R7", clause="Right"))
    def test_outside(self): self.bad("PH-13: SD-II-A registers", lambda x: self.u(x, "PH-13").update(result="OUTSIDE"))
    def test_conditional(self): self.bad("PH-13: CONDITIONAL, and only", lambda x: self.u(x, "PH-13").pop("conditions"))
    def test_violated_with_parameters(self): self.bad("PH-13: CONDITIONAL, and only", lambda x: self.u(x, "PH-13").update(result="VIOLATED"))
    def test_unknown_condition(self): self.bad("no condition P-X", lambda x: self.u(x, "PH-13")["conditions"].append("P-X"))
    def test_conditional_no_fact(self): self.bad("PH-25: CONDITIONAL needs a fact", lambda x: (self.u(x, "PH-25").update(result="CONDITIONAL", conditions=["P-NF-T"]), self.u(x, "PH-25").pop("needs")))
    def test_norm(self): self.bad("no norm NX-99", lambda x: self.u(x, "PH-13")["norms"].append("NX-99"))
    def test_witness(self): self.bad("is not declared", lambda x: x["witnesses"].update(R3sem="HISem.nothing"))
    def test_role(self): self.bad("role WISH", lambda x: x["norms"][0].update(role="WISH"), NO)

    def test_quote(self):
        with open(os.path.join(self.d, NO), encoding="utf-8") as h: x = json.load(h)
        for r in {n["rfc"] for n in x["norms"]}:
            with open(os.path.join(self.d, f"rfc{r}.txt"), "w") as h: h.write("nothing")
        self.assertTrue(any("quotation not found" in e for e in C.check(self.d, self.d)[0]))


if __name__ == "__main__":
    unittest.main()
