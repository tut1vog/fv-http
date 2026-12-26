#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-r.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-r.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.SUM, C.EV, C.HIST) + C.QREG + tuple(C.FILES.values())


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

    def unit(self, x, i): return next(u for u in x["units"] if u["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_missing(self): self.bad("PH-22: unit missing", lambda x: x.update(units=[u for u in x["units"] if u["id"] != "PH-22"]))
    def test_dup(self): self.bad("duplicate units", lambda x: x["units"].append(dict(x["units"][0])))
    def test_class(self): self.bad("PH-11: fact sufficiency", lambda x: self.unit(x, "PH-11").update(facts_sufficient="yes"))
    def test_v03(self): self.bad("PH-13: v0.3 verdict", lambda x: self.unit(x, "PH-13").update(v03="definition"))
    def test_fact(self): self.bad("fact F-999 not in the register", lambda x: self.unit(x, "PH-40")["basis"].append("F-999"))
    def test_source(self): self.bad("fact F-007 not from a source", lambda x: self.unit(x, "PH-13")["basis"].append("F-007"))
    def test_counts(self): self.bad("counts do not match", lambda x: x["counts"].update(B=6))
    def test_hproto(self): self.bad("protocol-level subset", lambda x: x["h_proto"].pop())
    def test_rep(self): self.bad("nine of the review", lambda x: x["representative"].pop())
    def test_witness(self): self.bad("witness RHccEx.nothing not defined", lambda x: x["representative"][0]["witnesses"].append("RHccEx.nothing"))
    def test_qunits(self): self.bad("not PH-03, 07, 24, 33, 39", lambda x: x["q_units"].pop())
    def test_qgrade(self): self.bad("PH-24: grade strict differs", lambda x: next(u for u in x["q_units"] if u["id"] == "PH-24").update(q_grade="strict"))
    def test_qwitness(self): self.bad("PH-33: witness RHccEx.nothing", lambda x: next(u for u in x["q_units"] if u["id"] == "PH-33")["witnesses"].append("RHccEx.nothing"))
    def test_questions(self): self.bad("three questions", lambda x: x["questions"].pop("normal_behaviour"))
    def test_gaincat(self): self.bad("PH-22: gain category", lambda x: next(g for g in x["gain"] if g["id"] == "PH-22").update(cat="z"))
    def test_gain_a(self): self.bad("PH-02: category a but", lambda x: [x.update(units=x["units"]), next(u for u in x["units"] if u["id"] == "PH-02").update(v03="definition"), next(g for g in x["gain"] if g["id"] == "PH-02").update(cat="a")])
    def test_gain_d(self): self.bad("PH-13: category d without", lambda x: next(g for g in x["gain"] if g["id"] == "PH-13").update(cat="d"))
    def test_frozen(self): self.bad("marked frozen", lambda x: x.update(h_proto_frozen=True))
    def test_review2(self): self.bad("F152-F157", lambda x: x["review_747_2"].pop())
    def test_review2_wit(self): self.bad("F153: witness RHccIEx.nothing", lambda x: next(f for f in x["review_747_2"] if f["id"] == "F153")["witnesses"].append("RHccIEx.nothing"))
    def test_theorem(self): self.bad("RHcc.nothing: not defined", lambda x: x["theorems"].append("RHcc.nothing"))


if __name__ == "__main__":
    unittest.main()
