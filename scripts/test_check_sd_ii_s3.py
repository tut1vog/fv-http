#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-s3.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-s3.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.SUP, C.S1, C.DOC, C.EV, C.K24, C.R23, C.HIST) + tuple(C.FILES.values()) + tuple(f"theories/{m}.v" for m in C.FROZEN)


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in set(FILES):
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
    def row(self, x, i): return next(r for r in x["table47"] if r["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_frozen_file(self):
        with open(os.path.join(self.d, "theories/RHccI.v"), "a") as h: h.write("\n")
        self.assertIn("frozen file changed: theories/RHccI.v", C.check(self.d))
    def test_v2(self): self.bad("not the frozen HCCv1", lambda x: x.update(hcc_v2=True))
    def test_strict(self): self.bad("PH-06: level strict without", lambda x: self.unit(x, "PH-06").update(level="strict"))
    def test_ph33(self): self.bad("PH-33 stays conditional", lambda x: self.unit(x, "PH-33-Varnish").update(level="strict"))
    def test_ph13_sup(self): self.bad("PH-13: strict without the F194", lambda x: self.unit(x, "PH-13").update(facts=["F-214", "F-215"]))
    def test_ph08_own(self): self.bad("PH-08: no fact of its own", lambda x: self.unit(x, "PH-08").update(facts=["F-073"]))
    def test_ph40_scope(self): self.bad("PH-40: strict without the variants", lambda x: self.unit(x, "PH-40-cross").pop("not_covered"))
    def test_dcore(self): self.bad("DCore v0.3 baseline", lambda x: x["dcore_baseline"].pop("Q"))
    def test_stats(self): self.bad("statistics s3", lambda x: x["statistics"]["s3"].update(table47=14))
    def test_history(self): self.bad("a unit counted twice", lambda x: x["approved_history"]["s3"].append("PH-40"))
    def test_increments(self): self.bad("increments", lambda x: x["increments"].pop())
    def test_f196(self): self.bad("F196 verdicts", lambda x: x["f196"]["cases"][1].update(verdict="Gap"))
    def test_premise_cond(self): self.bad("PH-33-Apache: conditional without", lambda x: self.unit(x, "PH-33-Apache").pop("premise"))
    def test_premise(self): self.bad("PH-06: conditional without", lambda x: self.unit(x, "PH-06").pop("premise"))
    def test_sup_denominator(self):
        p = os.path.join(self.d, C.SUP)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        x["denominators_unchanged"]["table47"] = 49
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        self.assertIn("supplement changes a denominator", C.check(self.d))
    def test_fact(self): self.bad("PH-39: a fact is not", lambda x: self.unit(x, "PH-39")["facts"].append("F-999"))
    def test_control(self): self.bad("SHist3Ex.nothing not defined", lambda x: self.unit(x, "PH-22").update(control="SHist3Ex.nothing"))
    def test_approved(self): self.bad("approved strict", lambda x: x["approved_strict"].append("PH-33"))
    def test_table_size(self): self.bad("not the 47 units", lambda x: x["table47"].pop())
    def test_table_v03(self): self.bad("PH-04: DCore v0.3 level", lambda x: self.row(x, "PH-04").update(v03="strict"))
    def test_table_sd10(self): self.bad("PH-01: SD 1.0 level", lambda x: self.row(x, "PH-01").update(sd10="OPEN"))
    def test_table_strict(self): self.bad("PH-33: strict does not match", lambda x: self.row(x, "PH-33").update(hcc="strict"))
    def test_table_theorem(self): self.bad("SHist3.nothing not defined", lambda x: self.row(x, "PH-08").update(theorem="SHist3.nothing"))


if __name__ == "__main__":
    unittest.main()
