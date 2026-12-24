#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-d.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-d.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
J = "evidence/sd-ii-d/joint.json"


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in (J, C.DOC):
            os.makedirs(os.path.dirname(os.path.join(self.d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(self.d, f))
        os.symlink(os.path.join(ROOT, "theories"), os.path.join(self.d, "theories"))

    def tearDown(self): shutil.rmtree(self.d)

    def bad(self, needle, fn):
        p = os.path.join(self.d, J)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def c(self, x, i): return next(c for c in x["clauses"] if c["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_clauses(self): self.bad("clauses must be", lambda x: x["clauses"].pop())
    def test_condition(self): self.bad("R6: names no registered condition", lambda x: self.c(x, "R6").pop("condition"))
    def test_status(self): self.bad("R7: status", lambda x: self.c(x, "R7").update(status="MAYBE"))
    def test_answer(self): self.bad("answer HOLDS with a clause", lambda x: x.update(answer="HOLDS"))
    def test_declared(self): self.bad("is not declared", lambda x: self.c(x, "R7")["theorems"].append("H1Joint.nothing"))
    def test_witness(self): self.bad("fails R9", lambda x: x["witnesses"][0].update(fails="R9"))
    def test_doc(self): self.bad("condition U99 not listed", lambda x: x["conditions"].update(U99="x"))


if __name__ == "__main__":
    unittest.main()
