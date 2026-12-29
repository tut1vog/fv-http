#!/usr/bin/env python3
"""Regression tests of scripts/check-sd2-xa.py: the register passes, each seeded defect is reported."""
import copy, importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd2-xa.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
IN = C.inputs()


class T(unittest.TestCase):
    def bad(self, needle, fn, doc=None):
        x = copy.deepcopy(IN[0]); fn(x, {u["id"]: u for u in x["units"]})
        e = C.check(x, *IN[1:4], doc or IN[4], IN[5])
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def test_pass(self): self.assertEqual(C.check(*IN), [])
    def test_unit(self): self.bad("units differ", lambda x, u: x["units"].pop())
    def test_fact(self): self.bad("no fact F-999", lambda x, u: u["PH-05"]["history"]["facts"].append("F-999"))
    def test_foreign_fact(self): self.bad("not recorded for this unit", lambda x, u: u["PH-05"]["history"]["facts"].append("F-124"))
    def test_theorem(self): self.bad("no theorem TRHistEx.nope", lambda x, u: u["PH-05"]["core"]["theorems"].append("TRHistEx.nope"))
    def test_strict(self): self.bad("does not support strict", lambda x, u: u["PH-01"].update(category="strict"))
    def test_abstract(self): self.bad("does not support abstract", lambda x, u: u["PH-01"]["expressibility"].update(skeleton="no"))
    def test_missed(self): self.bad("does not support missed", lambda x, u: u["PH-06"]["core"].update(verdict="violated"))
    def test_not_desync(self): self.bad("does not support not_desync", lambda x, u: u["PH-10"]["desync"].update(verdict="yes"))
    def test_gap(self): self.bad("and no gap", lambda x, u: u["PH-10"]["expressibility"].update(gaps=[]))
    def test_kettle(self): self.bad("kettle flag", lambda x, u: u["PH-41"].update(kettle=True))
    def test_summary(self): self.bad("summary of main", lambda x, u: x["summary"]["main"].update(strict=9))
    def test_doc(self): self.bad("no row in the report", lambda x, u: None, IN[4].replace("| PH-05 |", "| PH-5 |"))


if __name__ == "__main__":
    unittest.main()
