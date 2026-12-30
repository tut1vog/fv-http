#!/usr/bin/env python3
"""Regression tests of scripts/check-sd2-xa.py: the register passes, each seeded defect is reported,
and a unit where the core refuses what is no desync can be recorded and is counted as an FP."""
import copy, importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd2-xa.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
IN = C.inputs()


class T(unittest.TestCase):
    def run_(self, fn, doc=None, lock=None):
        x = copy.deepcopy(IN[0]); fn(x, {u["id"]: u for u in x["units"]})
        return x, C.check(x, *IN[1:4], doc or IN[4], IN[5], lock or IN[6], *IN[7:])

    def bad(self, needle, fn, **k):
        e = self.run_(fn, **k)[1]
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def test_pass(self): self.assertEqual(C.check(*IN), [])
    def test_final(self):   # a stale table in the final report alone
        a, b = IN[4].rsplit("<!-- table matrix -->", 1)
        self.bad("not the table matrix", lambda x, u: None, doc=a + "<!-- table matrix -->" + b.replace("| TP | ", "| TP | 1", 1))
    def test_unit(self): self.bad("units differ", lambda x, u: x["units"].pop())
    def test_fact(self): self.bad("no fact F-999", lambda x, u: u["PH-05"]["history"]["facts"].append("F-999"))
    def test_foreign_fact(self): self.bad("not recorded for this unit", lambda x, u: u["PH-05"]["history"]["facts"].append("F-124"))
    def test_theorem(self): self.bad("l_nope has no fixed type", lambda x, u: u["PH-05"]["V"]["theorems"].append("l_nope"))
    def test_counterpart(self): self.bad("l_pause has no counterpart", lambda x, u: None, lock=IN[6].replace("Example l_pause_d ", "Example l_paused_d ", 1))
    def test_unlocked(self): self.bad("not the frozen one", lambda x, u: None, lock=IN[6].replace("~ Core", "Core", 1))
    def test_bare_verdict(self): self.bad("V+ without a theorem", lambda x, u: u["PH-05"]["V"].update(theorems=[]))
    def test_unreached(self): self.bad("E2 without an execution", lambda x, u: u["PH-05"]["V"].update(reach=[]))
    def test_not_apart(self): self.bad("speaks of the candidate", lambda x, u: u["PH-13"]["D"].update(basis="F-215：核心成立"))
    def test_no_basis(self): self.bad("names no fact", lambda x, u: u["PH-13"]["D"].update(basis="没有失步"))
    def test_no_evidence(self): self.bad("on no evidence", lambda x, u: u["PH-28"]["D"].update(verdict="D-"))
    def test_condition(self): self.bad("no condition", lambda x, u: u["PH-42"]["H"].update(level="H1"))
    def test_supplied(self):
        m = copy.deepcopy(IN[7]); m["facts"][0]["locator"] = ""
        self.assertTrue(any("S42-1: a supplied fact" in e for e in C.check(*IN[:7], m, IN[8])))
    def test_lost(self): self.bad("what it kept and lost", lambda x, u: u["PH-01"]["E"].update(lost=""))
    def test_gap(self): self.bad("and no gap", lambda x, u: u["PH-43"]["E"].update(level="E1", gaps=[]))
    def test_inexpressible(self): self.bad("nothing can be judged", lambda x, u: u["PH-42"]["E"].update(level="E0"))
    def test_kettle(self): self.bad("kettle flag", lambda x, u: u["PH-41"].update(kettle=True))
    def kettle_list(self, fn):
        x = copy.deepcopy(IN[3]); fn(x)
        e = C.check(*IN[:3], x, *IN[4:])
        self.assertTrue(any("not the one the claims give" in m for m in e), e)

    def test_kettle_list_more(self): self.kettle_list(lambda k: k["units"].append("PH-41"))
    def test_kettle_list_less(self): self.kettle_list(lambda k: k["units"].pop())
    def test_kettle_list_source(self): self.kettle_list(lambda k: k["sources"].pop())
    def test_stage(self): self.bad("PH-06 (A 单纯等待): l_nope", lambda x, u: u["PH-06"]["stages"][0].update(theorems=["l_nope"]))
    def test_clause(self): self.bad("meets clauses of the definition", lambda x, u: u["PH-05"]["D"].update(clauses=[]))
    def test_class(self): self.bad("meets clauses of the definition", lambda x, u: u["PH-41"]["D"]["classes"].append("D_attribution"))
    def test_origin(self): self.bad("DA_other has a premise (writer) without", lambda x, u: u["PH-42"]["D"]["clauses"][0].update(writer=[]))
    def test_foreign_premise(self): self.bad("DM_inside has a premise (reader) without", lambda x, u: u["PH-05"]["D"]["clauses"][0].update(reader=["F-007"]))
    def test_parts(self): self.bad("nope: no fixed type", lambda x, u: x["parts"][0].update(execution="TRHistEx.nope"))
    def test_recheck(self): self.bad("SD2-F48: no such stage", lambda x, u: x["recheck"][0]["stages"].append("PH-06 Z"))
    def test_table(self): self.bad("has not the table units", lambda x, u: None, doc=IN[4].replace("| PH-05 |", "| PH-5 |"))

    def test_results(self):
        for d, v, r in (("D+", "V+", "TP"), ("D+", "V-", "FN"), ("D-", "V+", "FP"), ("D-", "V-", "TN"), ("D?", "V+", "OPEN"), ("D+", "V?", "OPEN")):
            self.assertEqual(C.result(d, "E1", v), r)
        self.assertEqual(C.result("D+", "E0", "N/A"), "N/A")

    def test_false_positive(self):
        """Nothing refuses it but the tables, which have to be written anew."""
        x, e = self.run_(lambda x, u: u["PH-13"]["V"].update(verdict="V+", theorems=["l_inside"], reach=["l_unread"]))
        self.assertTrue(e and all("has not the table" in m for m in e), e)
        self.assertIn("| FP | 1 | 0 | 1 |", C.tables(x)["matrix"])


if __name__ == "__main__":
    unittest.main()
