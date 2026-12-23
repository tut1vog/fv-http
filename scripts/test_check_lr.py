#!/usr/bin/env python3
"""Tests of scripts/check_lr.py: each defect put into the registries is reported."""
import copy, os, sys, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_lr as lr


class Defects(unittest.TestCase):
    def setUp(self):
        reg, self.doc = lr.load()
        self.reg = copy.deepcopy(reg)

    def errors(self):
        return "\n".join(lr.check(self.reg, self.doc))

    def link(self, level):
        return next(k for k in self.reg["correspondence"] if k["level"] == level)

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_missing_field(self):
        self.reg["claims"][0]["quantifiers"] = ""
        self.assertIn("quantifiers is missing", self.errors())

    def test_unknown_theorem(self):
        self.reg["claims"][0]["theorems"].append("MTSufficiency.no_such_theorem")
        self.assertIn("no such theorem", self.errors())

    def test_duplicate(self):
        self.reg["claims"].append(self.reg["claims"][0])
        self.assertIn("LC-01: used twice", self.errors())

    def test_unregistered_source(self):
        self.link("EXACT")["sources"][0]["ref"] = "LB-99"
        self.assertIn("LB-99 is not registered", self.errors())

    def test_exact_without_theorem(self):
        self.link("EXACT")["mechanised"] = []
        self.assertIn("EXACT names no theorem", self.errors())

    def test_separation_without_theorem(self):
        self.link("SEPARATED")["mechanised"] = []
        self.assertIn("SEPARATED names no theorem", self.errors())

    def test_condition_not_stated(self):
        self.link("CONDITIONAL")["missing"] = "无"
        self.assertIn("does not say what is missing", self.errors())

    def test_exact_on_metadata(self):
        k = self.link("EXACT")
        k["sources"], k["missing"] = [{"ref": "LB-07", "at": "—"}], "无"
        self.assertIn("read only as metadata", self.errors())

    def test_level_differs_from_report(self):
        self.link("ANALOGY")["level"] = "OPEN"
        self.assertIn("does not give its level", self.errors())

    def test_novelty_differs_from_report(self):
        self.reg["novelty"]["assessments"][0]["domain"] = "N2"
        self.assertIn("LC-01: docs/lr-v1.md does not give its novelty", self.errors())

    def test_candidate_not_marked(self):
        x = next(x for x in self.reg["novelty"]["assessments"] if "N3" in x.values())
        x["review_status"] = "CONFIRMED"
        self.assertIn("not marked as a candidate", self.errors())

    def test_mathematics_outside_list(self):
        self.reg["novelty"]["assessments"][0].update(mathematics="N4", condition="候选", review_status="CANDIDATE")
        self.assertIn("not in the list of general mathematics", self.errors())

    def test_claim_without_correspondence(self):
        for k in self.reg["correspondence"]:
            k["claims"] = [c for c in k["claims"] if c != "LC-32"] or ["LC-01"]
        self.assertIn("LC-32: no correspondence", self.errors())

    def test_too_few_originals(self):
        for b in self.reg["bibliography"][5:]:
            b["kind"] = "FOLLOW_UP"
        self.assertIn("original papers", self.errors())

    def test_report_names_unregistered(self):
        self.doc += "\nLK-99\n"
        self.assertIn("LK-99 is not registered", self.errors())

    def test_candidate_not_shown(self):
        self.doc = self.doc.replace("N3（候选）", "N3")
        self.assertIn("LC-31: docs/lr-v1.md does not give its novelty", self.errors())

    def test_no_source(self):
        self.link("EXACT")["sources"] = []
        self.assertIn("not marked as elementary", self.errors())

    def test_analogy_with_a_basis(self):
        self.link("ANALOGY")["basis"] = "SOURCE_THEOREM"
        self.assertIn("ANALOGY does not go with the basis", self.errors())


class Defects2(unittest.TestCase):
    def setUp(self):
        reg, self.doc = lr.load2()
        self.reg, self.first = copy.deepcopy(reg), lr.load()[0]

    def errors(self):
        return "\n".join(lr.check2(self.reg, self.doc, self.first))

    def implication(self, status):
        return next(x for x in self.reg["implications"]["implications"] if x["status"] == status)

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_proved_without_theorem(self):
        self.implication("PROVED")["theorems"] = []
        self.assertIn("PROVED names no theorem", self.errors())

    def test_unmerged_names_a_theorem(self):
        self.implication("UNMERGED")["theorems"] = ["LRServe.full_iff"]
        self.assertIn("UNMERGED names a theorem of main", self.errors())

    def test_unknown_theorem(self):
        self.implication("REFUTED")["theorems"] = ["LRServe.no_such_theorem"]
        self.assertIn("no such theorem", self.errors())

    def test_identifier_of_round_1(self):
        self.reg["correspondence"][0]["id"] = "LK-01"
        self.assertIn("LK-01: used twice", self.errors())

    def test_status_differs_from_report(self):
        self.implication("LITERATURE")["status"] = "OPEN"
        self.assertIn("does not give OPEN", self.errors())

    def test_task_without_answer(self):
        self.reg["decisions"]["answers"] = [x for x in self.reg["decisions"]["answers"] if x["task"] != "LR14"]
        self.assertIn("no answer for LR14", self.errors())

    def test_unmerged_among_proved(self):
        c = self.reg["decisions"]["classes"]
        c["adaptation"]["items"] += c["external"]["items"]
        c["external"]["items"] = []
        self.assertIn("UNMERGED does not belong in the class adaptation", self.errors())

    def test_refuted_shown_as_holding(self):
        self.implication("REFUTED")["holds"] = "YES"
        self.assertIn("YES and MAIN do not fit REFUTED", self.errors())

    def test_class_row_differs_from_status(self):
        self.doc = self.doc.replace("| 外部分支依赖 | — |", "| 外部分支依赖 | LI-27 |")
        self.assertIn("external: docs/lr-v2.md does not list its relations by status", self.errors())

    def test_unmerged_assessed_with_proved(self):
        a = self.reg["novelty"]["assessments"]
        next(x for x in a if x["items"] == ["LI-27"])["items"].append("LI-26")
        self.assertIn("LI-27: not in main or open, assessed with", self.errors())

    def test_unclassified(self):
        self.reg["decisions"]["classes"]["open"]["items"] = []
        self.assertIn("in 0 classes", self.errors())

    def test_candidate_confirmed_without_review(self):
        self.reg["novelty"]["assessments"][-1]["review_status"] = "CONFIRMED"
        self.assertIn("not marked as a candidate", self.errors())

    def test_report_names_missing_theorem(self):
        self.doc += "\n`LRServe.no_such_theorem`\n"
        self.assertIn("no such theorem LRServe.no_such_theorem", self.errors())


class Defects3(unittest.TestCase):
    def setUp(self):
        reg, self.doc = lr.load3()
        self.reg, self.first, self.second = copy.deepcopy(reg), lr.load()[0], lr.load2()[0]

    def errors(self):
        return "\n".join(lr.check3(self.reg, self.doc, self.first, self.second))

    def implication(self, status):
        return next(x for x in self.reg["implications"]["implications"] if x["status"] == status)

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_statement_missing(self):
        self.reg["external-theorems"]["theorems"][0]["quantifiers"] = ""
        self.assertIn("quantifiers is missing or empty", self.errors())

    def test_inclusion_without_theorem(self):
        self.implication("REFUTED")["theorems"] = []
        self.assertIn("REFUTED names no theorem", self.errors())

    def test_open_with_theorem(self):
        self.implication("OPEN")["theorems"] = ["LRBaseline.two_top"]
        self.assertIn("OPEN names a theorem", self.errors())

    def test_translation_claimed(self):
        next(x for x in self.reg["implications"]["implications"] if x["id"] == "LI-62")["translation"] = "NOT_APPLICABLE"
        self.assertIn("correspondence MANUAL with translation NOT_APPLICABLE", self.errors())

    def test_other_project_without_correspondence(self):
        next(x for x in self.reg["implications"]["implications"] if x["id"] == "LI-64").update(correspondence="NONE", translation="NOT_APPLICABLE")
        self.assertIn("speaks of another project", self.errors())

    def test_too_few_works(self):
        t = self.reg["external-theorems"]
        t["theorems"] = [x for x in t["theorems"] if x["ref"] in lr.VERILITH | {"LB-31"}]
        self.assertIn("fewer than two works besides verilith", self.errors())

    def test_no_trusted_base(self):
        b = self.reg["trusted-base"]
        b["entries"] = [x for x in b["entries"] if x["ref"] != "LB-30"]
        self.assertIn("LB-30: a theorem is quoted and no trusted base is given", self.errors())

    def test_allowed_wording_differs(self):
        self.reg["novelty"]["LC-31"]["allowed"] += "首次。"
        self.assertIn("does not give the allowed wording", self.errors())

    def test_candidate_confirmed_without_review(self):
        next(x for x in self.reg["novelty"]["assessments"] if x["items"] == ["LC-31"])["review_status"] = "CONFIRMED"
        self.assertIn("not marked as a candidate", self.errors())

    def test_task_without_answer(self):
        self.reg["decisions"]["answers"] = [x for x in self.reg["decisions"]["answers"] if x["task"] != "LR25"]
        self.assertIn("no answer for LR25", self.errors())

    def test_status_differs_from_report(self):
        x = self.implication("PROVED")
        x["status"] = "REFUTED"
        self.assertIn("does not give REFUTED", self.errors())


class Defects4(unittest.TestCase):
    def setUp(self):
        reg, self.doc = lr.load4()
        self.reg = copy.deepcopy(reg)

    def errors(self):
        return "\n".join(lr.check4(self.reg, self.doc, lr.before4()))

    def implication(self, status):
        return next(x for x in self.reg["correspondence"]["implications"] if x["status"] == status)

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_question_not_answered(self):
        self.reg["bibliography"]["references"][0]["obstacle"] = ""
        self.assertIn("LB-47: obstacle is missing or empty", self.errors())

    def test_question_not_answered_for_a_reused_work(self):
        self.reg["bibliography"]["reused"][0]["transfer"] = ""
        self.assertIn("LB-03: one of the three questions is not answered", self.errors())

    def test_refuted_without_theorem(self):
        self.implication("REFUTED")["theorems"] = []
        self.assertIn("REFUTED names no theorem", self.errors())

    def test_open_without_what_is_missing(self):
        self.implication("OPEN")["premises"] = "—"
        self.assertIn("OPEN does not say what is missing", self.errors())

    def test_ruling_differs_from_report(self):
        self.reg["decisions"]["advice"][7]["ruling"] = "ACCEPTED"
        self.assertIn("LE-08: docs/lr-v4.md does not give", self.errors())

    def test_unknown_ruling(self):
        self.reg["decisions"]["advice"][0]["ruling"] = "DONE"
        self.assertIn("LE-01: unknown ruling DONE", self.errors())

    def test_open_with_theorem(self):
        self.implication("OPEN")["theorems"] = ["LRAbs.obs_exact"]
        self.assertIn("OPEN names a theorem", self.errors())

    def test_verdict_missing(self):
        self.reg["applicability"]["matrix"][3]["verdicts"].pop()
        self.assertIn("not one known verdict for each tool", self.errors())

    def test_object_not_judged(self):
        self.reg["applicability"]["matrix"].pop()
        self.assertIn("TD-α is not judged once", self.errors())

    def test_column_missing(self):
        self.reg["applicability"]["existence"]["rows"][0]["cells"].pop()
        self.assertIn("does not answer every column", self.errors())

    def test_task_without_answer(self):
        d = self.reg["decisions"]
        d["answers"] = [x for x in d["answers"] if x["task"] != "Q3"]
        self.assertIn("no answer for Q3", self.errors())

    def test_advice_on_unregistered(self):
        self.reg["decisions"]["advice"][0]["evidence"] = ["LI-999"]
        self.assertIn("LE-01: LI-999 is not registered", self.errors())

    def test_identifier_of_an_earlier_round(self):
        self.implication("PROVED")["id"] = "LI-44"
        self.assertIn("LI-44: used twice", self.errors())

    def test_status_differs_from_report(self):
        x = self.implication("PROVED")
        x["status"] = "REFUTED"
        self.assertIn("does not give REFUTED", self.errors())

    def test_report_names_missing_theorem(self):
        self.doc += "\n`LRAbs.no_such_theorem`\n"
        self.assertIn("no such theorem LRAbs.no_such_theorem", self.errors())


class Defects5(unittest.TestCase):
    def setUp(self):
        reg, self.doc = lr.load5()
        self.reg = copy.deepcopy(reg)

    def errors(self):
        return "\n".join(lr.check5(self.reg, self.doc, lr.before5()))

    def implication(self, status):
        return next(x for x in self.reg["combination"]["implications"] if x["status"] == status)

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_theory_without_conditions(self):
        self.reg["bibliography"]["references"][1]["conditions"] = ""
        self.assertIn("LB-59: conditions is missing or empty", self.errors())

    def test_refuted_without_witness(self):
        self.implication("REFUTED")["witness"] = "—"
        self.assertIn("REFUTED without its witness", self.errors())

    def test_proved_without_theorem(self):
        self.implication("PROVED")["theorems"] = []
        self.assertIn("PROVED names no theorem", self.errors())

    def test_unknown_theorem(self):
        self.reg["common-abstraction"]["conditions"][0]["theorems"] = ["LRHet.nothing"]
        self.assertIn("no such theorem or file: LRHet.nothing", self.errors())

    def test_open_without_what_is_missing(self):
        self.implication("OPEN")["premises"] = "—"
        self.assertIn("OPEN does not say what is missing", self.errors())

    def test_structure_not_judged(self):
        self.reg["preservation"]["properties"][0]["cells"].pop()
        self.assertIn("not one answer for each structure", self.errors())

    def test_tool_not_judged(self):
        self.reg["applicability"]["matrix"][0]["verdicts"].pop()
        self.assertIn("not one known verdict for each tool", self.errors())

    def test_question_not_answered(self):
        self.reg["decisions"]["answers"].pop()
        self.assertIn("no answer for FINAL", self.errors())

    def test_reduction_without_its_premise(self):
        self.implication("REDUCTION_PROVED")["premises"] = "—"
        self.assertIn("REDUCTION_PROVED does not say what is missing", self.errors())

    def test_ruling_differs_from_report(self):
        self.reg["decisions"]["advice"][1]["ruling"] = "ACCEPTED"
        self.assertIn("LE-10: docs/lr-v5.md does not give", self.errors())

    def test_label_rule_differs_from_report(self):
        self.reg["theory-objects"]["labels"][4]["use"] = "可以"
        self.assertIn("LX-05: docs/lr-v5.md does not give", self.errors())

    def test_identifier_used_before(self):
        self.reg["combination"]["implications"][0]["id"] = "LI-75"
        self.assertIn("LI-75: used twice", self.errors())

    def test_not_assessed(self):
        self.reg["decisions"]["assessments"][0]["items"].pop()
        self.assertIn("LI-138: PROVED, assessed 0 times", self.errors())


class Defects6(unittest.TestCase):
    def setUp(self):
        reg, self.doc = lr.load6()
        self.reg = copy.deepcopy(reg)

    def errors(self):
        return "\n".join(lr.check6(self.reg, self.doc, lr.before6()))

    def implication(self, status):
        return next(x for n in lr.PARTS6 for x in self.reg[n]["implications"] if x["status"] == status)

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_refuted_without_witness(self):
        self.implication("REFUTED")["witness"] = "—"
        self.assertIn("REFUTED without its witness", self.errors())

    def test_proved_without_theorem(self):
        self.implication("PROVED")["theorems"] = []
        self.assertIn("PROVED names no theorem", self.errors())

    def test_open_without_what_is_missing(self):
        self.implication("PROVED").update(status="OPEN", premises="—", theorems=[])
        self.assertIn("OPEN does not say what is missing", self.errors())

    def test_unknown_theorem(self):
        self.reg["redundancy"]["kinds"][0]["theorems"] = ["LRComp.nothing"]
        self.assertIn("LQ-01: no such theorem or file: LRComp.nothing", self.errors())

    def test_level_without_what_it_takes(self):
        self.reg["joint-explanation"]["levels"][0]["upgrade"] = ""
        self.assertIn("LV-14: upgrade is missing or empty", self.errors())

    def test_step_without_its_loss(self):
        del self.reg["preservation"]["steps"][4]["lost"]
        self.assertIn("LJ-10: lost is missing or empty", self.errors())

    def test_gain_differs_from_report(self):
        self.reg["applicability"]["assets"][0]["gain"] = "有"
        self.assertIn("LW-01: docs/lr-v6.md does not give", self.errors())

    def test_question_not_answered(self):
        self.reg["decisions"]["answers"].pop()
        self.assertIn("no answer for FINAL", self.errors())

    def test_unknown_evidence(self):
        self.reg["decisions"]["advice"][0]["evidence"] = ["LI-999"]
        self.assertIn("LE-15: LI-999 is not registered", self.errors())

    def test_unknown_ruling(self):
        self.reg["decisions"]["advice"][0]["ruling"] = "FINE"
        self.assertIn("LE-15: unknown ruling FINE", self.errors())

    def test_not_assessed(self):
        self.reg["decisions"]["assessments"][0]["items"].pop()
        self.assertIn("LI-178: PROVED, assessed 0 times", self.errors())

    def test_identifier_used_before(self):
        self.reg["complementarity"]["implications"][0]["id"] = "LI-106"
        self.assertIn("LI-106: used twice", self.errors())


class Defects7(unittest.TestCase):
    def setUp(self):
        reg, self.doc = lr.load7()
        self.reg = copy.deepcopy(reg)

    def errors(self):
        return "\n".join(lr.check7(self.reg, self.doc, lr.before7()))

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_check_without_what_goes_wrong(self):
        self.reg["preservation"]["checks"][2]["failure"] = ""
        self.assertIn("LQ-08: failure is missing or empty", self.errors())

    def test_unknown_theorem_in_a_level(self):
        self.reg["preservation"]["levels"][0]["theorems"] = ["LRExpl.nothing"]
        self.assertIn("LV-18: no such theorem or file: LRExpl.nothing", self.errors())

    def test_observation_differs_from_report(self):
        self.reg["applicability"]["observations"][2]["source"] = "保持"
        self.reg["applicability"]["observations"][2]["late"] = "都可以"
        self.assertIn("LW-09: docs/lr-v7.md does not give 都可以", self.errors())

    def test_refuted_without_witness(self):
        x = next(x for x in self.reg["preservation"]["implications"] if x["status"] == "REFUTED")
        x["witness"] = "—"
        self.assertIn(f"{x['id']}: REFUTED without its witness", self.errors())

    def test_advice_to_nobody(self):
        self.reg["decisions"]["advice"][0]["to"] = "XX"
        self.assertIn("LE-21: advice to XX", self.errors())

    def test_question_not_answered(self):
        self.reg["decisions"]["answers"].pop()
        self.assertIn("no answer for FINAL", self.errors())

    def test_identifier_used_before(self):
        self.reg["explanation"]["implications"][0]["id"] = "LI-139"
        self.assertIn("LI-139: used twice", self.errors())


class Defects8(unittest.TestCase):
    def setUp(self):
        reg, self.doc = lr.load8()
        self.reg = copy.deepcopy(reg)

    def errors(self):
        return "\n".join(lr.check8(self.reg, self.doc, lr.before8()))

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_member_without_distinction(self):
        self.reg["sigma"]["members"][4]["distinction"] = ""
        self.assertIn("LZ-05: distinction is missing or empty", self.errors())

    def test_member_differs_from_report(self):
        self.reg["sigma"]["members"][6]["abstraction"] = "可以进入公共核心"
        self.assertIn("LZ-07: docs/lr-v8.md does not give 可以进入公共核心", self.errors())

    def test_unknown_theorem(self):
        self.reg["sigma"]["members"][0]["theorems"] = ["LRSigma.nothing"]
        self.assertIn("LZ-01: no such theorem or file: LRSigma.nothing", self.errors())

    def test_advice_to_eb(self):
        self.reg["decisions"]["advice"][0]["to"] = "EB"
        self.assertIn("LE-27: advice to EB", self.errors())

    def test_question_not_answered(self):
        self.reg["decisions"]["answers"] = self.reg["decisions"]["answers"][1:]
        self.assertIn("no answer for RQ1", self.errors())


if __name__ == "__main__":
    unittest.main()
