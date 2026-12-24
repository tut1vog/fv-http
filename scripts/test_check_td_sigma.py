#!/usr/bin/env python3
"""Tests of scripts/check-td-sigma.py: each defect put into the registries is reported."""
import copy, importlib.util, json, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_td_sigma", os.path.join(HERE, "check-td-sigma.py"))
ts = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ts)
REG, TEMPLATE, REPORT, REPORT2, REPORT3, REPORT4, REPORT5, REPORT6, REPORT7, REPORT8, REPORT9, REPORT10, REPORT11, REPORT12, REPORT13 = ts.load()


class Defects(unittest.TestCase):
    def setUp(self):
        self.reg = copy.deepcopy(REG)
        self.template, self.report, self.report2, self.report3, self.report4, self.report5, self.report6, self.report7, self.report8, self.report9, self.report10, self.report11, self.report12, self.report13 = TEMPLATE, REPORT, REPORT2, REPORT3, REPORT4, REPORT5, REPORT6, REPORT7, REPORT8, REPORT9, REPORT10, REPORT11, REPORT12, REPORT13

    def errors(self):
        return "\n".join(ts.check(self.reg, self.template, self.report, self.report2, self.report3, self.report4, self.report5, self.report6, self.report7, self.report8, self.report9, self.report10, self.report11, self.report12, self.report13))

    def theory(self, i):
        return next(x for x in self.reg["theories"]["theories"] if x["theory_id"] == i)

    def cls(self, i):
        return next(x for x in self.reg["historical-correspondence"]["classes"] if x["id"] == i)

    def rel(self, i):
        return next(x for x in self.reg["relations"]["relations"] if x["id"] == i)

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_missing_field(self):
        del self.theory("TS-RFC")["carrier"]
        self.assertIn("TS-RFC: carrier is missing", self.errors())

    def test_unknown_class(self):
        self.theory("TS-RFC")["asset_class"] = "THEORY"
        self.assertIn("not a registered asset class", self.errors())

    def test_unknown_domain(self):
        self.theory("TS-RFC")["domain"] = ["DM-NONE"]
        self.assertIn("DM-NONE is not a registered domain", self.errors())

    def test_unknown_quantifier(self):
        self.theory("TS-RFC")["quantifiers"].append("ALL")
        self.assertIn("ALL is not a registered quantifier", self.errors())

    def test_duplicate_id(self):
        self.reg["theories"]["theories"].append(copy.deepcopy(self.theory("TS-RFC")))
        self.assertIn("TS-RFC: the id is used twice", self.errors())

    def test_unknown_theorem(self):
        self.theory("TS-RFC")["theorems"][0]["ref"] = "Ambiguity.no_such_theorem"
        self.assertIn("no such theorem", self.errors())

    def test_sealed_reference(self):
        self.theory("TS-RFC")["evidence_status"]["H3"]["refs"].append("evidence/eb/sealed.json")
        self.assertIn("must not read", self.errors())

    def test_missing_level(self):
        del self.theory("TS-RFC")["evidence_status"]["H4"]
        self.assertIn("exactly H1 .. H5", self.errors())

    def test_established_without_refs(self):
        self.theory("TS-RFC")["evidence_status"]["H2"]["refs"] = []
        self.assertIn("TS-RFC H2: no references", self.errors())

    def test_h3_only_rocq(self):
        self.theory("TS-RFC")["evidence_status"]["H3"]["refs"] = ["Ambiguity.req_unique"]
        self.assertIn("(LV-3)", self.errors())

    def test_h5_without_evaluation(self):
        self.theory("TS-RFC")["evidence_status"]["H5"]["status"] = "ESTABLISHED"
        self.assertIn("(LV-4)", self.errors())

    EV = {"id": "IE-01", "objects": [{"id": "HC-02", "version": "v1"}], "tasks": ["ET-EXPLAIN"],
          "evaluator": "独立评价者", "records": ["docs/eval-final.md"]}

    def h5(self, who, **evaluation):
        lv = {"status": "ESTABLISHED", "basis": "x", "refs": ["docs/eval-final.md"]}
        if evaluation:
            lv["evaluation"] = evaluation
        self.cls(who)["levels"]["H5"] = lv

    def test_reviewer_injection(self):
        # an unrelated, empty evaluation; a class H5 ESTABLISHED on a Rocq theorem only
        self.reg["evidence-levels"]["independent_evaluations"].append({"id": "IE-09"})
        self.cls("HC-01")["levels"]["H5"] = {"status": "ESTABLISHED", "basis": "x", "refs": ["Ambiguity.req_unique"]}
        e = self.errors()
        self.assertIn("independent evaluation IE-09: objects is missing", e)
        self.assertIn("HC-01 H5: ESTABLISHED needs a record under docs/ or evidence/ (LV-3)", e)
        self.assertIn("HC-01 H5: ESTABLISHED needs evaluation {id, version, task} (LV-4)", e)

    def test_class_h3_rocq_only(self):
        self.cls("HC-02")["levels"]["H3"]["refs"] = ["Ambiguity.req_unique"]
        self.assertIn("HC-02 H3: PARTIAL needs a record under docs/ or evidence/ (LV-3)", self.errors())

    def test_evaluation_matches(self):
        self.reg["evidence-levels"]["independent_evaluations"].append(copy.deepcopy(self.EV))
        self.h5("HC-02", id="IE-01", version="v1", task="ET-EXPLAIN")
        self.assertEqual(self.errors(), "")

    def test_evaluation_unregistered(self):
        self.h5("HC-02", id="IE-01", version="v1", task="ET-EXPLAIN")
        self.assertIn("IE-01 is not a registered independent evaluation", self.errors())

    def test_evaluation_unrelated(self):
        self.reg["evidence-levels"]["independent_evaluations"].append(copy.deepcopy(self.EV))
        self.h5("HC-03", id="IE-01", version="v1", task="ET-EXPLAIN")
        self.assertIn("IE-01 does not evaluate HC-03 at version v1", self.errors())

    def test_evaluation_version(self):
        self.reg["evidence-levels"]["independent_evaluations"].append(copy.deepcopy(self.EV))
        self.h5("HC-02", id="IE-01", version="v2", task="ET-EXPLAIN")
        self.assertIn("IE-01 does not evaluate HC-02 at version v2", self.errors())

    def test_evaluation_task(self):
        self.reg["evidence-levels"]["independent_evaluations"].append(copy.deepcopy(self.EV))
        self.h5("HC-02", id="IE-01", version="v1", task="ET-VERDICT")
        self.assertIn("IE-01 does not cover the task ET-VERDICT", self.errors())

    def test_evaluation_empty_record(self):
        ev = copy.deepcopy(self.EV)
        ev["records"] = []
        self.reg["evidence-levels"]["independent_evaluations"].append(ev)
        self.h5("HC-02", id="IE-01", version="v1", task="ET-EXPLAIN")
        e = self.errors()
        self.assertIn("independent evaluation IE-01: records is missing", e)
        self.assertIn("IE-01 has no evaluation record", e)

    def test_evaluation_rocq_record(self):
        ev = copy.deepcopy(self.EV)
        ev["records"] = ["Ambiguity.req_unique"]
        self.reg["evidence-levels"]["independent_evaluations"].append(ev)
        self.assertIn("a record is not a Rocq definition", self.errors())

    def test_theory_h5_partial(self):
        self.theory("TS-RFC")["evidence_status"]["H5"]["status"] = "PARTIAL"
        self.assertIn("TS-RFC H5: PARTIAL needs evaluation", self.errors())

    def test_not_comparable_kind(self):
        self.rel("TR-22")["kind"] = "INCOMPARABLES"
        self.assertIn("not a registered relation kind", self.errors())

    def test_iia_task_missing(self):
        self.reg["ii-a"]["tasks"].pop()
        self.assertIn("the tasks are not TDS11 .. TDS20", self.errors())

    def test_iia_proved_without_theorem(self):
        self.reg["ii-a"]["propositions"][0]["refs"] = ["docs/td-sigma-v1.md"]
        self.assertIn("PROVED needs a Rocq theorem", self.errors())

    def test_iia_matrix_cell_missing(self):
        m = self.reg["ii-a"]["recoverability"]
        m[:] = [c for c in m if not (c["asset"] == "TS-T1" and c["question"] == "QO")]
        self.assertIn("TS-T1 QO is missing", self.errors())

    def test_iia_answers_without_theorem(self):
        self.reg["ii-a"]["recoverability"][0]["by_says"]["refs"] = []
        self.assertIn("ANSWERS needs a Rocq theorem", self.errors())

    def test_iia_unmerged_dependency(self):
        self.reg["ii-a"]["external_tools"][0]["status"] = "REVIEWED"
        self.reg["ii-a"]["tasks"][0]["refs"].append("LRHet.covered_decides")
        self.assertIn("is an unmerged external tool", self.errors())

    def test_obligation_proved_without_theorem(self):
        o = next(x for x in self.reg["obligations"]["obligations"] if x["id"] == "SO-03")
        o["resolution"]["refs"] = ["docs/td-sigma-v1.md"]
        self.assertIn("SO-03: PROVED needs a Rocq theorem in its resolution", self.errors())

    def test_iia_no_comparison(self):
        self.reg["ii-a"]["comparison"] = []
        self.assertIn("the comparisons are not CMP-01", self.errors())

    def test_iia_comparison_report_only(self):
        self.reg["ii-a"]["comparison"][0]["refs"] = ["docs/td-sigma-v1.md"]
        self.assertIn("CMP-01: a comparison needs a Rocq theorem", self.errors())

    def test_iia_duplicate_cell(self):
        m = self.reg["ii-a"]["recoverability"]
        c = copy.deepcopy(m[0])
        c["by_says"]["status"] = "OPEN"
        m.append(c)
        self.assertIn("the cell is registered twice", self.errors())

    def test_iia_bridge_open_needs_obligation(self):
        b = next(x for x in self.reg["ii-a"]["bridge"] if x["status"] == "OPEN")
        del b["obligation"]
        self.assertIn("OPEN needs a registered obligation", self.errors())

    def test_nested_name_needs_module(self):
        self.reg["ii-a"]["tasks"][2]["refs"].append("TSFamily.cons_changes")
        self.assertIn("TSFamily.cons_changes: no such theorem", self.errors())

    def test_nested_name_wrong_module(self):
        self.reg["ii-a"]["tasks"][2]["refs"].append("TSFamily.Other.cons_changes")
        self.assertIn("TSFamily.Other.cons_changes: no such theorem", self.errors())

    def test_nested_name_known(self):
        self.assertTrue(ts.is_theorem("TSFamily.Synthetic.first_breaks"))
        self.assertFalse(ts.is_theorem("TSFamily.first_breaks"))
        self.assertTrue(ts.is_theorem("TSFamily.sound_conservative"))

    def test_obligation_status(self):
        self.reg["obligations"]["obligations"][0]["status"] = "DONE"
        self.assertIn("not a registered obligation status", self.errors())

    def test_report2_misses_id(self):
        self.report2 = self.report2.replace("CT-6", "CT-X")
        self.assertIn("does not name CT-6", self.errors())

    def test_tool_classifies(self):
        self.theory("PT-MT")["evidence_status"]["H1"]["status"] = "OPEN"
        self.assertIn("(LV-5)", self.errors())

    def test_h3_without_h2(self):
        t = self.theory("TS-P3")
        t["evidence_status"]["H3"]["status"] = "ESTABLISHED"
        self.assertIn("TS-P3 H3: ESTABLISHED while H2 is not (LV-7)", self.errors())

    def test_h3_without_h2_material(self):
        t = self.theory("EM-HIST")
        t["evidence_status"]["H3"]["status"] = "ESTABLISHED"
        self.assertNotIn("(LV-7)", self.errors())

    def test_history_as_theorem(self):
        self.theory("TS-RFC")["theorems"][0]["kind"] = "HISTORICAL_EVALUATION"
        self.assertIn("(LV-6)", self.errors())

    def test_score(self):
        self.theory("TS-RFC")["score"] = 3
        self.assertIn("is a score (LV-2)", self.errors())

    def test_case_id_in_theory(self):
        self.theory("TS-RFC")["limitations"].append("见 PH-01")
        self.assertIn("names the case PH-01", self.errors())

    def test_case_id_in_report(self):
        self.report += "\nCVE-2020-0001\n"
        self.assertIn("names the case CVE-2020-0001", self.errors())

    def test_relation_endpoint(self):
        self.rel("TR-01")["a"] = "TS-NONE"
        self.assertIn("TS-NONE is not a registered theory", self.errors())

    def test_proved_without_theorem(self):
        self.rel("TR-01")["refs"] = ["docs/kettle-mapping.md"]
        self.assertIn("TR-01: PROVED needs a Rocq theorem", self.errors())

    def test_open_without_obligation(self):
        del self.rel("TR-24")["obligation"]
        self.assertIn("TR-24: an open or undetermined relation needs a registered obligation", self.errors())

    def test_theory_relations_out_of_sync(self):
        self.theory("TS-RFC")["relations"].remove("TR-01")
        self.assertIn("differ from relations.json", self.errors())

    def test_obligation_dependency(self):
        self.reg["obligations"]["obligations"][1]["depends_on"].append("SO-99")
        self.assertIn("SO-99 is not a registered obligation", self.errors())

    def test_phenomenon_twice(self):
        self.cls("HC-02")["phenomena"].append(self.cls("HC-01")["phenomena"][0])
        self.assertIn("in both HC-01 and HC-02", self.errors())

    def test_phenomenon_missing(self):
        self.cls("HC-01")["phenomena"].pop()
        self.assertIn("not in any class", self.errors())

    def test_count_differs(self):
        self.cls("HC-01")["eval_counts"]["L1"] += 1
        self.assertIn("HC-01: eval_counts.L1", self.errors())

    def test_h3_without_derivation(self):
        self.cls("HC-01")["levels"]["H3"] = {"status": "PARTIAL", "basis": "x", "refs": ["docs/eval-final.md"]}
        self.assertIn("HC-01 H3: PARTIAL without a joint or conditional derivation", self.errors())

    def test_task_not_done(self):
        self.reg["charter"]["tasks"][3]["status"] = "OPEN"
        self.assertIn("TDS04 is not DONE", self.errors())

    def test_report_misses_id(self):
        self.report = self.report.replace("SO-16", "SO-XX")
        self.assertIn("does not name SO-16", self.errors())

    def test_template_section(self):
        self.template = self.template.replace("## 8. 证据状态", "## 8. 证据")
        self.assertIn("section 证据状态 is missing", self.errors())

    # TD-Σ v0.1
    def mem(self, i):
        return next(x for x in self.reg["v01"]["members"] if x["id"] == i)

    def capc(self, i):
        return next(x for x in self.reg["v01"]["capability"] if x["id"] == i)

    def test_v01_withdrawn_task_reused(self):
        self.reg["v01"]["tasks"][0]["id"] = "TDS21"
        self.assertIn("TDS21 is withdrawn", self.errors())

    def test_v01_member_not_a_constructor(self):
        self.mem("MRFC")["id"] = "MNONE"
        self.assertIn("are not the constructors of TSCand.mem", self.errors())

    def test_v01_member_dropped(self):
        self.reg["v01"]["members"] = [m for m in self.reg["v01"]["members"] if m["id"] != "MH2"]
        self.assertIn("are not the constructors of TSCand.mem", self.errors())

    def test_v01_review_missing_theory(self):
        self.reg["v01"]["review"] = [r for r in self.reg["v01"]["review"] if r["theory"] != "TS-ES"]
        self.assertIn("does not cover each full local theory exactly once", self.errors())

    def test_v01_review_wrong_member(self):
        next(r for r in self.reg["v01"]["review"] if r["theory"] == "TS-RFC")["member"] = "MPS"
        self.assertIn("the member MPS belongs to TS-PS", self.errors())

    def test_v01_member_without_profile_role(self):
        next(r for r in self.reg["v01"]["review"] if r["theory"] == "TS-PS")["roles"] = ["SEMANTIC_MODULE"]
        self.assertIn("a member needs the role PROFILE_SUBSPACE", self.errors())

    def test_v01_embedded_not_in_tscand(self):
        self.mem("MRFC")["embedded"][0]["ref"] = "Ambiguity.req_unique"
        self.assertIn("is not a theorem of TSCand", self.errors())

    def test_v01_embedded_unused_source(self):
        self.mem("MRFC")["embedded"][0]["from"] = ["Stream.stream_comparable"]
        self.assertIn("the proof does not use Stream.stream_comparable", self.errors())

    def test_v01_direct_without_source(self):
        self.mem("MRFC")["embedded"][0]["from"] = []
        self.assertIn("TSCand.rfc_safe: no references", self.errors())

    def test_v01_sd_scope_missing(self):
        self.mem("MTDA")["sd"]["scope"] = ""
        self.assertIn("v01 member MTDA sd: scope is missing", self.errors())

    def test_v01_no_missing_correspondence(self):
        self.mem("MPS")["missing"] = []
        self.assertIn("v01 member MPS: missing is empty", self.errors())

    def test_v01_composition_defined(self):
        self.reg["v01"]["candidate"]["composition"] = "DEFINED"
        self.assertIn("must stay UNDEFINED", self.errors())

    def test_v01_capability_missing_class(self):
        self.reg["v01"]["capability"] = self.reg["v01"]["capability"][1:]
        self.assertIn("does not cover each historical class exactly once", self.errors())

    def test_v01_capability_rescored(self):
        self.capc("HC-07")["evidence"]["historical"]["inherited_h3"] = "ESTABLISHED"
        self.assertIn("is not the registered H3", self.errors())

    def test_v01_capability_independent(self):
        self.capc("HC-01")["independent"]["status"] = "PENDING_DONE"
        self.assertIn("not a registered independent status", self.errors())

    def test_v01_explained_without_theorem(self):
        self.capc("HC-03")["explained"]["refs"] = ["TSCand.SD_resp"]
        self.assertIn("PARTIAL needs a theorem of TSCand", self.errors())

    def test_v01_explained_not_connected(self):
        self.capc("HC-08")["explained"] = {"status": "PARTIAL", "refs": ["TSCand.time_safe"], "text": "x"}
        self.assertIn("explained without being connected", self.errors())

    def test_v01_adoption_new_proof(self):
        self.reg["v01"]["adoptions"][0]["refs"].append("TSCand.rfc_safe")
        self.assertIn("is not an existing LR theorem", self.errors())

    def test_v01_adoption_le18(self):
        self.reg["v01"]["adoptions"][-1]["id"] = "LE-18"
        self.assertIn("the adoptions are not", self.errors())

    def test_v01_report_missing_member(self):
        self.report3 = self.report3.replace("MTIME", "M-TIME")
        self.assertIn("does not name MTIME", self.errors())

    def test_v01_sealed(self):
        self.capc("HC-01")["evidence"]["historical"]["ref"] = "evidence/eb/x.json"
        self.assertIn("must not read", self.errors())

    # TDS-F14: the four mutations of the review, and their kin
    def test_v01_capability_no_member(self):
        self.capc("HC-01")["members"] = []
        self.assertIn("HC-01: no member", self.errors())

    def test_v01_capability_wrong_member(self):
        self.capc("HC-01")["members"] = ["MRESP"]
        self.assertIn("HC-01 connected: TSCand.rfc_safe is not a theorem", self.errors())

    def test_v01_capability_wrong_theorem(self):
        self.capc("HC-01")["connected"]["refs"] = ["TSCand.resp_safe"]
        self.assertIn("HC-01 connected: TSCand.resp_safe is not a theorem", self.errors())

    def test_v01_capability_wrong_explained(self):
        self.capc("HC-01")["explained"].update(status="EXPLAINED", refs=["TSCand.resp_safe"])
        e = self.errors()
        self.assertIn("HC-01 explained: TSCand.resp_safe is not a theorem", e)
        self.assertIn("EXPLAINED needs an explanation and linked evidence", e)

    def test_v01_capability_wrong_predicate(self):
        self.capc("HC-01")["formal"]["refs"] = ["TSCand.SD_resp"]
        self.assertIn("is not the safety predicate of a member", self.errors())

    def test_v01_explanation_without_target(self):
        self.capc("HC-05")["explained"]["target"] = ""
        self.assertIn("an explanation names what it explains", self.errors())

    def test_v01_linked_without_record(self):
        self.capc("HC-05")["explained"]["basis"].append("EVIDENCE_LINKED")
        self.assertIn("needs a record of the candidate's own", self.errors())

    def test_v01_basis_missing(self):
        self.capc("HC-03")["explained"]["basis"] = []
        self.assertIn("does not fit PARTIAL", self.errors())

    def test_v01_layer_unknown(self):
        self.mem("MT1")["layer"]["profile"] = "PROFILE"
        self.assertIn("not a registered semantic layer", self.errors())

    def test_v01_alignment_missing(self):
        del self.mem("MT1")["alignment"]
        self.assertIn("MT1 alignment: no target", self.errors())

    def test_v01_alignment_open_direction(self):
        self.mem("MRFC")["alignment"]["targets"][0]["direction"] = "SUFFICIENT"
        self.assertIn("SUFFICIENT needs a theorem or definition, not OPEN", self.errors())

    def test_v01_core_question_unanswered(self):
        self.reg["v01"]["core_questions"][2]["answer"] = " "
        self.assertIn("each answered", self.errors())

    def test_v01_gap_dropped(self):
        del self.reg["v01"]["admission_gaps"]["items"][5]
        self.assertIn("the admission gaps are not", self.errors())

    def test_v01_gap_research_obligation(self):
        self.reg["v01"]["admission_gaps"]["items"][0]["gap"] = "SO-21"
        self.assertIn("is not an admission requirement", self.errors())

    # TD-Σ v0.2
    def v2fam(self, i):
        return next(x for x in self.reg["v02"]["families"] if x["id"] == i)

    def test_v02_wrong_tag(self):
        self.v2fam("EF-D1")["members"][0]["member"] = "MTDB"
        e = self.errors()
        self.assertIn("does not send E_T1 to MTDB", e)
        self.assertIn("MTDB is in two evaluation families", e)

    def test_v02_member_family_mismatch(self):
        next(m for m in self.reg["v02"]["members"] if m["id"] == "MRFC")["family"] = "EF-D1"
        self.assertIn("v02 member MRFC: family EF-D1 is not the one", self.errors())

    def test_v02_outside_without_reason(self):
        next(m for m in self.reg["v02"]["members"] if m["id"] == "MRESP")["outside"] = ""
        self.assertIn("a member in no family says why", self.errors())

    def test_v02_fact_without_source(self):
        self.v2fam("EF-PAIR")["facts"][1]["source"] = ""
        self.assertIn("the source of the fact is missing", self.errors())

    def test_v02_blind_not_theorem(self):
        self.v2fam("EF-D1")["blind"] = "TSEval.D1.app"
        self.assertIn("is not a theorem", self.errors())

    def test_v02_rereview_upgrade_without_trace(self):
        next(x for x in self.reg["v02"]["rereview"]["items"] if x["id"] == "HC-07")["after"] = "MODEL_EXPLANATION"
        self.assertIn("HC-07: a model explanation needs a trace", self.errors())

    def test_v02_rereview_foreign_theorem(self):
        next(x for x in self.reg["v02"]["rereview"]["items"] if x["id"] == "HC-01")["refs"] = ["TSCand.resp_safe"]
        self.assertIn("is not a theorem of a member of the class", self.errors())

    def test_v02_rereview_missing_class(self):
        self.reg["v02"]["rereview"]["items"].pop()
        self.assertIn("does not cover the PARTIAL classes", self.errors())

    def test_v02_trace_without_source_use(self):
        t = self.reg["v02"]["traces"][0]
        t["steps"] = [s for s in t["steps"] if s["ref"] != "BodyDev.cl0_backend_smuggles"]
        self.assertIn("uses none of the source theorems", self.errors())

    def test_v02_instance_not_eval(self):
        self.reg["v02"]["instances"][0]["ref"] = "TSCand.rfc_safe"
        self.assertIn("is not a theorem of TSEval.D1", self.errors())

    def test_v02_no_undecided_instance(self):
        self.reg["v02"]["instances"] = [x for x in self.reg["v02"]["instances"] if x["outcome"] != "NO_ANSWER"]
        self.assertIn("no instance shows NO_ANSWER", self.errors())

    def test_v02_submission_field_missing(self):
        del self.reg["v02"]["submission"]["fields"]["C7"]
        self.assertIn("the fields are not C1 .. C10", self.errors())

    def test_v02_submission_not_draft(self):
        self.reg["v02"]["submission"]["status"] = "SUBMITTED"
        self.assertIn("only a DRAFT", self.errors())

    def test_v02_ready_with_open(self):
        self.reg["v02"]["decision"]["pre_review"] = "READY"
        self.assertIn("READY with OPEN fields", self.errors())

    def test_v02_gap_before_wrong(self):
        self.reg["v02"]["gap_changes"][0]["before"] = "READY"
        self.assertIn("before is not the v0.1 status", self.errors())

    def test_v02_report_missing(self):
        self.report4 = self.report4.replace("IN-6", "IN6")
        self.assertIn("does not name IN-6", self.errors())

    def inst(self, i):
        return next(x for x in self.reg["v02"]["instances"] if x["id"] == i)

    # TDS-F21: the three mutations of the v0.2 review
    def test_v02_instance_applicable_emptied(self):
        self.inst("IN-1")["applicable"] = []
        e = self.errors()
        self.assertIn("v02 IN-1: the applicable members [] are not those the facts give", e)
        self.assertIn("v02 IN-1: NOT_APPLICABLE exactly when no member applies", e)

    def test_v02_instance_conflict(self):
        self.inst("IN-1")["outcome"] = "CONFLICT"
        e = self.errors()
        self.assertIn("v02 IN-1: CONFLICT is unreachable", e)

    def test_v02_instance_foreign_theorem(self):
        self.inst("IN-1")["ref"] = "TSEval.Pair.cl0_pair_out"
        self.assertIn("v02 IN-1: TSEval.Pair.cl0_pair_out is not a theorem of TSEval.D1", self.errors())

    def test_v02_instance_wrong_outcome_word(self):
        self.inst("IN-6")["outcome"] = "ANSWER"
        self.assertIn("v02 IN-6: the statement of TSEval.D1.system_undecided is not about ANSWER", self.errors())

    def test_v02_instance_fact_unknown(self):
        self.inst("IN-7")["facts"] = ["F-REC"]
        self.assertIn("v02 IN-7", self.errors())

    def test_v02_subfamily_scope(self):
        self.inst("IN-3")["members_used"] = ["MT1"]
        self.assertIn("v02 IN-3: the applicable members", self.errors())

    def test_v02_conflict_reachable(self):
        next(o for o in self.reg["v02"]["outcomes"] if o["id"] == "CONFLICT")["reachable"] = True
        self.assertIn("CONFLICT: it is excluded", self.errors())

    def test_v02_output_implemented_needs_c8(self):
        self.reg["v02"]["submission"]["fields"]["C8"]["note"] = "READY"
        self.assertIn("C8 stays PARTIAL", self.errors())

    def test_v02_label_decides_needs_note(self):
        del self.v2fam("EF-PAIR")["independence_note"]
        self.assertIn("the label decides the answer", self.errors())

    def test_v02_independence_c9(self):
        self.reg["v02"]["submission"]["fields"]["C9"]["note"] = "PARTIAL"
        self.assertIn("C9 stays OPEN", self.errors())

    def test_v02_system_field(self):
        del self.reg["v02"]["submission"]["system"]["consistency"]
        self.assertIn("(TI-01)", self.errors())

    def test_v02_localisation_drops_premise(self):
        x = next(x for x in self.reg["v02"]["rereview"]["items"] if x["id"] == "HC-02")
        x["localisation"] = "若观察到不安全，则前端写出类不在 W 中"
        self.assertIn("HC-02: the localisation drops a premise", self.errors())

    def test_v02_over_approx_transfer(self):
        a = next(a for a in self.reg["v02"]["assumptions"] if a["status"] == "OVER_APPROXIMATES")
        a["limit"] = "比公开描述宽"
        self.assertIn("conclusions do not transfer", self.errors())

    def test_v02_model_explanation_boundary(self):
        del next(x for x in self.reg["v02"]["rereview"]["items"] if x["id"] == "HC-05")["boundary"]
        self.assertIn("HC-05: a model explanation states its boundary", self.errors())

    def test_v02_fix_missing(self):
        self.reg["v02"]["review_fixes"].pop()
        self.assertIn("TDS-F16 .. TDS-F21", self.errors())

    # TD-Σ v0.3
    def oi(self, i):
        return next(x for x in self.reg["v03"]["instances"] if x["id"] == i)

    def test_v03_instance_wrong_verdict(self):
        self.oi("OI-1")["v_all"] = "V_ANSWER false"
        e = self.errors()
        self.assertIn("v03 OI-1: v_all is V_ANSWER false, the target recomputed on the input gives V_ANSWER true", e)
        self.assertIn("v03 OI-1: v_all is not the verdict of its entries", e)

    def test_v03_instance_input_changed(self):
        self.oi("OI-4")["input"]["rd"][0][2] = 11
        e = self.errors()
        self.assertIn("v03 OI-4: the input is not JDDomain.agree", e)
        self.assertIn("v03 OI-4: the input is not a legal execution of D1", e)

    def test_v03_instance_entry_not_in_statement(self):
        self.oi("OI-4")["entries"][1] = {"who": "E_TDB", "applies": True, "said": None, "basis": None, "reason": "R_SILENT"}
        e = self.errors()
        self.assertIn("v03 OI-4: the entry of E_TDB is not the one recomputed on the input", e)
        self.assertIn("does not have En E_TDB true (Unsaid R_SILENT)", e)

    def test_v03_instance_refused_legal(self):
        self.oi("OI-6")["input"]["rd"] = [[0, 10, 10]]
        self.assertIn("v03 OI-6: the input is legal, it is not refused", self.errors())

    def test_v03_instance_conflict(self):
        x = self.oi("OI-8")
        x["entries"][0] = {"who": "E_T1", "applies": True, "said": True, "basis": "B_T1_EXACT", "reason": None}
        x["v_all"] = "V_CONFLICT"
        self.assertIn("v03 OI-8: a conflict is unreachable", self.errors())

    def test_v03_basis_not_constructor(self):
        self.reg["v03"]["record"]["bases"].pop()
        self.assertIn("the bases are not the constructors", self.errors())

    def test_v03_fact_unconditional(self):
        f = next(f for f in self.reg["v03"]["facts"] if f["id"] == "C6-CL0-BE")
        f["conclusion"] = "UNCONDITIONAL"
        self.assertIn("G-SAME does not support LOWER", self.errors())

    def test_v03_fact_uncovered(self):
        self.reg["v03"]["facts"] = [f for f in self.reg["v03"]["facts"] if f["fact"] != "F-RFC"]
        self.assertIn("does not cover every fact of v0.2", self.errors())

    def test_v03_independence_label_reason(self):
        x = next(x for x in self.reg["v03"]["independence"] if x["kind"] == "定义")
        x["families"]["EF-PAIR"]["basis"] = "适用标签决定回答"
        self.assertIn("a label that decides the answer is not a reason to refute independence", self.errors())

    def test_v03_independence_aspects(self):
        x = next(x for x in self.reg["v03"]["independence"] if x["kind"] == "参数")
        del x["families"]["EF-PAIR"]["aspects"]["circular"]
        self.assertIn("v03 independence 参数 EF-PAIR: the aspects are not", self.errors())

    # TDS-F26: the two mutations of the v0.3 review
    def test_v03_instance_entry_changed(self):
        self.oi("OI-1")["entry"] = "ENTRY-SYS"
        self.assertIn("v03 OI-1: the statement of TSOut.Out.out_skip2 does not go through explain_sys", self.errors())

    def test_v03_instance_input_removed(self):
        self.oi("OI-1")["input"] = None
        self.assertIn("v03 OI-1: a concrete instance gives its input", self.errors())

    def test_v03_parametric_with_input(self):
        self.oi("OI-8")["input"] = {"rocq": "", "wr": [], "rd": []}
        self.assertIn("v03 OI-8: a parametric instance has no fixed input", self.errors())

    def test_v03_refused_with_record(self):
        self.oi("OI-6")["v_all"] = "V_NO_ANSWER"
        self.assertIn("v03 OI-6: a refused input has no record", self.errors())

    def test_v03_combine_recomputed(self):
        next(x for x in self.reg["v03"]["complexity"] if x["dim"] == "组合")["value"] = 24
        self.assertIn("v03 complexity 组合: 24 is not the recomputed", self.errors())

    def test_v03_review_unconditional(self):
        self.reg["v03"]["assumption_review"][0]["conditional"] = "成立"
        self.assertIn("AR-1: only a conditional conclusion", self.errors())

    def test_v03_unmerged_without_commit(self):
        next(x for x in self.reg["v03"]["iv_sources"] if x["id"] == "IV-HAP-C2")["version"] = "PR #578"
        self.assertIn("IV-HAP-C2: unmerged material is cited with its branch and commit", self.errors())

    def test_v03_missing_proved(self):
        self.reg["v03"]["missing"][0]["status"] = "PROVED"
        self.assertIn("MC-1: no correspondence is proved", self.errors())

    def test_v03_complexity_recomputed(self):
        next(x for x in self.reg["v03"]["complexity"] if x["dim"] == "证明")["value"] = 1
        self.assertIn("is not the recomputed", self.errors())

    def test_v03_readiness_merged(self):
        self.reg["v03"]["readiness"] = self.reg["v03"]["readiness"][:1]
        self.assertIn("ET-VERDICT and ET-EXPLAIN separately", self.errors())

    def test_v03_pre_review(self):
        self.reg["v03"]["decision"]["pre_review"] = "READY"
        self.assertIn("does not enter the formal pre-review", self.errors())

    def test_v03_reevaluation_wrong_pair(self):
        next(x for x in self.reg["v03"]["reevaluation"] if x["id"] == "HC-07")["pair"] = "LRSigma.h2_pair"
        self.assertIn("LRSigma.h2_pair does not join TSCand.time_safe", self.errors())

    def test_v03_reevaluation_boundary(self):
        del next(x for x in self.reg["v03"]["reevaluation"] if x["id"] == "HC-10")["boundary"]
        self.assertIn("HC-10: a model explanation states its boundary", self.errors())

    def test_v03_report_missing(self):
        self.report5 = self.report5.replace("MC-6", "MC6")
        self.assertIn("does not name MC-6", self.errors())

    # TD-Σ v0.4
    def test_v04_snapshot_differs(self):
        self.reg["v04"]["iv_snapshot"]["Leaves"] = "Definition Leaves := True."
        self.assertIn("TSIV.Leaves is not the text of", self.errors())

    def test_v04_output_wrong(self):
        next(x for x in self.reg["v04"]["record_outputs"] if x["record"] == "ER-7" and x["asked"] == "CQC")["v_all"] = "V_ANSWER false"
        self.assertIn("v04 output ER-7 CQC: V_ANSWER false is not what the target gives", self.errors())

    def test_v04_output_other_record(self):
        next(x for x in self.reg["v04"]["record_outputs"] if x["record"] == "ER-6" and x["asked"] == "CQC")["record"] = "ER-7"
        self.assertIn("is not about this record", self.errors())

    def test_v04_closure_forbidden(self):
        self.reg["v04"]["closure"]["forbidden"].append("JCLocal.t1_cross")
        self.assertIn("the execution path reaches JCLocal.t1_cross", self.errors())

    def test_v04_closure_proved(self):
        self.reg["v04"]["closure"]["status"] = "PROVED"
        self.assertIn("at most CONDITIONAL", self.errors())

    def test_v04_interface_none_in_family(self):
        next(x for x in self.reg["v04"]["model_explanations"] if x["cls"] == "HC-05")["interface"] = "NONE"
        self.assertIn("v04 model explanation HC-05: a member has an interface exactly when", self.errors())

    def test_v04_unique_without_settled(self):
        next(x for x in self.reg["v04"]["iv_correspondence"] if x["id"] == "IVC-2")["td"].append("TSIV.reads_unique")
        self.assertIn("v04 IVC-2: uniqueness needs Settled", self.errors())

    def test_v04_example_answered(self):
        self.reg["v04"]["example"]["result"] = "ANSWERED"
        self.assertIn("an answer with a missing fact", self.errors())

    def test_v04_plan_merged(self):
        self.reg["v04"]["plan"] = self.reg["v04"]["plan"][:1]
        self.assertIn("ET-VERDICT and ET-EXPLAIN separately", self.errors())

    def test_v04_bool_is_not_a_number(self):
        # TDS-F30: JSON true is an int in Python, not a natural number
        src = json.loads(open(os.path.join(ts.REPO, "evidence/td-sigma/et-verdict/records.json")).read())
        src["records"][0]["wr"][0][0] = True
        old = ts.read
        ts.read = lambda p: json.dumps(src) if p.endswith("records.json") else old(p)
        try:
            self.assertIn("v04 record ER-1: wr is a list of pairs", self.errors())
        finally:
            ts.read = old

    def test_v04_unknown_question(self):
        self.reg["v04"]["record_outputs"][0]["asked"] = "CQX"
        self.assertIn("the question is CQC or CQE", self.errors())

    def test_v04_bytes_without_leaves(self):
        x = next(x for x in self.reg["v04"]["iv_correspondence"] if x["id"] == "IVC-2")
        x["iv"] = []
        x["td"] = ["TSIV.reads_bytes"]
        self.assertIn("v04 IVC-2: the octets need Leaves from IV", self.errors())

    def test_v04_instantiation_claimed(self):
        self.reg["v04"]["iv_correspondence"][0]["levels"]["instantiation"] = "PROVED"
        self.assertIn("the instantiation is not mechanized here", self.errors())

    def test_v04_scope_unestablished_with_proof(self):
        next(x for x in self.reg["v04"]["scope"] if x["id"] == "SC-4")["ref"] = "TSIV.reads_unique"
        self.assertIn("v04 SC-4: what is not established cites no theorem", self.errors())

    def test_v04_mapping_changed(self):
        self.reg["v04"]["evaluator_input"]["mapping"][2]["answer"] = "SAFE"
        self.assertIn("the mapping of verdicts to answers", self.errors())

    def test_v04_short_hash(self):
        self.reg["v04"]["iv_snapshot"]["sha"] = "38d83f6"
        self.assertIn("the full hash of the version is missing", self.errors())

    # TD-Σ v0.5
    # TD-L2-II-A
    def la(self):
        return self.reg["l2-ii-a"]

    def test_l2a_tasks(self):
        self.la()["tasks"].pop()
        self.assertIn("l2-ii-a: the tasks are not TDL2-11 .. TDL2-20", self.errors())

    def test_l2a_case_id(self):
        self.la()["reports"][0]["facts"][0]["statement"] = "F-017"
        self.assertIn("l2-ii-a.json: names the case F-017", self.errors())

    def test_l2a_level_raised(self):
        self.la()["reports"][1]["level"]["overall"] = "CONDITIONAL_EXPLANATION"
        self.assertIn("l2-ii-a L2-3 level: the overall level does not match the parts", self.errors())

    def test_l2a_target_as_premise(self):
        self.la()["reports"][0]["correspondence"][2]["premises"].append("FA2-3")
        self.assertIn("l2-ii-a L2-2 correspondence P3: FA2-3 is a target used as a premise", self.errors())

    def test_l2a_unreviewed(self):
        self.la()["reports"][2]["conditions"].pop()
        self.assertIn("l2-ii-a L2-4 AS4-5: no condition reviews it", self.errors())

    def test_l2a_uncovered_unclassified(self):
        self.la()["failures"] = [x for x in self.la()["failures"] if x["report"] != "L2-3" or x["part"] != "P4"]
        self.assertIn("l2-ii-a L2-3 P4: an uncovered part without the class of its failure", self.errors())

    def test_l2a_failure_class(self):
        self.la()["failures"][0]["cls"] = "OTHER"
        self.assertIn("is not a registered failure class", self.errors())

    def test_l2a_reuse_unknown(self):
        self.la()["reuse"][0]["used_by"].append("L2-9")
        self.assertIn("L2-9 is not a report", self.errors())

    def test_l2a_usage_missing(self):
        self.la()["usage"].pop()
        self.assertIn("l2-ii-a usage: not every report", self.errors())

    def test_l2a_round_questions(self):
        self.la()["round_questions"].pop()
        self.assertIn("l2-ii-a: the round_questions are not RQ-1 .. RQ-5", self.errors())

    def test_l2a_report_silent(self):
        self.report9 = self.report9.replace("C3-SAME", "C3-x")
        self.assertIn("td-sigma-l2-ii-a.md: does not name C3-SAME", self.errors())

    # TD-L2-II-C
    def lc(self):
        return self.reg["l2-ii-c"]

    def test_l2c_tasks(self):
        self.lc()["tasks"].pop()
        self.assertIn("l2-ii-c: the tasks are not TDL2-31 .. TDL2-40", self.errors())

    def test_l2c_scope_out_but_covered(self):
        self.lc()["scope"][0]["parts"]["P3"] = "RESPONSE"
        self.assertIn("l2-ii-c scope L2-1 P3: outside the request direction, but TD claims to explain it", self.errors())

    def test_l2c_scope_in_uncovered(self):
        self.lc()["scope"][2]["parts"]["P4"] = "IN"
        self.assertIn("l2-ii-c scope L2-3 P4: inside the request direction and uncovered, without a registered reason", self.errors())

    def test_l2c_writer_coverage(self):
        self.lc()["writer_abstraction"]["covers"].append("L2-2")
        self.assertIn("l2-ii-c writer abstraction: covers is not the claims whose writer outputs a qwrite", self.errors())

    def test_l2c_observation_kind(self):
        self.lc()["observations"][1]["kind"] = "WRITER_GROUNDED"
        self.assertIn("l2-ii-c observation L2-2: WRITER_GROUNDED, but the source of n is REFERENCE_COUNT", self.errors())

    def test_l2c_handwritten_unregistered(self):
        self.lc()["adjustments"] = [a for a in self.lc()["adjustments"] if a["id"] != "AD-3"]
        self.assertIn("l2-ii-c WR-3: a hand-written writer without its model change", self.errors())

    def test_l2c_freedom(self):
        self.lc()["freedom"][1]["by_researcher"] = 1
        self.assertIn("l2-ii-c freedom L2-2: by_researcher is 1", self.errors())

    def test_l2c_constraint(self):
        self.lc()["retrospective"][0]["results"]["IR-3"]["decided"] = "CONSTRAINT"
        self.assertIn("l2-ii-c retrospective L2-1 IR-3: only IR-7 is a constraint", self.errors())

    def test_l2c_freeze_empty(self):
        self.lc()["freeze"]["criteria"] = []
        self.lc()["freeze"]["answer"] = "YES"
        self.assertIn("l2-ii-c freeze: ready exactly when no required criterion is unmet", self.errors())

    def test_l2c_blocking(self):
        self.lc()["freeze"]["blocking"] = ["FZ-1"]
        self.assertIn("l2-ii-c freeze: the blocking criteria are ['FZ-1'], the roles and statuses give ['FZ-3', 'FZ-4']", self.errors())

    # F14: where a choice comes from
    def test_f14_hypothesis_not_independent(self):
        self.lc()["freedom"][0]["independent"] = 4
        self.assertIn("l2-ii-c freedom L2-1: independent is 4, the retrospective and the report give 3", self.errors())

    def test_f14_hypothesis_as_fact(self):
        self.lc()["retrospective"][0]["results"]["IR-2"]["decided"] = "FACT"
        self.assertIn("l2-ii-c freedom L2-1: by_fact is 0, the retrospective and the report give 1", self.errors())

    def test_f14_unknown_source(self):
        self.lc()["retrospective"][0]["results"]["IR-2"]["decided"] = "GUESS"
        self.assertIn("l2-ii-c retrospective L2-1 IR-2: GUESS is not a registered decided by", self.errors())

    # F15: scope apart from the result
    def test_f15_in_uncovered_with_reason(self):
        x = self.lc()["scope"][2]
        x["parts"]["P4"], x["reasons"]["P4"] = "IN", "响应方向的一部分登记为范围内"
        self.assertNotIn("l2-ii-c scope L2-3", self.errors())

    def test_f15_in_partial_without_reason(self):
        del self.lc()["scope"][2]["reasons"]["P3"]
        self.assertIn("l2-ii-c scope L2-3 P3: inside the request direction and partial, without a registered reason", self.errors())

    def test_f15_reason_on_explained(self):
        self.lc()["scope"][0]["reasons"] = {"P1": "x"}
        self.assertIn("l2-ii-c scope L2-1 P1: a reason for a part that is outside the scope or explained", self.errors())

    # F16: roles of the freeze criteria
    def test_f16_unmet_dropped_from_blocking(self):
        self.lc()["freeze"]["blocking"] = ["FZ-3"]
        self.assertIn("l2-ii-c freeze: the blocking criteria are ['FZ-3'], the roles and statuses give ['FZ-3', 'FZ-4']", self.errors())

    def test_f16_only_advisory_partial_yes(self):
        fz = self.lc()["freeze"]
        for x in fz["criteria"]:
            if x["id"] != "FZ-2":
                x["status"] = "MET"
                x["refs"] = x["refs"] or (["TSL2B.l21_excess"] if x["id"] != "FZ-5" else [])
        fz["blocking"], fz["answer"] = [], "YES"
        self.assertNotIn("l2-ii-c freeze", self.errors())
        self.assertNotIn("l2-ii-c FZ-", self.errors())

    def test_f16_required_partial_yes(self):
        fz = self.lc()["freeze"]
        fz["blocking"], fz["answer"] = [], "YES"
        self.assertIn("l2-ii-c freeze: ready exactly when no required criterion is unmet", self.errors())

    def test_f16_no_role(self):
        del self.lc()["freeze"]["criteria"][1]["role"]
        self.assertIn("l2-ii-c FZ-2: None is not a registered criterion role", self.errors())

    def test_f16_duplicate(self):
        fz = self.lc()["freeze"]
        fz["criteria"][1] = dict(fz["criteria"][0])
        self.assertIn("l2-ii-c freeze: the criteria are not FZ-1 .. FZ-5, each once", self.errors())

    def test_f16_missing(self):
        self.lc()["freeze"]["criteria"].pop(3)
        self.assertIn("l2-ii-c freeze: the criteria are not FZ-1 .. FZ-5, each once", self.errors())

    # F17: the two phases of IR-7
    def ir7(self):
        return next(r for r in self.lc()["rules"] if r["id"] == "IR-7")["phases"]

    def test_f17_model_change_frozen(self):
        self.ir7()["MODEL_DEFINITION"]["FROZEN"] = "ALLOWED_REGISTERED"
        self.assertIn("l2-ii-c IR-7 MODEL_DEFINITION: allowed in the frozen evaluation phase", self.errors())

    def test_f17_rechoice_counted(self):
        self.ir7()["POST_RESULT_RECHOICE"]["FROZEN"] = "ALLOWED"
        self.assertIn("l2-ii-c IR-7: a choice after the result counts in the frozen evaluation phase", self.errors())

    def test_f17_action_missing(self):
        del self.ir7()["DEFAULT_RULE"]
        self.assertIn("l2-ii-c IR-7: not each action once in the phases", self.errors())

    def test_l2c_handoff(self):
        self.lc()["handoff"] = [h for h in self.lc()["handoff"] if h["from"] != "SM-2"]
        self.assertIn("l2-ii-c handoff: not every missing correspondence of TD-L2-II-B goes to SC", self.errors())

    # TD-L2-II-D
    def ld(self):
        return self.reg["l2-ii-d"]

    def rc(self, claim):
        return next(x for x in self.ld()["recheck"] if x["claim"] == claim)

    def test_l2d_tasks(self):
        self.ld()["tasks"].pop()
        self.assertIn("l2-ii-d: the tasks are not TDL2-41 .. TDL2-50", self.errors())

    def test_l2d_catalog_no_domain(self):
        self.ld()["catalog"][0]["domain"] = ""
        self.assertIn("l2-ii-d CM-W1: no domain", self.errors())

    def test_l2d_handwritten_as_candidate(self):
        x = next(x for x in self.ld()["catalog"] if x["id"] == "CM-W3")
        x["status"], x["evidence"] = "CANDIDATE", "MODEL"
        self.assertIn("l2-ii-d CM-W3: HANDWRITTEN in TD-L2-II-C, CANDIDATE here", self.errors())

    def test_l2d_writer_missing(self):
        self.ld()["catalog"] = [x for x in self.ld()["catalog"] if x["id"] != "CM-W2"]
        self.assertIn("l2-ii-d catalog: the writer H2Stream.front_progressive (WR-2) is not listed", self.errors())

    def test_l2d_witness_with_params(self):
        x = next(x for x in self.ld()["catalog"] if x["id"] == "CM-W3")
        x["params"] = ["PA-W1a"]
        self.assertIn("l2-ii-d CM-W3: a fixed witness with parameters", self.errors())

    def test_l2d_param_no_default(self):
        x = next(x for x in self.ld()["parameters"] if x["id"] == "PA-R1")
        x["default"] = None
        self.assertIn("l2-ii-d PA-R1: no default, but not fixed by evidence (IR-2) or by the count rule (IR-5)", self.errors())

    def test_l2d_forced_instantiation(self):
        self.rc("L2-1")["outcome"], self.rc("L2-1")["missing"] = "INSTANTIATED", []
        self.assertIn("l2-ii-d recheck L2-1: UNDERDETERMINED exactly when an element is open, here ['IR-1', 'IR-5']", self.errors())

    def test_l2d_underdetermined_silent(self):
        self.rc("L2-4")["missing"] = []
        self.assertIn("l2-ii-d recheck L2-4: UNDERDETERMINED without the missing evidence", self.errors())

    def test_l2d_witness_writer(self):
        self.rc("L2-4")["writer"] = "CM-W3"
        self.rc("L2-4")["elements"]["IR-1"]["decided"] = "FACT"
        self.assertIn("l2-ii-d recheck L2-4: the writer CM-W3 is not a candidate writer of the catalog", self.errors())

    def test_l2d_no_writer_limit(self):
        self.rc("L2-3")["sd_limit"] = None
        self.assertIn("l2-ii-d recheck L2-3: no writer, but the SD rating is not limited to OBSERVATION_ONLY", self.errors())

    def test_l2d_frozen_count(self):
        self.ld()["freedom"][1]["frozen"]["by_researcher"] = 2
        self.assertIn("l2-ii-d freedom L2-2: frozen by_researcher is 2, the recheck gives 1", self.errors())

    def test_l2d_development_rewritten(self):
        self.ld()["freedom"][0]["development"]["by_researcher"] = 0
        self.assertIn("l2-ii-d freedom L2-1: development by_researcher is 0, TD-L2-II-C gives 2", self.errors())

    def test_l2d_spec_components(self):
        self.ld()["spec"]["components"].append("CM-W3")
        self.assertIn("l2-ii-d spec: the components are not the candidate definitions", self.errors())

    def test_l2d_freeze_blocking(self):
        self.ld()["freeze"]["criteria"][3]["status"] = "PARTIAL"
        self.assertIn("l2-ii-d freeze: the blocking criteria are [], the roles and statuses give ['FZ-4']", self.errors())

    def test_l2d_blocking_issue(self):
        self.ld()["open_issues"][0]["blocking"] = True
        self.assertIn("l2-ii-d freeze: YES with a blocking open issue", self.errors())

    def test_l2d_handoff(self):
        self.ld()["handoff"]["SC"].pop()
        self.assertIn("l2-ii-d handoff: not every handoff of TD-L2-II-C goes to SC", self.errors())

    def test_l2d_principle_missing(self):
        self.ld()["principles"] = [x for x in self.ld()["principles"] if x["case"] != "CONFLICT"]
        self.assertIn("l2-ii-d principles: no principle for CONFLICT", self.errors())

    # F18: PR-4 decided by the basis kind and the space
    def par(self, i):
        return next(x for x in self.ld()["parameters"] if x["id"] == i)

    def test_f18_case_by_judgement(self):
        self.par("PA-R3a")["pr4"] = "PC-1"
        self.assertIn("l2-ii-d PA-R3a: PR-4 case PC-1, the basis kind and the space give PC-4", self.errors())

    def test_f18_theorem_without_ref(self):
        del self.par("PA-W1b")["theorem"]
        self.assertIn("l2-ii-d PA-W1b: no references", self.errors())

    def test_f18_cases_missing(self):
        self.ld()["pr4_cases"].pop()
        self.assertIn("l2-ii-d pr4_cases: not PC-1 .. PC-5", self.errors())

    def test_f18_comparison(self):
        self.ld()["comparison"]["applies_to"] = ["PR-4"]
        self.assertIn("l2-ii-d comparison: not the observation that PR-2 .. PR-4 compare", self.errors())

    # F20: the freeze manifest
    def mf(self):
        return self.reg["c1/manifest"]

    def test_f20_clean(self):
        self.assertNotIn("c1 manifest", self.errors())

    def test_f20_candidate_changed(self):
        self.par("PA-R1")["default"] = "Spec.lenient"
        self.assertIn("c1 manifest: l2-ii-d/parameters changed since the freeze; a change of the candidate is a new version (C2), see migration", self.errors())

    def test_f20_frozen_without_commit(self):
        self.mf()["baseline"]["commit"] = None
        self.assertIn("c1 manifest: frozen without the full commit of its baseline", self.errors())

    def test_f20_approved_with_commit(self):
        self.mf()["status"] = "APPROVED"
        self.assertIn("c1 manifest: a baseline commit before the freeze", self.errors())

    def test_f20_component_missing(self):
        del self.mf()["components"]["CM-R3"]
        self.assertIn("c1 manifest: the components are not", self.errors())

    def test_f20_development_set(self):
        self.mf()["development_set"]["sources"].pop()
        self.assertIn("c1 manifest: the development sources are not", self.errors())

    def test_l2d_report_silent(self):
        self.report13 = self.report13.replace("PR-6", "PR-x")
        self.assertIn("td-sigma-l2-ii-d.md: does not name PR-6", self.errors())

    # TD-L2-II-B
    def lb(self):
        return self.reg["l2-ii-b"]

    def test_l2b_tasks(self):
        self.lb()["tasks"].pop()
        self.assertIn("l2-ii-b: the tasks are not TDL2-21 .. TDL2-30", self.errors())

    def test_l2b_condition_unclassified(self):
        self.lb()["elements"][0]["conditions"].pop("C-CONN")
        self.assertIn("l2-ii-b elements L2-1: not each condition of the report once", self.errors())

    def test_l2b_condition_as_observation(self):
        self.lb()["elements"][1]["conditions"]["C2-CONN"] = "OBSERVATION"
        self.assertIn("l2-ii-b elements L2-2 C2-CONN: an observation is computed, not a condition", self.errors())

    def test_l2b_observation_not_theorem(self):
        self.lb()["elements"][2]["observation"] = ["TSL2B.Excess"]
        self.assertIn("l2-ii-b elements L2-3: the observation TSL2B.Excess is not a theorem", self.errors())

    def test_l2b_execution_without_correspondence(self):
        self.lb()["correspondences"] = [x for x in self.lb()["correspondences"] if x["from"] != "NgxNgx.rd1"]
        self.assertIn("l2-ii-b correspondences: the execution NgxNgx.rd1 has no registered correspondence", self.errors())

    def test_l2b_correspondence_not_theorem(self):
        self.lb()["correspondences"][0]["ref"] = "ReqFwd.be_mr"
        self.assertIn("l2-ii-b SC-1: ReqFwd.be_mr is not a theorem", self.errors())

    def test_l2b_shared_not_all(self):
        self.lb()["abstractions"][0]["used_by"].pop()
        self.assertIn("l2-ii-b AB-1a: shared, but not by every claim", self.errors())

    def test_l2b_sd_mismatch(self):
        self.lb()["sd"][1]["status"] = "SAME_INSTANCE"
        self.assertIn("l2-ii-b sd L2-2: SAME_INSTANCE is not the SD status of its assessment", self.errors())

    def test_l2b_freeze_too_early(self):
        self.lb()["freeze"]["answer"] = "YES"
        self.assertIn("l2-ii-b freeze: ready exactly when every criterion is met", self.errors())

    def test_l2b_met_without_refs(self):
        self.lb()["freeze"]["criteria"][0]["refs"] = []
        self.assertIn("l2-ii-b FZ-1: no references", self.errors())

    def test_l2b_report_silent(self):
        self.report11 = self.report11.replace("SM-2", "SM-x")
        self.assertIn("td-sigma-l2-ii-b.md: does not name SM-2", self.errors())

    def test_f10_predicate_retains(self):
        next(x for x in self.lb()["information"] if x["id"] == "IN-8")["status"] = "RETAINED"
        self.assertIn("l2-ii-b IN-8: the count predicate AB-1b retains nothing", self.errors())

    def test_f10_merged(self):
        self.lb()["abstractions"][1]["refs"].append("CompStream.mstream")
        self.assertIn("l2-ii-b AB-1b: the execution result and the count predicate are one abstraction", self.errors())

    def test_f11_count_missing(self):
        self.lb()["counts"].pop()
        self.assertIn("l2-ii-b counts: not every claim", self.errors())

    def test_f11_reference_as_writer(self):
        x = next(x for x in self.lb()["counts"] if x["claim"] == "L2-2")
        x["source"], x["refs"] = "WRITER_DERIVED", ["TSL2B.l22_excess"]
        self.assertIn("l2-ii-b counts L2-2: derived from the writer, but not through excess_refutes", self.errors())

    def test_f13_criterion_removed(self):
        self.lb()["freeze"]["criteria"].pop(3)
        self.assertIn("l2-ii-b freeze: the criteria are not FZ-1 .. FZ-5", self.errors())

    def test_f13_empty_yes(self):
        self.lb()["freeze"]["criteria"] = []
        self.lb()["freeze"]["answer"] = "YES"
        self.assertIn("l2-ii-b freeze: ready exactly when every criterion is met", self.errors())

    def test_f13_unmet_removed_yes(self):
        fz = self.lb()["freeze"]
        fz["criteria"] = [x for x in fz["criteria"] if x["status"] == "MET"]
        fz["answer"] = "YES"
        self.assertIn("l2-ii-b freeze: ready exactly when every criterion is met", self.errors())

    def test_f13_duplicate(self):
        fz = self.lb()["freeze"]
        fz["criteria"][1] = dict(fz["criteria"][0])
        self.assertIn("l2-ii-b freeze: the criteria are not FZ-1 .. FZ-5, each once", self.errors())

    # TD-L2-R1
    def r1(self):
        return self.reg["l2-r1"]

    def a1(self):
        return self.r1()["assessments"][0]

    def test_r1_clean(self):
        self.assertEqual("", self.errors())

    def test_r1_tasks(self):
        self.r1()["tasks"].pop()
        self.assertIn("l2-r1: the tasks are not TDL2-R01 .. TDL2-R06", self.errors())

    def test_r1_levels_not_monotone(self):
        self.r1()["m_levels"][3]["requires"] = ["WITNESS", "DEPENDENCE"]
        self.assertIn("l2-r1 M3: does not require what M2 requires", self.errors())

    def test_r1_m3_without_dependence(self):
        self.a1()["M"]["dependence"] = []
        self.assertIn("l2-r1 L2-1 M: M3 needs a dependence", self.errors())

    def test_r1_witness_dependence(self):
        self.a1()["M"]["dependence"] = [{"kind": "NECESSARY", "ref": "MC-10", "behaviour": "x", "scope": "FIXED_INSTANCE"}]
        self.assertIn("l2-r1 L2-1 M dependence MC-10: a witness carries no NECESSARY dependence", self.errors())

    def test_r1_requirement_fails(self):
        self.a1()["M"]["requirements"][2]["status"] = "PARTIAL"
        self.assertIn("l2-r1 L2-1 M: M3 needs the requirement NON_CIRCULAR to pass", self.errors())

    def test_r1_inferred_not_hypothesis(self):
        o = next(x for x in self.a1()["origins"] if x["id"] == "FA-1b")
        o["hypothesis"] = False
        self.assertIn("l2-r1 L2-1 origin FA-1b: INFERRED_FROM_OUTCOME is used only as a hypothesis", self.errors())

    def test_r1_inferred_relabelled(self):
        o = next(x for x in self.a1()["origins"] if x["id"] == "FA-1b")
        o["origin"] = "OBSERVED"
        self.assertIn("l2-r1 L2-1 origin FA-1b: likely inferred from the outcome, but not registered so", self.errors())

    def test_r1_target_hypothesis(self):
        o = next(x for x in self.a1()["origins"] if x["id"] == "FA-1c")
        o["hypothesis"] = True
        self.assertIn("l2-r1 L2-1 origin FA-1c: a target is not a hypothesis", self.errors())

    def test_r1_e_independent(self):
        self.a1()["E"]["value"] = "INDEPENDENT"
        self.assertIn("l2-r1 L2-1 E: independent, but", self.errors())

    def test_r1_g_early(self):
        self.a1()["G"]["value"] = "PASS"
        self.assertIn("l2-r1 L2-1 G: generalization is evaluated only after the freeze", self.errors())

    def test_r1_sd_missing(self):
        self.a1()["sd"] = []
        self.assertIn("l2-r1 L2-1 sd: the derivation MC-1 has no SD correspondence", self.errors())

    def test_r1_sd_unproved(self):
        self.a1()["sd"][0]["refs"] = ["TSL2.cl0_iff_skip"]
        self.assertIn("l2-r1 L2-1 sd MC-1: SAME_INSTANCE without a theorem on a TS-Σ member", self.errors())

    def test_r1_jdc_changed(self):
        self.r1()["jdc"]["rows"][2]["status"] = "ADMITTED"
        self.assertIn("l2-r1 jdc: not the unchanged JDC 1.2 table", self.errors())

    def test_r1_td_level(self):
        self.a1()["td_level"] = "INDEPENDENT_EXPLANATION"
        self.assertIn("l2-r1 L2-1: the TD level is not the one of its report", self.errors())

    def la_a(self, cid):
        return next(x for x in self.la()["assessments"] if x["claim"] == cid)

    def test_f05_contrast_one_sided(self):
        d = self.la_a("L2-2")["M"]["dependence"][0]
        d["outcomes"] = [o for o in d["outcomes"] if o["q"]]
        self.assertIn("l2-ii-a assessment L2-2 M dependence MC2-1: a contrast without", self.errors())

    def test_f05_wrong_direction(self):
        d = self.la_a("L2-2")["M"]["dependence"][0]
        d["kind"], d["proved"] = "SUFFICIENT", "B=>notQ"
        self.assertIn("MC2-1: a theorem of the form B=>notQ does not give a SUFFICIENT dependence", self.errors())

    def test_f05_safe_side_as_target(self):
        a = self.la_a("L2-2")["M"]
        a["dependence"].append(a["safe_side"].pop())
        self.assertIn("l2-ii-a assessment L2-2 M dependence MC2-3: SAFE_SIDE is not a registered dependence subject", self.errors())

    def test_f06_m3_without_target_dependence(self):
        self.la_a("L2-4")["M"]["level"] = "M3"
        self.assertIn("l2-ii-a assessment L2-4 M: M3 needs a dependence on the target beyond the witness", self.errors())

    def test_f06_family_beyond_theorem(self):
        self.la_a("L2-4")["M"]["safe_side"][0]["family_pred"] = ["ngx_front_any"]
        self.assertIn("ngx_front_any is not in the statement of NgxNgx.pair_ngx_ngx_x", self.errors())

    def test_f07_role_not_preregistered(self):
        self.la_a("L2-3")["targets"][3]["role"] = "PRE_REGISTERED"
        self.assertIn("l2-ii-a assessment L2-3 targets: the PRE_REGISTERED parts are not the ones registered in advance", self.errors())

    def test_f07_q_mismatch(self):
        self.la_a("L2-3")["q"] = ["P4"]
        self.assertIn("l2-ii-a assessment L2-3 q: the target is not the parts registered in advance", self.errors())

    def test_f07_uncovered_mismatch(self):
        self.la_a("L2-3")["targets"][3]["result"] = "RESTATEMENT"
        self.assertIn("l2-ii-a assessment L2-3 target P4: uncovered here and in the report differ", self.errors())

    def test_f07_d_pass_with_uncovered(self):
        self.la_a("L2-4")["D"]["value"] = "PASS"
        self.assertIn("l2-ii-a assessment L2-4 D: PASS exactly when no part is uncovered", self.errors())

    def test_f08_witness_alone(self):
        a = self.la_a("L2-4")["M"]
        a["level"] = "M3"
        a["dependence"] = [{"kind": "SUFFICIENT", "proved": "B=>Q", "about": "TARGET", "ref": "MC4-1", "behaviour": "全部条件", "outcome": "两条请求", "scope": "FIXED_INSTANCE"}]
        self.assertIn("l2-ii-a assessment L2-4 M: M3 needs a dependence on the target beyond the witness", self.errors())

    def test_f08_rule_counts_sufficient(self):
        self.r1()["m3_rule"]["counting"].append("SUFFICIENT")
        self.assertIn("l2-r1 m3_rule: a sufficient condition or an equivalence alone must not give M3", self.errors())

    def test_f09_metrics_count(self):
        self.la()["metrics"][1]["theorems_new"].pop()
        self.assertIn("l2-ii-a metrics L2-3: theorems_new is", self.errors())

    def test_f09_proof_deps(self):
        self.la()["metrics"][1]["proof_deps"] = []
        self.assertIn("l2-ii-a metrics L2-3: proof_deps is [], the report has", self.errors())

    def test_f09_summary(self):
        self.la()["summary"]["m3"] = 3
        self.assertIn("l2-ii-a summary: m3 is 3, the assessments give 2", self.errors())

    def test_r1_m0_with_witness(self):
        a = next(x for x in self.la()["assessments"] if x["claim"] == "L2-3")
        a["M"]["witness"] = ["MC3-3"]
        self.assertIn("l2-ii-a assessment L2-3 M: M0 with a witness", self.errors())

    def test_r1_l2ii_missing(self):
        self.la()["assessments"].pop()
        self.assertIn("l2-ii-a assessments: not every report", self.errors())

    def test_r1_metrics_wrong(self):
        self.la()["metrics"][0]["assumptions"] = 1
        self.assertIn("l2-ii-a metrics L2-2: assumptions is 1, the report has 4", self.errors())

    def test_r1_report_silent(self):
        self.report10 = self.report10.replace("TSL2R.skip_sd", "x")
        self.assertIn("td-sigma-l2-r1.md: does not name TSL2R.skip_sd", self.errors())

    # TD-Σ v0.6
    def v6(self):
        return self.reg["v06"]

    def test_v06_case_id(self):
        self.v6()["facts"][0]["statement"] = "F-058"
        self.assertIn("v06.json: names the case F-058", self.errors())

    def test_v06_case_id_report(self):
        self.report8 = self.report8 + "\nPH-05\n"
        self.assertIn("td-sigma-v0.6.md: names the case PH-05", self.errors())

    def test_v06_trace_missing(self):
        self.reg["historical-correspondence"]["l2_traces"] = []
        self.assertIn("v06 claim: its trace is not in the historical correspondence", self.errors())

    def test_v06_fact_not_traced(self):
        self.v6()["facts"].append(dict(self.v6()["facts"][0], id="FA-99"))
        self.assertIn("v06 facts: not the facts of the trace", self.errors())

    def test_v06_same_source_wrong(self):
        next(f for f in self.v6()["facts"] if f["id"] == "FA-4")["same_source"] = True
        self.assertIn("v06 FA-4: same_source does not match the sources", self.errors())

    def test_v06_conclusion_not_theorem(self):
        self.v6()["conclusions"][0]["ref"] = "TSL2.no_such"
        self.assertIn("v06 MC-1: TSL2.no_such is not a theorem", self.errors())

    def test_v06_condition_four_items(self):
        del self.v6()["conditions"][0]["review"]["SCOPE"]
        self.assertIn("v06 C-BACK: not reviewed on the five items", self.errors())

    def test_v06_condition_fails(self):
        self.v6()["conditions"][1]["review"]["NON_CIRCULAR"]["status"] = "NOT_MET"
        self.assertIn("v06 level: a condition fails one of the five items", self.errors())

    def test_v06_independent_claimed(self):
        self.v6()["level"]["overall"] = "INDEPENDENT_EXPLANATION"
        self.assertIn("v06 level: an independent explanation with added conditions or same-source facts", self.errors())

    def test_v06_why_not_independent(self):
        self.v6()["level"]["not_independent"] = []
        self.assertIn("v06 level: why the explanation is not independent is missing", self.errors())

    def test_v06_part_uncovered(self):
        self.v6()["correspondence"].pop()
        self.assertIn("v06 correspondence: not every part of the claim", self.errors())

    def test_v06_derived_without_conclusion(self):
        self.v6()["correspondence"][2]["conclusions"] = []
        self.assertIn("v06 correspondence P3: a derived part without a conclusion", self.errors())

    def test_v06_loss_unjudged(self):
        del self.v6()["native"][0]["interface_only"]
        self.assertIn("v06 NC-1: whether the loss is the interface's alone is not said", self.errors())

    def test_v06_connection_without_target(self):
        self.v6()["connections"][0]["strengthens"] = "nothing"
        self.assertIn("v06 CX-1: nothing is not a registered assumption or conclusion", self.errors())

    def test_v06_connection_no_change(self):
        self.v6()["connections"][0]["after"] = self.v6()["connections"][0]["before"]
        self.assertIn("v06 CX-1: which conclusion it strengthens", self.errors())

    def test_v06_core_questions(self):
        self.v6()["core_questions"].pop()
        self.assertIn("v06: the core questions are not TD-Q1 .. TD-Q5", self.errors())

    def test_v06_report_silent(self):
        self.report8 = self.report8.replace("OP-3", "OP-x")
        self.assertIn("td-sigma-v0.6.md: does not name OP-3", self.errors())

    def test_v06_assumption_unreviewed(self):
        self.v6()["conditions"] = [c for c in self.v6()["conditions"] if c["assumption"] != "AS6-5"]
        self.assertIn("v06 AS6-5: no condition reviews it", self.errors())

    def test_v06_target_as_premise(self):
        self.v6()["correspondence"][2]["premises"].append("FA-1c")
        self.assertIn("v06 correspondence P3: FA-1c is a target used as a premise", self.errors())

    def test_v06_joint_missing(self):
        del self.v6()["joint"]
        self.assertIn("v06 level: a conditional explanation without joint satisfiability", self.errors())

    def test_v06_joint_partial(self):
        self.v6()["joint"]["conditions"].pop()
        self.assertIn("v06 joint: not all the conditions together", self.errors())

    def test_v06_overall_above_parts(self):
        for x in self.v6()["level"]["parts"]:
            if x["level"] == "CONDITIONAL_EXPLANATION":
                x["level"] = "MODEL_EXPLANATION"
        self.assertIn("v06 level: the overall level does not match the parts", self.errors())

    def test_v06_changed_not_scope(self):
        self.v6()["conditions"][0]["review"]["GROUND"]["status"] = "CHANGED"
        self.assertIn("v06 C-BACK GROUND: CHANGED applies only to SCOPE", self.errors())

    def test_v06_inference_unexplained(self):
        next(f for f in self.v6()["facts"] if f["id"] == "FA-1b")["inference_note"] = ""
        self.assertIn("v06 FA-1b: whether it is inferred from the outcome is not explained", self.errors())

    def test_v05_link_unused(self):
        self.reg["v05"]["links"][0]["iv"].append("IVSettled.reading_fun")
        self.assertIn("does not use IVSettled.reading_fun", self.errors())

    def test_v05_existence_dropped(self):
        self.reg["v05"]["scope"] = [x for x in self.reg["v05"]["scope"] if x["status"] != "CONDITION"]
        self.assertIn("the existence of a chain of acceptances is not kept as a condition", self.errors())

    def test_v05_s0_linked_unmerged(self):
        self.reg["v05"]["writer"]["s0"]["linked"] = "PROVED"
        self.assertIn("an unmerged S0 is not linked", self.errors())

    def test_v05_answered_with_premises(self):
        self.reg["v05"]["example"]["result"] = "ANSWERED"
        self.assertIn("an answer with premises is conditional", self.errors())

    def test_v05_jd_condition_claimed(self):
        next(x for x in self.reg["v05"]["jd_review"]["conditions"] if x["owner"] == "JD")["status"] = "MET"
        self.assertIn("a condition of JD's is with JD", self.errors())

    def test_v05_jd_without_review(self):
        del self.reg["v05"]["jd_review"]
        self.assertIn("done exactly when JD's pre-review is registered", self.errors())

    def test_v05_three_questions(self):
        self.reg["v05"]["core_questions"] = self.reg["v05"]["core_questions"][:3]
        self.assertIn("TD-Q1 .. TD-Q5", self.errors())

    def test_v05_dx2_counted(self):
        self.reg["v05"]["example"]["counted"] = True
        self.assertIn("not counted as an answered instance", self.errors())

    def test_v05_writer_source_accepted(self):
        self.reg["v05"]["writer"]["obligations"][1]["status"] = "ACCEPTED"
        self.assertIn("separate obligations", self.errors())

    def test_v05_native_missing(self):
        self.reg["v05"]["losses"][0]["native_ref"] = "LRSigma.nope"
        self.assertIn("the member's own explanation and its theorem are missing", self.errors())

    def test_v05_repro_incomplete(self):
        self.reg["v05"]["reproduce"] = [r for r in self.reg["v05"]["reproduce"] if "TSET" not in r]
        self.assertIn("not complete", self.errors())


if __name__ == "__main__":
    unittest.main()
