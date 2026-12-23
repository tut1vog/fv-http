#!/usr/bin/env python3
"""Tests of scripts/check-td.py: each defect put into the registries is reported."""
import copy, importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_td", os.path.join(HERE, "check-td.py"))
td = importlib.util.module_from_spec(spec)
spec.loader.exec_module(td)


class Defects(unittest.TestCase):
    def setUp(self):
        reg, self.template, self.docs = td.load()
        self.reg = copy.deepcopy(reg)

    def errors(self):
        return "\n".join(td.check(self.reg, self.template, self.docs)[0])

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_missing_field(self):
        self.reg["questions"][0]["refuted_by"] = ""
        self.assertIn("refuted_by is missing", self.errors())

    def test_unknown_theorem(self):
        self.reg["constraints"][0]["refs"].append("JCLocal.no_such_theorem")
        self.assertIn("no such theorem", self.errors())

    def test_class_differs_from_report(self):
        self.reg["assumptions"][0]["class"] = "RESEARCH_REQUIREMENT"
        self.assertIn("does not give its class", self.errors())

    def test_necessity_without_proof(self):
        self.reg["assumptions"][0]["class"] = "MATHEMATICAL_NECESSITY"
        self.assertIn("without a proof", self.errors())

    def test_unregistered_link(self):
        self.reg["directions"][0]["limited_by"].append("TC-99")
        self.assertIn("TC-99 is not registered", self.errors())

    def test_pending_needs_source(self):
        self.reg["constraints"][0]["pending"] = [{"ref": "JCLocal.no_such_theorem", "source": ""}]
        self.assertIn("names no source", self.errors())

    def test_claim_without_theorem(self):
        next(a for a in self.reg["assumptions"] if a.get("claims"))["claims"][0]["refs"] = []
        self.assertIn("a claim is PROVED", self.errors())

    def test_open_aspect(self):
        self.reg["quotient"][0]["refs"] = []
        self.assertIn("names its theorems", self.errors())

    def test_case_identifier(self):
        self.template += "\nPH-01\n"
        self.assertIn("case identifier", self.errors())

    def test_concept_field(self):
        self.reg["concepts"][0]["fields"]["C6"] = "NOT_APPLICABLE：无"
        self.assertIn("C6 cannot be NOT_APPLICABLE", self.errors())

    def test_concept_requirement(self):
        del self.reg["concepts"][1]["nondegeneracy"]["NG-7"]
        self.assertIn("nondegeneracy does not have exactly", self.errors())

    def test_concept_independence(self):
        self.reg["concepts"][0]["independence"]["参数"]["status"] = "CHECKED"
        self.assertIn("参数 needs a registered status", self.errors())

    def test_concept_modules(self):
        c = {"roots": ["A.x"], "modules": ["A"]}
        self.assertEqual(td.strays(c, lambda r: {"A.x", "NgxReq.y"}), ["NgxReq"])

    def test_level_condition(self):
        del self.reg["guarantee_levels"][2]["condition"]
        self.assertIn("GL-3: a level is PROVED", self.errors())

    def test_evidence_states(self):
        self.reg["evidence_states"].pop()
        self.assertIn("five of TD45", self.errors())

    def test_template_item(self):
        self.template = self.template.replace("## 8. 信息损失", "## 8. 其他")
        self.assertIn("eleven items", self.errors())

    def test_obligation_without_theorem(self):
        next(o for o in self.reg["obligations"] if o["status"] == "PARTIAL")["refs"] = []
        self.assertIn("an obligation is OPEN", self.errors())

    def test_concept_stale_name(self):
        self.reg["concepts"][0]["fields"]["C2"] += "（TDAlphaDef.no_such_definition）"
        self.assertIn("names TDAlphaDef.no_such_definition", self.errors())

    def test_concept_definition(self):
        self.reg["concepts"][0]["definition"] = "docs/td-iv-a-v1.md"
        self.assertIn("defined by the latest report", self.errors())

    def test_claim_status(self):
        self.reg["claims_status"][0]["evidence_level"] = "G-GUESS"
        self.assertIn("evidence level and direction", self.errors())

    def test_claim_open_named_proved(self):
        next(x for x in self.reg["claims_status"] if x["proof_status"] == "OPEN")["proof_status"] = "PROVED"
        self.assertIn("only a claim with its theorems", self.errors())

    def test_independence_condition(self):
        del self.reg["concepts"][0]["independence"]["定义"]["condition"]
        self.assertIn("CONDITIONAL without its condition", self.errors())

    def test_independence_obligation(self):
        del self.reg["concepts"][0]["independence"]["机制事实"]["obligation"]
        self.assertIn("OPEN without its remaining obligation", self.errors())

    def test_iv_status(self):
        self.reg["iv_obligations"][0]["status"] = "PROVED"
        self.assertIn("an obligation is PROVED without a remainder", self.errors())

    def test_reach_levels(self):
        self.reg["reach_levels"].pop()
        self.assertIn("four of TD64", self.errors())

    def test_manifest_hash(self):
        f = next(iter(self.reg["manifest"]["files"]))
        self.reg["manifest"]["files"][f] = "0" * 64
        self.assertIn("changed since the freeze", self.errors())

    def test_manifest_claim(self):
        self.reg["manifest"]["claims"].append("CS-11")
        self.assertIn("CS-11 is listed as PROVED", self.errors())

    def test_code_hash_raw_bytes(self):
        """TD-F41: whitespace inside a string, or in a comment, changes the hash."""
        import tempfile
        src = td.read("theories/TDAlpha.v")
        self.assertIn('"Host: a"', src)
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "theories"))
            for new in (src.replace('"Host: a"', '"Host:a"', 1), src.replace("(*", "(* ", 1), src + "\n"):
                with open(os.path.join(d, "theories/TDAlpha.v"), "w") as f:
                    f.write(new)
                self.assertNotEqual(td.code_hash("theories/TDAlpha.v", d), td.code_hash("theories/TDAlpha.v"))

    def test_manifest_missing_file(self):
        """TD-F41: a frozen file that is missing fails the check."""
        real = td.code_hash
        td.code_hash = lambda p, root=None: None if p.endswith("TDLayer.v") else real(p, root)
        try:
            self.assertIn("the frozen file theories/TDLayer.v is missing", self.errors())
        finally:
            td.code_hash = real

    def update(self, i):
        return next(x for x in self.reg["updates"] if x["id"] == i)

    def test_update_frozen_claim(self):
        """An update after the freeze leaves the claim as it was frozen."""
        next(x for x in self.reg["claims_status"] if x["id"] == "CS-38")["proof_status"] = "PROVED"
        self.assertIn("TU-02: CS-38 keeps its state at the freeze", self.errors())

    def test_update_obligation(self):
        self.update("TU-01")["after"] = "OPEN"
        self.assertIn("TU-01: TO-05 is registered as DONE, not OPEN", self.errors())

    def test_update_theorem(self):
        self.update("TU-02")["refs"] = ["docs/lr-v4.md"]
        self.assertIn("TU-02: a settled update has its theorem", self.errors())

    def test_fix_mapping(self):
        self.reg["fix_mapping"] = [x for x in self.reg["fix_mapping"] if "R1-F06" not in x["jdc"]]
        self.assertIn("TD-F21 to TD-F41", self.errors())


class Measurement(unittest.TestCase):
    GRAPH = {"TDContext.CtxW": {"TDContext.gans"}, "TDContext.gans": {"JDDomain.QCross", "JDDomain.QEnd"}}

    def closure(self, graph):
        def go(roots):
            seen, todo = set(), set(roots)
            while todo:
                seen |= todo
                todo = {y for x in todo for y in graph.get(x, ())} - seen
            return seen
        return go

    def test_clean(self):
        self.assertIsNone(td.measured(self.closure(self.GRAPH))[0])

    def test_roots_only(self):
        self.assertIn("does not follow", td.measured(lambda roots: set(roots))[0])

    def test_one_step_only(self):
        self.assertIn("does not follow", td.measured(lambda roots: set(roots) | {y for x in roots for y in self.GRAPH.get(x, ())})[0])

    def test_sees_everything(self):
        self.assertIn("where there is none", td.measured(lambda roots: set(roots) | td.FORBIDDEN)[0])

    def test_indirect_target(self):
        self.assertIn("TDJoint.joint rests on", td.measured(self.closure({**self.GRAPH, "TDJoint.joint": {"X.y"}, "X.y": {"JDDomain.qendb"}}))[0])


if __name__ == "__main__":
    unittest.main()
