#!/usr/bin/env python3
"""Tests of scripts/check-eb.py.  The defects of a bundle are data
(evidence/eb/round-1/fixtures/cases.json) and are run by check-eb.py itself;
here: the checks survive the removal of every candidate, malformed input is
refused and not a crash, the commitment binds, and a registry that is altered
is reported."""
import copy, glob, importlib.util, itertools, json, os, shutil, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_eb", os.path.join(HERE, "check-eb.py"))
eb = importlib.util.module_from_spec(spec)
spec.loader.exec_module(eb)
VALID = eb.DIR + "fixtures/valid.json"


class Bundles(unittest.TestCase):
    def setUp(self):
        self.K, self.b = eb.contract(), eb.load(VALID)

    def codes(self, b=None):
        return {c for c, _ in eb.check_any(self.K, b or self.b)[0]}

    def test_fixtures(self):
        for c, got in eb.fixtures(self.K):
            with self.subTest(c["id"]):
                self.assertEqual(got, sorted(c["expect"]))

    def test_without_candidates(self):
        """Only the program, the two targets and the data of EB: same answer."""
        with tempfile.TemporaryDirectory() as d:
            for f in ["scripts/check-eb.py", "scripts/jd_eval.py"] + [os.path.relpath(f, eb.REPO) for f in glob.glob(eb.path(eb.DIR + "**/*.json"), recursive=True)]:
                os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
                shutil.copy(eb.path(f), os.path.join(d, f))
            run = lambda root: subprocess.run([sys.executable, os.path.join(root, "scripts/check-eb.py"), "--bundle", os.path.join(root, VALID)], capture_output=True, text=True)
            here, there = run(eb.REPO), run(d)
            self.assertEqual((there.returncode, there.stderr), (0, ""))
            self.assertEqual(here.stdout, there.stdout)

    def test_malformed(self):
        """Any value of the bundle replaced by one of another type: refused, no exception."""
        def paths(x, p=()):
            yield p
            for k, y in (x.items() if isinstance(x, dict) else enumerate(x) if isinstance(x, list) else ()):
                yield from paths(y, p + (k,))
        opened = eb.edited(self.b, eb.load(eb.DIR + "fixtures/cases.json")["shared"]["opened"])
        for base, p in [(self.b, p) for p in paths(self.b)] + [(opened, p) for p in paths(opened) if p[:1] == ("lifecycle",)]:
            for v in (None, 7, "x", [], {}, [None], {"x": 1}):
                b = copy.deepcopy(base)
                if p:
                    x = b
                    for k in p[:-1]:
                        x = x[k]
                    if type(x[p[-1]]) is type(v):
                        continue
                    x[p[-1]] = v
                else:
                    b = v
                with self.subTest(path=p, value=v):
                    errs, _ = eb.check_any(self.K, b)
                    self.assertTrue(errs or p[-1:] in {("commitment",), ("candidate_frozen_at",), ("text_sha256",), ("locator",), ("note",), ("encoding",), ("rule",), ("system",)}
                                    or "encoding" in p or "parties" in p, (p, v))

    def test_commitment(self):
        n, m = "00" * 32, "01" * 32
        a = eb.commit("v", self.b["raw"], n)
        self.assertEqual(a, eb.commit("v", json.loads(json.dumps(self.b["raw"])), n))
        other = copy.deepcopy(self.b["raw"])
        other["facts"][0]["statement"] += "。"
        self.assertEqual(len({a, eb.commit("v", self.b["raw"], m), eb.commit("w", self.b["raw"], n), eb.commit("v", other, n)}), 4)

    def test_counts(self):
        """The chain E_apart <= E_certified <= D <= N; the gaps add up; the two targets have the same N."""
        s = self.b["statistics"]
        for q in eb.TARGETS:
            self.assertTrue(s[q]["E_apart"] <= s[q]["E_certified"] <= s[q]["E_semantic_max_conditional"] <= s[q]["D"] == s[q]["D_violated"] + s[q]["D_absent"] <= s[q]["N"])
            self.assertGreater(s[q]["D"] and s[q]["E_certified"], 0)
            self.assertEqual(sum(s[q]["gap"].values()), s[q]["D"] - s[q]["E_certified"])
            self.assertEqual(sum(s[q]["open"].values()), s[q]["N"] - s[q]["D"])
        self.assertEqual(s["Q-END"]["N"], s["Q-CROSS"]["N"])
        self.assertLess(s["Q-CROSS"]["E_certified"], s["Q-CROSS"]["D"])         # EU-4: a conclusion the premises do not settle
        self.assertEqual(eb.ratio(0, 0), "undefined")

    def case(self, name):
        spec = eb.load(eb.DIR + "fixtures/cases.json")
        c = next(c for c in spec["cases"] if c["id"] == name)
        return eb.edited(self.b, [e for s in c.get("with", []) for e in spec["shared"][s]] + c["edits"])

    def test_gap(self):
        """EB-F04: what is missing from an encoding is not reported as missing from the facts."""
        for name, why, bound in [("gap-missing", "MISSING_ENCODING", 0), ("gap-open", "INCOMPLETE_COVERAGE", 0), ("gap-disputed", "UNRESOLVED", 0),
                                 ("gap-inconsistent", "INCONSISTENT_EVIDENCE", 0), ("gap-runs", "INCOMPLETE_COVERAGE", 0)]:
            with self.subTest(name):
                errs, n = eb.check_any(self.K, self.case(name))
                old, new = self.b["statistics"]["Q-CROSS"], n["Q-CROSS"]
                self.assertEqual(errs, [])
                self.assertEqual((new["gap"][why], new["E_certified"]), (1, old["E_certified"] - 1))
                self.assertEqual((new["N"], new["D"], new["E_semantic_max_conditional"]), (old["N"], old["D"], old["E_semantic_max_conditional"] - bound))

    def test_reviewed_bounds(self):
        """EB-F09: without a review the interval is [0, D]; a review moves only its own unit."""
        old, new = self.b["statistics"]["Q-CROSS"], eb.check_any(self.K, self.case("reviewed"))[1]["Q-CROSS"]
        self.assertEqual((old["E_semantic_min_reviewed"], old["E_semantic_max_reviewed"]), (0, old["D"]))
        self.assertEqual((new["E_semantic_min_reviewed"], new["E_semantic_max_reviewed"]), (1, old["D"] - 1))

    def test_exposure_order(self):
        """EB-F01: every order of every pair and triple of records gives the same answer, and the worst one."""
        for n in (1, 2, 3):
            for xs in itertools.combinations_with_replacement(eb.SEEN, n):
                got = set()
                for ys in itertools.permutations(xs):
                    b = self.case("ok-opened")
                    b["raw"]["sources"][2]["exposures"] = [{"party": "P-DES", "status": y, "basis": "合成"} for y in ys]
                    ids = eb.raw_layer(self.K["schema"], b["raw"], lambda *a: None)
                    got.add(tuple(eb.exposed(ids, b["assignments"])))
                with self.subTest(xs):
                    self.assertEqual(len(got), 1)
                    self.assertEqual(bool(got.pop()), set(xs) != {"ATTESTED_NONE"})

    def test_conflict_wherever_listed(self):
        """EB-F03: the list in which a contrary statement stands does not matter."""
        for where in (["background"], ["conclusions", "Q-CROSS", "basis"], ["conclusions", "Q-END", "basis"], ["premises"], None):
            b = copy.deepcopy(self.b)
            b["raw"]["facts"].append(dict(b["raw"]["facts"][0], id="FCT-20", asserts=False, quantifier="ALL_RUNS"))
            x = b["raw"]["units"][0]
            for k in where or []:
                x = x[k]
            if where:
                x.append("FCT-20")
            with self.subTest(where):
                self.assertIn("CONFLICT", self.codes(b))

    def test_standing(self):
        self.assertIn("synthetic rehearsal", eb.standing(self.case("ok-opened")))
        self.assertIn("claims generalisation", eb.standing(dict(self.case("ok-opened"), synthetic=False)))
        self.assertIn("no claim", eb.standing(dict(self.b, synthetic=False)))

    def test_empty(self):
        for k in self.b["raw"]:
            self.b["raw"][k] = []
        zero = {k: dict.fromkeys(v, 0) if isinstance(v, dict) else 0 for k, v in self.b["statistics"]["Q-END"].items()}
        self.b["statistics"] = {"units": 0, "out_of_domain": 0, "Q-CROSS": zero, "Q-END": dict(zero)}
        self.assertEqual(self.codes(), set())


class Contract(unittest.TestCase):
    """check_contract on registries altered in memory."""
    def errors(self, file=None, edit=None):
        load = eb.load

        def fake(p):
            x = copy.deepcopy(load(p))
            if p.endswith(file or "\0"):
                edit(x)
            return x
        eb.load = fake
        try:
            return "\n".join(eb.check_contract(eb.contract()))
        finally:
            eb.load = load

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_requirement_not_traced(self):
        self.assertIn("RQ-02 of JD or JDC is not traced", self.errors("eb/round-1/requirements.json", lambda x: x["requirements"].pop(1)))

    def test_requirement_changed_in_jd(self):
        self.assertIn("RQ-02: its text changed", self.errors("jd/round-1/requirements.json", lambda x: x["requirements"][1].update(statement="别的")))

    def test_quote_gone(self):
        self.assertIn("no longer says so", self.errors("eb/round-1/requirements.json", lambda x: x["requirements"][-1].update(quote="没有这句话")))

    def test_conflict_without_resolution(self):
        self.assertIn("says how it stands", self.errors("eb/round-1/requirements.json", lambda x: x["requirements"][-1].pop("resolution")))

    def test_check_not_registered(self):
        self.assertIn("LEAKED", self.errors("benchmark-contract.json", lambda x: x.update(checks=[c for c in x["checks"] if c["code"] != "LEAKED"])))

    def test_check_without_defect(self):
        self.assertIn("no defect for REUSED", self.errors("cases.json", lambda x: x.update(cases=[c for c in x["cases"] if "REUSED" not in c["expect"]])))

    def test_policy_without_basis(self):
        self.assertIn("a policy names its basis", self.errors("roles.json", lambda x: next(c for c in x["conditions"] if c["layer"] == "POLICY").pop("revise_when")))

    def test_witness(self):
        self.assertIn("W-2 does not show", self.errors("benchmark-contract.json", lambda x: x["witnesses"][1]["shows"].update({"Q-CROSS": True})))

    def test_project_overclaims(self):
        def edit(x):
            next(a for a in x["project"]["assessment"] if a["claim"] == "IND-RESEARCH")["status"] = "HOLDS"
        self.assertIn("IND-RESEARCH is HOLDS", self.errors("roles.json", edit))


if __name__ == "__main__":
    unittest.main()
