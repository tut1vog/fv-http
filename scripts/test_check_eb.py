#!/usr/bin/env python3
"""Tests of scripts/check-eb.py.  The defects of a bundle are data
(evidence/eb/round-1/fixtures/cases.json) and are run by check-eb.py itself;
here: the checks survive the removal of every candidate, malformed input is
refused and not a crash, the commitment binds, and a registry that is altered
is reported."""
import copy, glob, importlib.util, json, os, shutil, subprocess, sys, tempfile, unittest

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
                    self.assertTrue(errs or p[-1:] in {("commitment",), ("candidate_frozen_at",), ("text_sha256",), ("locator",), ("note",), ("encoding",), ("rule",)}
                                    or "encoding" in p or "parties" in p, (p, v))

    def test_commitment(self):
        n, m = "00" * 32, "01" * 32
        a = eb.commit("v", self.b["raw"], n)
        self.assertEqual(a, eb.commit("v", json.loads(json.dumps(self.b["raw"])), n))
        other = copy.deepcopy(self.b["raw"])
        other["facts"][0]["statement"] += "。"
        self.assertEqual(len({a, eb.commit("v", self.b["raw"], m), eb.commit("w", self.b["raw"], n), eb.commit("v", other, n)}), 4)

    def test_counts(self):
        """The chain E_apart <= E <= D <= N, and the two targets have the same N."""
        s = self.b["statistics"]
        for q in eb.TARGETS:
            self.assertTrue(s[q]["E_apart"] <= s[q]["E"] <= s[q]["D"] == s[q]["D_violated"] + s[q]["D_absent"] <= s[q]["N"])
            self.assertGreater(s[q]["D"] and s[q]["E"], 0)
        self.assertEqual(s["Q-END"]["N"], s["Q-CROSS"]["N"])
        self.assertLess(s["Q-CROSS"]["E"], s["Q-CROSS"]["D"])         # EU-4: a conclusion the premises do not settle
        self.assertEqual(eb.ratio(0, 0), "undefined")

    def test_empty(self):
        for k in self.b["raw"]:
            self.b["raw"][k] = []
        zero = dict.fromkeys(self.b["statistics"]["Q-END"], 0)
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

    def test_witness(self):
        self.assertIn("W-2 does not show", self.errors("benchmark-contract.json", lambda x: x["witnesses"][1]["shows"].update({"Q-CROSS": True})))

    def test_project_overclaims(self):
        def edit(x):
            next(a for a in x["project"]["assessment"] if a["claim"] == "IND-RESEARCH")["status"] = "HOLDS"
        self.assertIn("IND-RESEARCH is HOLDS", self.errors("roles.json", edit))


if __name__ == "__main__":
    unittest.main()
