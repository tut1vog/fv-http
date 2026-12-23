#!/usr/bin/env python3
"""Tests of scripts/eb_pilot.py: an altered encoding, sample, quotation or
review is reported."""
import copy, unittest
import eb_pilot as P


class Trial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = P.data()

    def errors(self, edit=lambda d: None):
        d = copy.deepcopy(self.data)
        edit(d)
        return "\n".join(P.check(d)[0])

    def test_clean(self):
        self.assertEqual(self.errors(), "")

    def test_sample(self):
        """12 phenomena and the 4 controls, each once; another salt draws others."""
        got = P.select(self.data["selection"])
        self.assertEqual((len(got), len(dict(got)), [s for _, s in got].count("CONTROL")), (16, 16, 4))
        self.assertNotEqual(got, P.select(dict(self.data["selection"], salt="x")))

    def test_other_sample(self):
        self.assertIn("not the sample", self.errors(lambda d: d["selection"].update(salt="x")))

    def test_quotation(self):
        self.assertIn("the quotation", self.errors(lambda d: next(f for f in d["main"]["raw"]["facts"] if f["quote"]).update(quote="not in the source")))

    def test_quotation_in_a_variant(self):
        """EB-F07: a fact that only a variant has is compared with its source too."""
        for v in range(2):
            for key, val in (("quote", "placeholder"), ("locator", "elsewhere"), ("report", "RPT-1"), ("id", "FCT-999")):
                def edit(d, v=v, key=key, val=val):
                    fact = [e[1] for e in d["review"]["variants"][v]["edits"] if e[0][-1] == "+" and isinstance(e[1], dict)][-1]
                    self.assertNotEqual(fact[key], val)
                    fact[key] = val
                with self.subTest(variant=v, field=key):
                    self.assertRegex(self.errors(edit), "the quotation|not from the pool")

    def test_variant_changes_more(self):
        """EB-F07: a variant changes what it registers and nothing else."""
        for path, val in ((["raw", "units", 0, "scope", "reason"], "x"), (["raw", "facts", 1, "statement"], "x"), (["raw", "sources", 0, "family"], "FAM-MU"), (["generalisation"], True)):
            for v in range(2):
                with self.subTest(path=path, variant=v):
                    self.assertIn("does not register", self.errors(lambda d: d["review"]["variants"][v]["edits"].append([path, val])))
        self.assertIn("not the registered ones", self.errors(lambda d: d["review"]["variants"][1]["units"].pop()))

    def test_excluded_system_keeps_nothing_open(self):
        """EB-F06, the reviewer's mutation: a system of EU-19 stops satisfying a premise."""
        def edit(d):
            u = next(u for u in d["main"]["raw"]["units"] if u["id"] == "EU-19")
            for s in u["encoding"]:
                if s["id"] != "reuse":
                    s["holds"][u["premises"][0]] = False
        eb, d = P.checker(), copy.deepcopy(self.data)
        edit(d)
        self.assertIn("UNKNOWN_RESOLVED", {c for c, _ in eb.check_any(eb.contract(), d["main"])[0]})

    def test_coverage_not_argued(self):
        self.assertIn("coverage is argued", self.errors(lambda d: next(u for u in d["main"]["raw"]["units"] if u["id"] == "EU-19")["coverage"].update(status="ARGUED")))

    def test_fact_dropped(self):
        self.assertIn("has a place", self.errors(lambda d: d["main"]["raw"]["units"][5]["background"].pop()))

    def test_overclaim(self):
        self.assertIn("asserts no independence", self.errors(lambda d: d["main"]["claims_asserted"].append("IND-RESEARCH")))

    def test_cause_missing(self):
        self.assertIn("one cause", self.errors(lambda d: d["review"]["not_certified"].pop()))

    def test_mapping(self):
        self.assertIn("fields of EVAL", self.errors(lambda d: d["mapping"]["rows"].pop()))
        self.assertIn("fields of EB", self.errors(lambda d: d["mapping"]["no_source"].pop()))

    def test_no_eval_label_in_the_encoding(self):
        """EVAL labels do not change a count: they appear in the comparison only."""
        load = P.load

        def other(p):
            x = load(p)
            if p.endswith("eval/benchmark.json"):
                for ph in x["phenomena"]:
                    ph["external"]["boundary"]["value"] = "no"
            return x
        stratum = P.select
        P.load, P.select = other, lambda rule, s=stratum(self.data["selection"]): s
        try:
            r = P.report(self.data)
        finally:
            P.load, P.select = load, stratum
        self.assertEqual(r["counts"], P.report(self.data)["counts"])


if __name__ == "__main__":
    unittest.main()
