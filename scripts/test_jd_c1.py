#!/usr/bin/env python3
"""Tests of scripts/jd_c1.py, on synthetic units; none of them comes from the sealed frame."""
import copy, json, os, sys, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import jd_c1 as C

SALT = "a" * 40
PRE = C.load("preregistration.json")
COMPS = {"CM-W1", "CM-W2", "CM-R1", "CM-R2", "CM-O1"}
PARAMS = {"PA-W2a": "p_strict", "PA-W2b": False, "PA-W2c": "t_base", "PA-W2d": "CfNone", "PA-R1": "strict"}
REAL = "TSL2D.l22_tprofiles"          # exists on the branch of #611; any existing name will do
REAL = REAL if C.defined(REAL) else "Spec.strict"


def rec(i, *aliases, cwe="CWE-444", **k):
    return dict({"id": i, "aliases": list(aliases), "database_specific": {"cwe_ids": [cwe]}}, **k)


def unit(i, scope="IN", component=None, reason=None, corr="EXACT"):
    return {"unit": f"U{i:02}", "key": f"K{i}", "component": component or f"c{i}", "scope": scope, "scope_reason": reason,
            "facts": ["f"], "Q_source": "q", "Q_formal": None if corr == "UNEXPRESSIBLE" else "Excess",
            "correspondence": corr, "correspondence_why": None if corr == "EXACT" else "why",
            "payload": [{"part": "p", "provenance": "SOURCE"}], "strata": {"devtype": "none"}}


def evidence(m):
    d = {"witness": [REAL]}
    if m in ("M2", "M3"):
        d.update(derivation=[REAL], requirements={k: {"status": "PASS", "why": "w"} for k in C.REQUIREMENTS})
    if m == "M3":
        d["dependence"] = [{"kind": "CONTRAST", "proved": "B<=>Q", "about": "TARGET", "theorem": REAL}]
    return d


def row(i, m=None, **k):
    el = {x: "DEFAULT" for x in C.ELEMENTS}
    r = {"unit": f"U{i:02}", "outcome": "INSTANTIATED", "writer": "CM-W2", "components": ["CM-W2", "CM-R1"],
         "parameters": dict(PARAMS), "elements": el, "missing": [], "primary_cause": None, "M": m, "E": "INSUFFICIENT", "derivation": evidence(m)}
    if m is None:
        r.update(outcome="UNDERDETERMINED", missing=["COMPONENT"], primary_cause="CATALOGUE", E=None, derivation={},
                 elements=dict(el, **{"IR-2": "OPEN"}), parameters=dict(PARAMS, **{"PA-W2b": "OPEN"}))
    if m == "M0":
        r["uncovered"] = "RESTATEMENT"
    return dict(r, **k)


UNITS = [unit(1), unit(2, "OUT", reason="RESPONSE"), unit(3), unit(4, component="c1"), unit(5)]
ROWS = [row(1, "M3"), row(3), row(4, "M0"), row(5)]


class Frame(unittest.TestCase):
    def test_aliases_join_and_exclusion_drops_the_group(self):
        frame, dropped = C.make_frame([rec("B", "CVE-1"), rec("A", "CVE-1"), rec("D", "CVE-2")], ["CVE-2"])
        self.assertEqual(([e["records"] for e in frame], dropped), ([["A", "B"]], 1))

    def test_inclusion(self):
        rule = {"cwe": "CWE-444"}
        self.assertTrue(C.matching(rec("A"), rule))
        self.assertFalse(C.matching(rec("A", withdrawn="2026"), rule))
        self.assertFalse(C.matching(rec("A", cwe="CWE-20"), rule))

    def test_draw_depends_on_the_salt_not_the_order(self):
        frame = [{"key": str(i)} for i in range(50)]
        self.assertEqual(C.draw(frame, SALT, 9), C.draw(frame[::-1], SALT, 9))
        self.assertNotEqual(C.draw(frame, SALT, 9), C.draw(frame, "b" * 40, 9))


class Draw(unittest.TestCase):
    def setUp(self):
        self.frame = [{"key": str(i)} for i in range(10)]
        self.pre = {"draw": {"n": 3}, "frame": {"frame_sha256": C.sha(C.canonical(self.frame))}}
        self.man = {"status": "FROZEN", "baseline": {"commit": SALT}}
        self.d = {"salt": SALT, "keys": C.draw(self.frame, SALT, 3),
                  "times": {"preregistration_locked": "2026-12-24T02:00Z", "c1_frozen": "2026-12-24T03:00Z", "drawn": "2026-12-24T03:10Z"}}

    def test_good(self):
        self.assertEqual(C.check_draw(self.pre, self.d, self.man, self.frame), [])

    def test_not_frozen_or_other_salt(self):
        self.assertTrue(C.check_draw(self.pre, self.d, dict(self.man, status="APPROVED"), self.frame))
        self.assertTrue(C.check_draw(self.pre, dict(self.d, salt="b" * 40), self.man, self.frame))

    def test_keys_without_the_frame_are_not_verified(self):          # JDC1-F04, first case of the review
        self.assertTrue(C.check_draw(self.pre, self.d, self.man, None))

    def test_other_keys(self):
        self.assertTrue(C.check_draw(self.pre, dict(self.d, keys=["9", "8", "7"]), self.man, self.frame))

    def test_order(self):
        t = dict(self.d["times"], preregistration_locked="2026-12-24T04:00Z")
        self.assertTrue(C.check_draw(self.pre, dict(self.d, times=t), self.man, self.frame))

    def test_lock_needs_a_commit(self):
        self.assertTrue(C.check_lock({}, PRE, have_git=False))
        self.assertEqual(C.check_lock({"preregistration_commit": SALT}, PRE, have_git=False), [])


class Statistics(unittest.TestCase):
    def test_underdetermined_stays_in_n(self):
        s = C.stats(UNITS, ROWS)["primary"]
        self.assertEqual((s["N"], s["I"], s["M"], s["UNDERDETERMINED"]), (4, 2, 1, 2))
        self.assertEqual((s["I/N"]["value"], s["M/I"]["value"], s["M/N"]["value"]), (0.5, 0.5, 0.25))

    def test_no_instance(self):
        self.assertIsNone(C.three([row(1), row(2)])["M/I"]["value"])

    def test_disputed_bounds_assign_no_level(self):          # JDC1-F05 ②
        d = C.stats(UNITS, [ROWS[0], row(3, disputed=True, primary_cause="DISPUTED", missing=[]), *ROWS[2:]])
        self.assertEqual(d["primary"]["I"], 2)
        self.assertEqual(d["disputed"]["I/N if instantiated"]["k"], 3)
        self.assertEqual((d["disputed"]["M/N lower"]["k"], d["disputed"]["M/N upper"]["k"]), (1, 2))

    def test_one_per_component(self):
        self.assertEqual(C.stats(UNITS, ROWS)["one_per_component"]["N"], 3)

    def test_interval(self):
        self.assertEqual(C.interval(0, 10), [0.0, 0.308])
        self.assertEqual(C.interval(5, 10), [0.187, 0.813])
        self.assertEqual(C.interval(10, 10), [0.692, 1.0])

    def test_finite_interval_is_narrower_and_exact_at_census(self):
        lo, hi = C.finite_interval(10, 40, 183)
        blo, bhi = C.interval(10, 40)
        self.assertTrue(blo <= lo and hi <= bhi)
        self.assertEqual(C.finite_interval(4, 10, 10), [0.4, 0.4])

    def test_kappa(self):
        k = C.kappa([("A", "A"), ("A", "B"), ("B", "B"), ("B", "B")])
        self.assertEqual((k["agree"], k["kappa"], k["table"]["A"]["B"]), (3, 0.5, 1))
        self.assertIsNone(C.kappa([("A", "A")] * 3)["kappa"])     # one category: not applicable

    def test_researcher_supplements_counted_apart(self):
        u = copy.deepcopy(UNITS)
        u[0]["payload"] = [{"part": "p", "provenance": "RESEARCHER", "why": "w"}]
        self.assertEqual(C.stats(u, ROWS)["researcher_supplemented"], {"N": 1, "I": 1, "M": 1})


class Assessments(unittest.TestCase):
    def bad(self, i, units=UNITS, **k):
        rows = copy.deepcopy(ROWS)
        rows[i].update(k)
        self.assertTrue(C.check_assess(PRE, units, rows, COMPS), k)

    def test_good(self):
        self.assertEqual(C.check_assess(PRE, UNITS, ROWS, COMPS), [])

    def test_unregistered_values_and_names(self):           # JDC1-F04, second case of the review
        self.bad(0, elements={k: "WHATEVER" for k in C.ELEMENTS})
        self.bad(0, derivation=dict(evidence("M3"), witness=["Nowhere.thm"]))
        self.bad(0, writer="CM-W3")                              # the fixed witness is not a candidate
        self.bad(0, components=["CM-X9"])

    def test_admission(self):
        self.bad(0, derivation=dict(evidence("M3"), dependence=[]))
        self.bad(0, derivation=dict(evidence("M3"), dependence=[{"kind": "IFF", "proved": "B=>Q", "about": "TARGET", "theorem": REAL}]))
        self.bad(0, derivation=dict(evidence("M2"), requirements={}))
        self.bad(0, M="M2", derivation=evidence("M1"))

    def test_not_exact_targets_cap_m(self):                  # JDC1-F02
        units = [unit(1, corr="PARTIAL"), *UNITS[1:]]
        self.bad(0, units=units)
        rows = [row(1, "M1", M_formal="M3", derivation_formal=evidence("M3")), *ROWS[1:]]
        self.assertEqual(C.check_assess(PRE, units, rows, COMPS), [])

    def test_defects(self):
        self.bad(0, elements=dict(ROWS[0]["elements"], **{"IR-1": "OPEN"}))
        self.bad(1, missing=[])
        self.bad(1, primary_cause=None)
        self.bad(1, M="M2")
        self.bad(1, missing=["OTHER"])
        self.bad(2, uncovered=None)
        self.assertTrue(C.check_assess(PRE, UNITS, ROWS[:-1], COMPS))      # a hard unit left out

    def test_disputed_state(self):                           # JDC1-F04, third case of the review
        rows = copy.deepcopy(ROWS)
        rows[1] = row(3, "M2", outcome="UNDERDETERMINED", disputed=True, primary_cause="DISPUTED", M=None, E=None, missing=[])
        self.assertEqual(C.check_assess(PRE, UNITS, rows, COMPS), [])
        rows[1]["primary_cause"] = "CATALOGUE"
        self.assertTrue(C.check_assess(PRE, UNITS, rows, COMPS))

    def test_scope(self):
        d = {"keys": [u["key"] for u in UNITS]}
        self.assertEqual(C.check_units(PRE, d, UNITS), [])
        self.assertTrue(C.check_units(PRE, d, UNITS[:-1]))
        self.assertTrue(C.check_units(PRE, d, [*UNITS[:-1], unit(5, "OUT", reason="HARD")]))
        self.assertTrue(C.check_units(PRE, d, [*UNITS[:-1], dict(unit(5), correspondence="PARTIAL")]))   # no reason
        self.assertTrue(C.check_units(PRE, d, [*UNITS[:-1], dict(unit(5), payload=[{"part": "p", "provenance": "RESEARCHER"}])]))


class Content(unittest.TestCase):                           # JDC1-F07, F08
    def test_parameters_follow_the_components(self):
        bad = lambda **k: C.check_assess(PRE, UNITS, [dict(ROWS[0], **k), *ROWS[1:]], COMPS)
        self.assertTrue(bad(parameters={}))
        self.assertTrue(bad(parameters=dict(PARAMS, **{"PA-R2": "x"})))
        self.assertTrue(bad(parameters=dict(PARAMS, **{"PA-W2a": "OPEN"})))
        self.assertTrue(bad(components=[], parameters={}))
        self.assertTrue(bad(writer="CM-W1"))                       # not among its components

    def test_missing_payload(self):
        units = copy.deepcopy(UNITS)
        units[0]["payload"] = []
        self.assertTrue(C.check_assess(PRE, units, ROWS, COMPS))
        rows = copy.deepcopy(ROWS)
        rows[0]["elements"]["IR-4"] = "NA"
        self.assertTrue(C.check_assess(PRE, units, rows, COMPS))   # NA needs its reason
        units[0]["payload_na_why"] = "no input is chosen"
        self.assertEqual(C.check_assess(PRE, units, rows, COMPS), [])

    def test_m_formal_needs_q_formal_and_evidence(self):
        units = [unit(1, corr="PARTIAL"), *UNITS[1:]]
        ok = [row(1, "M1", M_formal="M2", derivation_formal=evidence("M2")), *ROWS[1:]]
        self.assertEqual(C.check_assess(PRE, units, ok, COMPS), [])
        self.assertTrue(C.check_assess(PRE, units, [dict(ok[0], derivation_formal={}), *ROWS[1:]], COMPS))
        units = [unit(1, corr="UNEXPRESSIBLE"), *UNITS[1:]]
        self.assertTrue(C.check_assess(PRE, units, ok, COMPS))

    def test_content_disagreement_is_seen(self):
        a = copy.deepcopy(ROWS)
        b = copy.deepcopy(ROWS)
        b[0]["components"] = ["CM-W2", "CM-R2"]
        b[0]["parameters"] = dict(PARAMS, **{"PA-R2": "cl0_all"})
        d = C.disagreements(a, b)
        self.assertEqual(sorted(f for _, f in d), ["components", "param:PA-R2"])
        g = C.agreement(a, b)
        self.assertEqual((g["layer:outcome"]["agree"], g["layer:basis"]["agree"]), (4, 24))
        self.assertEqual(g["layer:content"]["agree"], g["layer:content"]["fields"] - 2)
        self.assertEqual(g["units_identical"], 3)
        b2 = copy.deepcopy(ROWS)
        b2[0]["parameters"] = dict(PARAMS, **{"PA-R1": "lenient"})
        self.assertEqual(C.disagreements(a, b2), [("U01", "param:PA-R1")])


class Round(unittest.TestCase):
    def setUp(self):
        self.td = copy.deepcopy(ROWS)
        self.jd = copy.deepcopy(ROWS)
        self.jd[1] = row(3, "M2")                                 # one disagreement on the outcome, and on IR-2
        self.nonce = {"TD": "01" * 16, "JD": "02" * 16}
        self.inst = {"TD": self.td, "JD": self.jd}
        self.commits = {p: {"sha256": C.commitment(self.inst[p], self.nonce[p]), "nonce": self.nonce[p],
                            "published": f"2026-12-24T0{i}:00Z", "opened": "2026-12-24T05:00Z"} for i, p in enumerate(("TD", "JD"), 1)}
        self.rulings = [{"unit": "U03", "field": "outcome", "ruling": "DISPUTED"},
                        {"unit": "U03", "field": "IR-2", "ruling": "DISPUTED"},
                        {"unit": "U03", "field": "param:PA-W2b", "ruling": "DISPUTED"}]
        self.final = copy.deepcopy(ROWS)
        self.final[1] = dict(row(3), disputed=True, primary_cause="DISPUTED", missing=[])

    def run_(self, **k):
        a = dict(commits=self.commits, inst=self.inst, rulings=self.rulings, rows=self.final, corrections=[])
        a.update(k)
        return C.check_round(PRE, UNITS, COMPS, a["commits"], a["inst"], a["rulings"], a["rows"], a["corrections"])

    def test_good(self):
        self.assertEqual(self.run_(), [])
        self.assertEqual(len(C.disagreements(self.td, self.jd)), 3)

    def test_commitment_and_order(self):
        c = copy.deepcopy(self.commits)
        c["JD"]["nonce"] = "03" * 16
        self.assertTrue(self.run_(commits=c))
        c = copy.deepcopy(self.commits)
        c["JD"]["published"] = "2026-12-24T06:00Z"
        self.assertTrue(self.run_(commits=c))

    def test_every_disagreement_ruled_and_followed(self):
        self.assertTrue(self.run_(rulings=self.rulings[:1]))
        r = [{"unit": "U03", "field": "outcome", "ruling": "JD", "rule": "PR-1"},
             {"unit": "U03", "field": "IR-2", "ruling": "JD", "rule": "IR-2"},
             {"unit": "U03", "field": "param:PA-W2b", "ruling": "JD", "rule": "IR-2"}]
        self.assertTrue(self.run_(rulings=r))                     # the final row still says disputed and open
        final = copy.deepcopy(self.final)
        final[1] = row(3, "M2")
        self.assertEqual(self.run_(rulings=r, rows=final), [])
        self.assertTrue(self.run_(rulings=[dict(x, rule=None) for x in r], rows=final))

    def test_agreed_values_are_kept(self):                  # JDC1-F06
        final = copy.deepcopy(self.final)
        final[0]["writer"] = "CM-W1"
        final[0]["components"] = ["CM-W1", "CM-R1"]
        final[0]["parameters"] = {"PA-W1a": True, "PA-W1b": "one_chunk", "PA-W1c": "ph", "PA-R1": "strict"}
        final[0]["elements"]["IR-3"] = "FACT"
        self.assertEqual(C.check_assess(PRE, UNITS, final, COMPS), [])       # valid on its own
        self.assertTrue(self.run_(rows=final))
        final = copy.deepcopy(self.final)
        final[0]["elements"]["IR-3"] = "FACT"
        fix = [{"unit": "U01", "field": "IR-3", "original": "DEFAULT", "corrected": "FACT", "why": "both misread PC-1"}]
        self.assertEqual(self.run_(rows=final, corrections=fix), [])
        self.assertTrue(self.run_(rows=final, corrections=[dict(fix[0], why="")]))
        self.assertTrue(self.run_(rows=final, corrections=[dict(fix[0], original="HYPOTHESIS")]))

    def test_agreement(self):
        a = C.agreement(self.td, self.jd)
        self.assertEqual((a["outcome"]["n"], a["outcome"]["agree"]), (4, 3))


class Registered(unittest.TestCase):
    def test_repository(self):
        self.assertEqual(C.check(), [])

    def test_missing_section(self):
        pre = copy.deepcopy(PRE)
        del pre["lock"]
        self.assertTrue(C.check_pre(pre))


if __name__ == "__main__":
    unittest.main()
