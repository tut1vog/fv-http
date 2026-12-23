#!/usr/bin/env python3
"""Tests of scripts/eb_bundle.py and scripts/eb_freeze.py: format 3 loses no check of the
earlier formats, and the registered analysis cannot be moved by what is left out."""
import copy, hashlib, json, os, random, subprocess, sys, tempfile, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_freeze as F

B, E, eb = F.B, F.E, F.eb


def coding():
    return eb.edited(F.synthetic()[0], F.load(F.DIR + "rehearsal.json")["spec"]["first"])


def places(x, at=()):
    yield at, x
    for k, v in x.items() if isinstance(x, dict) else enumerate(x) if isinstance(x, list) else []:
        yield from places(v, at + (k,))


def put(x, at, new):
    for k in at[:-1]:
        x = x[k]
    x[at[-1]] = new


class Migration(unittest.TestCase):
    def pairs(self):
        """(model, bundle, layer) of round 3, as its own program builds them."""
        M = E.load(E.DIR + "models.json")
        base = E.load(M["base"])
        base["raw"]["claims"] = []
        for m in M["models"]:
            if m["kind"] == "layer" and not m.get("after") and not m.get("bundle_after"):
                b, l = eb.edited(base, m.get("bundle", [])), eb.edited(M["layer"], m["edits"])
                if m["id"] != "x-version":
                    l["material"] = E.digest(b["raw"])
                yield m, b, l

    def test_no_defect_of_round_3_disappears(self):
        """A layer with an error has one in format 3, or cannot be written in it."""
        gone = []
        for m, b, l in self.pairs():
            reviewed = any(x["reviews"] for x in l["claims"])
            try:
                new = B.up(b, l)
            except (KeyError, StopIteration, TypeError, AttributeError):
                self.assertTrue(m["expect"]["codes"], m["id"])
                continue
            c, errs = B.check(new)
            if m["expect"]["codes"] and not errs:
                gone.append(m["id"])
            elif not m["expect"]["codes"] and not reviewed:                    # a review is of the older rules, so it does not carry over
                self.assertEqual(errs, [], m["id"])
                self.assertEqual(E.bounds(c), m["expect"]["bounds"])
        # one file cannot be laid over the wrong version; and an incomplete review of the older rules is void anyway
        self.assertEqual(gone, ["x-version", "x-duty-facts"])

    def test_no_defect_of_round_1_disappears(self):
        """The same for the bundles of round 1.  What vanishes was wrong in a field
        that format 3 does not have: support, origin, why, statistics, coverage.reviews.
        Its successors have defects of their own in models.json."""
        spec, layer = E.load(eb.DIR + "fixtures/cases.json"), E.load(E.DIR + "models.json")["layer"]
        base = {k: E.load(eb.DIR + "fixtures/" + f) for k, f in spec["bases"].items()}
        gone = set()
        for c in spec["cases"]:
            if "files" in c or not c["expect"] or c.get("private") or base[c["base"]].get("schema") != "eb-bundle/2":
                continue
            b = eb.edited(base[c["base"]], [e for s in c.get("with", []) for e in spec["shared"][s]] + c["edits"])
            try:
                b["raw"]["claims"] = []
                l = copy.deepcopy(layer)
                l["material"] = E.digest(b["raw"])
                new = B.up(b, l)
            except (KeyError, StopIteration, TypeError, AttributeError, IndexError):
                continue
            if not B.check(new)[1]:
                gone.add(c["id"])
        self.assertEqual(gone, {"support", "bare-inference", "no-reason", "wrong-count", "false-conflict", "self-review", "review-twice"})

    def test_round_trip_of_the_trial_encoding(self):
        errs = []
        F.check_migration(errs.append)
        self.assertEqual(errs, [])


class Form(unittest.TestCase):
    def test_a_value_of_another_type_is_an_error_not_a_crash(self):
        b, n = coding(), 0
        self.assertEqual(B.check(b)[1], [])
        free = {"note", "rule", "otherwise", "condition", "argument", "item", "cause_why", "version", "why", "title", "origin"}
        for at, old in list(places(b)):
            if not at or at[0] not in ("raw", "coding", "history", "contract", "version") or at[:2] == ("raw", "facts") and len(at) > 2 and at[2] > 4:
                continue
            for new in ("false", 1, None, [], {}):
                if type(new) is type(old):
                    continue
                put(b, at, new)
                errs = B.check(b)[1]
                if not errs:
                    self.assertTrue(at[-1] in free | {"commitment", "sufficiency", "extraction", "report", "system", "exhaustive", "encoding", "locator", "quote", "scope"} and (new is None or isinstance(new, str)), (at, new))
                put(b, at, old)
                n += 1
        self.assertGreater(n, 1000)

    def test_the_commitment_covers_everything_a_coder_hands_in(self):
        b, nonce = coding(), "ab" * 32
        seal = B.commit(b, nonce)
        for at, old in list(places(b)):
            if at and at[0] != "lifecycle" and not isinstance(old, (dict, list)):
                put(b, at, "another")
                self.assertNotEqual(B.commit(b, nonce), seal, at)
                put(b, at, old)
        self.assertEqual(B.commit(b, nonce), seal)


class Review(unittest.TestCase):
    def against(self, b, unit="EU-4"):
        two, lay, more = B.down(b)
        c = E.Coding(two, lay, B.rules(), more)
        return E.against(c, next(x for x in c.l["claims"] if x["unit"] == unit))

    def test_a_review_rests_on_the_texts_and_the_scope_of_its_unit_only(self):
        b = coding()
        was = self.against(b)
        at = {t["source"]: n for n, t in enumerate(b["raw"]["texts"])}
        for path, new, void in [(["texts", at["SRC-4"], "extraction"], "other", True), (["texts", at["SRC-4"], "range"], "PART", True), (["units", 3, "scope", "cause"], "BOTH", True),
                                (["texts", at["SRC-1"], "extraction"], "other", False), (["units", 0, "scope", "cause"], "BOTH", False)]:
            self.assertEqual(self.against(eb.edited(b, [[["raw", *path], new]])) != was, void, path)


class Texts(unittest.TestCase):
    def test_quotations_word_for_word(self):
        text = "The reader keeps\nthe rest, and ends the mes-\nsage early."
        for q, want in [("the reader keeps the rest", True), ("The reader … ends the message early", True), ("ends the message … the reader", False), ("the reader drops the rest", False)]:
            self.assertEqual(B.found(q, text), want, q)

    def test_quotations_are_found_by_the_hash_not_the_name_of_the_source(self):
        """EB-F21: a coder who names its sources itself loses no quotation."""
        b, texts = F.synthetic()
        by = {hashlib.sha256(v.encode()).hexdigest(): v for v in texts.values()}
        count = lambda x: sorted((k, n) for k, n, _ in B.faithful(x, by).values())
        before = count(b)
        self.assertTrue(before and all(k == n for k, n in before))
        renamed = copy.deepcopy(b)
        for t in renamed["raw"]["texts"]:
            t["source"] = "SRC-OWN-" + t["source"][4:]
        for s in renamed["raw"]["sources"]:
            s["id"] = "SRC-OWN-" + s["id"][4:]
        self.assertEqual(count(renamed), before)
        wrong = copy.deepcopy(b)
        wrong["raw"]["texts"][0]["sha256"] = "0" * 64                                        # a version that is not archived is not looked up
        self.assertLess(sum(n for _, n in count(wrong)), sum(n for _, n in before))

    def test_plain_text_of_a_page(self):
        self.assertEqual(B.plain(b"<html><script>x()</script><p>a &amp; b</p>\r\n\r\n<div>c</div></html>").strip(), "a & b\nc")


SALT = b"a salt for the tests"


def pair(grade="REHEARSAL"):
    """Two codings of all sixteen items, with some disagreement, as the grade asks for them."""
    spec = F.load(F.DIR + "rehearsal.json")["spec"]
    a = eb.edited(F.widened(coding(), F.synthetic()[1])[0], spec["wide"])
    ids, groups, number = [p["id"] for p in a["raw"]["phenomena"]], F.sample(), {i: n for n, i in F.numbered(SALT).items()}
    order = [p for p in ids if p not in spec["controls"]] + spec["controls"]
    stands = dict(zip(order, sorted(groups, key=lambda i: groups[i] == "CONTROL")))
    for p in a["raw"]["phenomena"]:
        p["item"] = number[stands[p["id"]]]
        p["dev_overlap"] = [] if grade == "REHEARSAL" else [stands[p["id"]]]
    a["coding"]["grade"] = grade
    if grade != "REHEARSAL":                             # a registered version that can be read whole stands for every text
        a.update(synthetic=False, dataset="EB-DEV", claims_asserted=[])
        klein = next(t for t in F.load(F.DIR + "texts.json")["texts"] if t["source"] == "SRC-KLEIN2020")
        for t in a["raw"]["texts"]:
            t.update(sha256=klein["sha256"], range="FULL")
    b = eb.edited(a, spec["second"])
    b["coding"]["labels"] = "ATTESTED_NONE"
    return restarted(a), restarted(b)


def restarted(b):
    """b with a history of one step, which fits its content."""
    b = copy.deepcopy(b)
    b["history"] = []
    return F.recount(b, "2026-01-10", "VERSION", "合成")


def without(b, items):
    b = copy.deepcopy(b)
    gone = {p["id"] for p in b["raw"]["phenomena"] if p["item"] in items}
    b["raw"]["units"] = [u for u in b["raw"]["units"] if u["phenomenon"] not in gone]
    b["raw"]["phenomena"] = [p for p in b["raw"]["phenomena"] if p["id"] not in gone]
    return restarted(b)


def reviewed(b, grade=None, party="P-REV"):
    """b with complete reviews of up to two claims, made in the given grade."""
    has = [u["id"] for u in b["raw"]["units"] if u["conclusions"]["Q-CROSS"]["sufficiency"]]
    for u in {"EU-1", "EU-4"} & set(has):
        b = F.signed(b, u, "Q-CROSS", party, "2026-01-12")
    for u in b["raw"]["units"]:
        for c in u["conclusions"].values():
            for r in (c["sufficiency"] or {"reviews": []})["reviews"]:
                r["grade"] = grade or b["coding"]["grade"]
    return restarted(b)


class Command(unittest.TestCase):
    """The registered analysis as it is run: files in, figures or a refusal out."""

    def run_on(self, a, b, grade="REHEARSAL", run=None, salt=SALT):
        with tempfile.TemporaryDirectory() as d:
            files = {"run": json.dumps(run or F.register(grade, SALT, "2026-01-01")).encode(), "salt": salt, "a": json.dumps(a).encode(), "b": json.dumps(b).encode()}
            for n, x in files.items():
                with open(os.path.join(d, n), "wb") as f:
                    f.write(x)
            p = subprocess.run([sys.executable, os.path.join(E.REPO, "scripts/eb_freeze.py"), "analyse", *(os.path.join(d, n) for n in files)], capture_output=True, text=True)
        self.assertEqual(p.stderr, "")
        return json.loads(p.stdout) if p.returncode == 0 else p.stdout

    def refused(self, why, *args, **kw):
        got = self.run_on(*args, **kw)
        self.assertIsInstance(got, str)
        self.assertIn(why, got)

    def denominators(self, got):
        for q in eb.TARGETS:
            self.assertEqual({g: x["n"] for g, x in got["primary"][q].items()}, {"ALL": 16, "MAIN": 12, "CONTROL": 4})
            self.assertEqual({g: sum(x["table"].values()) for g, x in got["primary"][q].items()}, {"ALL": 16, "MAIN": 12, "CONTROL": 4})

    def test_the_denominator_is_that_of_the_registration(self):
        a, b = pair()
        items = [p["item"] for p in a["raw"]["phenomena"]]
        self.denominators(full := self.run_on(a, b))
        for x, y, first, second in [(a, without(b, items[:1]), 0, 1), (without(a, items[:1]), b, 1, 0), (without(a, items[:3]), without(b, items[:3]), 3, 3),
                                    (without(a, items[6:]), without(b, items[6:]), 10, 10)]:
            self.denominators(got := self.run_on(x, y))
            self.assertEqual([len(got["missing"]["items"][k]) for k in ("first", "second", "both")], [first, second, min(first, second)])
            for q in eb.TARGETS:
                self.assertLess(got["primary"][q]["ALL"]["agree"], full["primary"][q]["ALL"]["agree"])
        same = eb.edited(a, [[["coding", "coder"], "P-ENB"]])
        cut = self.run_on(without(a, items[:1]), without(same, items[:1]))                 # perfect agreement on what is there
        self.assertEqual({q: cut["primary"][q]["ALL"]["agree"] for q in eb.TARGETS}, {q: 15 for q in eb.TARGETS})

    def test_item_numbers_blank_twice_unknown_or_of_another_phenomenon(self):
        a, b = pair()
        for which in (0, 1):
            for at, new, why in [(0, None, "without an item number"), (0, a["raw"]["phenomena"][1]["item"], "is used for 2 phenomena"), (0, "ITEM-17", "is not a registered item"), (0, "PH-39", "is not a registered item")]:
                two = [a, b]
                two[which] = eb.edited(two[which], [[["raw", "phenomena", at, "item"], new]])
                self.refused(why, *two)
        a, b = pair("DEVELOPMENT")
        x, y = (a["raw"]["phenomena"][n]["item"] for n in (0, 1))
        self.refused("is not the number of", eb.edited(a, [[["raw", "phenomena", 0, "item"], y], [["raw", "phenomena", 1, "item"], x]]), b, "DEVELOPMENT")

    def test_migrated_material_is_refused(self):
        m = F.load(B.MIGRATED["main"])
        for grade in B.rules()["grades"]:
            self.refused("migrated", m, m, grade)

    def test_the_registration_of_the_run(self):
        a, b = pair()
        self.refused("not of this salt", a, b, salt=b"another salt of the tests")
        for k, v in (("sample", "0" * 64), ("method", "eb-method/0")):
            self.refused("not of this salt", a, b, run={**F.register("REHEARSAL", SALT, "2026-01-01"), k: v})
        self.refused("eb-run/1", a, b, run={"items": {"ITEM-01": "PH-39"}})
        self.refused("but the run is", a, b, "DEVELOPMENT")
        self.refused("one coder", a, eb.edited(b, [[["coding", "coder"], "P-ENA"]]))

    def test_a_development_experiment_never_moves_the_interval(self):
        a, b = pair("DEVELOPMENT")
        same = eb.edited(a, [[["coding", "coder"], "P-ENB"]])
        for x, y in [(a, b), (a, same), (reviewed(a), reviewed(b)), (reviewed(a), reviewed(same)), (reviewed(a, "INDEPENDENT"), reviewed(same, "INDEPENDENT")), (reviewed(a, "REHEARSAL"), b)]:
            got = self.run_on(x, y, "DEVELOPMENT")
            self.assertEqual((got["sufficiency"]["formal"]["status"], got["sufficiency"]["formal"]["interval"]), ("UNCHANGED", F.on_record()))
            self.assertEqual(x["history"][-1]["bounds"]["Q-CROSS"][0], 0)                  # nor the interval that the coding itself registers
            self.denominators(got)
        self.assertEqual(F.on_record()["MAIN"], {"Q-CROSS": [0, 3, 3], "Q-END": [0, 3, 3]})
        got = self.run_on(reviewed(a), reviewed(same), "DEVELOPMENT")["sufficiency"]["diagnostic"]
        self.assertEqual((got["first"]["Q-CROSS"], got["joint"]["MAIN"]["Q-CROSS"][0]), ([1, 10, 11], 1))

    def test_an_independent_run_needs_its_conditions(self):
        a, b = pair("INDEPENDENT")
        got = self.run_on(reviewed(a), reviewed(eb.edited(a, [[["coding", "coder"], "P-ENB"]])), "INDEPENDENT")["sufficiency"]["formal"]
        self.assertEqual((got["status"], got["interval"]), ("UNCHANGED", F.on_record()))
        self.assertTrue({"G-09 is OPEN", "G-10 is OPEN", "G-11 is OPEN"} <= set(got["why"]))

    def test_the_readable_range_is_that_of_the_materials(self):
        """eb-method/1.1: a coding reads what materials.json says, no more and no less."""
        a, b = pair("DEVELOPMENT")
        texts = {t["source"]: t for t in F.load(F.DIR + "texts.json")["texts"]}
        got = self.run_on(a, b, "DEVELOPMENT")
        self.assertEqual({g: sum(v.values()) for g, v in got["coverage"].items()}, {"ALL": 16, "MAIN": 12, "CONTROL": 4})
        self.assertEqual(got["coverage"]["MAIN"], {"FULL": 6, "PART": 3, "NONE": 3})
        for source, range_, why in (("SRC-K2021", "FULL", "materials.json says BLOCKED"), ("SRC-K2022", "FULL", "materials.json says SECTIONS"), ("SRC-KLEIN2020", "PART", "materials.json says FULL")):
            x = eb.edited(a, [[["raw", "texts", 0, "sha256"], texts[source]["sha256"]], [["raw", "texts", 0, "range"], range_]])
            self.assertIn(why, " ".join(F.ranges(x)))
            self.refused(why, restarted(x), b, "DEVELOPMENT")
        x = eb.edited(a, [[["raw", "texts", 0, "sha256"], texts["SRC-K2022"]["sha256"]], [["raw", "texts", 0, "range"], "PART"]])
        cited = [f for f in x["raw"]["facts"] if f["report"] and next(r for r in x["raw"]["reports"] if r["id"] == f["report"])["text"] == x["raw"]["texts"][0]["id"]]
        self.assertTrue(cited)
        self.assertEqual(sorted(e.split(":")[0] for e in F.ranges(x)), sorted(f["id"] for f in cited))   # the synthetic places are no section of it
        section = F.materials()["SRC-K2022"]["sections"][0]
        for r in x["raw"]["reports"]:
            r["locator"] = section
        for f in x["raw"]["facts"]:
            f["locator"] = f["locator"] and section
        self.assertEqual(F.ranges(x), [])

    def test_an_unregistered_version_is_refused(self):
        """EB-F19: a text that texts.json does not register is not material, whatever its range."""
        a, b = pair("DEVELOPMENT")
        x = eb.edited(a, [[["raw", "texts", 0, "sha256"], "0" * 64]])
        self.assertIn("not a version registered", " ".join(F.ranges(x)))
        self.refused("not a version registered", restarted(x), b, "DEVELOPMENT")
        self.assertEqual(F.ranges(pair()[0]), [])                                         # the rehearsal keeps its synthetic texts
        x = eb.edited(a, [[["raw", "texts", 0, "sha256"], None], [["raw", "texts", 0, "source"], "SRC-HINDAWI2022"], [["raw", "texts", 0, "range"], "NONE"], [["coding", "read"], [t for t in a["coding"]["read"] if t != a["raw"]["texts"][0]["id"]]]])
        self.assertEqual([e for e in F.ranges(x) if e.startswith(a["raw"]["texts"][0]["id"] + ":")], [])  # a source that was not obtained has no version, and is read nowhere
        self.assertTrue(F.ranges(x))                                                       # but nothing may be cited from it

    def test_a_place_outside_the_sections_is_refused(self):
        """EB-F19: a fact or an excerpt cites only the sections that materials.json lists."""
        a, b = pair("DEVELOPMENT")
        texts = {t["source"]: t for t in F.load(F.DIR + "texts.json")["texts"]}
        section = F.materials()["SRC-K2022"]["sections"][0]
        x = copy.deepcopy(a)
        for t in x["raw"]["texts"]:
            t.update(sha256=texts["SRC-K2022"]["sha256"], range="PART")
        for r in x["raw"]["reports"]:
            r["locator"] = section
        for f in x["raw"]["facts"]:
            f["locator"] = f["locator"] and section
        for e in x["raw"]["excerpts"]:
            e["locator"] = section
        self.assertEqual(F.ranges(x), [])
        f = next(i for i, f in enumerate(x["raw"]["facts"]) if f["report"] and f["locator"])
        y = eb.edited(x, [[["raw", "facts", f, "locator"], "Gitlab"]])
        self.assertEqual(F.ranges(y), [f"{y['raw']['facts'][f]['id']}: cites Gitlab of {next(r['text'] for r in y['raw']['reports'] if r['id'] == y['raw']['facts'][f]['report'])}, which is not in the range of materials.json"])
        if x["raw"]["excerpts"]:
            y = eb.edited(x, [[["raw", "excerpts", 0, "locator"], "Gitlab"]])
            self.assertIn(x["raw"]["excerpts"][0]["id"] + ": cites Gitlab", " ".join(F.ranges(y)))
        r = next(r for r in x["raw"]["reports"] if any(f["report"] == r["id"] for f in x["raw"]["facts"]))
        r["locator"] = "Gitlab"                                                           # a report out of range may stand, but nothing is taken from it
        self.assertTrue(F.ranges(x))

    def test_the_domain_is_compared_with_the_record(self):
        a, b = pair("DEVELOPMENT")
        got = self.run_on(a, b, "DEVELOPMENT")["domain"]
        for k in ("first", "second"):
            for g, n in (("MAIN", 9), ("CONTROL", 4)):                                     # 9 and 4 in the domain at round 2
                step = sum(x["denominator"] for x in got["changes"][k] if F.sample()[F.numbered(SALT)[x["item"]]] == g)
                self.assertEqual(got[k][g], n + step)
            self.assertTrue(all(x["reason"] and x["after"]["ground"] for x in got["changes"][k]))


class Analysis(unittest.TestCase):
    def run_on(self, a, b, grade="REHEARSAL", freeze=None):
        ca, cb = B.check(a), B.check(b)
        self.assertEqual((ca[1], cb[1]), ([], []))
        return F.analyse(B.rules(), F.register(grade, SALT, "2026-01-01"), SALT, (ca[0], a), (cb[0], b), F=freeze)

    def test_leaving_out_an_item_never_raises_agreement(self):
        a, b = pair()
        full = self.run_on(a, b)
        for p in b["raw"]["phenomena"]:
            got = self.run_on(a, without(b, [p["item"]]))
            for q in eb.TARGETS:
                self.assertEqual(got["primary"][q]["ALL"]["n"], 16)
                self.assertLessEqual(got["primary"][q]["ALL"]["agree"], full["primary"][q]["ALL"]["agree"])
            self.assertEqual(got["missing"]["items"]["second"], [p["item"]])

    def test_order_and_exchange(self):
        a, b = pair()
        want, rnd = self.run_on(a, b), random.Random(37)
        for x in (a, b):
            for k in ("facts", "units", "phenomena", "reports"):
                rnd.shuffle(x["raw"][k])
        self.assertEqual(self.run_on(a, b), want)
        other = self.run_on(b, a)
        for q in eb.TARGETS:
            for k in ("n", "agree", "kappa", "ci"):
                self.assertEqual(other["primary"][q]["ALL"][k], want["primary"][q]["ALL"][k])
        self.assertEqual(other["sufficiency"]["diagnostic"]["joint"], want["sufficiency"]["diagnostic"]["joint"])

    def test_the_two_coders_need_the_same_texts(self):
        a, b = pair()
        self.assertTrue(self.run_on(a, b)["access"]["same_texts"])
        b["raw"]["texts"][4]["range"] = "PART"
        self.assertIn("did not read the same material", " ".join(F.refuse(F.register("REHEARSAL", SALT, "2026-01-01"), SALT, (a, b))))
        with self.assertRaises(ValueError):                                               # EB-F19: no comparison at all, not a comparison marked unequal
            self.run_on(a, b)

    def test_only_an_independent_review_moves_the_formal_interval(self):
        """With every condition of the freeze met, which the present file does not say."""
        met = F.load(F.DIR + "freeze.json")
        met["status"] = "FROZEN"
        for g in met["gates"]:
            g["state"] = "MET"
        a, _ = pair("INDEPENDENT")
        b = eb.edited(a, [[["coding", "coder"], "P-ENB"]])
        formal = lambda x, y: self.run_on(x, y, "INDEPENDENT", met)["sufficiency"]["formal"]
        got = formal(reviewed(a), reviewed(b))
        self.assertEqual((got["status"], got["interval"]["MAIN"]["Q-CROSS"]), ("COMPUTED", [1, 8, 9, 9]))
        got = formal(reviewed(a, "DEVELOPMENT"), reviewed(b, "DEVELOPMENT"))               # carried over from a development experiment
        self.assertEqual(got["interval"]["MAIN"]["Q-CROSS"], [0, 9, 9, 9])
        shared = eb.edited(b, [[["parties", n, "contexts"], ["ctx-P-ENA"]] for n, p in enumerate(b["parties"]) if p["id"] == "P-ENB"])
        for x, y, why in [(eb.edited(reviewed(a), [[["coding", "labels"], "EXPOSED"]]), b, "may have seen"), (a, shared, "coders are not apart")]:
            got = formal(x, y)
            self.assertEqual((got["status"], got["interval"]), ("UNCHANGED", F.on_record()))
            self.assertIn(why, " ".join(got["why"]))
        run = F.register("INDEPENDENT", SALT, "2026-02-01")
        self.assertIn("a review of 2026-01-12 is older than the run", F.dependent(run, (reviewed(a), b), met))
        self.assertEqual(F.dependent(F.register("INDEPENDENT", SALT, "2026-01-01"), (reviewed(a), b), met), [])

    def test_the_package_is_exactly_the_sample_under_the_registered_numbers(self):
        a, _ = pair("DEVELOPMENT")
        p, item = F.package(a, SALT, 2), F.numbered(SALT)
        self.assertEqual({i["id"] for i in p["items"]}, set(item))
        quotes = {x["dev_overlap"][0]: {f["quote"] for f in a["raw"]["facts"] if f["report"] in x["reports"] and f["quote"]} for x in a["raw"]["phenomena"]}
        for i in p["items"]:
            self.assertEqual({x["quote"] for x in i["quotations"]}, quotes[item[i["id"]]])
        with self.assertRaises(ValueError):
            F.package(without(a, ["ITEM-01"]), SALT, 2)


if __name__ == "__main__":
    unittest.main()
