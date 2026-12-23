#!/usr/bin/env python3
"""EB-II-B: how a claim of sufficient evidence is reviewed (EB21-EB30).

  eb_protocol.py                       checks the protocol, its synthetic models, the
                                       layers of the trial encoding, the results and the report
  eb_protocol.py --write               writes evidence/eb/round-3/results.json
  eb_protocol.py package SALT STAGE    the blinded material for a second coder on stdout; SALT is a
                                       file kept by the custodian, STAGE is 1 (segmentation) or 2 (coding)
  eb_protocol.py mapping SALT          item -> phenomenon, for the custodian only
  eb_protocol.py agreement A LA B LB   agreement of two codings, each a bundle and its layer

The rules are evidence/eb/round-3/protocol.json.  A layer (eb-layer/2) is laid
over a bundle of evidence/eb and leaves it unchanged: it says how certain each
fact is, why a target stays open, what is claimed about sufficiency and who
reviewed it.  Nothing here reads a candidate theory.

F stands for the premises of a unit, C for an added condition, Q for the
conclusion on a target.  A system is compatible with F if every premise holds
on it; the encoding lists some of them.
"""
import collections, copy, difflib, fractions, hashlib, itertools, json, math, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "scripts"))
import eb_pilot as pilot
import jd_eval as J

eb = pilot.checker()
load = pilot.load
DIR, DOC, GUIDE = "evidence/eb/round-3/", "docs/eb-ii-b-v1.md", "docs/eb-coding-guide.md"
ABOUT = set(eb.contract()["schema"]["enums"]["about"])
PARTS = {"main": "evidence/eb/round-2/trial-main.json", "controls": "evidence/eb/round-2/trial-controls.json"}
TEXT, MAYBE = str, (str, type(None))
ASSUMPTION = {"id": TEXT, "assumes": TEXT, "support": TEXT, "facts": [TEXT], "otherwise": MAYBE}
GRADE = {"certainty": TEXT, "ground": TEXT, "note": MAYBE}
RUN = {"id": TEXT, "w": list, "r": list, "assoc": list, "c?": bool}
FINDING = {"finding": TEXT, "why": TEXT}
LAYER = {                        # a list holds records of its one element, "*" stands for any name, "?" marks an optional field
    "schema": TEXT, "bundle": TEXT, "material": TEXT, "coder": TEXT, "read": {"*": {"at": TEXT, "text_sha256": TEXT}}, "hands": {"*": TEXT}, "facts": {"*": GRADE},
    "excerpts": [{"id": TEXT, "source": TEXT, "locator": TEXT, "quote": TEXT, "says": TEXT, "about": TEXT, **GRADE}],
    "terms": [{"id": TEXT, "unit": TEXT, "target": TEXT, "term": TEXT, "fact": TEXT, "definition": TEXT, "why": TEXT}],
    "existence": [{"unit": TEXT, "target": TEXT, "scope": TEXT, "execution": TEXT, "decision": MAYBE, "condition": MAYBE, "evidence": [TEXT], "result": TEXT, "why": TEXT}],
    "changes": [{"unit": TEXT, "target": TEXT, "rule": TEXT, "why": TEXT}],
    "reasons": [{"unit": TEXT, "target": TEXT, "reason": TEXT, "also": [TEXT], "evidence": [TEXT], "rule": MAYBE, "why": TEXT}],
    "claims": [{"id": TEXT, "unit": TEXT, "target": TEXT, "claim": TEXT, "argument": TEXT, "assumptions": [ASSUMPTION], "witness": [TEXT], "withdrawn": ({"at": TEXT, "why": TEXT}, type(None)),
                "reviews": [{"party": TEXT, "at": TEXT, "against": TEXT, "facts": [TEXT], "items": {"*": FINDING}}]}],
    "conditions": [{"id": TEXT, "unit": TEXT, "target": TEXT, "condition": TEXT, "about": TEXT, "changes": TEXT, "in_original": bool, "evidence": [TEXT], "coverage": TEXT, "argument": MAYBE,
                    "assumptions": [ASSUMPTION], "judged": {"*": {"ok": bool, "why": TEXT}},
                    "systems": [{"id": TEXT, "why": TEXT, "holds": {"*": bool}, "c?": bool, "complete?": dict, "runs": [RUN]}]}],
    "history": [{"at": TEXT, "event": TEXT, "bounds": {"*": [int]}, "why": TEXT}]}
WANT = {"VIOLATED": True, "ABSENT": False}


def shape(x, spec, at="layer"):
    """Where x is not of the form of spec.  No value is taken for another type: "false" is not False, True is not 1."""
    if isinstance(spec, tuple):
        return [] if any(not shape(x, t, at) for t in spec) else [f"{at}: of the wrong type"]
    if isinstance(spec, type):
        return [] if type(x) is spec and x != "" else [f"{at}: not a {spec.__name__}, or empty"]
    if isinstance(spec, list):
        return [e for i, y in enumerate(x) for e in shape(y, spec[0], f"{at}[{i}]")] if isinstance(x, list) else [f"{at}: not a list"]
    if not isinstance(x, dict):
        return [f"{at}: not a record"]
    if "*" in spec:
        return [e for k, y in x.items() for e in shape(y, spec["*"], f"{at}.{k}")]
    must, may = {k for k in spec if k[-1] != "?"}, {k[:-1] for k in spec if k[-1] == "?"}
    if not must <= set(x) <= must | may:
        return [f"{at}: not exactly the fields " + ", ".join(sorted(must))]
    return [e for k, y in x.items() for e in shape(y, spec.get(k, spec.get(k + "?")), f"{at}.{k}")]


PROTOCOL = load(DIR + "protocol.json")
RULES = ("schema", "certainty", "hand", "ground", "inference", "support", "duties", "findings", "existence")          # what a reviewer is asked to apply


def digest(x):
    return hashlib.sha256(eb.canonical(x)).hexdigest()


class Coding:
    """A bundle that passed scripts/check-eb.py, with its layer.  rules: the
    protocol it is coded by; more: what a later format says of a unit or source
    beyond these two (scripts/eb_bundle.py), which a review rests on as well."""

    def __init__(self, bundle, layer, rules=None, more=None):
        self.b, self.l, self.rules, self.more = bundle, layer, rules or PROTOCOL, more or {}
        self.ids = eb.raw_layer(eb.contract()["schema"], bundle["raw"], lambda *a: None)
        self.facts, self.units = self.ids["fact"], self.ids["unit"]
        self.excerpts = {x["id"]: x for x in layer["excerpts"]}

    def reviews(self, x):
        """The reviews of a claim that count: format 3 names those that do not (EB-F17)."""
        return [r for r in x["reviews"] if (x["unit"], x["target"], r["party"]) not in self.more.get("uncounted", ())]

    def partly(self, s):
        """Whether only a part of the source could be read (eb-method/1.1): its texts say
        what of them could be read, and none of them could be read in full."""
        ts = self.more.get(s, {}).get("texts", [])
        return bool(ts) and all(t["range"] is not None for t in ts) and not any(t["range"] == "FULL" for t in ts)

    def closure(self, fs):
        return eb.closure(self.facts, [f for f in fs if f in self.facts])

    def certainty(self, i):
        """Of a fact or an excerpt; an inference from a conjecture is a conjecture."""
        if i in self.excerpts:
            return self.excerpts[i]["certainty"]
        c = self.l["facts"][i]["certainty"]
        if c == "INFERENCE" and any(self.certainty(g) == "CONJECTURE" for g in self.facts[i]["derived_from"]):
            return "CONJECTURE"
        return c

    def ground(self, i):
        return (self.excerpts[i] if i in self.excerpts else self.l["facts"][i])["ground"]

    def family(self, i):
        s = self.excerpts[i]["source"] if i in self.excerpts else self.ids["report"][self.facts[i]["report"]]["source"]
        return self.ids["source"][s]["family"]

    def concluded(self, u, q):
        """The answer of the independent conclusion after RQ-26, or None."""
        v = WANT.get(u["conclusions"][q]["value"]) if u["scope"]["in"] else None
        return None if v and any((b["unit"], b["target"]) == (u["id"], q) and b["result"] != "KEEP" for b in self.l["existence"]) else v

    def direct(self, i, pre):
        """A direct statement among pre, or an inference all of whose grounds are.
        Whether the inference is right is for the reviewer (duty INFERENCES)."""
        if i in self.excerpts:
            return i in pre and self.certainty(i) == "DIRECT"
        return i in pre and (self.certainty(i) == "DIRECT" or self.certainty(i) == "INFERENCE" and all(self.direct(g, pre) for g in self.facts[i]["derived_from"]))

    def fits(self, u):
        return {s["id"]: s for s in J.admitted(eb.case(u))} if u["encoding"] else {}


# ---- the layer against its bundle (EB21-EB23, RQ-26, RV-4) ----------

def well_formed(P, c, say):
    """The layer has exactly its fields and speaks of this bundle; later checks rely on it."""
    l, errs = c.l, []
    bad = errs.append
    if l["bundle"] != c.b["version"] or l["material"] != digest(c.b["raw"]):
        bad("written for another version of the material")
    if l["coder"] not in c.b["assignments"].get("ENCODER_A", []) + c.b["assignments"].get("ENCODER_B", []):
        bad("its coder is not an encoder of the bundle")
    if set(l["facts"]) - set(c.facts) or set(l["read"]) - set(c.ids["source"]) or set(l["hands"]) - set(c.ids["source"]):
        bad("a fact or source that the bundle does not have")
    known, targets = set(c.facts) | set(c.excerpts), set(eb.TARGETS)
    for name in ("excerpts", "terms", "existence", "changes", "reasons", "claims", "conditions"):
        for x in l[name]:
            if x.get("unit", next(iter(c.units))) not in c.units or x.get("target", "Q-END") not in targets or not set(x.get("evidence", [])) <= known:
                bad(f"{name}: an unknown unit, target or piece of evidence")
            if "about" in x and x["about"] not in ABOUT:
                bad(f"{name}: {x['about']} is no kind of statement")
        ids = [x["id"] for x in l[name] if "id" in x]
        if len(set(ids)) != len(ids) or name == "excerpts" and set(ids) & set(c.facts):
            bad(f"{name}: an identifier used twice")
    if any(x["source"] not in c.ids["source"] for x in l["excerpts"]):
        bad("excerpts: an unknown source")
    if errs:
        for e in errs:
            say("LAYER", e)
        return False
    for x in c.excerpts.values():
        if x["source"] not in l["read"]:
            say("LAYER", f"{x['id']}: an excerpt comes from a text that was read")
    return True


def check_certainty(P, c, say):
    marks = {k: re.compile(r"\b(?:" + "|".join(v) + r")\b", re.I) for k, v in P["markers"].items()}
    for i, f in c.facts.items():
        x = c.l["facts"].get(i)
        if not x or x["certainty"] not in P["certainty"]:
            return say("CERTAINTY", f"{i}: no certainty")          # nothing below can be read
        if (x["certainty"] == "UNKNOWN") != (f["status"] == "UNKNOWN") or f["status"] == "STATED" and (x["certainty"] == "INFERENCE") != (f["origin"] == "INFERENCE"):
            say("CERTAINTY", f"{i}: {x['certainty']} does not fit its status and origin")
    for i, x in [*c.l["facts"].items(), *c.excerpts.items()]:
        cert, quote = x["certainty"], x["quote"] if "quote" in x else c.facts[i]["quote"] or ""
        if cert not in P["certainty"] or x["ground"] not in P["certainty"][cert]["ground"]:
            say("GROUND", f"{i}: {x['ground']} is no ground of {cert}")
        # the wording of the source decides, not the reader's confidence in it
        for k, m in marks.items():
            if (w := m.search(quote)) and cert in ("DIRECT", "GENERALISED") and cert != k and not x["note"]:
                say("CERTAINTY", f"{i}: {cert}, but the quotation says “{w[0]}” and no note explains it")
    for s in c.ids["source"]:
        if c.l["hands"].get(s) not in P["hand"]:
            say("GROUND", f"{s}: the source is not graded")
    for u in c.units.values():
        used = c.closure(u["premises"] + [f for x in u["conclusions"].values() for f in x["basis"]])
        if bad := sorted(f for f in used if c.certainty(f) == "CONJECTURE"):
            say("CONJECTURE_USED", f"{u['id']}: rests on the conjecture " + ", ".join(bad))


def short(c, u, q):
    """The target has no reviewed-ready sufficient evidence: undetermined, or decided and not certified."""
    return u["scope"]["in"] and (c.concluded(u, q) is None or eb.gap(u, q) is not None)


def check_reasons(P, c, say):
    n = collections.Counter((r["unit"], r["target"]) for r in c.l["reasons"])
    want = {(i, q) for i, u in c.units.items() for q in eb.TARGETS if short(c, u, q)}
    if set(n) != want or set(n.values()) - {1}:
        say("REASON", "not one reason for every open or uncertified target: " + ", ".join(" ".join(x) for x in sorted(set(n) ^ want | {k for k, v in n.items() if v > 1})))
    for r in c.l["reasons"]:
        who = f"{r['unit']} {r['target']}"
        if r["reason"] not in P["reasons"] or not set(r["also"]) <= set(P["reasons"]) - {r["reason"]}:
            say("REASON", f"{who}: an unknown reason, or the main one repeated")
            continue
        need = P["reasons"][r["reason"]]["needs"].split()
        unread = {c.ids["report"][x]["source"] for x in c.ids["phenomenon"][c.units[r["unit"]]["phenomenon"]]["reports"]}
        unread = unread - set(c.l["read"]) | {s for s in unread if c.partly(s)}
        ev = r["evidence"]
        if "read" in need and unread:                  # silence can be claimed only of a text that was read
            say("REASON", f"{who}: {r['reason']}, but nobody read " + ", ".join(sorted(unread)))
        if "unread" in need and not unread:
            say("REASON", f"{who}: every source was read")
        if "excerpt" in need and not set(ev) & set(c.excerpts) or "fact" in need and not set(ev) & set(c.facts) \
                or "conjecture" in need and not any(c.certainty(e) == "CONJECTURE" for e in ev) or "rule" in need and not r["rule"]:
            say("REASON", f"{who}: {r['reason']} needs " + ", ".join(need))


def check_existence(P, c, say):
    """RQ-26: that something can happen in a system is concluded only from a report
    that it did, for either target.  Q-END needs besides that the reader decided
    where the message ends; that this is missing says nothing on Q-CROSS."""
    E = P["existence"]
    n = collections.Counter((b["unit"], b["target"]) for b in c.l["existence"])
    said = {(i, q) for i, u in c.units.items() for q in eb.TARGETS if u["scope"]["in"] and u["conclusions"][q]["value"] == "VIOLATED"}
    if said - set(n) or set(n.values()) - {1}:
        say("EXISTENCE", "not one audit for " + ", ".join(" ".join(k) for k in sorted(said - set(n) | {k for k, v in n.items() if v > 1})))
    for b in c.l["existence"]:
        who, end = f"{b['unit']} {b['target']}", b["target"] == "Q-END"
        if b["execution"] not in E["execution"] or b["scope"] not in E["scope"] or (b["decision"] in E["decision"]) != end or not end and b["decision"] is not None or not b["evidence"]:
            say("EXISTENCE", f"{who}: an unknown value, no evidence, or a decision on ends where none is asked")
            continue
        if b["result"] != ("KEEP" if b["execution"] == "OBSERVED" and (not end or b["decision"] == "COMPLETED") else "UNDETERMINED"):
            say("EXISTENCE", f"{who}: {b['execution']} {b['decision'] or ''} does not lead to {b['result']}")
        if b["result"] == "KEEP" and (b["unit"], b["target"]) not in said:
            say("EXISTENCE", f"{who}: there is no positive conclusion to keep")
        if b["result"] == "KEEP" and (not any(c.ground(e) == "OBSERVED" for e in b["evidence"]) or any(c.certainty(e) in ("CONJECTURE", "UNKNOWN") for e in b["evidence"])):
            say("EXISTENCE", f"{who}: nothing in the evidence reports an observation, or part of it is a conjecture")
    gone = {(i, q) for i, q in said if c.concluded(c.units[i], q) is None}
    told = [(x["unit"], x["target"]) for x in c.l["changes"]]
    if set(told) != gone or len(told) != len(gone):
        say("EXISTENCE", "the registered changes are not those of the audit: " + ", ".join(" ".join(k) for k in sorted(set(told) ^ gone)))


def check_terms(P, c, say):
    """RV-4: a term counts through a definition of a source, and is counted apart from D."""
    for t in c.l["terms"]:
        u, f = c.units[t["unit"]], c.facts.get(t["fact"])
        if not f or f["status"] == "UNKNOWN" or t["term"].lower() not in (f["quote"] or "").lower() or t["definition"] not in (set(c.excerpts) | set(c.facts)) - {t["fact"]}:
            say("TERM", f"{t['id']}: the term is not in the quotation, or no other statement defines it")
        elif c.certainty(t["definition"]) in ("CONJECTURE", "UNKNOWN") or c.certainty(t["fact"]) == "CONJECTURE":
            say("TERM", f"{t['id']}: a conjecture defines nothing")
        if c.concluded(u, t["target"]) is not None:
            say("TERM", f"{t['id']}: the target has a direct conclusion already")


# ---- claims of sufficiency and their review (EB26) -------------------------

def against(c, x):
    """What a review of the claim is a review of (EB27): the unit, its facts with
    what they rest on, their sources as they were read, the excerpts used on this
    target, and the rules of the review.  Change any of it, and the review is void;
    a change elsewhere in the material leaves it standing."""
    u, q, l = copy.deepcopy(c.units[x["unit"]]), x["target"], c.l
    if u["coverage"]:
        u["coverage"].pop("reviews")
    here = lambda y: (y["unit"], y["target"]) == (x["unit"], q)
    cited = {e for name in ("existence", "reasons", "conditions") for y in l[name] if here(y) for e in y["evidence"]} | {e for t in l["terms"] if here(t) for e in (t["fact"], t["definition"])} \
        | {e for a in x["assumptions"] for e in a["facts"]}
    fs = sorted(c.closure([*u["premises"], *u["background"], *u["unknown"], *u["conclusions"][q]["basis"], *cited]))
    xs = sorted(cited & set(c.excerpts))
    reports = sorted({c.facts[f]["report"] for f in fs if c.facts[f]["report"]} | set(c.ids["phenomenon"][u["phenomenon"]]["reports"]))
    sources, todo = set(), [c.ids["report"][i]["source"] for i in reports] + [c.excerpts[e]["source"] for e in xs]
    while todo:
        if (s := todo.pop()) not in sources:
            sources.add(s)
            todo += [d["on"] for d in c.ids["source"][s]["dependencies"]]
    pick = lambda kind, key: [c.ids[kind][i] for i in sorted({c.facts[f][key] for f in fs if c.facts[f][key]})]
    return digest({"rules": {k: c.rules[k] for k in RULES}, "unit": u, "phenomenon": c.ids["phenomenon"][u["phenomenon"]],
                   "facts": [[c.facts[f], l["facts"][f]] for f in fs], "excerpts": [c.excerpts[e] for e in xs],
                   "systems": pick("system", "system"), "executions": pick("execution", "execution"), "reports": [c.ids["report"][i] for i in reports],
                   "sources": [[{k: v for k, v in c.ids["source"][s].items() if k != "exposures"}, l["read"].get(s), l["hands"].get(s)] for s in sorted(sources)],
                   "audit": [y for y in l["existence"] if here(y)], "terms": [t for t in l["terms"] if here(t)],
                   "claim": {k: v for k, v in x.items() if k not in ("reviews", "withdrawn")},
                   **({"more": [c.more[i] for i in (x["unit"], *sorted(sources)) if i in c.more]} if c.more else {})})


def to_check(c, x):
    """The facts whose faithfulness the reviewer answers for."""
    u = c.units[x["unit"]]
    return sorted(c.closure(u["premises"] + u["conclusions"][x["target"]]["basis"]))


def assumptions(P, c, x, pre, code, say):
    """Every assumption of a coverage argument is stated for this very system; a
    generalisation about a class of components leaves the exception open."""
    for a in x["assumptions"]:
        if a["support"] not in P["support"] or not set(a["facts"]) <= set(c.facts) | set(c.excerpts) or bool(a["facts"]) != (a["support"] != "NOT_STATED"):
            say(code, f"{x['id']} {a['id']}: support and facts do not fit")
        elif a["support"] != "STATED" or not all(c.direct(f, pre) for f in a["facts"]):
            say(code, f"{x['id']} {a['id']}: neither a direct statement among the premises nor an inference from such statements only")


def check_claims(P, c, say):
    seen = set()
    asg, ps = c.b["assignments"], {p["id"]: set(p["contexts"]) for p in c.b["parties"]}
    own = {p for r in ("ENCODER_A", "ENCODER_B", "CURATOR") for p in asg.get(r, [])}
    for x in c.l["claims"]:
        u, q, who = c.units[x["unit"]], x["target"], x["id"]
        if x["claim"] not in P["duties"] or (x["unit"], q) in seen:
            say("CLAIM", f"{who}: an unknown claim, or two on one target")
            continue
        seen.add((x["unit"], q))
        want, fit = c.concluded(u, q), c.fits(u)
        if want is None:
            say("CLAIM", f"{who}: no independent conclusion that the premises could be sufficient for")
        truth = {i: J.truth(s, J.QUESTIONS[q]) for i, s in fit.items()}
        if x["claim"] == "INSUFFICIENT":
            if len(set(x["witness"])) != 2 or {truth.get(i) for i in x["witness"]} != {True, False} or x["assumptions"]:
                say("CLAIM", f"{who}: needs two listed systems that satisfy every premise and answer differently")
        else:
            if x["witness"] or not fit or set(truth.values()) != {want}:
                say("CLAIM", f"{who}: the listed systems do not all give the conclusion, or there is none")
            if not u["coverage"] or u["coverage"]["status"] != "ARGUED":
                say("CLAIM", f"{who}: the encoding does not argue that it covers the compatible systems")
            if not x["assumptions"]:
                say("CLAIM", f"{who}: no assumption is listed; also “none beyond the premises” is one")
        assumptions(P, c, x, c.closure(u["premises"]), "CLAIM", say)
        for r in x["reviews"]:
            if set(r["items"]) != set(P["duties"][x["claim"]]["items"]) \
                    or not all(v["finding"] in P["findings"] for v in r["items"].values()) \
                    or r["against"] == against(c, x) and sorted(r["facts"]) != to_check(c, x):
                say("DUTY", f"{who}: the review of {r['party']} does not answer every item, or not for every fact")
            elif r["party"] not in ps or any(r["party"] == p or ps[r["party"]] & ps[p] for p in own):
                say("REVIEWER", f"{who}: {r['party']} is unknown, or not apart from the encoders and the curator")
        if len({r["party"] for r in x["reviews"]}) != len(x["reviews"]):
            say("REVIEWER", f"{who}: one party, two reviews")


def state(c, x):
    """What a claim is worth.  Without a complete and current review it is the encoder's judgement."""
    if x["withdrawn"]:
        return "WITHDRAWN"
    found = [{v["finding"] for v in r["items"].values()} for r in c.reviews(x) if r["against"] == against(c, x)]
    return "DISPUTED" if any("FAILS" in f for f in found) else "REVIEWED" if {"HOLDS"} in found else "JUDGEMENT"


# ---- conditional explanations (EB24, EB25) ---------------------------------

def restricted(s, by_run):
    """(member, system): whether the system satisfies C, and the system on the
    executions where C holds.  Member is None if no listed execution satisfies C
    and the list is not said to be complete."""
    if not by_run:
        return s["c"], s
    runs = [r for r in s["runs"] if r["c"]]
    return True if runs else False if s.get("complete") else None, {**s, "runs": runs}


def implied(xs):
    """The state of "every member has the property", xs being [(member, property)],
    each True, False or None if not known.  Only a certain member that certainly
    lacks the property refutes; what is not known can only leave it open."""
    xs = [(m, p) for m, p in xs if m is not False]
    return "EMPTY" if not xs else "NO" if (True, False) in xs else "YES" if set(xs) == {(True, True)} else "UNKNOWN"


def entailments(premises, want, systems, q, by_run):
    """The three questions, each by itself, over the systems listed.  An answer
    says nothing on systems that are not listed; that needs a coverage argument
    for each question."""
    F = [s for s in systems if all(s["holds"][p] is True for p in premises)]

    def right(s):
        t = J.truth(s, J.QUESTIONS[q])
        return None if t is None else t is want

    def always(s):
        cs = [r["c"] for r in s["runs"]] if by_run else [s["c"]]
        return False if False in cs else True if not by_run or s.get("complete") else None
    return {"F=>Q": implied([(True, right(s)) for s in F]), "F&C=>Q": implied([(m, right(r)) for m, r in (restricted(s, by_run) for s in F)]),
            "F=>C": implied([(True, always(s)) for s in F])}


def failures(c, x):
    """requirement -> what a program finds against it."""
    u, q, by_run = c.units[x["unit"]], x["target"], x["changes"] != "SYSTEMS"
    want, out = c.concluded(u, q), {}
    if not x["evidence"] or any(c.certainty(e) in ("CONJECTURE", "UNKNOWN") for e in x["evidence"]):
        out["GROUND"] = "no evidence, or only a conjecture"
    basis = c.closure(u["conclusions"][q]["basis"])
    quoted = lambda i: (c.excerpts[i] if i in c.excerpts else c.facts[i])["quote"] or ""
    leaks = [e for e in x["evidence"] if c.closure([e]) & basis or any(quoted(b) and quoted(b) in quoted(e) for b in basis)]
    met = [(s, r) for s in x["systems"] for m, r in [restricted(s, by_run)] if m]
    if leaks or x["about"] in eb.OUTCOMES:
        out["NON_CIRCULAR"] = "its evidence is that of the conclusion, or it states an outcome"
    elif not any(J.truth(r, J.QUESTIONS[q]) is (not want) for _, r in met):
        out["NON_CIRCULAR"] = "no system is known to satisfy C without the conclusion: C alone may give the result"
    if not any(all(s["holds"][p] for p in u["premises"]) for s, _ in met):
        out["SATISFIABLE"] = "no system is known to satisfy F and C"
    return out


def check_conditions(P, c, say):
    R = P["conditions"]["requirements"]
    for x in c.l["conditions"]:
        u, who, by_run = c.units[x["unit"]], x["id"], x["changes"] != "SYSTEMS"
        runs = [r for s in x["systems"] for r in s["runs"]]
        if x["changes"] not in P["conditions"]["changes"] or not all(set(s["holds"]) == set(u["premises"]) for s in x["systems"]) \
                or any(("c" in s) == by_run or not s["runs"] for s in x["systems"]) or any(("c" in r) != by_run for r in runs) or c.concluded(u, x["target"]) is None:
            say("CONDITION", f"{who}: C is a property of {'executions' if by_run else 'systems'}, given for each, on a unit with a conclusion")
            continue
        # identifiers, executions in D1, and a valid basis wherever a list of executions is called complete
        if bad := J.check_suite({"kind": "eb", "cases": [{"id": who, "scope": True, "premises": u["premises"], "labels": {}, "units": x["systems"]}]}):
            say("CONDITION", "; ".join(bad))
            continue
        if set(x["judged"]) != set(R):
            say("CONDITION", f"{who}: not every requirement is answered")
            continue
        for k, w in failures(c, x).items():
            if x["judged"][k]["ok"]:
                say("CONDITION", f"{who}: {k} is claimed, but {w}")
        if x["coverage"] not in ("ARGUED", "OPEN") or (x["coverage"] == "ARGUED") != bool(x["argument"] and x["assumptions"]):
            say("CONDITION", f"{who}: coverage is OPEN, or ARGUED with the argument and its assumptions")
        assumptions(P, c, x, c.closure(u["premises"]) | c.closure(x["evidence"]) | set(x["evidence"]), "CONDITION", say)


def conditional(c, x):
    """What a conditional explanation is worth to its encoder.  It never enters E."""
    u, by_run = c.units[x["unit"]], x["changes"] != "SYSTEMS"
    ent = entailments(u["premises"], c.concluded(u, x["target"]), x["systems"], x["target"], by_run)
    fails = sorted(k for k, v in x["judged"].items() if not v["ok"])
    cert = not fails and not x["in_original"] and ent["F&C=>Q"] == "YES" and x["coverage"] == "ARGUED"
    used = c.closure(u["premises"]) | set(x["evidence"])
    apart = cert and not {c.family(i) for i in used} & {c.family(i) for i in u["conclusions"][x["target"]]["basis"]}
    return {"id": x["id"], "unit": x["unit"], "target": x["target"], "changes": x["changes"], "in_original": x["in_original"],
            "entailments": ent, "fails": fails, "E_cond": cert, "E_cond_apart": apart}


# ---- the interval (EB27) ---------------------------------------------------

def bounds(c):
    """target -> [lower, upper, D]: the number of conclusions whose premises are
    sufficient lies between lower and upper as far as the reviews can be trusted."""
    st = {(x["unit"], x["target"]): (x["claim"], state(c, x)) for x in c.l["claims"]}
    out = {}
    for q in eb.TARGETS:
        D = [i for i, u in c.units.items() if c.concluded(u, q) is not None]
        n = collections.Counter(st.get((i, q)) for i in D)
        out[q] = [n["SUFFICIENT", "REVIEWED"], len(D) - n["INSUFFICIENT", "REVIEWED"], len(D)]
    return out


def legal(before, after, event):
    """Whether the event accounts for the change of [lower, upper, D] of one target."""
    (l, h, d), (l2, h2, d2) = before, after
    return 0 <= l2 <= h2 <= d2 and {"REVIEW": d2 == d and l2 >= l and h2 <= h, "DISAGREEMENT": d2 == d and l2 <= l and h2 >= h,
                                    "WITHDRAWAL": d2 <= d and l2 <= l and h2 - d2 >= h - d, "VERSION": True}.get(event, False)


def check_history(P, c, say):
    h, now = c.l["history"], bounds(c)
    if not h or any(len(b) != 3 for x in h for b in x["bounds"].values()) or any(x["event"] not in P["interval"]["events"] or not eb.is_date(x["at"]) or set(x["bounds"]) != set(eb.TARGETS) for x in h):
        return say("INTERVAL", "no history, or a malformed step")
    if h[-1]["bounds"] != now:
        say("INTERVAL", f"the last step is not what the reviews give: {now}")
    for a, b in zip(h, h[1:]):
        if a["at"] > b["at"] or not all(legal(a["bounds"][q], b["bounds"][q], b["event"]) for q in eb.TARGETS):
            say("INTERVAL", f"{b['at']} {b['event']} does not account for {a['bounds']} -> {b['bounds']}")


def joint(rows):
    """[lower, upper, D of both, D of either] for units of two codings.  rows:
    [((value, claim, state), the same of the other)], value None if undetermined."""
    has = lambda r, k: r[0] is not None and r[1:] == (k, "REVIEWED")
    either = [p for p in rows if any(r[0] is not None for r in p)]
    both = [p for p in either if p[0][0] is not None and p[0][0] == p[1][0]]
    return [sum(all(has(r, "SUFFICIENT") for r in p) for p in both),
            sum(not all(has(r, "INSUFFICIENT") for r in p if r[0] is not None) for p in either), len(both), len(either)]


def checked(P, b, l, more=None):
    """(the coding or None, [(code, what)]): the form first, since the rest relies on it."""
    if bad := shape(l, LAYER):
        return None, [("LAYER", w) for w in bad]
    c = Coding(b, l, P, more)
    return c, check_layer(P, c)


def check_layer(P, c):
    errs = []
    say = lambda code, what: errs.append((code, what))
    if c.l["schema"] != "eb-layer/2":
        return [("LAYER", "not of the form eb-layer/2")]
    if not well_formed(P, c, say):
        return errs
    check_certainty(P, c, say)
    if errs:
        return errs
    for f in (check_existence, check_reasons, check_terms, check_claims, check_conditions):
        f(P, c, say)
    if not errs:
        check_history(P, c, say)
    return errs


# ---- the second coding (EB28) ----------------------------------------------

def order(salt, sample=None):
    """The sample in the order of the custodian's salt: neither stratum nor control shows."""
    rank = lambda i: hashlib.sha256(salt + i.encode()).hexdigest()
    return sorted(sample or (i for i, _ in pilot.select(load(pilot.DIR + "selection.json"))), key=rank)


def package(salt, stage, pools=None, src=None, texts=None):
    """What a coder receives, from sources and quotations only: by default those
    of EVAL on the sample.  pools: phenomenon -> facts; src: source -> title and
    url; texts: source -> the archived text that the places refer to."""
    sample = pools and list(pools)
    pools = pools or {i: p["pool"] for i, p in pilot.material().items()}
    src = src or {s["id"]: s for s in load("evidence/eval/sources.json")["sources"]}
    sample = order(salt, sample)
    items = [(f"ITEM-{n:02}", pools[i]) for n, i in enumerate(sample, 1)]
    used = sorted({f["source"] for _, fs in items for f in fs}, key=lambda s: hashlib.sha256(salt + s.encode()).hexdigest())
    name = {s: f"TEXT-{n:02}" for n, s in enumerate(used, 1)}
    place = lambda fs: sorted({(name[f["source"]], f["locator"]) for f in fs})
    out = {"schema": "eb-package/1", "stage": stage, "guide": GUIDE, "texts": [{"id": name[s], "title": src[s]["title"], "address": src[s]["url"], **(texts[s] if texts else {})} for s in used]}
    if stage == 1:                                       # which reports belong together is the coder's own answer
        return {**out, "places": [{"text": t, "locator": p} for t, p in place([f for _, fs in items for f in fs])]}
    return {**out, "items": [{"id": i, "places": [{"text": t, "locator": p} for t, p in place(fs)],
                              "quotations": sorted(({"text": name[f["source"]], "locator": f["locator"], "quote": f["quote"]} for f in fs), key=lambda x: (x["text"], x["locator"], x["quote"]))} for i, fs in items]}


IDENTIFIER = re.compile(r"\b(?:EU|PHN|PH|FCT|F|CLM|RPT|SYS|SRC)-[\w-]*\d|\bS-(?:DEP|LEVEL|QUANT|UNDET|PART|RICH)|\b(?:VIOLATED|ABSENT|UNDETERMINED|SUFFICIENT|INSUFFICIENT|CONTROL)\b")
PACKAGE = {"top": {"schema", "stage", "guide", "texts"}, "text": {"id", "title", "address"}, "place": {"text", "locator"}, "item": {"id", "places", "quotations"}, "quotation": {"text", "locator", "quote"}}


def withheld():
    """The words of EVAL and of the first coding on the sample: none may reach the second coder."""
    out = set()
    for i, p in pilot.material().items():
        out |= {p.get("title")} | {f.get("statement") for f in p["pool"]}
    for f in PARTS.values():
        raw = load(f)["raw"]
        out |= {x["statement"] for x in raw["facts"]} | {x["title"] for x in raw["phenomena"]} | {x["about"] for x in raw["reports"]} | {s["why"] for u in raw["units"] for s in u["encoding"] or []}
    return {s for s in out if s and len(s) > 5}


def leaks(p, secret):
    """[(code, what)]: anything but sources, places and quotations."""
    out = []
    say = lambda w: out.append(("PACKAGE_LEAK", w))
    parts = [("text", x) for x in p.get("texts", [])] + [("place", x) for x in p.get("places", [])]
    for i in p.get("items", []):
        parts += [("item", i)] + [("place", x) for x in i.get("places", [])] + [("quotation", x) for x in i.get("quotations", [])]
    if set(p) != PACKAGE["top"] | {"places" if p.get("stage") == 1 else "items"} or any(set(x) - ({"sha256", "range"} if k == "text" else set()) != PACKAGE[k] for k, x in parts):
        say("a field that is not a source, a place or a quotation")
    free = [v for k, x in parts for f, v in x.items() if isinstance(v, str) and f != "quote"] + [p.get("guide", "")]
    for t in free + [x["quote"] for k, x in parts if k == "quotation" and "quote" in x]:
        if m := IDENTIFIER.search(t):
            say(f"an identifier or verdict of the first coding: {m[0]}")
        say_it = [s for s in secret if s in t]
        if say_it:
            say("words of EVAL or of the first coding: " + say_it[0])
    return out


def guide_leaks(text):
    """The guide teaches the rules with synthetic examples: no source, component or identifier of the sample."""
    names = {s["title"] for f in PARTS.values() for s in load(f)["raw"]["sources"]} | {"Netflix", "Bitbucket", "Varnish", "Apache", "Akamai", "Node.js", "llhttp", "IIS", "GitLab", "T-Mobile", "Netty", "Squid", "HDHunter", "Gudifu"}
    return sorted({n for n in names if n in text} | {m[0] for m in re.finditer(r"\b(?:EU|PHN|PH|FCT|F)-\d+\w*", text)})


# ---- agreement (EB29) ------------------------------------------------------

def binom_ci(k, n, a=0.05):
    """The exact (Clopper-Pearson) interval, or None without observations."""
    if not n:
        return None
    tail = lambda p, lo, hi: sum(math.comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(lo, hi))

    def solve(f):
        lo, hi = 0.0, 1.0
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if f(mid) else (lo, mid)
        return lo
    return [round(solve(lambda p: tail(p, k, n + 1) < a / 2) if k else 0.0, 3), round(solve(lambda p: tail(p, 0, k + 1) > a / 2) if k < n else 1.0, 3)]


def compare(pairs):
    """Raw counts first; kappa is undefined if chance alone would give full agreement."""
    n, k = len(pairs), sum(a == b for a, b in pairs)
    ca, cb = collections.Counter(a for a, _ in pairs), collections.Counter(b for _, b in pairs)
    e = sum(ca[x] * cb[x] for x in ca)                   # expected agreement, times n^2
    return {"n": n, "agree": k, "ci": binom_ci(k, n), "kappa": round((k * n - e) / (n * n - e), 3) if n and e != n * n else None}


def view(c):
    """What the comparison looks at.  Facts have a source and a quotation; units, the facts they use."""
    norm = lambda s: re.sub(r"\W+", " ", s.lower()).strip()
    src = lambda r: c.ids["source"][c.ids["report"][r]["source"]]["origin"]
    facts = [{"id": i, "at": src(f["report"]), "quote": norm(f["quote"]), "certainty": c.certainty(i), "about": f["about"], "asserts": f["asserts"]} for i, f in c.facts.items() if f["quote"]]
    why = {(r["unit"], r["target"]): r["reason"] for r in c.l["reasons"]}
    claim = {(x["unit"], x["target"]): (x["claim"], state(c, x)) for x in c.l["claims"]}
    units = []
    for i, u in c.units.items():
        fs = c.closure(u["premises"] + u["background"] + [f for x in u["conclusions"].values() for f in x["basis"]])
        units.append({"id": i, "item": c.more.get(i, {}).get("item"), "facts": fs, "scope": u["scope"]["in"], "value": {q: c.concluded(u, q) for q in eb.TARGETS},
                      "claim": {q: claim.get((i, q), ("NONE", None)) for q in eb.TARGETS}, "reason": {q: why.get((i, q)) for q in eb.TARGETS}})
    return {"facts": facts, "units": units}


def tiers(cand):
    """One rule for facts and for units, registered in protocol.json (agreement.alignment).
    cand: {(i, j): similarity}.  The most similar pairs first; among pairs of equal
    similarity one is taken only if neither side has another choice.  Otherwise the
    whole connected group is ambiguous and leaves the matching together.  Neither
    the order of the records nor which coding is the first plays a part.
    [(i, j)], [(the first side's, the second side's, their pairs)]"""
    pairs, groups, gone = [], [], (set(), set())
    for w in sorted(set(cand.values()), reverse=True):
        edges = {(i, j) for (i, j), v in cand.items() if v == w and i not in gone[0] and j not in gone[1]}
        while edges:
            part = {edges.pop()}
            while more := {e for e in edges if any(e[0] == f[0] or e[1] == f[1] for f in part)}:
                part |= more
                edges -= more
            left, right = {i for i, _ in part}, {j for _, j in part}
            gone[0].update(left), gone[1].update(right)
            if len(part) == 1:
                pairs += part
            else:
                groups.append((left, right, part))
    return pairs, groups


LIMIT = 5000                     # matchings of one comparison that are looked at; beyond, the range is not given


def largest(part):
    """The size of a largest matching of the pairs, by augmenting paths (EB-F15)."""
    nxt, mate = collections.defaultdict(list), {}
    for i, j in part:
        nxt[i].append(j)

    def grow(i, seen):
        for j in nxt[i]:
            if j not in seen:
                seen.add(j)
                if j not in mate or grow(mate[j], seen):
                    mate[j] = i
                    return True
        return False
    return sum(grow(i, set()) for i in nxt)


def matchings(part):
    """Every largest matching of the pairs, or None if there are more than LIMIT.
    A choice is followed only if the rest can still be completed, so each one
    leads to a matching, and whether the limit is met depends on their number alone."""
    out = []

    def go(rest, need, got):
        if not need:
            out.append(got)
        elif rest:
            i = min(a for a, _ in rest)
            for e in sorted(e for e in rest if e[0] == i):
                after = {f for f in rest if f[0] != i and f[1] != e[1]}
                if len(out) <= LIMIT and largest(after) == need - 1:
                    go(after, need - 1, got + [e])
            without = {f for f in rest if f[0] != i}
            if len(out) <= LIMIT and largest(without) == need:
                go(without, need, got)
    go(set(part), largest(part), [])
    return None if len(out) > LIMIT else out


def rate(k, n):
    return round(k / n, 3) if n else None


def align(a, b):
    """Facts of one source that share at least half of the shorter quotation.  Only
    source and quotation count: what the coders are compared on must not decide
    whom they are compared with."""
    cand = {}
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if x["at"] == y["at"]:
                m = difflib.SequenceMatcher(None, x["quote"], y["quote"], False).find_longest_match(0, len(x["quote"]), 0, len(y["quote"])).size
                if m and 2 * m >= min(len(x["quote"]), len(y["quote"])):
                    cand[i, j] = fractions.Fraction(m, max(len(x["quote"]), len(y["quote"])))
    return tiers(cand)


def align_units(a, b, fa, fb, facts):
    """Units by the facts they use, not by a name or place: coders cut the material
    by themselves, and one section of a source may report several phenomena.  Facts
    of one ambiguous group count as interchangeable.  If both were handed the same
    list of items (stage 2 of the protocol), the item is the partner."""
    if all(u.get("item") for u in a + b):
        return tiers({(i, j): 1 for i, x in enumerate(a) for j, y in enumerate(b) if x["item"] == y["item"]})
    pairs, groups = facts
    names = ({}, {})
    for n, (left, right) in enumerate([({i}, {j}) for i, j in pairs] + [g[:2] for g in groups]):
        names[0].update({fa[i]["id"]: n for i in left}), names[1].update({fb[j]["id"]: n for j in right})
    bag = lambda u, k: collections.Counter(names[k][f] for f in u["facts"] if f in names[k])
    cand = {}
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if k := (bag(x, 0) & bag(y, 1)).total():
                cand[i, j] = fractions.Fraction(k, max(len(x["facts"]), len(y["facts"])))
    return tiers(cand)


def ambiguous(groups):
    return {"groups": len(groups), "first": sum(len(g[0]) for g in groups), "second": sum(len(g[1]) for g in groups)}


def below(P, a, b, pairs):
    """The levels that rest on one alignment of the units."""
    common = [(a[i], b[j]) for i, j in pairs]
    out = {"UNIT": {"scope": compare([(x["scope"], y["scope"]) for x, y in common])}, "CONCLUSION": {}, "SUFFICIENCY": {}, "ATTRIBUTION": {}, "BOUNDS": {}}
    inside = [(x, y) for x, y in common if x["scope"] and y["scope"]]
    group = lambda r: P["reasons"][r]["group"]
    row, none = lambda z, q: (z["value"][q], *z["claim"][q]), (None, "NONE", None)
    for q in eb.TARGETS:
        out["CONCLUSION"][q] = compare([(x["value"][q], y["value"][q]) for x, y in inside])
        same = [(x, y) for x, y in inside if x["value"][q] is not None and x["value"][q] == y["value"][q]]
        out["SUFFICIENCY"][q] = {**compare([(x["claim"][q][0], y["claim"][q][0]) for x, y in same]), "dropped": len(inside) - len(same)}
        why = [(x["reason"][q], y["reason"][q]) for x, y in inside if x["reason"][q] and y["reason"][q]]
        out["ATTRIBUTION"][q] = {"group": compare([(group(x), group(y)) for x, y in why]), "reason": compare(why), "dropped": len(inside) - len(why)}
        # here nothing is dropped: a unit that only one coder has, or has in scope, counts for that coder
        alone = [(row(x, q), none) for i, x in enumerate(a) if i not in {i for i, _ in pairs}] + [(none, row(y, q)) for j, y in enumerate(b) if j not in {j for _, j in pairs}]
        out["BOUNDS"][q] = joint([(row(x, q), row(y, q)) for x, y in common] + alone)
    return out


def agreement(P, a, b):
    """The five levels, each on what the level above left in common.  Figures are of
    the records that have one possible partner; "range" is the least and greatest
    rate of agreement over every matching of the ambiguous ones, None if there are
    too many to look at."""
    facts = align(a["facts"], b["facts"])
    pairs, groups = facts
    choice = [matchings(g[2]) for g in groups]
    m, k, na, nb = len(pairs), sum(largest(g[2]) for g in groups), len(a["facts"]), len(b["facts"])
    level = {"aligned": m, "AMBIGUOUS_ALIGNMENT": {**ambiguous(groups), "pairs": k}, "only_first": na - m - ambiguous(groups)["first"], "only_second": nb - m - ambiguous(groups)["second"],
             "extraction": rate(2 * (m + k), na + nb)}
    for f in ("certainty", "about", "asserts"):
        res = compare([(a["facts"][i][f], b["facts"][j][f]) for i, j in pairs])
        ks = [[sum(a["facts"][i][f] == b["facts"][j][f] for i, j in x) for x in c] if c else None for c in choice]
        level[f] = {**res, "range": None if None in ks else [rate(res["agree"] + sum(map(g, ks)), m + k) for g in (min, max)]}
    out = {"FACT": level}
    pairs, groups = align_units(a["units"], b["units"], a["facts"], b["facts"], facts)
    choice = [matchings(g[2]) for g in groups]
    many = None in choice or math.prod(map(len, choice)) > LIMIT
    worlds = [] if many else [below(P, a["units"], b["units"], pairs + sum(c, [])) for c in itertools.product(*choice)]

    def spread(x, ys):
        """x with the range of every rate over the alignments ys."""
        if "agree" in x:
            rates = [rate(y["agree"], y["n"]) for y in ys]
            seen = [r for r in rates if r is not None]
            return {**x, "range": None if many or not seen else [min(seen), max(seen)]}
        return {k: spread(v, [y[k] for y in ys]) if isinstance(v, dict) else v for k, v in x.items()}
    out.update(spread(below(P, a["units"], b["units"], pairs), worlds))
    n = ambiguous(groups)
    out["UNIT"] = {"common": len(pairs), "AMBIGUOUS_ALIGNMENT": n, "only_first": len(a["units"]) - len(pairs) - n["first"], "only_second": len(b["units"]) - len(pairs) - n["second"], **out["UNIT"]}
    if worlds:                                           # the bounds must hold whichever alignment is the right one; if there are too many, all stay unmatched
        out["BOUNDS"] = {q: [f(w["BOUNDS"][q][i] for w in worlds) for i, f in enumerate((min, max, min, max))] for q in eb.TARGETS}
    return out


# ---- the synthetic models --------------------------------------------------

def model(P, m, base):
    """The result of one model of models.json."""
    if m["kind"] == "layer":                             # the base coding with edits; "$" values are filled in
        b, l = eb.edited(base[0], m.get("bundle", [])), eb.edited(base[1], m["edits"])
        if m.get("rebind"):                              # the coder looked at the new version; the reviews are as they were
            l["material"] = digest(b["raw"])
        for x in l["claims"]:
            for r in x["reviews"]:
                if r["against"] == "$NOW":
                    r["against"] = against(Coding(b, l), x)
                if r["facts"] == "$ALL":
                    r["facts"] = to_check(Coding(b, l), x)
        l = eb.edited(l, m.get("after", []))             # what changed once the reviews were there
        b = eb.edited(b, m.get("bundle_after", []))
        if m.get("rebind"):
            l["material"] = digest(b["raw"])
        c, errs = checked(P, b, l)
        out = {"codes": sorted({e for e, _ in errs})}
        if not errs:
            out.update(states={x["id"]: state(c, x) for x in l["claims"]}, bounds=bounds(c),
                       conditions={x["id"]: {k: v for k, v in conditional(c, x).items() if k in ("entailments", "fails", "E_cond", "E_cond_apart")} for x in l["conditions"]})
        return out
    if m["kind"] == "entailment":
        return entailments(m["premises"], m["want"], m["systems"], m["target"], m["by_run"])
    if m["kind"] == "interval":
        return legal(m["before"], m["after"], m["event"])
    if m["kind"] == "joint":
        return joint([tuple(tuple(r) for r in p) for p in m["rows"]])
    if m["kind"] == "package":
        return sorted({e for e, _ in leaks(eb.edited(package(b"synthetic", m["stage"]), m["edits"]), withheld())})
    if m["kind"] == "agreement":
        a = Coding(eb.edited(base[0], m["bundle"]) if m.get("both") else base[0], base[1])
        l = eb.edited(base[1], m["edits"])
        b = eb.edited(base[0], m["bundle"])
        l["material"] = digest(b["raw"])
        return agreement(P, view(a), view(Coding(b, l)))
    raise ValueError(m["kind"])


def models(P):
    M = load(DIR + "models.json")
    base = (load(M["base"]), M["layer"])
    base[1]["material"] = digest(base[0]["raw"])
    return [(m, model(P, m, base)) for m in M["models"]]


# ---- results, protocol and report ------------------------------------------

def shared(c, u, q):
    """OQ-11: the source families that a unit's premises and the basis of its conclusion have in common."""
    fam = lambda fs: eb.families(c.ids, fs)[1]
    return fam(c.closure(u["premises"])) & fam(u["conclusions"][q]["basis"])


def codings():
    return {part: Coding(load(f), load(DIR + f"layer-{part}.json")) for part, f in PARTS.items()}


def report(P, cs):
    out = {"schema": "eb-protocol-results/1", "parts": {}, "claims": [], "conditions": []}
    for part, c in cs.items():
        us, r = [u for u in c.units.values() if u["scope"]["in"]], {}
        cert = collections.Counter(x["certainty"] for x in c.l["facts"].values())
        r["certainty"] = {k: cert[k] for k in P["certainty"]}
        read = {s: s in c.l["read"] for s in c.ids["source"]}
        r["sources"] = {"read": sum(read.values()), "unread": len(read) - sum(read.values()), "hands": dict(sorted(collections.Counter(c.l["hands"].values()).items()))}
        b = bounds(c)
        for q in eb.TARGETS:
            D = [u for u in us if c.concluded(u, q) is not None]
            why = collections.Counter(P["reasons"][x["reason"]]["group"] for x in c.l["reasons"] if x["target"] == q)
            cond = [conditional(c, x) for x in c.l["conditions"] if x["target"] == q]
            st = collections.Counter((x["claim"], state(c, x)) for x in c.l["claims"] if x["target"] == q)
            r[q] = {"N": len(us), "D": len(D), "D_round2": sum(u["conclusions"][q]["value"] in WANT for u in us),
                    "D_term": sum(t["target"] == q for t in c.l["terms"]), "lower": b[q][0], "upper": b[q][1],
                    "claims": {f"{k}.{s}": st[k, s] for k in P["duties"] for s in P["claim_states"]},
                    "shared": dict(sorted(collections.Counter(f for u in D for f in shared(c, u, q)).items())), "same_source": sum(bool(shared(c, u, q)) for u in D),
                    "conditions": len(cond), "E_cond": sum(x["E_cond"] for x in cond), "E_cond_apart": sum(x["E_cond_apart"] for x in cond),
                    "reasons": {g: why[g] for g in P["reason_groups"]}}
            out["conditions"] += cond
        out["claims"] += [{"id": x["id"], "unit": x["unit"], "target": x["target"], "claim": x["claim"], "state": state(c, x), "against": against(c, x), "facts": to_check(c, x)} for x in c.l["claims"]]
        out["parts"][part] = r
    out["width"] = {str(n): binom_ci(n, n) for n in (9, 13, 16, 29, 59)}          # what full agreement on n units would show
    return out


def check_round_2(cs, say):
    """The layer leaves the accepted encoding alone and repeats its open questions."""
    r2 = load(pilot.DIR + "results.json")
    for part, c in cs.items():
        if c.b["statistics"] != r2["counts"][part]:
            say(f"{part}: the bundle is not the one of round 2")
    rows = {(x["unit"], x["target"]) for x in load(pilot.DIR + "review.json")["not_certified"]}
    if rows != {(r["unit"], r["target"]) for c in cs.values() for r in c.l["reasons"]}:
        say("reasons: not the targets that round 2 left uncertified")


def read_guide():
    with open(os.path.join(REPO, GUIDE), encoding="utf-8") as f:
        return f.read()


def run_checks():
    errs, P = [], PROTOCOL
    say = errs.append
    codes = {c["code"] for c in P["checks"]}
    with open(os.path.abspath(__file__), encoding="utf-8") as f:
        used = set(re.findall(r'(?:say\(|\[\(|append\(\()"([A-Z_]+)"', f.read()))
    if used != codes:
        say("protocol: the registered checks are not those of the program: " + ", ".join(sorted(used ^ codes)))
    if any(r["group"] not in P["reason_groups"] for r in P["reasons"].values()) or any(set(x["ground"]) - set(P["ground"]) for x in P["certainty"].values()):
        say("protocol: an unknown group or ground")
    hit, ms = set(), models(P)
    for m, got in ms:
        hit |= set(got if m["kind"] == "package" else got["codes"] if m["kind"] == "layer" else [])
        if got != m["expect"]:
            say(f"model {m['id']}: {json.dumps(got, ensure_ascii=False)}, expected {json.dumps(m['expect'], ensure_ascii=False)}")
    if codes - hit:
        say("models: no defect for " + ", ".join(sorted(codes - hit)))
    cs = codings()
    for part, c in cs.items():
        for code, what in [("LAYER", w) for w in shape(c.l, LAYER)] or check_layer(P, c):
            say(f"layer-{part}: {code}: {what}")
    if errs:
        return errs, None, P, ms
    check_round_2(cs, say)
    guide = guide_leaks(read_guide())
    if guide:
        say(f"{GUIDE}: names what a second coder should not see: " + ", ".join(guide))
    packs = [leaks(package(b"synthetic", s), withheld()) for s in (1, 2)]
    if any(packs):
        say("package: " + "; ".join(w for p in packs for _, w in p))
    now = {"G-01": not errs and not codes - hit, "G-02": not guide, "G-03": not any(packs), "G-04": any(m["kind"] == "agreement" for m, _ in ms) and not errs}
    for g in P["gates"]:
        if (g["by"] == "program") != (g["id"] in now) or g["by"] == "program" and g["met"] != now[g["id"]]:
            say(f"gate {g['id']}: registered as {g['met']}, found {now.get(g['id'])}")
    return errs, report(P, cs), P, ms


def numbers(P, r, ms):
    flat = {"models": len(ms), "checks": len(P["checks"]), "gates.met": sum(g["met"] for g in P["gates"]), "gates": len(P["gates"]),
            "claims": len(r["claims"]), "conditions": len(r["conditions"])}

    def walk(x, p):
        for k, v in x.items():
            walk(v, p + [k]) if isinstance(v, dict) else flat.__setitem__(".".join(p + [k]), v)
    walk(r["parts"], [])
    for n, (lo, _) in r["width"].items():
        flat[f"width.{n}"] = f"{100 * lo:.0f}%"
    return flat


def main(argv):
    if argv[:1] in (["package"], ["mapping"]) and len(argv) == (3 if argv[0] == "package" else 2):
        with open(argv[1], "rb") as f:
            salt = f.read()
        if len(salt) < 16:
            sys.exit("the salt has fewer than 16 bytes; it could be guessed")
        if argv[0] == "mapping":
            print(json.dumps({f"ITEM-{n:02}": i for n, i in enumerate(order(salt), 1)}, indent=1))
            return 0
        if argv[2] not in ("1", "2"):
            sys.exit(__doc__)
        p = package(salt, int(argv[2]))
        if bad := leaks(p, withheld()):
            sys.exit("\n".join(w for _, w in bad))
        print(json.dumps(p, ensure_ascii=False, indent=1))
        return 0
    if argv[:1] == ["agreement"] and len(argv) == 5:
        cs, errs = [], []
        for i in (1, 3):
            b, l = J.load(argv[i]), J.load(argv[i + 1])
            errs += [f"{argv[i]}: {e}: {w}" for e, w in eb.check_any(eb.contract(), b)[0]]
            if not errs:
                c, bad = checked(PROTOCOL, b, l)
                cs.append(c)
                errs += [f"{argv[i + 1]}: {e}: {w}" for e, w in bad]
        print("\n".join(errs) if errs else json.dumps(agreement(PROTOCOL, *map(view, cs)), ensure_ascii=False, indent=1))
        return int(bool(errs))
    if argv not in ([], ["--write"]):
        sys.exit(__doc__)
    errs, r, P, ms = run_checks()
    if r and argv:
        with open(os.path.join(REPO, DIR, "results.json"), "w", encoding="utf-8") as f:
            f.write(json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    elif r and load(DIR + "results.json") != r:
        errs.append("results.json is not what the layers give; run eb_protocol.py --write")
    if r:
        num = numbers(P, r, ms)
        with open(os.path.join(REPO, DOC), encoding="utf-8") as f:
            text = f.read()
        for k, v in re.findall(r"<!-- eb3:([\w.=>&-]+) -->(.*?)<!-- /eb3 -->", text):
            if str(num.get(k)) != v:
                errs.append(f"{DOC}: {k} is {num.get(k)}, not {v}")
        for i in [f"EB{k}" for k in range(21, 31)] + [c["code"] for c in P["checks"]] + [g["id"] for g in P["gates"]] + list(P["reasons"]) \
                + [x["id"] for x in r["conditions"]] + sorted({x["unit"] for x in r["claims"]}):
            if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", text):
                errs.append(f"{DOC}: does not name {i}")
    for e in errs:
        print("ERROR", e)
    if not errs:
        print(f"eb_protocol: {len(ms)} models, {len(r['claims'])} claims and {len(r['conditions'])} conditions follow the protocol; the results and the report agree")
    return int(bool(errs))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
