#!/usr/bin/env python3
"""Checks of the evaluation benchmark EB (docs/eb-v1.md, EB01-EB10).

  check-eb.py                     the contract of round 1, its fixtures and every
                                  bundle under evidence/eb
  check-eb.py --bundle F [G ...]  these files as one set (a version and its published
                                  commitment, say); prints the counts of each bundle
  check-eb.py --bundle F --private
                                  the same for the custodian, away from the public
                                  repository: sealed content is not an error

A bundle is a version of a data set: the raw layer (sources, reports, facts,
phenomena, evaluation units), who did what, its life cycle and its counts.
The format is evidence/eb/round-1/evidence-schema.json; a field that is not in
it is refused.  Each error has a code, registered under "checks" in
benchmark-contract.json with the rule it enforces; scripts/test_check_eb.py
has a defect for every code.

A bundle is checked without any candidate: only the targets and the evidence
axis of scripts/jd_eval.py are used, no theory, no registry of candidates.
What a program cannot see is listed under "review" in the contract: above all
whether a fact renders its source, and whether an exposure record is true.
"""
import argparse, collections, copy, datetime, glob, hashlib, importlib.util, json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "scripts"))
import jd_eval as J

DIR, DOC = "evidence/eb/round-1/", "docs/eb-v1.md"
MARK = re.compile(r"<!-- eb:([\w.-]+) -->(.*?)<!-- /eb -->")
TARGETS = {"Q-CROSS": "TAKEN_ACROSS", "Q-END": "END_DIFFERS"}     # the proposition a conclusion must rest on
OUTCOMES = set(TARGETS.values()) | {"COUNT_DIFFERS", "ASSOCIATION", "CONSEQUENCE", "NOT_OBSERVED"}   # never premises
GAPS = ("MISSING_ENCODING", "INSUFFICIENT_FACTS", "INCOMPLETE_COVERAGE", "INCONSISTENT_EVIDENCE", "UNRESOLVED")   # D - E
SEEN = ("EXPOSED", "POSSIBLE", "ATTESTED_NONE")                   # the worst first
PUBLIC = {"OPENED", "DEVELOPMENT", "INVALIDATED"}                 # states in which held-out content may be public
# Names of the present candidates and of the modules of theories/.  The closed
# format is the real barrier; this finds candidate terms inside free text.
CANDIDATE = re.compile(r"\bProfile\s*v?\d|\bSD\s*v?\d|\bTD-?(?:α|β|[Aa]lpha|[Bb]eta)|\bT[₀₁₂]|\bT[0-2]\b|\bDS-0\d\b"
                       r"|\b(?:SD|P3|PES|TD|JC|JD|MT|DA|PC)[A-Z][A-Za-z0-9]*\.\w+|\bhopsi\b|\bHopSI\b")


def path(p):
    return os.path.join(REPO, p)


def load(p):
    return J.load(path(p))


def canonical(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def commit(version, raw, nonce):
    """The commitment to the content of a version.  The nonce is secret until
    the version is opened: the material is public research, so a bare hash
    could be found by guessing."""
    return hashlib.sha256(b"eb-commit/1\0" + bytes.fromhex(nonce) + canonical({"version": version, "raw": raw})).hexdigest()


def texts(x):
    return isinstance(x, list) and all(isinstance(y, str) for y in x)


def is_date(x):
    try:
        return isinstance(x, str) and len(x) == 10 and bool(datetime.date.fromisoformat(x))
    except ValueError:
        return False


def is_partial_date(x):
    """YYYY, YYYY-MM or YYYY-MM-DD: publications are often dated no better."""
    return isinstance(x, str) and re.fullmatch(r"\d{4}(-\d\d(-\d\d)?)?", x) is not None and is_date(x + "-01-01"[len(x) - 10 or 6:])


# ---- the format ------------------------------------------------------------

def fields(schema, kind, x, where, ids, say):
    """x is a record of this kind: exactly its fields, each of its type."""
    spec = schema["records"][kind]
    if not isinstance(x, dict):
        return say("FIELD", f"{where}: not a record")
    for k in sorted(set(x) - set(spec)):
        say("FIELD", f"{where}: {k} is not a field of {kind}")
    for k, f in spec.items():
        if k not in x:
            say("FIELD", f"{where}: {k} is missing")
            continue
        v, (t, _, arg), at = x[k], f["type"].partition(":"), f"{where}.{k}"
        if v is None:
            if not f.get("null"):
                say("FIELD", f"{at}: null")
            continue
        if t == "rec":
            fields(schema, arg, v, at, ids, say)
        elif t == "recs":
            if not isinstance(v, list):
                say("FIELD", f"{at}: not a list")
            else:
                for i, y in enumerate(v):
                    fields(schema, arg, y, f"{at}[{i}]", ids, say)
        elif t in ("refs", "texts"):
            if not isinstance(v, list) or not all(isinstance(y, str) and y for y in v) or len(set(v)) != len(v):
                say("FIELD", f"{at}: not a list of distinct identifiers")
            elif t == "refs":
                for y in v:
                    if y not in ids[arg]:
                        say("REF", f"{at}: no {arg} {y}")
        elif t == "ref":
            if not isinstance(v, str) or v not in ids[arg]:
                say("REF", f"{at}: no {arg} {v}")
        elif t == "enum":
            if not isinstance(v, str) or v not in schema["enums"][arg]:
                say("FIELD", f"{at}: {v} is not a value of {arg}")
        elif t in ("text", "id") and not (isinstance(v, str) and v.strip()) or t == "bool" and not isinstance(v, bool) \
                or t == "int" and not J.is_int(v) or t == "date" and not is_date(v) \
                or t == "pdate" and not is_partial_date(v):
            say("FIELD", f"{at}: not of type {t}")


def raw_layer(schema, raw, say):
    """The records by kind and identifier."""
    ids = {k: {} for k in schema["prefixes"]}
    if not isinstance(raw, dict) or set(raw) != set(schema["collections"]) or not all(isinstance(v, list) for v in raw.values()):
        say("FIELD", "raw: not exactly the lists " + ", ".join(schema["collections"]))
        return ids
    for name, kind in schema["collections"].items():
        for i, x in enumerate(raw[name]):
            n = x.get("id") if isinstance(x, dict) else None
            if not isinstance(n, str) or not re.fullmatch(schema["prefixes"][kind] + r"-[\w-]+", n):
                say("ID", f"{name}[{i}]: the identifier is not {schema['prefixes'][kind]}-…")
            elif n in ids[kind]:
                say("ID", f"{n}: used twice")
            else:
                ids[kind][n] = x
    for name, kind in schema["collections"].items():
        for i, x in enumerate(raw[name]):
            fields(schema, kind, x, x.get("id", f"{name}[{i}]") if isinstance(x, dict) else f"{name}[{i}]", ids, say)
    return ids


# ---- the evidence ----------------------------------------------------------

def closure(facts, start):
    """The facts, what they were inferred from, and what says the same."""
    same = collections.defaultdict(set)
    for f in facts.values():
        for g in f["restates"]:
            same[f["id"]].add(g)
            same[g].add(f["id"])
    seen, todo = set(), list(start)
    while todo:
        i = todo.pop()
        if i not in seen:
            seen.add(i)
            todo += list(facts[i]["derived_from"]) + list(same[i])
    return seen


def families(ids, fs):
    src = {ids["report"][ids["fact"][f]["report"]]["source"] for f in fs if ids["fact"][f]["report"]}
    return src, {ids["source"][s]["family"] for s in src}


def check_sources(ids, say):
    for s in ids["source"].values():
        if s["reading"] == "verified_text" and not s["text_sha256"]:
            say("SOURCE", f"{s['id']}: verified text without its hash")
        for d in s["dependencies"]:
            if ids["source"][d["on"]]["family"] != s["family"]:
                say("FAMILY", f"{s['id']} depends on {d['on']}, but is in another family")
        for p, n in collections.Counter(e["party"] for e in s["exposures"]).items():
            if n > 1:
                say("EXPOSURE", f"{s['id']}: {n} exposure records of {p}; one source and party, one record")


def check_facts(ids, say):
    for f in ids["fact"].values():
        i = f["id"]
        if f["status"] == "UNKNOWN":
            if f["asserts"] is not None or f["quantifier"] is not None or f["quote"] is not None:
                say("UNKNOWN_AS_FALSE", f"{i}: unknown, but it asserts something")
            continue
        if f["asserts"] is None or f["report"] is None or f["quantifier"] is None:
            say("FACT", f"{i}: stated without asserts, report or quantifier")
        if (f["quantifier"] == "THIS_RUN") != (f["execution"] is not None):
            say("FACT", f"{i}: a statement on one execution, and only such a one, names it")
        elif f["execution"] and f["system"] not in (None, ids["execution"][f["execution"]]["system"]):
            say("FACT", f"{i}: its execution is of another system")
        if f["origin"] == "SOURCE" and not (f["quote"] and f["locator"]):
            say("NO_QUOTE", f"{i}: a statement of the source without quotation and place")
        if (f["origin"] == "INFERENCE") != bool(f["derived_from"] and f["rule"]) or f["origin"] == "SOURCE" and f["derived_from"]:
            say("INFERENCE", f"{i}: an inference names what it is drawn from and why; a statement does not")
        if any(ids["fact"][g]["status"] == "UNKNOWN" for g in f["derived_from"]):
            say("UNKNOWN_USED", f"{i}: inferred from something unknown")


def relevant(ids, u):
    """Every fact that bears on the unit, wherever it is listed: premises,
    background, the bases of both targets, what its reports say on a target,
    what these were inferred from or restate, and what was inferred from them
    about a target."""
    facts, here = ids["fact"], set(ids["phenomenon"][u["phenomenon"]]["reports"])
    out = closure(facts, u["premises"] + u["background"] + [f for c in u["conclusions"].values() for f in c["basis"]]
                  + [f["id"] for f in facts.values() if f["report"] in here and f["about"] in TARGETS.values()])
    while more := [f["id"] for f in facts.values() if f["id"] not in out and f["about"] in TARGETS.values() and set(f["derived_from"]) & out]:
        out |= closure(facts, more)
    return out


def system_of(ids, f):
    return f["system"] or (ids["execution"][f["execution"]]["system"] if f["execution"] else None)


def same_system(a, b):
    """A statement that names no system may be about any."""
    return a is None or b is None or a == b


def clash(ids, f, g):
    """The two statements cannot both be true: one proposition, opposite
    answers, and scopes that meet.  "Some run does" and "some run does not", or
    two different executions, are compatible."""
    return f["about"] == g["about"] and f["asserts"] != g["asserts"] and same_system(system_of(ids, f), system_of(ids, g)) and \
        ("ALL_RUNS" in (f["quantifier"], g["quantifier"]) or f["quantifier"] == g["quantifier"] == "THIS_RUN" and f["execution"] == g["execution"])


def bears(ids, u, f):
    """The statement says something on the execution that the unit is about."""
    return f["quantifier"] == "ALL_RUNS" and same_system(system_of(ids, f), ids["execution"][u["execution"]]["system"]) \
        or f["quantifier"] == "THIS_RUN" and f["execution"] == u["execution"]


def check_conclusion(ids, u, q, c, rel, say):
    facts, who, one = ids["fact"], f"{u['id']} {q}", u["level"] == "EXECUTION"
    basis = [facts[f] for f in c["basis"]]
    src, fam = families(ids, c["basis"])
    if (c["support"]["sources"], c["support"]["families"]) != (len(src), len(fam)):
        say("SUPPORT", f"{who}: the basis has {len(src)} sources of {len(fam)} families")
    if any(f["status"] == "UNKNOWN" for f in basis):
        say("UNKNOWN_USED", f"{who}: an unknown fact as basis")
        return
    said = [f for i in sorted(rel) if (f := facts[i])["about"] == TARGETS[q] and f["status"] == "STATED" and (not one or bears(ids, u, f))]
    pairs = [(f["id"], g["id"]) for i, f in enumerate(said) for g in said[i + 1:] if clash(ids, f, g)]
    if c["value"] == "UNDETERMINED":
        if not c["why"]:
            say("BASIS", f"{who}: undetermined without a reason")
        elif c["why"] == "CONFLICTING" and not pairs:
            say("BASIS", f"{who}: undetermined for a conflict that no two statements have")
        return
    if c["why"]:
        say("BASIS", f"{who}: decided, with a reason for being undetermined")
    want = c["value"] == "VIOLATED"
    # only a statement on the target's own proposition decides it: not equal
    # numbers, not a failed search, not the other target, not a consequence
    if off := [f["id"] for f in basis if f["about"] != TARGETS[q]]:
        say("BASIS", f"{who}: the basis states something else: " + ", ".join(off))
    on = [f for f in basis if f["about"] == TARGETS[q] and f["asserts"] == want and (not one or bears(ids, u, f))]
    if not on:
        say("BASIS", f"{who}: no fact of the basis states {TARGETS[q]} = {want}" + " of this execution" * one)
    elif not any(f["origin"] == "SOURCE" for f in on):
        say("BASIS", f"{who}: rests on the encoder's inference only")
    if not one and not want and (c["exhaustive"] in (None, "BARE_ASSERTION") or on and not any(f["quantifier"] == "ALL_RUNS" for f in on)):
        say("NEGATIVE", f"{who}: a negative conclusion on a system needs a statement on every run, and its ground")
    # one violation anywhere refutes "never", also one of another system of the phenomenon
    against = [f["id"] for f in said if f["asserts"] != want] if one or not want else []
    if pairs or against:
        say("CONFLICT", f"{who}: the sources contradict each other or the conclusion ({', '.join(sorted({i for p in pairs for i in p} | set(against)))}); it is undetermined")


def check_unit(ids, u, say):
    facts, i = ids["fact"], u["id"]
    pre, used = closure(facts, u["premises"]), {f for c in u["conclusions"].values() for f in c["basis"]}
    if pre & closure(facts, used):
        say("OVERLAP", f"{i}: premises and basis share " + ", ".join(sorted(pre & closure(facts, used))))
    for f in sorted(pre):
        if facts[f]["about"] in OUTCOMES or facts[f]["mixed"]:
            say("OUTCOME_PREMISE", f"{i}: {f} states an outcome, or cannot be split; it is no premise")
        if facts[f]["status"] == "UNKNOWN":
            say("UNKNOWN_USED", f"{i}: an unknown fact as premise")
    for f in u["unknown"]:
        if facts[f]["status"] != "UNKNOWN":
            say("FACT", f"{i}: {f} is stated, but listed as unknown")
    here = set(ids["phenomenon"][u["phenomenon"]]["reports"])
    listed = lambda f: f["id"] in pre | set(u["background"]) | {b for q, c in u["conclusions"].items() if TARGETS[q] == f["about"] for b in c["basis"]}
    lost = [f["id"] for f in facts.values() if f["report"] in here and f["status"] == "STATED" and f["about"] in TARGETS.values() and not listed(f)]
    if lost:
        say("OMITTED", f"{i}: its reports also state " + ", ".join(lost))
    if (u["level"] == "EXECUTION") != (u["execution"] is not None):
        return say("LEVEL", f"{i}: a unit on one execution, and only such a one, names it")
    rel = relevant(ids, u)
    for q, c in u["conclusions"].items():
        check_conclusion(ids, u, q, c, rel, say)


def case(u):
    """The unit as a case of scripts/jd_eval.py: its labels are the decided conclusions."""
    return {"id": u["id"], "scope": u["scope"]["in"], "premises": u["premises"],
            "label_facts": sorted({f for c in u["conclusions"].values() for f in c["basis"]}),
            "labels": {q: c["value"] == "VIOLATED" for q, c in u["conclusions"].items() if c["value"] != "UNDETERMINED"},
            "units": u["encoding"]}


def check_encoding(ids, say):
    """The compatible systems are a well-formed JD suite and leave open what the sources leave open."""
    ok = True
    for u in ids["unit"].values():
        if (u["encoding"] is None) != (u["coverage"] is None):
            say("ENCODING", f"{u['id']}: an encoding, and only an encoding, says how far it covers the compatible systems")
            ok = False
            continue
        if u["encoding"] is None:
            continue
        try:
            why = J.check_suite({"kind": "eb", "cases": [case(u)]})
        except (TypeError, AttributeError, KeyError) as e:
            why = [f"{u['id']}: {e}"]
        for w in why:
            say("ENCODING", w)
        if why:
            ok = False
            continue
        if u["level"] == "EXECUTION" and any(len(s["runs"]) != 1 for s in u["encoding"]):
            say("ENCODING", f"{u['id']}: about one execution, with a system of several")
        # the systems that the evaluation looks at: one that breaks a premise keeps
        # nothing open.  With none left there is no answer to keep either; then
        # gap() never certifies the unit
        fit = J.admitted(case(u))
        for f in u["unknown"]:
            if fit and not all(any(s["holds"].get(f) is v for s in fit) for v in (True, False)):
                say("UNKNOWN_RESOLVED", f"{u['id']}: {f} is unknown, but the systems that satisfy every premise do not keep both answers")
    return ok


def check_counting(ids, say):
    """One phenomenon, one unit: neither counted twice nor left out."""
    n = collections.Counter(u["phenomenon"] for u in ids["unit"].values())
    keys = collections.defaultdict(list)
    for p in ids["phenomenon"].values():
        keys[canonical(p["key"])].append(p["id"])
        if n[p["id"]] != 1:
            say("COUNTING", f"{p['id']}: {n[p['id']]} evaluation units")
    for ps in keys.values():
        if len(ps) > 1:
            say("COUNTING", f"{', '.join(ps)}: the same key, so the same phenomenon")


def gap(u, q):
    """Why a decided conclusion is not certified by the encoding, or None (EB17).
    It says what the encoding shows, not what the facts imply: without an
    encoding nothing is known about that."""
    if u["encoding"] is None:
        return "MISSING_ENCODING"
    ev, cover = J.evidence(case(u))[q], u["coverage"]["status"]
    if cover == "DISPUTED":
        return "UNRESOLVED"
    if ev == "UNSETTLED":                    # a compatible system of either kind: more systems do not help
        return "INSUFFICIENT_FACTS"
    if ev == "RUNS_INCOMPLETE" or cover == "OPEN":
        return "INCOMPLETE_COVERAGE"
    return None if ev == "SETTLED" else "INCONSISTENT_EVIDENCE"


def reviewed(u, q, finding):
    """Somebody other than the encoders found so, and nobody found otherwise."""
    return {r["finding"] for r in (u["coverage"] or {"reviews": []})["reviews"] if r["target"] == q} == {finding}


def check_reviews(ids, b, say):
    own = {p for r in ("ENCODER_A", "ENCODER_B", "CURATOR") for p in b["assignments"].get(r, [])}
    known = {p["id"] for p in b["parties"]}
    for u in ids["unit"].values():
        rs = u["coverage"]["reviews"] if u["coverage"] else []
        for r in rs:
            if r["party"] not in known or r["party"] in own:
                say("REVIEW", f"{u['id']}: {r['party']} is unknown, or reviews its own work")
        if len({(r["party"], r["target"]) for r in rs}) != len(rs):
            say("REVIEW", f"{u['id']}: one party, two findings on one target")


def count(ids, schema):
    """What the material can support, whatever the candidate (EB09, EB17-EB19)."""
    us = [u for u in ids["unit"].values() if u["scope"]["in"]]
    out = {"units": len(ids["unit"]), "out_of_domain": len(ids["unit"]) - len(us)}
    for q in TARGETS:
        val = lambda v: [u for u in us if u["conclusions"][q]["value"] == v]
        dec = val("VIOLATED") + val("ABSENT")
        fam = lambda u: families(ids, u["conclusions"][q]["basis"])[1]
        gaps = collections.Counter(gap(u, q) for u in dec)
        whys = collections.Counter(u["conclusions"][q]["why"] for u in val("UNDETERMINED"))
        apart = [u for u in dec if gap(u, q) is None and not families(ids, closure(ids["fact"], u["premises"]))[1] & fam(u)]
        out[q] = {"N": len(us), "D_violated": len(val("VIOLATED")), "D_absent": len(val("ABSENT")), "D": len(dec),
                  "D_cross": sum(len(fam(u)) > 1 for u in dec), "E_certified": gaps[None], "E_apart": len(apart),
                  "E_semantic_max_conditional": len(dec) - gaps["INSUFFICIENT_FACTS"],
                  "E_semantic_max_reviewed": len(dec) - sum(gap(u, q) == "INSUFFICIENT_FACTS" and reviewed(u, q, "INSUFFICIENT") for u in dec),
                  "E_semantic_min_reviewed": sum(gap(u, q) is None and reviewed(u, q, "SUFFICIENT") for u in dec),
                  "open": {w: whys[w] for w in schema["enums"]["undetermined_why"]}, "gap": {g: gaps[g] for g in GAPS},
                  "families": len({f for u in dec for f in fam(u)})}
    return out


def ratio(a, b):
    """No denominator, no rate: neither 0 % nor 100 %."""
    return f"{a}/{b} ({100 * a / b:.1f} %)" if b else "undefined"


# ---- independence and the life cycle ---------------------------------------

def supported(roles, parties, assigned):
    """claim -> why the assignment of roles does not support it, or None (EB07)."""
    out = {}
    for c in roles["claims"]:
        why = None
        need = {r for pair in c["separate"] for r in pair} | set(c.get("both_human", []))
        if missing := sorted(r for r in need if not assigned.get(r)):
            why = "nobody is " + ", ".join(missing)
        for a, b in c["separate"]:
            if why:
                break
            pa, pb = set(assigned[a]), set(assigned[b])
            ctx = lambda ps: {x for p in ps for x in parties[p]["contexts"]}
            if pa & pb:
                why = f"{a} and {b} are the same party"
            elif c["apart"] and ctx(pa) & ctx(pb):
                why = f"{a} and {b} share " + ", ".join(sorted(ctx(pa) & ctx(pb)))
        if not why and any(parties[p]["kind"] != "HUMAN" for r in c.get("both_human", []) for p in assigned[r]):
            why = "the encoders are not both human"
        out[c["id"]] = why
    return out


def check_people(roles, b, say):
    ps, asg = b["parties"], b["assignments"]
    ok = isinstance(ps, list) and isinstance(asg, dict) and all(
        isinstance(p, dict) and set(p) == {"id", "kind", "model", "contexts", "note"} and isinstance(p["id"], str) and p["kind"] in ("HUMAN", "AGENT")
        and texts(p["contexts"]) and (p["kind"] == "HUMAN") == (p["model"] is None) for p in ps)
    if ok:
        known = {p["id"]: p for p in ps}
        ok = len(known) == len(ps) and set(asg) <= {r["id"] for r in roles["roles"]} and all(texts(v) and set(v) <= set(known) for v in asg.values())
    if not ok:
        say("PARTY", "parties or assignments: unknown party, unknown role, or an agent without its model")
        return None
    return known


def exposed(ids, assigned):
    """Why the material does not count as unseen by the designers.  No record is not a record of none."""
    out, seen = [], set()
    for u in ids["unit"].values():
        ph = ids["phenomenon"][u["phenomenon"]]
        if ph["dev_overlap"]:
            out.append(f"{u['id']}: the same phenomenon as {', '.join(ph['dev_overlap'])} of the development material")
        fs = u["premises"] + u["background"] + [f for c in u["conclusions"].values() for f in c["basis"]]
        seen |= families(ids, fs)[0] | {ids["report"][r]["source"] for r in ph["reports"]}
    for s in sorted(seen):
        ex = {}
        for e in ids["source"][s]["exposures"]:                # whatever the order, the worst record stands
            ex[e["party"]] = min(e["status"], ex.get(e["party"], SEEN[-1]), key=SEEN.index)
        out += [f"{s}: exposure of the designer {p} is {ex.get(p, 'not recorded')}" for p in assigned.get("DESIGNER", []) if ex.get(p) != "ATTESTED_NONE"]
    return out or ([] if assigned.get("DESIGNER") else ["nobody is DESIGNER"])


def check_life(life, b, ids, known, why, say):
    L, data = b["lifecycle"], b["dataset"]
    states, steps = {s["id"] for s in life["states"]}, {(t["from"], t["to"]) for t in life["transitions"]}
    shape = {"history", "commitment", "candidate_frozen_at", "uses", "leaks"}
    if not isinstance(L, dict) or set(L) != shape or not isinstance(L["history"], list) or not L["history"] \
            or not all(isinstance(h, dict) and isinstance(h.get("state"), str) and h["state"] in states and is_date(h.get("at")) for h in L["history"]) \
            or not all(isinstance(L[k], list) and all(isinstance(x, dict) and is_date(x.get("at")) for x in L[k]) for k in ("uses", "leaks")) \
            or not all(set(u) == {"round", "at", "version", "candidates"} and isinstance(u["round"], str) and u["round"] and isinstance(u["version"], str)
                       and texts(u["candidates"]) and u["candidates"] and len(set(u["candidates"])) == len(u["candidates"]) for u in L["uses"]):
        return say("LIFECYCLE", "lifecycle: malformed, or an unknown state")
    h = L["history"]
    if h[0]["state"] != "COLLECTED" or any((x["state"], y["state"]) not in steps or x["at"] > y["at"] for x, y in zip(h, h[1:])):
        say("LIFECYCLE", "lifecycle: not a path of the life cycle, or out of order: " + " ".join(x["state"] for x in h))
    if b["generalisation"] and data != "EB-HOLDOUT":
        say("GENERALISATION", f"{data} supports no claim of generalisation")
    if data != "EB-HOLDOUT":
        return
    at = {x["state"]: x["at"] for x in h}
    if h[-1]["state"] not in PUBLIC and not b.get("_private"):
        say("SEALED_PUBLIC", f"held-out content in state {h[-1]['state']} is in the repository")
    k = L["commitment"]
    if "SEALED" in at:
        if not isinstance(k, dict) or set(k) != {"manifest", "nonce", "published_at"} or not is_date(k["published_at"]) \
                or not isinstance(k["nonce"], str) or not re.fullmatch("[0-9a-f]{64}", k["nonce"]):
            say("COMMITMENT", "sealed without a commitment: manifest, 256-bit nonce, date")
        elif k["manifest"] != commit(b["version"], b["raw"], k["nonce"]):
            say("COMMITMENT", "the content is not the one committed to")
        elif "EVALUATED" in at and k["published_at"] > at["EVALUATED"]:
            say("COMMITMENT", "the commitment was published after the evaluation")
    if "EVALUATED" in at and not (is_date(L["candidate_frozen_at"]) and L["candidate_frozen_at"] <= at["EVALUATED"]):
        say("LIFECYCLE", "evaluated before the candidates were frozen")
    # one use is one round, with every candidate of it; a second use, whatever
    # it is called and even of the same candidates, is a second look
    if ("EVALUATED" in at) != bool(L["uses"]):
        say("USES", "evaluated without a registered round, or a round without evaluation")
    for u in L["uses"]:
        if u["version"] != b["version"]:
            say("USES", f"round {u['round']} is of another version, {u['version']}")
        if u["at"] < at.get("EVALUATED", u["at"]):
            say("USES", f"round {u['round']} is before the evaluation")
    if L["uses"] and "EVALUATED" in at and L["uses"][0]["at"] != at["EVALUATED"]:
        say("USES", "the first round is not at the date of the evaluation")
    if len(L["uses"]) > 1:
        say("REUSED", "used more than once: after the first round it is development material")
    if not b["generalisation"]:
        return
    if L["leaks"]:
        say("LEAKED", "leaked before it was opened")
    if h[-1]["state"] == "INVALIDATED" or "EVALUATED" not in at:
        say("GENERALISATION", "the version was invalidated, or never used for an evaluation")
    for c in ("IND-REQUIRE", "IND-SELECT", "IND-DESIGN", "IND-ENCODE", "IND-CUSTODY"):
        if why.get(c):
            say("GENERALISATION", f"needs {c}: {why[c]}")
    for w in exposed(ids, b["assignments"]):
        say("EXPOSED", w)


TOP = {"schema", "version", "synthetic", "dataset", "raw", "parties", "assignments", "lifecycle", "claims_asserted", "generalisation", "statistics"}


def contract():
    return {k: load(DIR + f) for k, f in (("schema", "evidence-schema.json"), ("contract", "benchmark-contract.json"),
                                          ("roles", "roles.json"), ("life", "lifecycle.json"))}


def check_bundle(K, b, private=False):
    """([(code, what)], counts or None)."""
    errs = []
    say = lambda code, what: errs.append((code, what))
    if not isinstance(b, dict) or set(b) != TOP or b["schema"] != "eb-bundle/2" or not isinstance(b["dataset"], str) or b["dataset"] not in {d["id"] for d in K["contract"]["datasets"]} \
            or not isinstance(b["version"], str) or not all(isinstance(b[k], bool) for k in ("synthetic", "generalisation")) \
            or not isinstance(b["claims_asserted"], list) or not all(isinstance(c, str) for c in b["claims_asserted"]):
        return [("FIELD", "bundle: not exactly the fields of eb-bundle/2, or an unknown data set")], None
    if m := CANDIDATE.search(json.dumps(b["raw"], ensure_ascii=False)):
        say("CANDIDATE", f"the raw layer names a candidate: {m[0]}")
    ids = raw_layer(K["schema"], b["raw"], say)
    known = check_people(K["roles"], b, say)
    if errs:
        return errs, None
    check_sources(ids, say)
    check_facts(ids, say)
    for u in ids["unit"].values():
        check_unit(ids, u, say)
    check_reviews(ids, b, say)
    check_counting(ids, say)
    n = count(ids, K["schema"]) if check_encoding(ids, say) else None
    if n is not None and b["statistics"] != n:
        say("STATISTICS", "the registered counts are not those of the material")
    if (b["dataset"] == "EB-SYNTHETIC") and not b["synthetic"]:
        say("FIELD", "EB-SYNTHETIC holds synthetic material")
    why = supported(K["roles"], known, b["assignments"])
    why["IND-UNSEEN"] = "; ".join(exposed(ids, b["assignments"])) or None
    for c in b["claims_asserted"]:
        if c not in why:
            say("INDEPENDENCE", f"{c} is not a registered claim")
        elif why[c]:
            say("INDEPENDENCE", f"{c} is asserted, but {why[c]}")
    check_life(K["life"], dict(b, _private=private), ids, known, why, say)
    return errs, n


def check_stub(b):
    """What the repository may hold of a sealed version: the commitment, nothing else."""
    if set(b) != {"schema", "version", "dataset", "synthetic", "manifest", "published_at", "custodian"} or b["dataset"] != "EB-HOLDOUT":
        return [("SEALED_PUBLIC", "a sealed version is published as its commitment only")]
    return [] if re.fullmatch("[0-9a-f]{64}", str(b["manifest"])) and is_date(b["published_at"]) else [("COMMITMENT", "manifest or date malformed")]


def check_any(K, b, private=False):
    return (check_stub(b), None) if isinstance(b, dict) and b.get("schema") == "eb-sealed/1" else check_bundle(K, b, private)


def check_set(K, files, private=False):
    """[(name, code, what)]: each file, and what the files say of one version.
    files: name -> content.  A commitment proves nothing unless it was public
    before the content, so an opened version needs its stub, unchanged."""
    out = [(n, code, what) for n, b in files.items() for code, what in check_any(K, b, private)[0]]
    vers = collections.defaultdict(lambda: ([], []))
    for n, b in files.items():
        if isinstance(b, dict) and isinstance(b.get("version"), str):
            vers[b["version"]][b.get("schema") == "eb-sealed/1"].append(n)
    for v, (bundles, stubs) in vers.items():
        for ns in (bundles, stubs):
            for n in ns[1:]:
                if canonical(files[n]) != canonical(files[ns[0]]):
                    out.append((n, "COMMITMENT", f"another content or commitment of {v} than {ns[0]}"))
        for n in bundles:
            b = files[n]
            k = b["lifecycle"].get("commitment") if isinstance(b.get("lifecycle"), dict) else None
            if b.get("dataset") != "EB-HOLDOUT" or not isinstance(k, dict):
                if stubs:
                    out.append((n, "COMMITMENT", f"{v} was published as sealed, but this content has no commitment"))
            elif not stubs:
                out.append((n, "COMMITMENT", f"no published commitment of {v}"))
            elif any((files[s].get("manifest"), files[s].get("published_at"), files[s].get("synthetic")) != (k.get("manifest"), k.get("published_at"), b.get("synthetic")) for s in stubs):
                out.append((n, "COMMITMENT", f"not the commitment published for {v}"))
    return out


def standing(b):
    """What a bundle without errors is good for."""
    if b["synthetic"]:
        return "synthetic rehearsal: it exercises the procedure and claims nothing about real material"
    if b["generalisation"]:
        return "claims generalisation: the program found nothing against it; the review items of the contract are for people"
    return "development material: no claim of generalisation"


# ---- the fixtures ----------------------------------------------------------

def edited(base, edits):
    """base with [path, value] put in; a path ending in "+" appends, value "$COMMIT" is the commitment."""
    b = copy.deepcopy(base)
    for p, v in edits:
        x = b
        for k in p[:-1]:
            x = x[k]
        if p[-1] == "+":
            x.append(copy.deepcopy(v))
        else:
            x[p[-1]] = copy.deepcopy(v)
    k = (b.get("lifecycle") or {}).get("commitment") if isinstance(b.get("lifecycle"), dict) else None
    if k and k.get("manifest") == "$COMMIT":
        k["manifest"] = commit(b["version"], b["raw"], k["nonce"])
    return b


def fixtures(K):
    """(case, codes found) for every registered case."""
    spec = load(DIR + "fixtures/cases.json")
    base = {k: load(DIR + "fixtures/" + f) for k, f in spec["bases"].items()}
    shared = spec["shared"]
    for c in spec["cases"]:
        b = edited(base[c["base"]], [e for s in c.get("with", []) for e in shared[s]] + c["edits"])
        if "files" in c:                                 # published next to it: each a base with edits
            more = {f"{i}": edited(base[f["base"]], [e for s in f.get("with", []) for e in shared[s]] + f["edits"]) for i, f in enumerate(c["files"])}
            for f in more.values():
                if f.get("manifest") == "$COMMIT":
                    f["manifest"] = b["lifecycle"]["commitment"]["manifest"]
            yield c, sorted({code for _, code, _ in check_set(K, {"": b, **more}, c.get("private", False))})
        else:
            yield c, sorted({code for code, _ in check_any(K, b, c.get("private", False))[0]})


# ---- the contract ----------------------------------------------------------

def sources_of_requirements():
    """identifier -> the text of the requirement, from the registries of JD and JDC."""
    jd, reg = "evidence/jd/round-1/", load("evidence/jd/candidates/registry.json")
    out = {r["id"]: r["statement"] for r in load(jd + "requirements.json")["requirements"]}
    out.update({r["id"]: r["needs"] for r in load(jd + "decision-rules.json")["rules"]})
    out.update({r["id"]: r["question"] for r in load(jd + "open-questions.json")["questions"]})
    out.update({r["id"]: r["statement"] for r in reg["obligations"]})
    out.update({r["id"]: r["what"] for r in reg["formal_comparison_entry"]["conditions"]})
    return out


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()[:12]


def check_requirements(say):
    R, have = load(DIR + "requirements.json"), sources_of_requirements()
    rows = R["requirements"]
    n = collections.Counter(r["id"] for r in rows)
    for i in sorted(set(have) - set(n)):
        say(f"requirements: {i} of JD or JDC is not traced")
    for r in rows:
        i = r["id"]
        if n[i] > 1:
            say(f"requirements: {i} twice")
        if r["status"] not in R["statuses"] or not r["note"] or not (r["tasks"] or r["status"] == "NOT_APPLICABLE") \
                or not set(r["tasks"]) <= {f"EB{k:02}" for k in range(1, 11)}:
            say(f"requirements {i}: status, tasks or note")
        if "quote" in r:
            with open(path(r["source"]), encoding="utf-8") as f:
                if r["quote"] not in f.read():
                    say(f"requirements {i}: {r['source']} no longer says so")
        elif i not in have:
            say(f"requirements {i}: neither registered in JD nor quoted")
        elif r["status"] != "NOT_APPLICABLE" and r["sha"] != digest(have[i]):
            say(f"requirements {i}: its text changed since it was traced ({digest(have[i])})")
        if (r["status"] == "CONFLICT") != ("resolution" in r) or r.get("resolution", {}).get("state") not in (None, "RESOLVED", "REFERRED"):
            say(f"requirements {i}: a conflict, and only a conflict, says how it stands")
    return rows


def check_contract(K):
    errs = []
    say = errs.append
    rows = check_requirements(say)
    C, S, roles, life = K["contract"], K["schema"], K["roles"], K["life"]
    for q, t in C["targets"].items():
        if q not in J.MAIN or t["proposition"] != TARGETS.get(q):
            say(f"contract: {q} is not a main target with its proposition")
    for w in C["witnesses"]:                             # executions that show why a shortcut is not evidence
        got = {q: J.QUESTIONS[q](w["run"]) for q in w["shows"]}
        if J.check_run(w["run"]) or got != w["shows"]:
            say(f"contract: {w['id']} does not show what it says")
    if {s["to"] for s in life["transitions"]} | {s["from"] for s in life["transitions"]} != {s["id"] for s in life["states"]}:
        say("lifecycle: a state without transition, or an unknown one")
    rid, claims = {r["id"] for r in roles["roles"]}, {c["id"] for c in roles["claims"]}
    if any(set(row["access"]) != rid for row in roles["access"]) or any(not set(p) <= rid for c in roles["claims"] for p in c["separate"]):
        say("roles: the access matrix or a claim does not fit the roles")
    layers = {k: [c for c in roles["conditions"] if c["layer"] == k] for k in roles["layers"]}
    if {c["claim"] for c in layers["NECESSARY"]} != claims or any(c["claim"] not in claims or c["layer"] not in roles["layers"] for c in roles["conditions"]) \
            or not all(c.get("basis") and c.get("revise_when") for c in layers["POLICY"]):
        say("roles: every claim has a necessary condition; a policy names its basis and when to revise it")
    if tuple(g["id"] for g in C["gaps"]["D-E"]) != GAPS:
        say("contract: the causes of D - E are not those of the program")
    P = roles["project"]
    why = supported(roles, {p["id"]: p for p in P["parties"]}, P["assignments"])
    if {a["claim"] for a in P["assessment"]} != claims:
        say("roles: not every claim is assessed for this project")
    for a in P["assessment"]:
        if a["status"] not in ("HOLDS", "CONDITIONAL", "FAILS") or a["status"] == "HOLDS" and why.get(a["claim"]):
            say(f"roles: {a['claim']} is {a['status']}, but {why.get(a['claim'])}")
    codes = [c["code"] for c in C["checks"]]
    with open(os.path.abspath(__file__), encoding="utf-8") as f:
        used = set(re.findall(r'(?:say\(|\[\(|\(n, )"([A-Z_]+)"', f.read()))
    if len(codes) != len(set(codes)) or set(codes) != used:
        say("contract: the registered checks are not those of the program: " + ", ".join(sorted(set(codes) ^ used)))
    hit = set()
    for c, got in fixtures(K):
        hit |= set(got)
        if got != sorted(c["expect"]):
            say(f"fixture {c['id']}: found {got}, expected {sorted(c['expect'])}")
    if set(codes) - hit:
        say("fixtures: no defect for " + ", ".join(sorted(set(codes) - hit)))
    # S <= E <= N on the synthetic candidates of JD: the inequality of EB09
    for name, r in load("evidence/jd/round-1/rehearsal/results.json")["candidates"].items():
        for q in TARGETS:
            f = r.get("targets", r.get("diagnostics"))[q]["figures"]
            if not f["strong"] <= f["settled"] <= f["in_domain"]:
                say(f"rehearsal {name} {q}: strong, settled and in-domain cases are out of order")

    with open(path(DOC), encoding="utf-8") as f:
        text = f.read()
    names = [r["id"] for r in rows if r["status"] != "NOT_APPLICABLE"] + [d["id"] for d in C["datasets"]] + codes + [h["id"] for h in C["review"]] \
        + sorted(claims) + [s["id"] for s in life["states"]] + [w["id"] for w in C["witnesses"]] + [f"EB{k:02}" for k in range(1, 11)] \
        + [g["id"] for gs in C["gaps"].values() for g in gs]
    for i in names:
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", text):
            say(f"{DOC}: does not name {i}")
    st = collections.Counter(r["status"] for r in rows)
    aud = load("evidence/jd/round-1/benchmark-audit.json")["counts"]
    base = load(DIR + "fixtures/valid.json")["statistics"]
    num = {"req": len(rows), "checks": len(codes), "review": len(C["review"]), "cases": len(load(DIR + "fixtures/cases.json")["cases"]),
           **{f"req.{k}": st[k] for k in load(DIR + "requirements.json")["statuses"]},
           **{f"dev.{k}": aud[k] for k in ("D", "known.boundary", "known.manifest", "boundary.no", "controls")},
           **{f"fix.{q}.{k}": v for q in TARGETS for k, v in base[q].items()},
           **{f"fix.{q}.{g}": v for q in TARGETS for g, v in base[q]["gap"].items()}}
    for k, v in MARK.findall(text):
        if str(num.get(k)) != v:
            say(f"{DOC}: {k} is {num.get(k)}, not {v}")
    return errs


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--bundle", nargs="+")
    ap.add_argument("--private", action="store_true")
    a = ap.parse_args(argv)
    K = contract()
    if a.bundle:
        try:
            files = {f: J.load(f) for f in a.bundle}
        except (ValueError, OSError) as e:
            print(f"FIELD: {e}")
            return 1
        if len(files) > 1:
            errs = check_set(K, files, a.private)
        else:                                            # alone: whether the commitment was published is not checked
            errs = [(f, *e) for f, b in files.items() for e in check_any(K, b, a.private)[0]]
        for f, code, what in errs:
            print(f"{code}: " + f"{f}: " * (len(files) > 1) + what)
        for f, b in files.items():
            if errs or b["schema"] == "eb-sealed/1":
                continue
            n = check_any(K, b, a.private)[1]
            print(f"{b['version']}: {standing(b)}")
            if b["dataset"] == "EB-HOLDOUT" and len(files) == 1:
                print("the published commitment was not given, so it was not compared")
            for q in TARGETS:
                c = n[q]
                print(f"{q}: conclusions {ratio(c['D'], c['N'])}, certified {ratio(c['E_certified'], c['N'])}, with premises of other families {ratio(c['E_apart'], c['N'])}")
        return int(bool(errs))
    errs = check_contract(K)
    skip = {path(DIR + f) for f in ("requirements.json", "roles.json", "benchmark-contract.json", "evidence-schema.json", "lifecycle.json", "fixtures/cases.json")}
    skip |= {path(f"evidence/eb/round-2/{f}.json") for f in ("selection", "mapping", "review", "results")}      # scripts/eb_pilot.py
    skip |= {path(f"evidence/eb/round-3/{f}.json") for f in ("protocol", "models", "layer-main", "layer-controls", "results")}  # scripts/eb_protocol.py
    skip |= {f for f in glob.glob(path("evidence/eb/round-4/*.json"))}                                                         # scripts/eb_freeze.py
    files = {}
    for f in sorted(glob.glob(path("evidence/eb/**/*"), recursive=True)):
        if os.path.isfile(f) and f not in skip:
            name = os.path.relpath(f, REPO)
            try:
                files[name] = J.load(f)
            except (ValueError, OSError) as e:
                errs.append(f"{name}: neither a bundle nor registered: {e}")
    errs += [f"{n}: {c}: {w}" for n, c, w in check_set(K, files)]
    for e in errs:
        print("ERROR", e)
    if not errs:
        print(f"check-eb: the contract, its fixtures and {len(files)} bundles agree")
    return int(bool(errs))


if __name__ == "__main__":
    sys.exit(main())
