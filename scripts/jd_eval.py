#!/usr/bin/env python3
"""JD-I: the candidate-neutral evaluation procedure (docs/phase-2.md section 4).

A candidate (a Profile together with an SD) never sees a case, its facts or
its label.  It receives execution records with opaque identifiers and returns,
for each, an observation and a verdict.  Everything else is computed here from
material fixed before the candidate: which executions satisfy the facts of a
case, whether they settle its label, and the state of the case.

  jd_eval.py export SUITE [--seed S] [--sealed N]           the questions (JSON)
  jd_eval.py score  SUITE ANSWERS [--seed S] [--sealed N]   the result (JSON)
  jd_eval.py rehearse [--write]     the synthetic candidates on the synthetic suite

A case has units.  A unit is one way the system described by the facts may be:
the set of its possible executions.  Its truth and its verdict are existential
("the violation can happen"); a unit with one execution is a report of that
execution.  "complete" says why the listed runs are all of them: {"basis":
"report" | "construction" | "theorem", "ref"}; without it a listed run can
show that the violation happens, but nothing shows that it cannot.  A unit with
no run is refused, unless "unreachable": {"ref"} names the proof that no
execution exists; it is then left out.

An execution record is one hop of one connection:
  w      the messages the writer wrote, [start, end) in stream positions
  r      the messages the reader took, in order
  assoc  assoc[i] = the request whose sender received the i-th response
An answer is {"obs": string or null, "verdict": "SAFE" | "UNSAFE" | "UNKNOWN",
"absent": "proved"?}.  The verdict may instead be one per question, {"Q-END":
"SAFE", ...}; a question left out is UNKNOWN.  A single verdict answers every
question, so it is wrong on one of two questions wherever they differ.  A
submission is {"answers": {id: answer}, "sufficient": {question: ref}}; the
second part, optional, names the proof that the observation determines the
question on the whole domain (reviewed by a person).  obs = null: the candidate has no representation of the
execution; absent = "proved": and that is a theorem, named in "ref".  Outside a
synthetic suite an answer with an observation also names the composition
("system") and the checked evidence that it yields the execution ("ref").

The result has a status.  REFUSED: the suite or the submission is malformed,
with the reasons.  NOT_ADMITTED: a gate failed; the figures are under
"diagnostics" and are not a score.  ADMITTED: the figures are under "targets".

The rehearsal is synthetic.  It scores no phenomenon of the EVAL benchmark,
neither Profile v3 nor SD v1.0.
"""
import argparse, collections, hashlib, json, os, random, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR = os.path.join(REPO, "evidence", "jd", "round-1", "rehearsal")
SUITE, RESULTS = os.path.join(DIR, "suite.json"), os.path.join(DIR, "results.json")
SEED, SEALED = "jd-i-rehearsal", 200

# ---- the questions, fixed by the evaluation, not by a candidate ------------

def q_end(x):
    """Two messages that start together end apart."""
    return any(a == c and b != d for a, b in x["w"] for c, d in x["r"])


def q_cross(x):
    """The reader took a message that is not (a part of) one written message from its start."""
    return any(not any(a == c and d <= b for a, b in x["w"]) for c, d in x["r"])


def q_more(x):
    """The reader took more messages than were written."""
    return len(x["r"]) > len(x["w"])


def q_assoc(x):
    """Some response went to the sender of another request."""
    return any(i != j for i, j in enumerate(x["assoc"]))


QUESTIONS = {"Q-END": q_end, "Q-CROSS": q_cross, "Q-MORE": q_more, "Q-ASSOC": q_assoc}
MAIN = ["Q-CROSS", "Q-END"]         # the main targets of phase II, each to be met (docs/phase-2.md section 6)
VERDICTS = ("SAFE", "UNSAFE", "UNKNOWN")

# ---- the state of a case ---------------------------------------------------

PRIMARY = ["OUT_OF_SCOPE", "INSUFFICIENT_EVIDENCE", "PROVED_UNREPRESENTABLE", "NO_KNOWN_REPRESENTATION", "CONTRADICTED",
           "DIVERGENT_EXPLANATIONS", "PARTIALLY_REPRESENTED", "NO_VERDICT", "STRONGLY_EXPLAINED"]
ABSENT, PROVED = None, "PROVED_ABSENT"


def axes(scope, label, units):
    """The four independent axes.  units: for every admitted unit
    (truth, verdict, cover): truth True, False, or None (no listed run shows the
    violation, and the runs are not known to be all); verdict UNSAFE, SAFE,
    UNKNOWN, or ABSENT, PROVED when no run is represented; cover: every
    listed run is represented.  label: True (the source says the violation
    occurs), False, or None."""
    qs = {q for q, _, _ in units}
    if label is None:
        ev = "NO_CONCLUSION"
    elif not units:
        ev = "NO_UNIT"
    elif {True, False} <= qs or (None in qs and (not label) in qs):
        ev = "UNSETTLED"
    elif None in qs:
        ev = "RUNS_INCOMPLETE"
    else:
        ev = "SETTLED" if qs == {label} else "BENCHMARK_DEFECT"
    rep = [(a, full) for _, a, full in units if a not in (ABSENT, PROVED)]
    if not units:
        r = "NA"
    elif not rep:
        r = "NONE_PROVED" if all(a == PROVED for _, a, _ in units) else "NONE_KNOWN"
    else:
        r = "FULL" if len(rep) == len(units) and all(full for _, full in rep) else "PARTIAL"
    ans = [a for a, _ in rep]
    want = {True: "UNSAFE", False: "SAFE"}.get(label)
    v = {"agree": ans.count(want), "contrary": sum(a not in (want, "UNKNOWN") for a in ans), "unknown": ans.count("UNKNOWN")} \
        if label is not None else {"agree": 0, "contrary": 0, "unknown": ans.count("UNKNOWN")}
    return {"scope": "IN" if scope else "OUT", "evidence": ev, "representation": r, "verdicts": v}


def primary(a):
    """One word for a table; the axes are always published with it."""
    v = a["verdicts"]
    if a["scope"] == "OUT":
        return "OUT_OF_SCOPE"
    if a["evidence"] != "SETTLED":
        return "INSUFFICIENT_EVIDENCE"
    if a["representation"] == "NONE_PROVED":
        return "PROVED_UNREPRESENTABLE"
    if a["representation"] == "NONE_KNOWN":
        return "NO_KNOWN_REPRESENTATION"
    if v["contrary"]:
        return "DIVERGENT_EXPLANATIONS" if v["agree"] else "CONTRADICTED"
    if a["representation"] == "PARTIAL":
        return "PARTIALLY_REPRESENTED"
    return "NO_VERDICT" if v["unknown"] else "STRONGLY_EXPLAINED"


def weak(a):
    """docs/research-goals.md, over the represented admitted units."""
    return a["verdicts"]["agree"] > 0


def strong_formula(a):
    v = a["verdicts"]
    return v["agree"] > 0 and not v["contrary"] and not v["unknown"]


# ---- material --------------------------------------------------------------

def move(x, k=3, c=7):
    """The same execution elsewhere in the stream: no question changes its answer."""
    f = lambda ms: [[k * a + c, k * b + c] for a, b in ms]
    return {"w": f(x["w"]), "r": f(x["r"]), "assoc": list(x["assoc"])}


def sealed(seed, n):
    """Executions drawn after the candidate is frozen; the seed is published with the result."""
    g, out = random.Random("sealed:" + seed), []
    for _ in range(n):
        p, w = 0, []
        for _ in range(g.randint(1, 4)):
            w.append([p, p + g.randint(3, 9)])
            p = w[-1][1]
        cuts = [b for _, b in w]
        for _ in range(g.choice([0, 0, 1, 2])):
            how = g.choice(["add", "drop"])
            if how == "add":
                cuts.append(g.randint(1, p - 1))
            elif len(cuts) > 1:
                cuts.remove(g.choice(cuts))
        cuts = sorted(set(cuts))
        r = [[a, b] for a, b in zip([0] + cuts, cuts)]
        r = r[:g.choice([len(r), len(r), g.randint(1, len(r))])]          # the reader may stop
        assoc = list(range(min(len(w), len(r))))
        if len(assoc) > 1 and g.random() < 0.3:
            assoc[0], assoc[1] = assoc[1], assoc[0]
        out.append({"w": w, "r": r, "assoc": assoc})
    return out


def shape(x):
    return {k: x[k] for k in ("w", "r", "assoc")}


def material(suite, seed, n):
    """key -> record, for the pool, the sealed executions, and the moved twin of each."""
    m = {("pool", c["id"], u["id"], x["id"]): shape(x) for c in suite["cases"] for u in c["units"] for x in u["runs"]}
    m.update({("sealed", str(i)): x for i, x in enumerate(sealed(seed, n))})
    m.update({k + ("moved",): move(x) for k, x in list(m.items())})
    return m


def opaque(seed, key):
    return hashlib.sha256(json.dumps([seed, *key]).encode()).hexdigest()[:16]


def export(suite, seed=SEED, n=SEALED):
    return sorted(({"id": opaque(seed, k), **x} for k, x in material(suite, seed, n).items()), key=lambda q: q["id"])


def admitted(case):
    """The units on which every premise holds: decided before any candidate
    exists.  A unit proved to have no execution is not one of them."""
    return [u for u in case["units"] if u["runs"] and all(u["holds"][p] for p in case["premises"])]


def truth(unit, q):
    """Whether the violation can happen in the unit; None: not shown either way."""
    return True if any(map(q, unit["runs"])) else False if unit.get("complete") else None


def evidence(case):
    """What the material settles by itself, for each question it has a label for."""
    return {n: axes(case["scope"], y, [(truth(u, QUESTIONS[n]), "UNKNOWN", True) for u in admitted(case)])["evidence"]
            for n, y in case["labels"].items()}


def unit_answer(answers):
    """(verdict on "can it happen", every listed run is represented), from the
    answers on the runs.  One unsafe run settles the verdict, not the cover."""
    if not answers:
        raise ValueError("a unit without executions has no answer")
    gone = [a for a in answers if a in (ABSENT, PROVED)]
    if len(gone) == len(answers):
        return (PROVED if set(answers) == {PROVED} else ABSENT), False
    if "UNSAFE" in answers:
        return "UNSAFE", not gone
    return ("UNKNOWN" if gone or "UNKNOWN" in answers else "SAFE"), not gone


# ---- what is refused, with the reason --------------------------------------

BASES = ("report", "construction", "theorem")


def is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def is_ref(x, *more):
    return isinstance(x, dict) and all(isinstance(x.get(k), str) and x[k] for k in ("ref", *more))


def check_run(x):
    """The execution is one of the domain D1 (docs/jd-ii-a-v1.md, JD11)."""
    out = []
    for k in "wr":
        ms = x.get(k)
        if not isinstance(ms, list) or not all(isinstance(m, list) and len(m) == 2 and all(map(is_int, m)) for m in ms):
            return [f"{k} is not a list of [start, end)"]
        if any(not 0 <= a < b for a, b in ms):
            out.append(f"{k} has an empty or reversed interval")
        if any(p[1] > q[0] for p, q in zip(ms, ms[1:])):
            out.append(f"{k} is out of order or overlaps")
    if out:
        return out
    if not x["w"]:                                       # JDDomain.no_writes: nothing written, nothing read (JDC-F04)
        if x["r"]:
            out.append("r reads where nothing was written")
    elif any(p[1] != q[0] for p, q in zip(x["w"], x["w"][1:])):
        out.append("w has a gap")
    if x["w"] and x["r"] and not (x["w"][0][0] == x["r"][0][0] and x["r"][-1][1] <= x["w"][-1][1]):
        out.append("r does not start where w starts, or ends after w")
    a = x.get("assoc")
    if not isinstance(a, list) or not all(is_int(i) and 0 <= i < len(x["w"]) for i in a):
        out.append("assoc names a message that was not written")
    elif len(set(a)) != len(a):
        out.append("assoc repeats a request")            # more responses than messages read is an early response
    return out


def check_suite(suite):
    """Every reason why the suite is refused."""
    out = []
    say = lambda where, what: out.append(f"{where}: {what}")

    def ids(where, xs):
        if not isinstance(xs, list) or not xs or not all(isinstance(x, dict) and isinstance(x.get("id"), str) and x["id"] for x in xs):
            say(where, "not a non-empty list of objects with an id")
            return []
        for i, n in collections.Counter(x["id"] for x in xs).items():
            if n > 1:
                say(where, f"id {i} is used {n} times")
        return xs

    if not isinstance(suite, dict) or not isinstance(suite.get("kind"), str):
        return ["suite: not an object with a kind"]
    known = suite.get("premises")
    for c in ids("cases", suite.get("cases")):
        w = c["id"]
        if not isinstance(c.get("scope"), bool):
            say(w, "scope is not true or false")
        ps = c.get("premises")
        if not isinstance(ps, list) or not all(isinstance(p, str) for p in ps) or len(set(ps)) != len(ps):
            say(w, "premises is not a list of distinct names")
            ps = []
        if isinstance(known, dict):
            for p in ps:
                if p not in known:
                    say(w, f"premise {p} is not registered in the suite")
        lf = c.get("label_facts", [])
        if not isinstance(lf, list) or not all(isinstance(f, str) for f in lf) or len(set(lf)) != len(lf):
            say(w, "label_facts is not a list of distinct names")
            lf = []
        if set(ps) & set(lf):
            say(w, "a fact is both a premise and the ground of the label")
        if not isinstance(c.get("labels"), dict) or not all(q in QUESTIONS and isinstance(y, bool) for q, y in c["labels"].items()):
            say(w, "labels is not {question: true or false}")
        for u in ids(w + " units", c.get("units")):
            z = f"{w}/{u['id']}"
            h = u.get("holds")
            if not isinstance(h, dict) or not all(isinstance(h.get(p), bool) for p in ps):
                say(z, "holds does not give true or false for every premise")
            if "complete" in u and not (isinstance(u["complete"], dict) and u["complete"].get("basis") in BASES and
                                        (u["complete"]["basis"] != "theorem" or is_ref(u["complete"]))):
                say(z, "complete has no valid basis, or a theorem without ref")
            if u.get("runs") == []:
                if not is_ref(u.get("unreachable")):
                    say(z, "no execution, and no proof that there is none")
                continue
            if "unreachable" in u:
                say(z, "unreachable, but it has executions")
            for x in ids(z + " runs", u.get("runs")):
                for e in check_run(x):
                    say(f"{z}/{x['id']}", e)
            if isinstance(u.get("complete"), dict) and u["complete"].get("basis") == "report" and isinstance(u.get("runs"), list) and len(u["runs"]) != 1:
                say(z, "a report is one execution")
    return out


def check_submission(sub, ids, synthetic):
    """Every reason why the submission is refused."""
    if not isinstance(sub, dict) or not isinstance(sub.get("answers"), dict):
        return ["submission: not an object with answers"]
    s = sub.get("sufficient", {})
    out = [] if isinstance(s, dict) and all(q in QUESTIONS and isinstance(x, str) and x for q, x in s.items()) else \
        ["submission: sufficient is not {question: ref}"]
    for i in ids:
        a = sub["answers"].get(i)
        if a is None:
            out.append(f"{i}: no answer")
        elif not isinstance(a, dict):
            out.append(f"{i}: not an object")
        elif "obs" not in a:
            out.append(f"{i}: no obs")
        elif not isinstance(a["obs"], (str, type(None))):
            out.append(f"{i}: obs is neither a string nor null")
        elif verdicts(a) is None:
            out.append(f"{i}: verdict is not one of {', '.join(VERDICTS)}, alone or per question")
        elif a.get("absent") not in (None, "proved"):
            out.append(f"{i}: absent is not \"proved\"")
        elif a.get("absent") and a["obs"] is not None:
            out.append(f"{i}: proved absent, but it has an observation")
        elif a.get("absent") and not is_ref(a):
            out.append(f"{i}: proved absent without ref")
        elif a["obs"] is not None and not synthetic and not is_ref(a, "system"):
            out.append(f"{i}: an observation without system and ref")
    return out + [f"{i}: answers no question that was asked" for i in sub["answers"] if i not in ids]


# ---- the score -------------------------------------------------------------

def verdicts(a):
    """The verdict on each question, or None if the answer is malformed."""
    v = a.get("verdict")
    if isinstance(v, dict):
        return {q: v.get(q, "UNKNOWN") for q in QUESTIONS} if set(v) <= set(QUESTIONS) and all(x in VERDICTS for x in v.values()) else None
    return dict.fromkeys(QUESTIONS, v) if v in VERDICTS else None


def gates(mat, ids, answers):
    bad = {"functional": [], "invariant": []}
    seen = {}
    for i in ids.values():
        a = answers[i]
        if a["obs"] is not None and seen.setdefault(a["obs"], verdicts(a)) != verdicts(a):
            bad["functional"].append(i)                # the verdict reads more than the observation
    res = lambda a: (a["obs"] is None, a["obs"] is not None and verdicts(a))
    bad["invariant"] = [ids[k] for k in mat if k[-1] != "moved" and res(answers[ids[k]]) != res(answers[ids[k + ("moved",)]])]
    return {g: {"ok": not b, "failures": len(b)} for g, b in bad.items()}


def answer(a, name):
    return verdicts(a)[name] if a["obs"] is not None else PROVED if a.get("absent") else ABSENT


def conformity(mat, ids, answers, name, proof):
    """Every execution against the question itself, the known pool and the sealed
    executions apart, and what the wrong verdicts show about their cause.

    One observation with both truths proves that no predicate on this
    observation is right.  The converse does not hold: observations that are
    not merged here may be merged elsewhere in the domain, so a wrong verdict
    is a fault of the predicate on this sample only, and of the predicate
    in general only with a proof that the observation is sufficient."""
    by, rows = {}, [(k, QUESTIONS[name](x), answers[ids[k]]) for k, x in mat.items()]
    for _, t, a in rows:
        if a["obs"] is not None:
            by.setdefault(a["obs"], set()).add(t)
    merged = sum(len(s) == 2 for s in by.values())
    out = {"merged_observations": merged, **{part: tally([r for r in rows if r[0][0] == part], by, name) for part in ("pool", "sealed")}}
    wrong = sum(out[p][k] for p in ("pool", "sealed") for k in ("missed", "false_alarm"))
    out["cause"] = ("SUFFICIENCY_CLAIM_REFUTED" if proof else "OBSERVATION_INSUFFICIENT") if merged else \
        None if not wrong else "PREDICATE" if proof else "UNDETERMINED"
    return out


def tally(rows, by, name):
    c = collections.Counter()
    for _, t, a in rows:
        v = answer(a, name)
        if v in (ABSENT, PROVED):
            c["unrepresented"] += 1
        elif v == "UNKNOWN":
            c["unknown"] += 1
        elif (v == "UNSAFE") == t:
            c["right_unsafe" if t else "right_safe"] += 1
        else:
            c["missed" if t else "false_alarm"] += 1
            c["wrong_merged" if len(by[a["obs"]]) == 2 else "wrong_separated"] += 1
    keys = ["right_unsafe", "right_safe", "missed", "false_alarm", "unknown", "unrepresented", "wrong_merged", "wrong_separated"]
    return {**{k: c[k] for k in keys}, "discriminates": bool(c["right_unsafe"] and c["right_safe"])}


def figures(cases, conf):
    """The six figures published together; none replaces another."""
    dom = [c for c in cases if c["scope"] == "IN"]
    own = [c for c in dom if c["evidence"] == "SETTLED"]
    n = lambda xs, f: sum(map(f, xs))
    return {"in_domain": len(dom), "settled": len(own),
            "represented": n(dom, lambda c: c["representation"] == "FULL"),
            "strong": n(own, lambda c: c["primary"] == "STRONGLY_EXPLAINED"),
            "strong_runs_incomplete": n(own, lambda c: c["primary"] == "STRONGLY_EXPLAINED" and not c["runs_complete"]),
            "executions": {p: {"asked": sum(conf[p][k] for k in ("right_unsafe", "right_safe", "missed", "false_alarm", "unknown", "unrepresented")),
                               "wrong": conf[p]["missed"] + conf[p]["false_alarm"], "undecided": conf[p]["unknown"],
                               "unrepresented": conf[p]["unrepresented"]} for p in ("pool", "sealed")},
            "merged_observations": conf["merged_observations"]}


def score(suite, sub, seed=SEED, n=SEALED):
    if why := check_suite(suite):
        return {"status": "REFUSED", "part": "suite", "reasons": why}
    mat = material(suite, seed, n)
    ids = {k: opaque(seed, k) for k in mat}
    if why := check_submission(sub, set(ids.values()), suite["kind"] == "synthetic"):
        return {"status": "REFUSED", "part": "submission", "reasons": sorted(why)}
    answers, proofs = sub["answers"], sub.get("sufficient", {})
    g = gates(mat, ids, answers)
    ok = all(x["ok"] for x in g.values())
    res = {}
    for name, q in QUESTIONS.items():
        cases = []
        for c in suite["cases"]:
            units = [{"unit": u["id"], "truth": truth(u, q), "runs": len(u["runs"]), "runs_complete": u.get("complete"),
                      "represented": sum(answers[ids["pool", c["id"], u["id"], x["id"]]]["obs"] is not None for x in u["runs"]),
                      "answer": unit_answer([answer(answers[ids["pool", c["id"], u["id"], x["id"]]], name) for x in u["runs"]])}
                     for u in admitted(c)]
            a = axes(c["scope"], c["labels"].get(name), [(u["truth"], *u["answer"]) for u in units])
            for u in units:
                u["answer"] = u["answer"][0]
            cases.append({"case": c["id"], "primary": primary(a), **a, "weak": weak(a), "strong_formula": strong_formula(a),
                          "runs_complete": all(u["runs_complete"] for u in units), "units": units})
        conf = conformity(mat, ids, answers, name, proofs.get(name))
        res[name] = {
            "main": name in MAIN, "figures": figures(cases, conf),
            "primary": {p: k for p in PRIMARY if (k := sum(c["primary"] == p for c in cases))},
            "strong_formula_only": [c["case"] for c in cases if c["strong_formula"] and c["primary"] != "STRONGLY_EXPLAINED"],
            "conformity": conf, "cases": cases}
    return {"status": "ADMITTED" if ok else "NOT_ADMITTED", "gates": g, "targets" if ok else "diagnostics": res}


# ---- synthetic candidates: one sound, the others wrong in a known way ------

def hop(x):
    own = all(any(a == c and d <= b for a, b in x["w"]) for c, d in x["r"])
    return "SAFE" if own and len({c for c, _ in x["r"]}) == len(x["r"]) else "UNSAFE"


def rel(x):
    """Positions up to moving: the rank of every boundary."""
    ps = sorted({p for m in x["w"] + x["r"] for p in m})
    return json.dumps([[[ps.index(p) for p in m] for m in x[k]] for k in "wr"])


def cand_hop(x, _):             # reads ownership of messages, like the hop predicate of SD v1.0 (a transcription, not SD v1.0)
    return rel(x), hop(x)


def cand_end(x, _):             # right observation, wrong predicate: flags every difference of ends
    return rel(x), "UNSAFE" if q_end(x) else "SAFE"


def cand_pair(x, _):            # the same observation, one predicate for each main target
    return rel(x), {"Q-CROSS": hop(x), "Q-END": cand_end(x, _)[1]}


def cand_count(x, _):           # keeps the numbers of messages only
    return f"{len(x['w'])},{len(x['r'])}", "UNSAFE" if q_more(x) else "SAFE"


def cand_unsafe(x, _):
    return "*", "UNSAFE"


def cand_safe(x, _):
    return "*", "SAFE"


def cand_unknown(x, _):
    return rel(x), "UNKNOWN"


def cand_excluder(x, _):        # declares unrepresentable whatever it would call safe
    return (rel(x), "UNSAFE") if hop(x) == "UNSAFE" else (None, "UNKNOWN")


def cand_lookup(x, pool):       # has seen the pool and its labels
    k = json.dumps(shape(x))
    return k, pool.get(k, "UNKNOWN")


def cand_lookup_moved(x, pool): # the same, and knows about the moved twins
    return rel(x), {rel(json.loads(k)): v for k, v in pool.items()}.get(rel(x), "UNKNOWN")


def cand_leak(x, _):            # one observation for all, verdicts that differ
    return "*", hop(x)


CANDIDATES = {"HOP": cand_hop, "END": cand_end, "PAIR": cand_pair, "COUNT": cand_count, "ALWAYS-UNSAFE": cand_unsafe, "ALWAYS-SAFE": cand_safe,
              "ALWAYS-UNKNOWN": cand_unknown, "EXCLUDER": cand_excluder, "LOOKUP": cand_lookup,
              "LOOKUP-MOVED": cand_lookup_moved, "LEAK": cand_leak}


def answers_of(cand, suite, seed=SEED, n=SEALED):
    pool = {json.dumps(shape(x)): "UNSAFE" if q_cross(x) else "SAFE" for c in suite["cases"] for u in c["units"] for x in u["runs"]}
    out = {}
    for q in export(suite, seed, n):
        obs, v = cand(shape(q), pool)
        out[q["id"]] = {"obs": obs, "verdict": v}
    return {"answers": out}


def rehearse(suite):
    return {"schema": "jd-rehearsal/1", "seed": SEED, "sealed": SEALED,
            "note": "合成候选在合成材料上的演练，由 scripts/jd_eval.py rehearse --write 生成。不是对任何 EVAL 现象、Profile v3 或 SD v1.0 的评分。",
            "candidates": {k: brief(score(suite, answers_of(f, suite))) for k, f in CANDIDATES.items()}}


def brief(r):
    """The states only; the axes of a case are recomputed by `score`."""
    for t in r.get("targets", r.get("diagnostics", {})).values():
        t["cases"] = {c["case"]: c["primary"] for c in t["cases"]}
    return r


def dump(d):
    return json.dumps(d, ensure_ascii=False, indent=1) + "\n"


def distinct(pairs):
    """An object with a repeated key would silently keep the last one."""
    d = dict(pairs)
    if len(d) != len(pairs):
        raise ValueError("repeated key: " + ", ".join(k for k, n in collections.Counter(k for k, _ in pairs).items() if n > 1))
    return d


def load(p):
    with open(p, encoding="utf-8") as f:
        return json.load(f, object_pairs_hook=distinct)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for c in ("export", "score"):
        p = sub.add_parser(c)
        p.add_argument("suite")
        if c == "score":
            p.add_argument("answers")
        p.add_argument("--seed", default=SEED); p.add_argument("--sealed", type=int, default=SEALED)
    sub.add_parser("rehearse").add_argument("--write", action="store_true")
    a = ap.parse_args(argv)
    if a.cmd in ("export", "score"):
        part = "suite"
        try:
            suite = load(a.suite)
            why = check_suite(suite)
            if not why and a.cmd == "score":
                part = "submission"
                sub = load(a.answers)
        except (ValueError, OSError) as e:               # not JSON, or a repeated key
            why = [str(e)]
        out = {"status": "REFUSED", "part": part, "reasons": why} if why else \
            export(suite, a.seed, a.sealed) if a.cmd == "export" else score(suite, sub, a.seed, a.sealed)
        sys.stdout.write(dump(out))
        return int(isinstance(out, dict) and out["status"] != "ADMITTED")
    else:
        out = dump(rehearse(load(SUITE)))
        if a.write:
            with open(RESULTS, "w", encoding="utf-8") as f:
                f.write(out)
        else:
            sys.stdout.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
