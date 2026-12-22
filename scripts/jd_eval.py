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
execution.

An execution record is one hop of one connection:
  w      the messages the writer wrote, [start, end) in stream positions
  r      the messages the reader took, in order
  assoc  assoc[i] = the request whose sender received the i-th response
An answer is {"obs": string or null, "verdict": "SAFE" | "UNSAFE" | "UNKNOWN",
"absent": "proved"?}.  The verdict may instead be one per question, {"Q-END":
"SAFE", ...}; a question left out is UNKNOWN.  A single verdict answers every
question, so it is wrong on one of two questions wherever they differ.  obs = null: the candidate has no representation of the
execution; absent = "proved": and that is a theorem, named in "ref".  Outside a
synthetic suite an answer with an observation also names the composition
("system") and the checked evidence that it yields the execution ("ref").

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
           "DIVERGENT_EXPLANATIONS", "NO_VERDICT", "PARTIALLY_REPRESENTED", "STRONGLY_EXPLAINED"]
ABSENT, PROVED = None, "PROVED_ABSENT"


def axes(scope, label, execs):
    """The four independent axes.  execs: (truth of the question, answer) for every
    admitted unit, answer in UNSAFE, SAFE, UNKNOWN, ABSENT, PROVED; label:
    True (the source says the violation occurs), False, or None."""
    qs = {q for q, _ in execs}
    if label is None:
        ev = "NO_CONCLUSION"
    elif not execs:
        ev = "NO_UNIT"
    elif len(qs) == 2:
        ev = "UNSETTLED"
    else:
        ev = "SETTLED" if qs == {label} else "BENCHMARK_DEFECT"
    ans = [a for _, a in execs]
    rep = [a for a in ans if a not in (ABSENT, PROVED)]
    if not execs:
        r = "NA"
    elif len(rep) == len(ans):
        r = "FULL"
    elif rep:
        r = "PARTIAL"
    else:
        r = "NONE_PROVED" if all(a == PROVED for a in ans) else "NONE_KNOWN"
    want = {True: "UNSAFE", False: "SAFE"}.get(label)
    v = {"agree": sum(a == want for a in rep), "contrary": sum(a not in (want, "UNKNOWN") for a in rep),
         "unknown": rep.count("UNKNOWN")} if label is not None else {"agree": 0, "contrary": 0, "unknown": rep.count("UNKNOWN")}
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
    if v["unknown"]:
        return "NO_VERDICT"
    return "PARTIALLY_REPRESENTED" if a["representation"] == "PARTIAL" else "STRONGLY_EXPLAINED"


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
    """The units on which every premise holds: decided before any candidate exists."""
    return [u for u in case["units"] if all(u["holds"][p] for p in case["premises"])]


def evidence(case):
    """What the material settles by itself, for each question it has a label for."""
    return {n: axes(case["scope"], y, [(any(map(QUESTIONS[n], u["runs"])), "UNKNOWN") for u in admitted(case)])["evidence"]
            for n, y in case["labels"].items()}


def unit_answer(answers):
    """The verdict on "can it happen" from the answers on the executions."""
    if "UNSAFE" in answers:
        return "UNSAFE"
    gone = [a for a in answers if a in (ABSENT, PROVED)]
    if gone:
        return PROVED if set(answers) == {PROVED} else ABSENT
    return "UNKNOWN" if "UNKNOWN" in answers else "SAFE"


# ---- the score -------------------------------------------------------------

def verdicts(a):
    """The verdict on each question, or None if the answer is malformed."""
    v = a.get("verdict")
    if isinstance(v, dict):
        return {q: v.get(q, "UNKNOWN") for q in QUESTIONS} if set(v) <= set(QUESTIONS) and all(x in VERDICTS for x in v.values()) else None
    return dict.fromkeys(QUESTIONS, v) if v in VERDICTS else None


def gates(mat, ids, answers, synthetic):
    bad = {"complete": [], "functional": [], "invariant": []}
    seen = {}
    for k, i in ids.items():
        a = answers.get(i)
        if not isinstance(a, dict) or verdicts(a) is None or \
           not isinstance(a.get("obs"), (str, type(None))) or a.get("absent") not in (None, "proved") or \
           (a.get("absent") and (a["obs"] is not None or not a.get("ref"))) or \
           (a["obs"] is not None and not synthetic and not (a.get("system") and a.get("ref"))):
            bad["complete"].append(i)
        elif a["obs"] is not None and seen.setdefault(a["obs"], verdicts(a)) != verdicts(a):
            bad["functional"].append(i)                # the verdict reads more than the observation
    if not bad["complete"]:
        res = lambda a: (a["obs"] is None, a["obs"] is not None and verdicts(a))
        bad["invariant"] = [ids[k] for k in mat if k[-1] != "moved" and res(answers[ids[k]]) != res(answers[ids[k + ("moved",)]])]
    return {g: {"ok": not b, "failures": len(b)} for g, b in bad.items()}


def answer(a, name):
    return verdicts(a)[name] if a["obs"] is not None else PROVED if a.get("absent") else ABSENT


def conformity(mat, ids, answers, name):
    """Every execution against the question itself, the known pool and the sealed
    executions apart; attributes each wrong verdict."""
    by, rows = {}, [(k, QUESTIONS[name](x), answers[ids[k]]) for k, x in mat.items()]
    for _, t, a in rows:
        if a["obs"] is not None:
            by.setdefault(a["obs"], set()).add(t)
    return {"merged_observations": sum(len(s) == 2 for s in by.values()),
            **{part: tally([r for r in rows if r[0][0] == part], by, name) for part in ("pool", "sealed")}}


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
            # one observation, both truths: no predicate on it can be right
            c["fault_abstraction" if len(by[a["obs"]]) == 2 else "fault_predicate"] += 1
    keys = ["right_unsafe", "right_safe", "missed", "false_alarm", "unknown", "unrepresented", "fault_abstraction", "fault_predicate"]
    return {**{k: c[k] for k in keys}, "discriminates": bool(c["right_unsafe"] and c["right_safe"])}


def score(suite, answers, seed=SEED, n=SEALED):
    mat = material(suite, seed, n)
    ids = {k: opaque(seed, k) for k in mat}
    g = gates(mat, ids, answers, suite["kind"] == "synthetic")
    out = {"gates": g, "admissible": all(x["ok"] for x in g.values()), "targets": {}}
    if not g["complete"]["ok"]:
        return out
    for name, q in QUESTIONS.items():
        cases = []
        for c in suite["cases"]:
            ex = [(any(map(q, u["runs"])), unit_answer([answer(answers[ids[("pool", c["id"], u["id"], x["id"])]], name) for x in u["runs"]]))
                  for u in admitted(c)]
            a = axes(c["scope"], c["labels"].get(name), ex)
            cases.append({"case": c["id"], "primary": primary(a), **a, "weak": weak(a), "strong_formula": strong_formula(a)})
        out["targets"][name] = {
            "primary": {p: k for p in PRIMARY if (k := sum(c["primary"] == p for c in cases))},
            "strong_formula_only": [c["case"] for c in cases if c["strong_formula"] and c["primary"] != "STRONGLY_EXPLAINED"],
            "conformity": conformity(mat, ids, answers, name), "cases": cases}
    return out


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
    return out


def rehearse(suite):
    return {"schema": "jd-rehearsal/1", "seed": SEED, "sealed": SEALED,
            "note": "合成候选在合成材料上的演练，由 scripts/jd_eval.py rehearse --write 生成。不是对任何 EVAL 现象、Profile v3 或 SD v1.0 的评分。",
            "candidates": {k: brief(score(suite, answers_of(f, suite))) for k, f in CANDIDATES.items()}}


def brief(r):
    """The states only; the axes of a case are recomputed by `score`."""
    for t in r["targets"].values():
        t["cases"] = {c["case"]: c["primary"] for c in t["cases"]}
    return r


def dump(d):
    return json.dumps(d, ensure_ascii=False, indent=1) + "\n"


def load(p):
    with open(p, encoding="utf-8") as f:
        return json.load(f)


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
    if a.cmd == "export":
        sys.stdout.write(dump(export(load(a.suite), a.seed, a.sealed)))
    elif a.cmd == "score":
        sys.stdout.write(dump(score(load(a.suite), load(a.answers), a.seed, a.sealed)))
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
