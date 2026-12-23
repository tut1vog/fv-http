#!/usr/bin/env python3
"""Checks of the JD round-1 records (docs/jd-v1.md, docs/phase-2.md).

  - the baseline: the frozen files are those registered, in the tree and at the
    registered commit (when the history has it);
  - the audit of the EVAL benchmark is what the frozen EVAL data give (--write
    regenerates it); JD reads that data and never writes it;
  - the encoding pilot uses no fact both as a premise and as the ground of the
    label, and its registered result is the computed one;
  - requirements, standards, states, decision rules and open questions refer to
    things that exist: files, theorems, each other;
  - numbers marked <!-- jd:key -->N<!-- /jd --> in the two documents;
  - the rehearsal suite passes the input checks of jd_eval;
  - JD-F10: every execution record of the rehearsal, read as an execution of
    D1 (JDDomain.exec), is legal, and jd_eval's Q-CROSS and Q-END agree with
    the Rocq definitions written out again here;
  - JD-II-A (docs/jd-ii-a-v1.md): every cell of the sufficiency matrix and
    every interface has one of the five values and points to theorems that
    exist or to registered obligations; every obligation is in the report.
  - JD-D08: the decisions on OQ-10 to OQ-14 (docs/jd-eb-decisions-v1.md) are
    the same in JD, in the JDC registry and contract, and in the EB trace
    (decisions(), tested by scripts/test_check_jd.py).
"""
import collections, hashlib, json, os, re, subprocess, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "scripts"))
import jd_eval as J

D = "evidence/jd/round-1/"
DOCS = ["docs/jd-v1.md", "docs/phase-2.md"]
SUFF, SDOC = "evidence/jd/round-2/sufficiency.json", "docs/jd-ii-a-v1.md"
SYS, SYSDOC = "evidence/jd/round-3/system.json", "docs/jd-ii-b-v1.md"
KINDS = {"PROOF", "EMPIRICAL", "HYPOTHESIS", "DESIGN"}
MARK = re.compile(r"<!-- jd:([\w.-]+) -->(.*?)<!-- /jd -->")


def path(p):
    return os.path.join(REPO, p)


def load(p):
    with open(path(p), encoding="utf-8") as f:
        return json.load(f)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def audit():
    """Counts over the frozen EVAL benchmark and rounds 3 and 4 (docs/jd-v1.md, JD08)."""
    ev = lambda f: load("evidence/eval/" + f)
    bench, facts = ev("benchmark.json"), {f["id"]: f for f in ev("evidence.json")["facts"]}
    slots = {s["phenomenon"]: s for s in ev("evidence.json")["slots"]}
    r3 = {r["phenomenon"]: r["independent"] for r in ev("round-3/ratings.json")["ratings"]}
    sd = {r["phenomenon"]: r for r in ev("round-4/sd.json")["rows"]}
    ph = [p for p in bench["phenomena"] if p["scope"] == "in" and not p["control"]]
    val = lambda p, d: p["external"][d]["value"]
    dims = ["boundary", "cardinality", "association", "connection", "consequence"]

    def rep(p):
        dim = [r3[p["id"]][k] for k in ("component", "composition", "observation")]
        s = {x.get("strength") for x in dim if x["verdict"] != "MET"}
        return "met" if not s else next(k for k in ("declared_out_of_scope", "evidence", "no_known_representation") if k in s)

    roles = lambda p: {facts[f]["role"] for f in p["external"]["boundary"]["facts"]}
    b = [p for p in ph if val(p, "boundary") != "undetermined"]
    claims = [c for c in ev("claims.json")["claims"] if c["kind"] == "phenomenon" and c.get("phenomenon") in {p["id"] for p in ph}]
    known = lambda ds: sum(any(val(p, d) != "undetermined" for d in ds) for p in ph)
    pct = lambda n: f"{100 * n / len(ph):.1f}"
    out = {"D": len(ph), "claims": len(claims), "claims.exists": sum(c["quantifier"] == "exists" for c in claims)}
    for d in dims:
        for v in ("yes", "no", "undetermined"):
            out[f"{d}.{v}"] = sum(val(p, d) == v for p in ph)
    manifest = sum(sd[p["id"]]["boundary"].get("manifest") == "yes" for p in b)
    out.update({
        "known.boundary": len(b), "known.boundary.pct": pct(len(b)), "known.manifest": manifest, "known.manifest.pct": pct(manifest),
        "known.three": known(dims[:3]), "known.four": known(dims[:4]), "known.five": known(dims),
        "label.boundary.no_outcome_fact": sum("outcome" not in roles(p) for p in b),
        "label.boundary.mechanism_only": sum(roles(p) == {"mechanism"} for p in b),
        "label.boundary.in_readings": sum(bool(set(p["external"]["boundary"]["facts"]) & set(slots[p["id"]]["readings"]["facts"])) for p in b),
        "controls": sum(p["control"] for p in bench["phenomena"]),
        "controls.boundary_known": sum(p["control"] and val(p, "boundary") != "undetermined" for p in bench["phenomena"]),
        "exposure.held_out": bench["denominators"]["by_exposure"]["held_out"], "exposure.prior_use": bench["denominators"]["by_exposure"]["prior_use"],
        "family.portswigger": bench["denominators"]["by_family"]["PortSwigger only"],
        "reliability.not_verified": sum(bench["denominators"]["by_reliability"].get(k, 0) for k in ("MIXED", "UNVERIFIED")),
        "constant.boundary": out["boundary.yes"], "constant.cardinality": out["cardinality.yes"],
        "known.cardinality": out["cardinality.yes"] + out["cardinality.no"]})
    c = collections.Counter((rep(p), val(p, "boundary") != "undetermined") for p in ph)
    for k in ("met", "no_known_representation", "declared_out_of_scope", "evidence"):
        out[f"rep.{k}"] = c[k, True] + c[k, False]
        out[f"rep.{k}.no_conclusion"] = c[k, False]
    out["rep.met.not_described"] = sum(rep(p) == "met" and r3[p["id"]]["description"]["verdict"] != "MET" for p in ph)
    return out


def lift(x):
    """A record of jd_eval as an execution of JDDomain: shift to 0; a reader message
    [s, m) gets the next start as its consumption end, the last one its message end
    (the record does not keep it; neither target reads it)."""
    o = x["w"][0][0] if x["w"] else 0                   # JDDomain.no_writes: then r is empty too
    w = [(a - o, b - o) for a, b in x["w"]]
    r = [(s - o, m - o) for s, m in x["r"]]
    return w, [(s, m, r[i + 1][0] if i + 1 < len(r) else m) for i, (s, m) in enumerate(r)]


def legal(w, r):
    """JDDomain.Legal."""
    p = 0
    for a, b in w:
        if not (a == p and a < b):
            return False
        p = b
    p = 0
    for s, m, c in r:
        if not (s == p and s < m <= c):
            return False
        p = c
    return all(c <= (w[-1][1] if w else 0) for _, _, c in r)


def qcross(w, r):
    """JDDomain.QCross."""
    return any(all(not (a == s and m <= b) for a, b in w) for s, m, _ in r)


def qend(w, r):
    """JDDomain.QEnd."""
    return any(a == s and m != b for s, m, _ in r for a, b in w)


def exact_of(w, r):
    """JD-F14: what the record says of JDProfile.Exact (message end = consumption end).
    A gap before the next start refutes it; the last message's consumption end is not
    recorded, but Legal (m <= c <= wend) fixes it when m reaches the end of what was written."""
    if any(m != c for _, m, c in r[:-1]):
        return False
    if not r or r[-1][1] == w[-1][1]:
        return True
    return None


def projection(suite):
    """JD-F10, JD-F14: (number of records, counter of Exact: True / False / None, errors)."""
    runs = [x for c in suite["cases"] for u in c["units"] for x in u["runs"]] + J.sealed(J.SEED, J.SEALED)
    bad, exact = [], collections.Counter()
    for x in runs:
        w, r = lift(x)
        if not legal(w, r):
            bad.append(f"projection: {x.get('id', x)} is not a legal execution of D1")
        elif (qcross(w, r), qend(w, r)) != (J.q_cross(x), J.q_end(x)):
            bad.append(f"projection: {x.get('id', x)}: jd_eval and JDDomain disagree")
        exact[exact_of(w, r)] += 1
    return len(runs), exact, bad


REG, CONTRACT, EBREQ, DECDOC = ("evidence/jd/candidates/registry.json", "docs/jdc-contract-v1.md",
                                "evidence/eb/round-1/requirements.json", "docs/jd-eb-decisions-v1.md")
TASKS = {"ET-VERDICT": "RQ-03", "ET-EXPLAIN": "RQ-23"}
CLASSES = {"E": None, "E_apart": "E", "E_cond": None, "E_cond_apart": "E_cond"}
CONDITIONS = ["SEMANTICS", "GROUND", "NON_CIRCULAR", "SATISFIABLE", "SCOPE"]
RESOLVES = {"OQ-10": "CF-02", "OQ-11": "CF-03"}       # the conflicts of EB that a decision settles


def decisions(opens, reqs, reg, eb, read):
    """JD-D08: one decision, the same everywhere. read(p) is the text of a file or None."""
    out = []
    rq = {r["id"]: r for r in reqs}
    ebr = {r["id"]: r for r in eb["requirements"]}
    doc = read(DECDOC) or ""
    for q in opens:
        i, st, d = q["id"], q.get("status"), q.get("decision")
        if st not in (None, "OPEN", "待裁决", "DECIDED"):
            out.append(f"{i}: status {st}")
        if (st == "DECIDED") != bool(d):
            out.append(f"{i}: a decision, and only a decided question, has one")
        if st == "待裁决" and ebr.get(i, {}).get("status") not in (None, "PENDING"):
            out.append(f"{i}: pending in JD, not in the EB trace")
        if not d:
            continue
        if not (d.get("option") and d.get("date") and d.get("text") and d.get("rules")):
            out.append(f"{i}: the decision needs option, date, text and rules")
        for r in d.get("rules", []):
            if r not in rq:
                out.append(f"{i}: the decision names {r}, which is not a requirement")
            elif i not in rq[r]["refs"]:
                out.append(f"{r}: does not refer back to {i}")
            if r not in ebr:
                out.append(f"{r}: not traced by EB")
        if d.get("record") != DECDOC or i not in doc or f"选项 {d.get('option')}" not in doc and f"{d.get('option')}：" not in doc:
            out.append(f"{i}: not recorded in {DECDOC}")
        if ebr.get(i, {}).get("status") == "PENDING":
            out.append(f"{i}: decided in JD, still pending in the EB trace")
        cf = ebr.get(RESOLVES.get(i), {})
        if i in RESOLVES and cf.get("resolution", {}).get("state") != "RESOLVED":
            out.append(f"{RESOLVES[i]}: {i} is decided, the conflict is not resolved in the EB trace")
    decided = {q["id"] for q in opens if q.get("status") == "DECIDED"}
    if "OQ-10" in decided:
        for t, r in TASKS.items():
            if r not in rq or t not in rq[r]["statement"]:
                out.append(f"{r}: does not say it is the rule of {t}")
    c, text = reg["contract"], read(CONTRACT) or ""
    first = text.split("\n", 1)[0]
    if c["version"] not in first:
        out.append(f"{CONTRACT}: its title is not {c['version']}")
    for h in c.get("history", []):
        if h.get("doc") and h["version"] not in ((read(h["doc"]) or "").split("\n", 1)[0]):
            out.append(f"{h['doc']}: not the text of {h['version']}")
    if c.get("base") and c["base"] not in [h["version"] for h in c.get("history", [])]:
        out.append(f"contract: the base {c['base']} is not kept in the history")
    tasks = {t["id"]: t for t in reg["explanation_interface"].get("tasks", [])}
    if decided >= {"OQ-10"} and {k: t.get("rule") for k, t in tasks.items()} != TASKS:
        out.append("registry: the two tasks and their rules")
    cls = {x["id"]: x.get("subset_of") for x in reg.get("evidence_classes", [])}
    if decided >= {"OQ-11", "OQ-14"} and cls != CLASSES:
        out.append("registry: the four evidence classes and their inclusions")
    conds = [x["id"] for x in reg.get("conditional_admission", [])]
    if "OQ-14" in decided:
        if conds != CONDITIONS:
            out.append("registry: the five conditions of a conditional explanation")
        for k in CONDITIONS:
            if k not in rq.get("RQ-27", {}).get("statement", "") or k not in text:
                out.append(f"{k}: not in RQ-27 and the contract")
    for k in [*TASKS, *CLASSES]:
        if decided >= {"OQ-10", "OQ-11", "OQ-14"} and k not in text:
            out.append(f"{CONTRACT}: no {k}")
    if "OQ-11" in decided and "OQ-11" not in next((g["note"] for g in reg["grades"] if g["id"] == "G-SAME"), ""):
        out.append("G-SAME: the grade does not carry the decision on OQ-11")
    return out


GAIN_REGIONS = ["GR-APPLY", "GR-ANSWER", "GR-SAFE", "GR-QUESTION", "GR-HISTORY"]
LRDEC = ["evidence/lr/round-4/decisions.json", "evidence/lr/round-5/decisions.json", "evidence/lr/round-6/decisions.json", "evidence/lr/round-7/decisions.json"]


def lr_feedback(sysm, lr, text, ref):
    """LR's advice to JD (section 8 of docs/lr-v4.md, lr-v5.md, ...) as JD registers it: every item
    addressed to JD, once, with the ruling LR records, theorems that exist, JD's own
    objects, and a mention in the report."""
    out = []
    mine = {x["id"]: x for r in lr for x in r["advice"] if x["to"] == "JD"}
    got = sysm.get("lr_feedback", {}).get("entries", [])
    ids = [x["id"] for x in got]
    if sorted(ids) != sorted(mine):
        out.append(f"lr_feedback: the items are {sorted(ids)}, LR addresses {sorted(mine)} to JD")
    own = {o["id"] for o in sysm["obligations"]} | {t["id"] for t in sysm["t0"]}
    for x in got:
        i = x["id"]
        if i in mine and x.get("ruling") != mine[i]["ruling"]:
            out.append(f"{i}: ruling {x.get('ruling')}, LR records {mine[i]['ruling']}")
        if not x.get("scope") or not x.get("refs"):
            out.append(f"{i}: a scope and theorems")
        for r in x.get("refs", []):
            ref(i, r)
        for a in x.get("affects", []):
            if a not in own:
                out.append(f"{i}: affects {a}, which is not JD's")
        if i not in text:
            out.append(f"{SYSDOC}: {i} is not in the report")
    g = sysm.get("gain_criterion")
    if g:
        if [x["id"] for x in g["regions"]] != GAIN_REGIONS:
            out.append("gain_criterion: the five regions")
        if "LRComp.gain_iff" not in g["refs"] or not g.get("nonempty"):
            out.append("gain_criterion: LRComp.gain_iff and the non-empty family")
        for r in g["refs"]:
            ref("gain_criterion", r)
        for i in GAIN_REGIONS:
            if i not in text:
                out.append(f"{SYSDOC}: {i} is not in the report")
    return out


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    errs = []
    err = errs.append
    counts = audit()
    if "--write" in argv:
        with open(path(D + "benchmark-audit.json"), "w", encoding="utf-8") as f:
            f.write(J.dump({"schema": "jd-audit/1", "source": "evidence/eval/（基准 eval-benchmark-v1，轮次 round-3、round-4），由 scripts/check-jd.py --write 生成", "counts": counts}))
    if load(D + "benchmark-audit.json")["counts"] != counts:
        err("benchmark-audit.json is not what the EVAL data give (check-jd.py --write)")

    base = load(D + "baseline.json")
    for o in base["objects"]:
        for f in o["files"]:
            git = subprocess.run(["git", "-C", REPO, "show", f"{base['commit']}:{f['path']}"], capture_output=True)
            if git.returncode == 0 and sha(git.stdout) != f["sha256"]:
                err(f"baseline {o['id']}: {f['path']} at {base['commit'][:7]} is not the registered file")
            if f["frozen"]:
                with open(path(f["path"]), "rb") as g:
                    if sha(g.read()) != f["sha256"]:
                        err(f"baseline {o['id']}: frozen file {f['path']} changed")

    pilot, facts = load(D + "encoding-pilot.json"), {f["id"] for f in load("evidence/eval/evidence.json")["facts"]}
    ph = {p["id"]: p for p in load("evidence/eval/benchmark.json")["phenomena"]}
    result = {}
    for c in pilot["cases"]:
        if set(c["premises"]) & set(c["label_facts"]):
            err(f"pilot {c['id']}: a premise is also the ground of the label")
        if not set(c["premises"]) | set(c["label_facts"]) <= facts:
            err(f"pilot {c['id']}: unknown fact")
        dim = "association" if "Q-ASSOC" in c["labels"] else "boundary"
        if set(c["label_facts"]) != set(ph[c["based_on"]]["external"][dim]["facts"]):
            err(f"pilot {c['id']}: the ground of the label is not the benchmark's")
        result[c["id"]] = J.evidence(c)
    if load(D + "encoding-pilot-result.json")["evidence"] != result:
        err("encoding-pilot-result.json is not the computed result")

    reqs, std = load(D + "requirements.json")["requirements"], load(D + "standards.json")["standards"]
    rules, opens = load(D + "decision-rules.json"), load(D + "open-questions.json")["questions"]
    states = load(D + "states.json")
    ids = [x["id"] for l in (reqs, std, rules["rules"], opens) for x in l]
    if len(ids) != len(set(ids)):
        err("duplicate identifier")
    if [s["code"] for s in states["primary"]] != J.PRIMARY:
        err("states.json and jd_eval.PRIMARY differ")
    def ref(who, r, more=()):
        if m := re.fullmatch(r"([A-Z]\w*)\.(\w+)", r):
            p = path(f"theories/{m[1]}.v")
            if not os.path.isfile(p) or not re.search(rf"\b(Theorem|Lemma|Corollary|Example|Definition|Fixpoint|Record|Inductive)\s+{m[2]}\b", open(p, encoding="utf-8").read()):
                err(f"{who}: no {r}")
        elif not (r in ids or r in more or os.path.exists(path(r.split("#")[0]))):
            err(f"{who}: no {r}")

    for x in [*reqs, *std, *rules["rules"], *opens]:
        if "kind" in x and x["kind"] not in KINDS:
            err(f"{x['id']}: kind {x['kind']}")
        for r in x.get("refs", []):
            ref(x["id"], r)

    for name in ("rehearsal/suite.json",):
        for e in J.check_suite(load(D + name)):
            err(f"{name}: {e}")

    def read(p):
        if not os.path.isfile(path(p)):
            return None
        with open(path(p), encoding="utf-8") as f:
            return f.read()
    derr = decisions(opens, reqs, load(REG), load(EBREQ), read)
    errs.extend(derr)
    ndec = sum(q.get("status") == "DECIDED" for q in opens)

    nproj, nexact, perr = projection(load(D + "rehearsal/suite.json"))
    errs.extend(perr)

    suff = load(SUFF)
    obl = [o["id"] for o in suff["obligations"]]
    values = set(suff["values"])
    if values != {"PROVED", "CONDITIONAL", "REFUTED", "OPEN", "NOT_APPLICABLE"}:
        err("sufficiency.json: values")
    cells = [(f"{row['target']}/{c}", row["cells"].get(c)) for row in suff["matrix"]["rows"] for c in suff["matrix"]["columns"]]
    cells = [(f"{row['target']}/{row['domain']}/{c}", v) for row in suff["matrix"]["rows"] for c, v in ((c, row["cells"].get(c)) for c in suff["matrix"]["columns"])]
    if sorted((r["target"], r["domain"]) for r in suff["matrix"]["rows"]) != sorted((t, d) for t in ("Q-CROSS", "Q-END") for d in suff["matrix"]["domains"]) \
            or any(v is None for _, v in cells):
        err("sufficiency.json: the matrix needs every column for Q-CROSS and Q-END on every domain")
    for who, x in [*((k, v) for k, v in cells if v), *((i["id"], i) for i in suff["interfaces"])]:
        v = x.get("value", x.get("status"))
        if v not in values:
            err(f"{who}: value {v}")
        if v == "CONDITIONAL" and not x.get("condition"):
            err(f"{who}: CONDITIONAL without a condition")
        if v == "OPEN" and not any(r in obl for r in x["refs"]):
            err(f"{who}: OPEN without an obligation")
        if not x["refs"]:
            err(f"{who}: no reference")
        for r in [*x["refs"], *x.get("theorems", [])]:
            ref(who, r, obl)
    for t in suff["targets"]:
        for k in ("definition", "procedure", "agreement", "sd"):
            ref(t["id"], t[k])
    for r in suff["domain"]["legal_execution"] + suff["domain"]["abstract_execution"] + [suff["domain"]["legal"], suff["domain"]["record_projection"]]:
        ref("D1", r)
    sysm = load(SYS)
    sobl = [o["id"] for o in sysm["obligations"]]
    scells = [(f"{r['id']}/{c}", r["cells"].get(c)) for r in sysm["matrix"]["rows"] for c in sysm["matrix"]["columns"]]
    if any(v is None for _, v in scells):
        err("system.json: the matrix needs every column on every row")
    for who, x in [*((k, v) for k, v in scells if v), *((t["id"], t) for t in sysm["t0"])]:
        if x["value"] not in values:
            err(f"{who}: value {x['value']}")
        if x["value"] == "CONDITIONAL" and not x.get("condition"):
            err(f"{who}: CONDITIONAL without a condition")
        if x["value"] == "OPEN" and not any(r in sobl for r in x["refs"]):
            err(f"{who}: OPEN without an obligation")
        for r in x["refs"]:
            ref(who, r, sobl)
    for l in sysm["levels"]:
        for r in (l["ref"], l.get("general")):
            if r:
                ref(l["id"], r)
    for rel in sysm["relations"]:
        for r in rel["refs"]:
            ref("relation", r)
    for o in sysm["obligations"]:
        for r in o["refs"]:
            ref(o["id"], r)
    stext = open(path(SYSDOC), encoding="utf-8").read()
    errs.extend(lr_feedback(sysm, [load(r) for r in LRDEC], stext, ref))
    for i in sobl + [r["id"] for r in sysm["matrix"]["rows"]] + [t["id"] for t in sysm["t0"]]:
        if i not in stext:
            err(f"{SYSDOC}: {i} is not in the report")
    for i in re.findall(r"\bRS-\d+\b", stext):
        if i not in sobl:
            err(f"{SYSDOC}: no {i}")

    text = open(path(SDOC), encoding="utf-8").read()
    for i in obl + [x["id"] for x in suff["interfaces"]]:
        if i not in text:
            err(f"{SDOC}: {i} is not in the report")
    for i in re.findall(r"\b(?:RO|IF)-\d+\b", text):
        if i not in obl + [x["id"] for x in suff["interfaces"]]:
            err(f"{SDOC}: no {i}")

    for d in DOCS:
        text = open(path(d), encoding="utf-8").read()
        for k, v in MARK.findall(text):
            if str(counts.get(k)) != v:
                err(f"{d}: {k} is {counts.get(k)}, the text says {v}")
        for i in re.findall(r"\b(?:RQ|ST|DR|OQ)-\d+\b", text):
            if i not in ids:
                err(f"{d}: no {i}")
    text = "".join(open(path(d), encoding="utf-8").read() for d in DOCS)
    for i in ids:
        if i not in text:
            err(f"{i} is in no document")
    print("\n".join("check-jd: " + e for e in errs) if errs else f"check-jd: {len(ids)} records, {len(counts)} counts, {len(result)} pilot cases, {len(cells)} matrix cells, {len(suff['interfaces'])} interfaces, {len(scells)} system cells, {nproj} records projected (Exact: {nexact[True]} hold, {nexact[False]} fail, {nexact[None]} unsettled), {ndec} decisions: ok")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
