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
  - JD-II-A (docs/jd-ii-a-v1.md): every cell of the sufficiency matrix and
    every interface has one of the five values and points to theorems that
    exist or to registered obligations; every obligation is in the report.
"""
import collections, hashlib, json, os, re, subprocess, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "scripts"))
import jd_eval as J

D = "evidence/jd/round-1/"
DOCS = ["docs/jd-v1.md", "docs/phase-2.md"]
SUFF, SDOC = "evidence/jd/round-2/sufficiency.json", "docs/jd-ii-a-v1.md"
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

    suff = load(SUFF)
    obl = [o["id"] for o in suff["obligations"]]
    values = set(suff["values"])
    if values != {"PROVED", "CONDITIONAL", "REFUTED", "OPEN", "NOT_APPLICABLE"}:
        err("sufficiency.json: values")
    cells = [(f"{row['target']}/{c}", row["cells"].get(c)) for row in suff["matrix"]["rows"] for c in suff["matrix"]["columns"]]
    if [r["target"] for r in suff["matrix"]["rows"]] != ["Q-CROSS", "Q-END"] or any(v is None for _, v in cells):
        err("sufficiency.json: the matrix needs every column for Q-CROSS and Q-END")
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
    for r in suff["domain"]["legal_execution"] + suff["domain"]["abstract_execution"] + [suff["domain"]["legal"]]:
        ref("D1", r)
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
    print("\n".join("check-jd: " + e for e in errs) if errs else f"check-jd: {len(ids)} records, {len(counts)} counts, {len(result)} pilot cases, {len(cells)} matrix cells, {len(suff['interfaces'])} interfaces: ok")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
