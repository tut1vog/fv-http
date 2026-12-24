#!/usr/bin/env python3
"""SD-II-A registers (docs/sd-ii-a-v1.md): evidence/sd-ii/{coverage,requirements,dependencies}.json.

  python3 scripts/check-sd-ii.py                  check, print nothing on success but one line
  python3 scripts/check-sd-ii.py --report         also print the statistics
  python3 scripts/check-sd-ii.py --write-summary  rewrite the summary block of docs/sd-ii-a-v1.md

What is checked:
  - the units are exactly the 54 units of the frozen EVAL benchmark, once each, and the
    benchmark is the frozen one (its hash in evidence/eval/freeze.json); title and every
    copied eval field equal the benchmark's;
  - facts.confirmed are exactly the facts the benchmark's external judgement cites for a
    dimension it decides (so no requirement is read off a candidate's verdict);
    facts.violating are those of a violating dimension decided "yes" (a fact that only
    supports a "no" is confirmed, but is no violation), and facts.by_requirement are
    those of the dimensions of that requirement's kind of violation;
  - status, causes, conditions, arguments and basis kinds are registered; CONTROL iff the
    benchmark marks a control; OUT_OF_SCOPE iff the scope review says OUT, with a reason;
    a change of scope against EVAL has a reason;
  - every unit that is not COVERED, CONTROL or OUT_OF_SCOPE has a cause; G3 needs an
    independent argument (g3.argument and an ARG basis); GAP needs G3, a fact that
    supports a violation of one of its requirements, the argument A-CARRIER or A-RESP,
    and a grade: CONFIRMED needs a witness (F_h, B, V_h, declared names), CANDIDATE
    says what is missing; CONDITIONAL needs conditions;
  - a unit with C-HIDDEN or C-OVERREAD (exactly one; they are not interchangeable) says
    how far the source establishes that commit; sd10.definition (does the violation, taken
    as given, entail an SD violation?) is separate from sd10.status and agrees with the
    commit evidence and the gap's grade;
    COVERED needs a basis that is neither an encoded EVAL object nor an argument only;
  - every Rocq reference names a declaration of theories/ (a module that only exists on a
    pending pull request must be registered under pending); facts, claims, EB items, EV
    controls and TD-Σ classes exist;
  - requirements: each requirement's cases equal the units that cite it; a RETAINED or
    CANDIDATE requirement has a unit with a fact supporting its kind of violation; MERGED
    names its targets; PARTLY_MERGED and PROVISIONAL_CAUSE name an open question;
    properties and controls reference registered requirements and units;
  - dependencies: registered targets and causes, existing units;
  - the numbers of the summary block and the statuses of the unit table of
    docs/sd-ii-a-v1.md are the computed ones.
"""
import argparse, glob, hashlib, json, os, re, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
DOC = "docs/sd-ii-a-v1.md"
STATUSES = ["COVERED", "CONDITIONAL", "PARTIAL", "GAP", "UNDETERMINED", "OUT_OF_SCOPE", "CONTROL"]
CAUSES = ["G1", "G2", "G3", "G4", "G5"]
KINDS = ["DEF", "THM", "FACT", "ARG", "EVAL", "EB", "EV", "DOC"]
TARGETS = ["HF", "HS", "TD", "SC", "SD-II"]
REQ_STATUS = ["RETAINED", "CANDIDATE", "MERGED", "PARTLY_MERGED", "PROVISIONAL_CAUSE"]
GRADES = ["CONFIRMED", "CANDIDATE"]
DEFINITION = ["ENTAILED", "PARTIAL", "REFUTED", "OPEN"]
COMMIT_EVIDENCE = ["STATED", "INFERRED", "NOT_ESTABLISHED"]
COMMIT_FORM = {"C-HIDDEN": "HIDDEN", "C-OVERREAD": "OVERREAD"}
# External dimensions whose "yes" is a violation (connection is a precondition), and the
# ones that support each requirement's kind of violation.
VIOLATING = ["boundary", "cardinality", "association", "consequence"]
BY_REQ = {"R1": ["boundary", "cardinality"], "R7": ["association"], "R3": ["consequence"], "R6": ["consequence"]}
DECL = r"^\s*(?:Local\s+|Global\s+|#\[[^\]]*\]\s*)*(?:Theorem|Lemma|Corollary|Fact|Remark|Proposition|Example|Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Record|Structure|Class|Instance|Let|Variant|Notation|Parameter|Axiom)\s+"
ROCQ = re.compile(r"^[A-Z][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_']*)+$")


def load(root, p):
    with open(os.path.join(root, p), encoding="utf-8") as f:
        return json.load(f)


def supporting(external, dims):
    """The facts of the dimensions [dims] that the benchmark decides "yes"."""
    return sorted({f for d in dims if external[d]["value"] == "yes" for f in external[d]["facts"]})


def expected_definition(u):
    """What sd10.definition must be, given the status, the commit evidence and the grade."""
    s = u["sd10"]["status"]
    if s in ("CONTROL", "OUT_OF_SCOPE"): return None
    if s == "COVERED": return "ENTAILED"
    if s == "PARTIAL": return "PARTIAL"
    if s == "CONDITIONAL":
        return "OPEN" if (u["sd10"].get("commit") or {}).get("evidence") == "NOT_ESTABLISHED" else "ENTAILED"
    if s == "GAP": return "REFUTED" if (u.get("gap") or {}).get("grade") == "CONFIRMED" else "OPEN"
    return "OPEN"


class Ctx:
    def __init__(self, root):
        self.root = root
        self.cache = {}

    def vtext(self, m):
        if m not in self.cache:
            p = os.path.join(self.root, "theories", m + ".v")
            self.cache[m] = open(p, encoding="utf-8").read() if os.path.isfile(p) else None
        return self.cache[m]

    def declared(self, ref):
        m, n = ref.split(".", 1)
        t = self.vtext(m)
        if t is None:
            return None
        name = n.split(".")[-1]
        return re.search(DECL + re.escape(name) + r"\b", t, re.M) is not None


def summary(cov, req, dep):
    units = cov["units"]
    st = {s: 0 for s in STATUSES}
    for u in units:
        st[u["sd10"]["status"]] = st.get(u["sd10"]["status"], 0) + 1
    main = [u for u in units if u["sd10"]["status"] not in ("CONTROL", "OUT_OF_SCOPE")]
    causes = {g: sum(1 for u in main if g in u["causes"]) for g in CAUSES}
    rs = {r["id"]: r for r in req["requirements"]}
    out = {"units": len(units), "main": len(main), "rescoped": sum(1 for u in units if u["scope_review"]["changed"]),
           "boundary": sum(1 for u in units if u["scope_review"]["boundary_case"]),
           "retained": sum(1 for r in rs.values() if r["status"] == "RETAINED"),
           "deps": len(dep["dependencies"]), "props": len(req["properties"]), "freedoms": len(req["controls"])}
    out.update({"st." + s: n for s, n in st.items()})
    out.update({"cause." + g: n for g, n in causes.items()})
    for r in rs.values():
        out["req." + r["id"]] = len(r["cases"])
    for g in GRADES:
        out["gap." + g] = sum(1 for u in main if (u.get("gap") or {}).get("grade") == g)
    for v in DEFINITION:
        out["def." + v] = sum(1 for u in main if u["sd10"].get("definition") == v)
    for v in COMMIT_EVIDENCE:
        out["commit." + v] = sum(1 for u in main if (u["sd10"].get("commit") or {}).get("evidence") == v)
    out["candidates"] = sum(1 for r in rs.values() if r["status"] == "CANDIDATE")
    out["gap.R3"] = sum(1 for u in main if u["sd10"]["status"] == "GAP" and "R3" in u["requirements"])
    return out


def render(s):
    rows = [("评价单元", "units"), ("研究范围内的历史现象", "main"), ("复审后改变范围", "rescoped"),
            ("HTTP 与应用交界的案例", "boundary")] + [(x, "st." + x) for x in STATUSES] + \
           [(f"GAP 的证据等级：{g}", "gap." + g) for g in GRADES] + \
           [(f"定义层面：{v}", "def." + v) for v in DEFINITION] + \
           [(f"提交证据：{v}", "commit." + v) for v in COMMIT_EVIDENCE] + \
           [(f"{g}（未覆盖原因，可多选）", "cause." + g) for g in CAUSES] + \
           [("保留的安全要求", "retained"), ("候选的安全要求", "candidates"), ("登记的已有性质", "props"), ("正常行为的自由度", "freedoms"), ("跨分支依赖", "deps")]
    lines = ["<!-- sd-ii-summary:begin -->", "", "由 `scripts/check-sd-ii.py --write-summary` 从 `evidence/sd-ii/` 生成，CI 检查一致。", "",
             "| 项 | 数目 |", "| --- | --- |"]
    lines += [f"| {a} | {s[k]} |" for a, k in rows]
    lines += ["", "<!-- sd-ii-summary:end -->"]
    return "\n".join(lines)


def check(root=ROOT):
    errs = []
    err = errs.append
    ctx = Ctx(root)
    cov = load(root, "evidence/sd-ii/coverage.json")
    req = load(root, "evidence/sd-ii/requirements.json")
    dep = load(root, "evidence/sd-ii/dependencies.json")
    bench = load(root, "evidence/eval/benchmark.json")
    freeze = load(root, "evidence/eval/freeze.json")
    h = hashlib.sha256(open(os.path.join(root, "evidence/eval/benchmark.json"), "rb").read()).hexdigest()
    if freeze["files"].get("evidence/eval/benchmark.json") != h:
        err("evidence/eval/benchmark.json is not the frozen benchmark (evidence/eval/freeze.json)")
    if cov["baseline"]["benchmark_sha256"] != h:
        err("coverage.json: baseline.benchmark_sha256 is not the benchmark's hash")
    facts = {f["id"] for f in load(root, "evidence/eval/evidence.json")["facts"]}
    claims = {c["id"] for c in load(root, "evidence/eval/claims.json")["claims"]}
    ev = {c["id"] for c in load(root, "evidence/ev/controls.json")["controls"]}
    hc = load(root, "evidence/td-sigma/historical-correspondence.json")
    hcs = {c["id"] for c in hc["classes"]}
    items = set()
    for p in glob.glob(os.path.join(root, "evidence/eb-runs/dev-run-1/first.json")):
        items |= {x["item"] for x in json.load(open(p, encoding="utf-8"))["raw"]["phenomena"]}
    pending = {m: pr for pr, x in cov.get("pending", {}).items() for m in x["modules"]}
    args = cov["arguments"]
    conds = cov["conditions"]

    def rocq(who, ref):
        if not ROCQ.match(ref):
            err(f"{who}: {ref!r} is not Module.name"); return
        d = ctx.declared(ref)
        if d is None:
            if ref.split(".")[0] not in pending:
                err(f"{who}: theories/{ref.split('.')[0]}.v does not exist and the module is not registered under pending")
        elif not d:
            err(f"{who}: {ref} is not declared in theories/{ref.split('.')[0]}.v")

    def anyref(who, ref):
        if re.match(r"^F-", ref):
            if ref not in facts: err(f"{who}: fact {ref} does not exist")
        elif ref.startswith(("docs/", "evidence/")):
            if not os.path.exists(os.path.join(root, ref)): err(f"{who}: {ref} does not exist")
        elif ROCQ.match(ref):
            rocq(who, ref)

    for k, a in args.items():
        for r in a["refs"] + a.get("witnesses", []):
            anyref(f"argument {k}", r)

    vd = cov["violation_dimensions"]
    if vd["violating"] != VIOLATING or vd["by_requirement"] != BY_REQ:
        err("coverage.json: violation_dimensions differ from the checker's")
    claim_facts = {c["id"]: set(c["facts"]) for c in load(root, "evidence/eval/claims.json")["claims"]}

    # units against the benchmark
    B = {p["id"]: p for p in bench["phenomena"]}
    ids = [u["id"] for u in cov["units"]]
    if len(ids) != len(set(ids)):
        err("coverage.json: a unit is registered twice")
    if set(ids) != set(B):
        err(f"coverage.json: units differ from the benchmark: missing {sorted(set(B) - set(ids))}, extra {sorted(set(ids) - set(B))}")
    if len(B) != 54:
        err(f"the benchmark has {len(B)} units, not 54")
    U = {}
    for u in cov["units"]:
        i = u["id"]; U[i] = u
        if i not in B:
            continue
        p = B[i]; e = u["eval"]
        if u["title"] != p["title"]: err(f"{i}: title differs from the benchmark")
        if e["scope"] != p["scope"] or e["control"] != p["control"] or e["direction"] != p["key"]["direction"] or e["legs"] != p["key"]["legs"]:
            err(f"{i}: eval scope, control, direction or legs differ from the benchmark")
        if e["external"] != {d: v["value"] for d, v in p["external"].items()}:
            err(f"{i}: eval.external differs from the benchmark")
        if e["claims"] != p["claims"]:
            err(f"{i}: eval.claims differ from the benchmark")
        conf = sorted({f for d in p["external"].values() if d["value"] != "undetermined" for f in d["facts"]})
        if sorted(u["facts"]["confirmed"]) != conf:
            err(f"{i}: facts.confirmed must be the facts of the benchmark's decided external dimensions {conf}")
        viol = supporting(p["external"], VIOLATING)
        if u["facts"]["violating"] != viol:
            err(f"{i}: facts.violating must be the facts of the violating dimensions decided yes {viol}")
        byreq = {r: supporting(p["external"], BY_REQ[r]) for r in u["requirements"] if r in BY_REQ}
        if u["facts"]["by_requirement"] != byreq:
            err(f"{i}: facts.by_requirement must be {byreq}")
        s = u["sd10"]["status"]
        if s not in STATUSES:
            err(f"{i}: unknown status {s}"); continue
        sr = u["scope_review"]
        if (s == "CONTROL") != bool(p["control"]):
            err(f"{i}: CONTROL exactly for the benchmark's controls")
        if (s == "OUT_OF_SCOPE") != (sr["value"] == "OUT"):
            err(f"{i}: OUT_OF_SCOPE exactly when the scope review says OUT")
        if sr["value"] not in ("IN", "OUT", "CONTROL"):
            err(f"{i}: scope_review.value {sr['value']}")
        if not sr.get("reason"):
            err(f"{i}: the scope review has no reason")
        changed = sr["value"] != "CONTROL" and (sr["value"] == "IN") != (p["scope"] == "in")
        if sr["changed"] != changed:
            err(f"{i}: scope_review.changed must be {changed}")
        for g in u["causes"]:
            if g not in CAUSES: err(f"{i}: unknown cause {g}")
        if s not in ("COVERED", "CONTROL", "OUT_OF_SCOPE") and not u["causes"]:
            err(f"{i}: a unit that is not fully covered needs a cause")
        if s in ("CONTROL", "OUT_OF_SCOPE") and (u["causes"] or u["requirements"]):
            err(f"{i}: {s} carries no cause and no requirement")
        if s not in ("CONTROL", "OUT_OF_SCOPE") and not u["requirements"]:
            err(f"{i}: an in-scope unit needs at least one requirement")
        basis = u["sd10"]["basis"]
        if not basis:
            err(f"{i}: no basis")
        kinds = {b["kind"] for b in basis}
        for b in basis:
            k, r = b["kind"], b["ref"]
            w = f"{i} basis {r}"
            if k not in KINDS: err(f"{w}: unknown kind {k}")
            elif k in ("DEF", "THM"): rocq(w, r)
            elif k == "FACT" and r not in facts: err(f"{w}: no such fact")
            elif k == "ARG" and r not in args: err(f"{w}: no such argument")
            elif k == "EB" and r not in items: err(f"{w}: no such EB item")
            elif k == "EV" and r not in ev: err(f"{w}: no such EV control")
            elif k == "DOC" and not os.path.exists(os.path.join(root, r)): err(f"{w}: no such file")
        for c in u["sd10"]["conditions"]:
            if c not in conds: err(f"{i}: unknown condition {c}")
        if s == "CONDITIONAL" and not u["sd10"]["conditions"]:
            err(f"{i}: CONDITIONAL names its conditions")
        if "G3" in u["causes"]:
            if not (u.get("g3") or {}).get("argument") or "ARG" not in kinds:
                err(f"{i}: G3 needs an independent argument (g3.argument and an ARG basis)")
        if s == "GAP":
            if "G3" not in u["causes"]: err(f"{i}: GAP is a limitation of the definition, so G3")
            if not any(byreq.values()): err(f"{i}: GAP needs a fact supporting a violation of one of its requirements")
            if not {"A-CARRIER", "A-RESP"} & {b["ref"] for b in basis}: err(f"{i}: GAP needs A-CARRIER or A-RESP")
        gap = u.get("gap")
        if (gap is not None) != (s == "GAP"):
            err(f"{i}: a gap grade exactly for GAP")
        elif gap:
            if gap["grade"] not in GRADES: err(f"{i}: unknown gap grade {gap['grade']}")
            if gap["grade"] == "CONFIRMED":
                w = gap.get("witness") or {}
                if not w.get("execution") or not w.get("refs") or not all(gap.get(k) for k in ("F_h", "B", "V_h")):
                    err(f"{i}: a CONFIRMED gap needs a compatible execution: witness, F_h, B and V_h")
                for r in [w.get("execution")] * bool(w.get("execution")) + w.get("refs", []): rocq(f"{i} gap", r)
            elif not gap.get("missing"): err(f"{i}: a CANDIDATE gap says what is missing")
        forms = [COMMIT_FORM[c] for c in u["sd10"]["conditions"] if c in COMMIT_FORM]
        cm = u["sd10"].get("commit")
        if s in ("CONDITIONAL", "PARTIAL") and len(forms) != 1:
            err(f"{i}: exactly one of C-HIDDEN and C-OVERREAD")
        if ([cm["form"]] if cm else []) != forms:
            err(f"{i}: sd10.commit must record the form of its commit condition {forms}")
        if cm:
            if cm["evidence"] not in COMMIT_EVIDENCE: err(f"{i}: unknown commit evidence {cm['evidence']}")
            known = set(conf).union(*(claim_facts.get(c, set()) for c in p["claims"]))
            if not cm["facts"] or not set(cm["facts"]) <= known: err(f"{i}: sd10.commit cites facts of the unit")
            if (cm["form"] == "HIDDEN") != bool({"A-EARLY", "A-SPLIT"} & {b["ref"] for b in basis}):
                err(f"{i}: Hidden goes with A-EARLY or A-SPLIT, Overread with A-LATE")
        if u["sd10"].get("definition") != expected_definition(u):
            err(f"{i}: sd10.definition must be {expected_definition(u)}")
        if s == "COVERED":
            if kinds <= {"ARG"} or (u["cross_refs"].get("eval_sd") or {}).get("derivation") == "encoded" and kinds <= {"ARG", "THM"}:
                err(f"{i}: COVERED needs a faithful representation, not an encoded object or an argument alone")
        x = u["cross_refs"]
        if x.get("td_sigma_class") and x["td_sigma_class"] not in hcs: err(f"{i}: no TD-Σ class {x['td_sigma_class']}")
        for c in x.get("ev_controls", []):
            if c not in ev: err(f"{i}: no EV control {c}")
        for c in e["claims"]:
            if c not in claims: err(f"{i}: no claim {c}")

    # requirements
    rs = {r["id"]: r for r in req["requirements"]}
    for r in req["requirements"]:
        w = f"requirement {r['id']}"
        if r["status"] not in REQ_STATUS: err(f"{w}: status {r['status']}")
        want = sorted(i for i, u in U.items() if r["id"] in u["requirements"])
        if sorted(r["cases"]) != want: err(f"{w}: cases must be the units citing it {want}")
        if r["status"] in ("MERGED", "PARTLY_MERGED"):
            if not r.get("into") or any(x not in rs or rs[x]["status"] != "RETAINED" for x in r["into"]): err(f"{w}: MERGED into a retained requirement")
            if r["cases"]: err(f"{w}: a merged requirement is cited by no unit")
        if r["status"] == "PARTLY_MERGED" and not r.get("merged_part"): err(f"{w}: PARTLY_MERGED names the merged part")
        if r["status"] in ("PARTLY_MERGED", "PROVISIONAL_CAUSE"):
            o = next((x for x in req["open"] if x["id"] == r.get("open")), None)
            if o is None or o["status"] == "RULED": err(f"{w}: {r['status']} names an open question")
        if r["status"] in ("RETAINED", "CANDIDATE"):
            if not any(U[i]["facts"]["by_requirement"].get(r["id"]) for i in r["cases"]): err(f"{w}: {r['status']} needs a case with a fact supporting its kind of violation")
            if not r.get("statement"): err(f"{w}: no statement")
        for x in r.get("refs", []): anyref(w, x)
    for u in U.values():
        for r in u["requirements"]:
            if r not in rs: err(f"{u['id']}: unknown requirement {r}")
            elif rs[r]["status"] in ("MERGED", "PARTLY_MERGED"): err(f"{u['id']}: cites merged requirement {r}")
    for p in req["properties"]:
        for r in p["refs"]: rocq(f"property {p['id']}", r)
        for g in p["guarantees"]:
            if g not in rs: err(f"property {p['id']}: unknown requirement {g}")
        for c in p["cases"]:
            if c not in U: err(f"property {p['id']}: unknown unit {c}")
    for c in req["controls"]:
        for i in c["units"]:
            if i not in U or U[i]["sd10"]["status"] != "CONTROL": err(f"freedom {c['id']}: {i} is not a control unit")
    for c in [u for u in U.values() if u["sd10"]["status"] == "CONTROL"]:
        if c.get("freedom") not in {x["id"] for x in req["controls"]}: err(f"{c['id']}: the control names no registered freedom")
    for o in req.get("observation_limits", []):
        for r in o["refs"]: rocq(f"observation limit {o['id']}", r)
        for i in o["cases"]:
            if i not in U: err(f"observation limit {o['id']}: unknown unit {i}")

    # dependencies
    for d in dep["dependencies"]:
        w = f"dependency {d['id']}"
        if d["to"] not in TARGETS: err(f"{w}: target {d['to']}")
        for g in d["causes"]:
            if g not in CAUSES: err(f"{w}: cause {g}")
        for i in d["cases"]:
            if i not in U: err(f"{w}: unknown unit {i}")
        if not d["cases"]: err(f"{w}: no case")
    if len({d["id"] for d in dep["dependencies"]}) != len(dep["dependencies"]): err("dependencies: duplicate id")

    s = summary(cov, req, dep)
    doc = os.path.join(root, DOC)
    if os.path.isfile(doc):
        t = open(doc, encoding="utf-8").read()
        m = re.search(r"<!-- sd-ii-summary:begin -->.*?<!-- sd-ii-summary:end -->", t, re.S)
        if not m: err(f"{DOC}: no summary block")
        elif m.group(0) != render(s): err(f"{DOC}: the summary block is stale (run --write-summary)")
        rows = dict(re.findall(r"^\| (PH-\d\d) \|.*\| `([A-Z_]+)` \|$", t, re.M))
        if set(rows) != set(U): err(f"{DOC}: the unit table must list every unit once")
        for i, st in rows.items():
            if i in U and U[i]["sd10"]["status"] != st: err(f"{DOC}: {i} is {st} in the unit table, {U[i]['sd10']['status']} in coverage.json")
        for k, v in re.findall(r"<!-- n:([\w.\-]+) -->(\d+)<!-- /n -->", t):
            if k not in s: err(f"{DOC}: unknown number n:{k}")
            elif s[k] != int(v): err(f"{DOC}: n:{k} is {v}, computed {s[k]}")
    else:
        err(f"{DOC} does not exist")
    return errs, s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--report", action="store_true")
    ap.add_argument("--write-summary", action="store_true")
    a = ap.parse_args()
    if a.write_summary:
        _, s = check()
        p = os.path.join(ROOT, DOC)
        t = open(p, encoding="utf-8").read()
        t = re.sub(r"<!-- sd-ii-summary:begin -->.*?<!-- sd-ii-summary:end -->", lambda _: render(s), t, flags=re.S)
        t = re.sub(r"<!-- n:([\w.\-]+) -->\d+<!-- /n -->", lambda m: f"<!-- n:{m.group(1)} -->{s.get(m.group(1), 0)}<!-- /n -->", t)
        open(p, "w", encoding="utf-8").write(t)
    errs, s = check()
    if a.report:
        for k, v in s.items():
            print(f"{k}: {v}")
    for e in errs:
        print("error:", e)
    if errs:
        sys.exit(1)
    print(f"ok: SD-II-A registers consistent ({s['units']} units, {s['main']} in scope, {s['retained']} retained requirements)")


if __name__ == "__main__":
    main()
