#!/usr/bin/env python3
"""Checks of the registry of candidate theories (docs/jd-c-v1.md, JDC01-JDC10;
docs/jd-c-ii-v1.md, JD-F15, JDC11-JDC20; docs/jd-c-iii-v1.md, JDC21-JDC30; docs/jd-c-co08-v1.md, CO-08;
docs/jd-c-iv-v1.md, JDC31-JDC40; docs/jd-c-co10-v1.md, CO-10; docs/jd-c-co11-v1.md, CO-11; docs/jd-c-v-v1.md and docs/jdc-contract-v1.md,
JDC-F10-F14, JDC41-JDC50; docs/jdc-final-v1.md, JDC-F15-F20; docs/jdc-closure-v1.md, the closure and TD-F08).

  check-jdc.py            the registry evidence/jd/candidates/registry.json:
                          every candidate fills the same adapter fields; every
                          status is one of the registered values, and a status
                          other than OPEN names its evidence; the references exist;
                          the comparisons name registered candidates; no
                          candidate carries a figure of historical explanation;
                          the identifiers and the measured sizes are in the report;
                          each candidate fills the five layers of the interface;
                          every mechanism fact names a source or why it is refused;
                          every row of the derivability matrix names its sources;
                          the interface's data dependencies have no cycle;
                          facts and parameters name registered evidence grades;
                          every cell of the readiness matrix records the
                          mathematical and the evidence status, the assumptions
                          and the scope; every layer of a component's chain
                          has a status and evidence
  check-jdc.py --measure  the project definitions each candidate's observation
                          and verdict rest on, followed through Rocq's `Print`
                          (needs `dune build theories`, inside `nix develop`);
                          fails if the registered numbers or modules differ,
                          or if the component language reaches a target or a
                          verdict (the independence audit)
"""
import json, os, re, subprocess, sys, tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REG, DOC, DOC2, DOC3 = "evidence/jd/candidates/registry.json", "docs/jd-c-v1.md", "docs/jd-c-ii-v1.md", "docs/jd-c-iii-v1.md"
DOC4 = "docs/jd-c-co08-v1.md"
DOC5 = "docs/jd-c-iv-v1.md"
DOC6 = "docs/jd-c-co10-v1.md"
DOC7 = "docs/jd-c-co11-v1.md"
DOC8, DOC9 = "docs/jd-c-v-v1.md", "docs/jdc-contract-v1.md"
DOC10 = "docs/jdc-final-v1.md"
DOC11 = "docs/jdc-closure-v1.md"
VALUES = {"PROVED", "CONDITIONAL", "REFUTED", "OPEN", "NOT_APPLICABLE"}
KINDS = {"PROOF", "EMPIRICAL", "HYPOTHESIS", "DESIGN"}
ADAPTER = ["component", "composition", "observation", "verdict", "knowledge", "external", "refs"]
PROPERTIES = ["Representability", "Compositionality", "Derivability", "Independence", "Non-vacuity", "Generality", "Faithfulness"]
LAYERS = ["P", "compose", "alpha", "K", "V"]
RELATIONS = {"LESS", "MORE", "EQUAL", "INCOMPARABLE", "OPEN"}
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")


def path(p):
    return os.path.join(REPO, p)


def read(p):
    with open(p, encoding="utf-8") as f:
        return f.read()


def load(p):
    with open(path(p), encoding="utf-8") as f:
        return json.load(f)


def known(r):
    """A theorem or definition Module.name of theories/, or a file."""
    if m := re.fullmatch(r"([A-Z]\w*)\.(\w+)", r):
        p = path(f"theories/{m[1]}.v")
        kinds = "Theorem|Lemma|Corollary|Definition|Fixpoint|Record|Inductive"
        return os.path.isfile(p) and re.search(rf"\b({kinds})\s+{m[2]}\b", read(p)) is not None
    return os.path.exists(path(r.split("#")[0]))


def closure(roots):
    """The constants of theories/ reachable from the definitions, roots included."""
    mods = {f[:-2] for f in os.listdir(path("theories")) if f.endswith(".v")}
    seen, todo = set(), set(roots)
    while todo:
        seen |= todo
        keys = sorted(todo)
        with tempfile.TemporaryDirectory() as d:
            f = os.path.join(d, "JdcMeasure.v")
            with open(f, "w") as g:
                g.write("From FvHttp Require " + " ".join(sorted({k.split(".")[0] for k in keys})) + ".\nSet Printing All.\nSet Printing Width 1000000.\n")
                g.writelines(f"Print FvHttp.{k}.\n" for k in keys)  # qualified: `Print Grammar` is a command
            r = subprocess.run(["rocq", "c", "-R", path("_build/default/theories"), "FvHttp", f], capture_output=True, text=True)
        if r.returncode:
            sys.exit(r.stdout + r.stderr)
        found = {q.removeprefix("FvHttp.") for q in QNAME.findall(r.stdout)}
        todo = {q for q in found if q.split(".")[0] in mods} - seen
    return seen


def measure(reg):
    out = {}
    for c in reg["candidates"]:
        if c["size"]["roots"]:
            s = closure(c["size"]["roots"])
            out[c["id"]] = {"definitions": len(s), "modules": sorted({x.split(".")[0] for x in s})}
    return out


def text_ok(v):
    """A non-empty string that is not only blanks."""
    return isinstance(v, str) and v.strip() != ""


def verdict(outcomes):
    """JCContract.verdict_of on the registered outcomes of each dimension."""
    v = list(outcomes.values())
    if "BETTER" in v and "WORSE" in v:
        return "INCOMPARABLE"
    if "UNKNOWN" in v:
        return "INSUFFICIENT"
    return "STRICT_A" if "BETTER" in v else "STRICT_B" if "WORSE" in v else "EQUAL"


def check(reg, measuring=False):
    """The list of defects of the registry reg."""
    errs = []
    err = errs.append
    ids = [c["id"] for c in reg["candidates"]]
    obl = {o["id"] for o in reg["obligations"]} | {o["id"] for o in load("evidence/jd/round-2/sufficiency.json")["obligations"]}
    if len(set(ids)) != len(ids):
        err("duplicate candidate")

    def refs(who, rs):
        for r in rs:
            if not (r in obl or known(r)):
                err(f"{who}: no {r}")

    def cell(who, x):
        if x.get("status") not in VALUES:
            err(f"{who}: status {x.get('status')}")
        if x.get("status") == "CONDITIONAL" and not x.get("condition"):
            err(f"{who}: CONDITIONAL without a condition")
        if x.get("status") == "OPEN" and not set(x.get("refs", [])) & obl:
            err(f"{who}: OPEN without an obligation")
        if not x.get("refs"):
            err(f"{who}: no reference")
        refs(who, x.get("refs", []))

    for c in reg["candidates"]:
        for k in ADAPTER:
            if not c["adapter"].get(k):
                err(f"{c['id']}: adapter field {k} is empty")
        refs(c["id"], c["adapter"]["refs"])
        if list(c["properties"]) != PROPERTIES:
            err(f"{c['id']}: the seven properties, in order")
        for k, x in [*c["properties"].items(), *c["targets"].items()]:
            cell(f"{c['id']} {k}", x)
        if set(c["targets"]) != {"Q-CROSS", "Q-END"}:
            err(f"{c['id']}: both targets")
        if c["explanation"] != "OPEN":
            err(f"{c['id']}: historical explanation is scored by EVAL, not here")
        if c["kind"] not in KINDS:
            err(f"{c['id']}: kind {c['kind']}")
    for x in reg["comparisons"]:
        who = f"{x['left']}-{x['right']} {x['order']} on {x['domain']}"
        if not {x["left"], x["right"]} <= set(ids) or x["relation"] not in RELATIONS:
            err(f"{who}: unknown candidate or relation")
        if not x["refs"]:
            err(f"{who}: no reference")
        refs(who, x["refs"])
    for x in [*reg["degenerate"], *reg["obligations"]]:
        refs(x["id"], x["refs"])
    if set(reg["interface"]) != set(ids):
        err("interface: one entry per candidate")
    for i, ls in reg["interface"].items():
        if list(ls) != LAYERS:
            err(f"interface {i}: the layers {LAYERS}, in order")
        for k, x in ls.items():
            cell(f"interface {i} {k}", x)
    facts = {x["id"] for x in reg["facts"]}
    for x in reg["facts"]:
        if not x["refs"] or not (x.get("source") if x["admitted"] else x.get("reason")):
            err(f"{x['id']}: an admitted fact names its source, a refused one its reason")
        refs(x["id"], x["refs"])
    for x in reg["derivability"]:
        who = f"derivability {x['candidate']} {x['item']}"
        if x["candidate"] not in ids:
            err(f"{who}: unknown candidate")
        cell(who, x)
        if not x["source"]:
            err(f"{who}: no source")
    audit = reg["independence"]
    refs("independence", audit["roots"] + audit["forbidden"])
    deps = reg["interface_deps"]
    if set(deps) != set(LAYERS):
        err("interface_deps: one entry per layer")
    def reach(k, seen=()):
        if k in seen:
            err(f"interface_deps: cycle through {k}")
            return set()
        return {k} | {y for x in deps.get(k, []) for y in reach(x, seen + (k,))}
    for k in deps:
        reach(k)
    grades = {g["id"] for g in reg["grades"]}
    for x in reg["facts"]:
        for g in x.get("grades", []) + ([x["current"]] if "current" in x else []):
            if g not in grades:
                err(f"{x['id']}: grade {g}")
    pids = set()
    for x in reg["parameters"]:
        pids.add(x["id"])
        if x["candidate"] not in ids or not x["scope"] or not x["uncertainty"]:
            err(f"{x['id']}: candidate, scope and uncertainty")
        for g in x["needs"] + [x["current"]]:
            if g not in grades:
                err(f"{x['id']}: grade {g}")
        cell(x["id"], x)
    rd = reg["readiness"]
    if set(rd["cells"]) != set(ids) or set(rd["verdict"]) != set(ids):
        err("readiness: one column per candidate")
    for i, col in rd["cells"].items():
        if len(col) != len(rd["dimensions"]):
            err(f"readiness {i}: one cell per dimension")
        for n, c in enumerate(col):
            if sorted(c) != ["assumptions", "evidence", "math", "scope"] or not all(c.values()):
                err(f"readiness {i} {rd['dimensions'][n]}: math, evidence, assumptions, scope")
            for r in re.findall(r"\b(?:[A-Z][A-Za-z0-9]*\.\w+)", c["math"] + " " + c["evidence"]):
                if not known(r):
                    err(f"readiness {i}: no {r}")
    for o in reg["obligations"]:
        if o.get("part_of") and o["part_of"] not in obl:
            err(f"{o['id']}: part of an unregistered obligation")
    for i, bs in rd["blocking"].items():
        for b in bs:
            if b not in obl | pids:
                err(f"readiness {i}: blocking {b} is not registered")
    if any(v not in ("YES", "NO", "OPEN") for v in rd["verdict"].values()):
        err("readiness: verdict YES, NO or OPEN")
    KINDS6 = ["定义依赖", "组件输入隔离", "单个矩形关系不可表达", "事实来源", "参数选择", "评价数据"]
    if [k["kind"] for k in audit["kinds"]] != KINDS6:
        err(f"independence: the six kinds {KINDS6}, in order")
    for k in audit["kinds"]:
        cell(f"independence {k['kind']}", k)

    text = read(path(DOC))
    text2 = read(path(DOC2))
    for i in ids + [x["id"] for x in reg["degenerate"]] + [x["id"] for x in reg["obligations"] if x["id"] not in ("CO-06", "CO-07", "CO-08", "CO-09", "CO-10", "CO-11", "CO-12", "CO-13", "CO-14", "CO-15", "CO-16")]:
        if i not in text:
            err(f"{DOC}: {i} is not in the report")
    for i in [*facts, "CO-06", "CO-07"]:
        if i not in text2:
            err(f"{DOC2}: {i} is not in the report")
    for i in re.findall(r"\b(?:MF|XF)-\d+\b", text2):
        if i not in facts:
            err(f"{DOC2}: no {i}")
    for i in re.findall(r"\b(?:CO|DG)-\d+\b", text2):
        if i not in {x["id"] for x in [*reg["degenerate"], *reg["obligations"]]}:
            err(f"{DOC2}: no {i}")
    for r in set(re.findall(r"`(JC\w+\.\w+)`", text2)):
        if not known(r):
            err(f"{DOC2}: no {r}")
    for comp in reg["components"]:
        if comp["candidate"] not in ids or not comp["chain"]:
            err(f"{comp['id']}: candidate and chain")
        for n, x in enumerate(comp["chain"]):
            cell(f"{comp['id']} layer {n + 1}", x)
            if not set(x["directions"]) <= set(reg["directions"]):
                err(f"{comp['id']} layer {n + 1}: direction not in {reg['directions']}")
            if x["status"] in ("PROVED", "CONDITIONAL") and not x["directions"]:
                err(f"{comp['id']} layer {n + 1}: a proved layer names its direction")
    text4 = read(path(DOC4))
    text5 = read(path(DOC5))
    text6 = read(path(DOC6))
    text7 = read(path(DOC7))
    for i in [c["id"] for c in reg["components"]] + ["CO-08", "CO-09"]:
        if i not in text4 + text5:
            err(f"{DOC4}, {DOC5}: {i} is not in the reports")
    for x in reg["descriptions"]:
        if x["nondegeneracy"] not in reg["nondegeneracy"]:
            err(f"{x['id']}: nondegeneracy {x['nondegeneracy']}")
        refs(x["id"], x["refs"] + x["roots"])
        if x["id"] not in text5 + text6 + text7:
            err(f"{DOC5}, {DOC6}, {DOC7}: {x['id']} is not in the reports")
    dsizes = {x["id"]: x["definitions"] for x in reg["descriptions"]}
    for doc, t in ((DOC5, text5), (DOC6, text6), (DOC7, text7)):
        for i, n in re.findall(r"<!-- jdc:desc\.(DS-\d+) -->(\d+)<!-- /jdc -->", t):
            if dsizes.get(i) != int(n):
                err(f"{doc}: size of {i} is {dsizes.get(i)}, the text says {n}")
    for x in reg["questions"]:
        cell("question " + x["q"], x)
    for i in ["CO-10"]:
        if i not in text5:
            err(f"{DOC5}: {i} is not in the report")
    for i in ["CO-10", "CO-11"]:
        if i not in text6:
            err(f"{DOC6}: {i} is not in the report")
    for r in set(re.findall(r"`(JC\w+\.\w+)`", text6)):
        if not known(r):
            err(f"{DOC6}: no {r}")
    for i in ["CO-11", "PA-08"]:
        if i not in text7:
            err(f"{DOC7}: {i} is not in the report")
    for r in set(re.findall(r"`(JC\w+\.\w+)`", text7)):
        if not known(r):
            err(f"{DOC7}: no {r}")
    for r in set(re.findall(r"`(JC\w+\.\w+)`", text5)):
        if not known(r):
            err(f"{DOC5}: no {r}")
    for r in set(re.findall(r"`(JC\w+\.\w+)`", text4)):
        if not known(r):
            err(f"{DOC4}: no {r}")
    text3 = read(path(DOC3))
    # JD-C-V: the contract, the domains, the trial registration
    text8 = read(path(DOC8))
    text9 = read(path(DOC9))
    for x in [*reg["questions"], *reg["obligations"]]:
        for y in x.get("parts", []):
            cell("question part " + y["q"], y)
    dom = {x["id"] for x in reg["domains"]}
    for x in reg["domains"]:
        refs(x["id"], x["refs"])
        if x.get("parent") and x["parent"] not in dom:
            err(f"{x['id']}: parent {x['parent']}")
        for y in x.get("restrictions", []):
            if y["source"] not in reg["domain_sources"] or not isinstance(y["knowing_nginx"], bool) or not y["reason"]:
                err(f"{x['id']} {y['item']}: source, knowing_nginx, reason")
    for x in reg["representability"]:
        cell("representability " + x["item"], x)
    fields = [f.get("id") for f in reg["contract"]["fields"]]
    if len(fields) != 10 or set(fields) != {f"C{i}" for i in range(1, 11)}:
        err("contract: fields C1-C10, each once")
    na = {f["id"] for f in reg["contract"]["fields"] if f.get("not_applicable")}
    levels = {x["id"] for x in reg["levels"]}
    kinds, cdims = reg["independence_kinds"], reg["complexity_dims"]
    sids = [x.get("id") for x in reg["submissions"]]
    if len(set(sids)) != len(sids):
        err(f"submissions: duplicate id {sorted({i for i in sids if sids.count(i) > 1})}")
    level_of = {}
    for x in reg["submissions"]:
        who = f"submission {x.get('id')}"
        if not text_ok(x.get("id")):
            err(f"{who}: no id")
        if x.get("level") not in levels:
            err(f"{who}: level {x.get('level')!r} is not one of {sorted(levels)}")
        level_of[x.get("id")] = x.get("level")
        f = x.get("fields", {})
        if set(f) != set(fields):
            err(f"{who}: the contract fields, missing {sorted(set(fields) - set(f))}, unknown {sorted(set(f) - set(fields))}")
        for k, v in f.items():
            if isinstance(v, dict):
                if v.get("status") != "NOT_APPLICABLE" or k not in na or not text_ok(v.get("reason")):
                    err(f"{who} {k}: NOT_APPLICABLE only in {sorted(na)}, with a reason")
            elif not text_ok(v):
                err(f"{who} {k}: empty field")
        c = x.get("complexity", {})
        if set(c) != set(cdims):
            err(f"{who}: the complexity dimensions {cdims}")
        for k, v in c.items():
            if not text_ok(v):
                err(f"{who} complexity {k}: empty field")
        ind = x.get("independence", {})
        if set(ind) != set(kinds):
            err(f"{who}: the independence kinds {kinds}")
        for k, v in ind.items():
            if isinstance(v, dict):
                cell(f"{who} {k}", v)
            else:
                err(f"{who} independence {k}: status and references")
        if x.get("level") == "系统层" or "system" in x:
            for k in reg["system_interface"]["required"]:
                if not text_ok(x.get("system", {}).get(k)):
                    err(f"{who}: system interface {k}")
    rels = {x["id"] for x in reg["relations"]}
    scopes = {x["id"] for x in reg["scopes"]}
    nc = reg["not_comparable"]["id"]
    for x in [*reg["relations"], reg["not_comparable"]]:
        refs(x["id"], x["refs"])
    names = set(sids) | {d["id"] for d in reg["descriptions"]}
    for x in reg["submission_comparisons"]:
        who = f"comparison {x.get('a')}-{x.get('b')}"
        r, a, b = x.get("relation"), x.get("a"), x.get("b")
        if not {a, b} <= names or x.get("domain") not in dom:
            err(f"{who}: registered submissions and domain")
        refs(who, x.get("refs", []))
        levels_differ = a in level_of and b in level_of and level_of[a] != level_of[b]
        if r == nc:
            if not levels_differ:
                err(f"{who}: {nc} needs two submissions of different levels")
            if "scope" in x:
                err(f"{who}: {nc} has no scope")
            continue
        if r not in rels:
            err(f"{who}: relation {r!r} is not one of {sorted(rels | {nc})}")
        if levels_differ:
            err(f"{who}: the levels differ, so the relation is {nc}")
        sc = x.get("scope")
        if sc not in scopes:
            err(f"{who}: scope {sc!r} is not one of {sorted(scopes)}")
        if sc == "GLOBAL" and x.get("domain") != "DOM-D1":
            err(f"{who}: GLOBAL is on DOM-D1")
        if sc == "SUBDOMAIN" and x.get("domain") == "DOM-D1":
            err(f"{who}: SUBDOMAIN names a subdomain")
        if sc == "CONDITIONAL" and not text_ok(x.get("condition")):
            err(f"{who}: CONDITIONAL names its condition")
        o = x.get("outcomes")
        if o is not None:
            if not o or not set(o.values()) <= set(reg["outcome_values"]):
                err(f"{who}: outcomes are {reg['outcome_values']}")
            elif verdict(o) != r:
                err(f"{who}: the outcomes give {verdict(o)}, not {r}")
        elif r != "INSUFFICIENT":
            err(f"{who}: {r} needs the outcome of each dimension")
        if r == "INSUFFICIENT" and not (x.get("missing") and all(text_ok(m) for m in x["missing"])):
            err(f"{who}: INSUFFICIENT names what is missing")
    rk = {x["id"]: x for x in reg["revision_kinds"]}
    if set(rk) != {"EVIDENCE_COMPLETION", "EVIDENCE_REVISION", "CANDIDATE_REVISION", "CONTRACT_REVISION"} or [i for i, x in rk.items() if x["protected"]] != ["EVIDENCE_COMPLETION"]:
        err("revision_kinds: the four kinds; only evidence completion is protected by JCContract.verdict_stable")
    for x in rk.values():
        refs(x["id"], x["refs"])
    if [x["id"] for x in reg["td_interface"]] != ["TI-01", "TI-02", "TI-03", "TI-04"]:
        err("td_interface: TI-01 to TI-04")
    for x in reg["td_template_map"]:
        if not x["fields"] or not set(x["fields"]) <= set(fields) | {"level"}:
            err(f"td_template_map {x['item']}: contract fields")
    for x in reg["admissions"]:
        refs(x["id"], [x["object"]])
        for y in x["parts"]:
            cell(f"{x['id']} {y['q']}", y)
    if [x["id"] for x in reg["formal_comparison_entry"]["conditions"]] != ["FE-1", "FE-2", "FE-3", "FE-4"]:
        err("formal_comparison_entry: FE-1 to FE-4")
    if {x["state"] for x in reg["freeze"]["states"]} - {"CLOSED", "FROZEN", "ACCEPTED"}:
        err("freeze: states are CLOSED, FROZEN, ACCEPTED")
    for x in reg["freeze"]["open"]:
        if x["id"] not in obl or not text_ok(x["handling"]):
            err(f"freeze: {x['id']}")
    for x in reg["knowledge"]:
        refs(x["id"], x["refs"])
    for x in reg["readiness"]["objects"]:
        if x["id"] not in set(ids) | {d["id"] for d in reg["descriptions"]}:
            err(f"readiness object {x['id']}")
        if "status" in x:
            cell(f"readiness object {x['id']}", x)
    for i in [*(f"JDC-F{n}" for n in range(10, 15)), *(f"CO-{n}" for n in range(12, 17)), *dom, *(x["id"] for x in reg["knowledge"])]:
        if i not in text8:
            err(f"{DOC8}: {i} is not in the report")
    contract_ids = [*fields, reg["contract"]["version"], *rels, *scopes, nc, *rk, *(x["id"] for x in reg["td_interface"])]
    for i in contract_ids:
        if i not in text9:
            err(f"{DOC9}: {i} is not in the contract")
    text10 = read(path(DOC10))
    for i in [*(f"JDC-F{n}" for n in range(15, 21)), "CO-06", *(x["id"] for x in reg["freeze"]["open"]), *(x["id"] for x in reg["td_interface"])]:
        if i not in text10:
            err(f"{DOC10}: {i} is not in the report")
    text11 = read(path(DOC11))
    for i in ["TD-F08", "CO-05", "CO-06", *(x["id"] for x in reg["admissions"]), *(x["id"] for x in reg["formal_comparison_entry"]["conditions"])]:
        if i not in text11:
            err(f"{DOC11}: {i} is not in the report")
    for t, doc in ((text8, DOC8), (text9, DOC9), (text10, DOC10), (text11, DOC11)):
        for r in set(re.findall(r"`(JC\w+\.\w+)`", t)):
            if not known(r):
                err(f"{doc}: no {r}")
    for i in [*grades, *[p for p in pids if p != "PA-08"], "CO-08"]:
        if i not in text3:
            err(f"{DOC3}: {i} is not in the report")
    for i in re.findall(r"\b(?:CO|DG)-\d+\b", text3):
        if i not in {x["id"] for x in [*reg["degenerate"], *reg["obligations"]]}:
            err(f"{DOC3}: no {i}")
    for r in set(re.findall(r"`(JC\w+\.\w+)`", text3)):
        if not known(r):
            err(f"{DOC3}: no {r}")
    for i in re.findall(r"\b(?:CO|DG)-\d+\b", text):
        if i not in {x["id"] for x in [*reg["degenerate"], *reg["obligations"]]}:
            err(f"{DOC}: no {i}")
    sizes = {c["id"]: {k: c["size"][k] for k in ("definitions", "modules")} for c in reg["candidates"] if c["size"]["roots"]}
    for i, n in re.findall(r"<!-- jdc:size\.(T\d) -->(\d+)<!-- /jdc -->", text):
        if sizes[i]["definitions"] != int(n):
            err(f"{DOC}: size of {i} is {sizes[i]['definitions']}, the text says {n}")
    if measuring:
        got = measure(reg)
        for i in sizes:
            if got[i] != sizes[i]:
                err(f"{i}: measured {json.dumps(got[i])}")
        for x in reg["descriptions"]:
            s = closure(x["roots"])
            got_d = {"definitions": len(s), "modules": sorted({y.split(".")[0] for y in s})}
            if got_d != {"definitions": x["definitions"], "modules": x["modules"]}:
                err(f"{x['id']}: measured {json.dumps(got_d)}")
        if bad := closure(audit["roots"]) & set(audit["forbidden"]):
            err(f"independence: the component language reaches {sorted(bad)}")
    return errs


def main():
    reg = load(REG)
    errs = check(reg, "--measure" in sys.argv)
    print("\n".join("check-jdc: " + e for e in errs) if errs else f"check-jdc: {len(reg['candidates'])} candidates, {len(reg['comparisons'])} comparisons, {len(reg['facts'])} facts, {len(reg['derivability'])} derivations: ok")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
