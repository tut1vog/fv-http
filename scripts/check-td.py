#!/usr/bin/env python3
"""Checks of the design charter and the assumption audit (docs/td-v1.md, TD01-TD10)
of the study of restricted contexts and joint observations
(docs/td-ii-a-v1.md, TD11-TD20), and of the separation of component
descriptions from the observation of an execution (docs/td-ii-b-v1.md,
TD21-TD30), of the two internal concepts (docs/td-iii-a-v1.md, TD31-TD40),
and of the definition of TD-alpha (docs/td-iv-a-v1.md, TD41-TD50) and its
fixed family of languages (docs/td-iv-b-v1.md, TD51-TD60), and of reachable
histories, explanation and component obligations (docs/td-iv-c-v1.md, TD61-TD70).

  check-td.py   the registries evidence/td/{assumptions,constraints,design-space,contexts,layers,concepts,alpha,updates}.json:
                every entry fills its fields; every class and status is a
                registered value; every reference is a definition of theories/
                or a file, except the ones listed as pending with their source;
                assumptions, constraints, directions and questions refer to
                registered ones; every question says what refutes it;
                the candidate template has its eleven items; the reports name
                every identifier and gives each assumption its registered class;
                each concept fills C1-C10, the six dimensions, the five kinds
                of independence, every requirement of non-degeneracy and the
                six acceptance rules, and says what drops it; TD-alpha's
                levels of guarantee, evidence states and correspondence to
                the RFC name their theorems; every Module.name a concept's
                fields, system, complexity and conditions mention exists, and
                an advancing concept is defined by the latest report; every
                claim of TD58 has a proof status, an evidence level and a
                direction, and only a PROVED one may stand without OPEN;
                every fix of TD-IV-B maps to its JDC-R1 items;
                every update after the freeze (docs/td-updates-v1.md) agrees
                with the registered state, and a settled one has its theorem;
                no case identifier occurs in evidence/td or in the reports
  check-td.py --freeze
                records the code hashes of the frozen files of TD-alpha v1.0
                in evidence/td/frozen/manifest.json; afterwards check-td.py
                fails when one of them changes
  check-td.py --measure
                the definitions the joint observation and the contract rest
                on, followed through Rocq's `Print` (needs `dune build
                theories`, inside `nix develop`), contain no target and no
                verdict (TJ-1); one control reaches the targets only through
                other definitions, one reaches none; the definitions of
                each concept lie in the modules registered for it.  This sees names, not a
                target restated under another name

It does not check that the text renders the theorems faithfully.
"""
import importlib.util, json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR = "evidence/td"
DOCS = ["docs/td-v1.md", "docs/td-ii-a-v1.md", "docs/td-ii-b-v1.md", "docs/td-iii-a-v1.md", "docs/td-iv-a-v1.md", "docs/td-iv-b-v1.md", "docs/td-iv-c-v1.md", "docs/td-v1.0.md", "docs/td-final.md", "docs/td-updates-v1.md"]
DOC, LAST, LAST_TD = DOCS[0], "docs/td-v1.0.md", 80
MANIFEST = "evidence/td/frozen/manifest.json"
FROZEN = ["TDAlpha", "TDAlphaDef", "TDAlphaMulti", "TDAlphaReach", "TDAlphaEntry", "TDContract", "TDLayer"]
ITEMS = ["研究域", "基本对象", "抽象关系", "组合规则", "性质解释", "计算方法", "证据来源", "信息损失", "可靠性", "可证伪性", "比较接口"]
CLASS = {"RESEARCH_REQUIREMENT": "研究要求", "MATHEMATICAL_NECESSITY": "数学必要条件",
         "ARCHITECTURE_CHOICE": "架构选择", "ENGINEERING_CONVENIENCE": "工程便利"}
FIELDS = {
    "assumptions": ["id", "name", "question", "class", "sources", "dependents", "necessity", "relaxing_loses", "jd_compatible", "conclusion", "open", "directions"],
    "constraints": ["id", "line", "name", "refs", "states", "premises", "scope", "does_not_say", "consequence", "relaxed_by", "assumptions"],
    "directions": ["id", "name", "question", "basic_objects", "relaxes", "limited_by", "view_of_safe_relation", "could_gain", "cost", "existing_assets", "first_round_view", "status"],
    "questions": ["id", "priority", "directions", "hypothesis", "refuted_by", "supported_by", "value", "depends_on"],
    "classes": ["id", "name", "definition", "basis", "scope", "quotient", "refs", "independent_basis"],
    "levels": ["id", "name", "objects", "refs"],
    "matrix": ["information", "source", "text", "refs"],
    "quotient": ["aspect", "status", "text"],
    "obligations": ["id", "text", "task", "status"],
    "interface_suggestions": ["id", "interface", "cannot_hold", "suggestion", "touches", "decision"],
    "layers": ["id", "name", "object", "proof", "refs"],
    "faithfulness": ["name", "requires", "keeps", "refs"],
    "reuse": ["method", "per_component", "per_pair", "per_execution", "role", "refs"],
    "review": ["level", "status", "text", "refs"],
    "coverage": ["restriction", "gains", "excludes", "refs"],
    "evidence_levels": ["id", "name", "claim", "does_not_give", "refs"],
    "nondegeneracy": ["id", "kind", "requirement", "check"],
    "domains": ["id", "name", "text", "comparable"],
    "concepts": ["id", "name", "level", "roots", "modules", "fields", "system", "complexity", "independence", "nondegeneracy", "acceptance",
                 "refuted_by", "scope_limited_by", "dropped_if", "decision", "conditions", "definition"],
    "guarantee_levels": ["id", "name", "quantifier", "status", "refs"],
    "environment": ["id", "assumption", "why", "if_dropped"],
    "evidence_states": ["state", "meaning", "final", "completion", "refs"],
    "explanations": ["output", "meaning", "refs"],
    "rfc_correspondence": ["item", "rfc", "rocq", "rfcmsg", "genmsg", "refs"],
    "claims_status": ["id", "claim", "proof_status", "evidence_level", "direction", "refs", "version"],
    "fix_mapping": ["td", "jdc", "content", "status", "where"],
    "reach_levels": ["level", "object", "equivalent_to", "reuse", "refs"],
    "explanation_matrix": ["question", "td_alpha", "t1", "td_beta", "refs"],
    "iv_obligations": ["id", "item", "iv_basis", "status", "remaining", "refs"],
    "updates": ["id", "source", "ruling", "target", "before", "after", "text", "scope", "remaining", "refs"],
}
IV_STATUS = {"PROVED", "CONDITIONAL", "UNKNOWN", "UNREPRESENTED"}
SETTLED = {"DONE", "PROVED"}
PROOF = {"PROVED", "PARTIAL", "OPEN"}
EVIDENCE = {"G-SPEC", "G-IMPL", "G-OBS", "G-SAME", "G-ASSUME", "NONE"}
DIRECTION = {"SPEC_TO_MODEL", "MODEL_TO_SPEC", "MODEL_ONLY", "IMPL_TO_MODEL", "NOT_APPLICABLE"}
NAME = re.compile(r"\b([A-Z]\w*)\.([a-z_]\w*)\b")
# The keys of a concept: those of jdc-contract/1.1 (docs/jdc-contract-v1.md) and the acceptance rules of TD-III-A.
PARTS = {
    "fields": [f"C{n}" for n in range(1, 11)],
    "system": ["semantics", "target_relation", "consistency"],
    "complexity": ["描述", "观察", "组合", "域识别", "判定", "证明"],
    "independence": ["定义", "参数", "研究域", "机制事实", "评价数据"],
    "acceptance": ["设计独立性", "解释优先", "来源独立", "非平凡性", "可否定性", "评价隔离"],
}
INDEPENDENCE = {"PROVED", "CONDITIONAL", "REFUTED", "OPEN", "NOT_APPLICABLE"}
FINDING = {"PROVED", "CHECKED", "PARTIAL", "REFUTED", "OPEN"}
# The observation of TD18, the contract of TD29, and what their definitions must not reach.
MEASURED = ["TDJoint.joint", "TDContract.Writes", "TDContract.Reads"]
FORBIDDEN = {"JDDomain.QCross", "JDDomain.QEnd", "JDDomain.qcrossb", "JDDomain.qendb", "JCLocal.t1_cross", "JCLocal.t1_end", "JDSystem.Can"}
# Not forbidden itself: it reaches both targets through [TDContext.gans].
POSITIVE = ("TDContext.CtxW", {"JDDomain.QCross", "JDDomain.QEnd"})
NEGATIVE = "TDJoint.ExtSuff"
# Identifiers of the historical cases and their facts (docs/eval-final.md), and of advisories.
CASE = re.compile(r"\b(?:PH-\d+|CVE-\d+|GHSA-\w+|F-\d{2,})\b")


def read(p):
    with open(os.path.join(REPO, p), encoding="utf-8") as f:
        return f.read()


def label(x):
    return next((x[k] for k in ("id", "information", "aspect", "name", "method", "level", "restriction", "state", "output", "item", "td", "question") if x.get(k)), "?")


def known(r):
    """A theorem or definition Module.name of theories/, or a file."""
    if m := re.fullmatch(r"([A-Z]\w*)\.(\w+)", r):
        p = f"theories/{m[1]}.v"
        kinds = "Theorem|Lemma|Corollary|Definition|Fixpoint|Record|Inductive"
        return os.path.isfile(os.path.join(REPO, p)) and re.search(rf"\b({kinds})\s+{m[2]}\b", read(p)) is not None
    return os.path.exists(os.path.join(REPO, r))


def code_hash(path, root=None):
    """The SHA-256 of the raw bytes of a file (TD-F41): any change, whitespace
    inside a string included, changes it; None for a missing file."""
    import hashlib
    from pathlib import Path
    p = Path(root or REPO, path)
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None


def frozen(reg, err):
    """The checks of the freeze manifest (TD71-TD80)."""
    m = reg["manifest"]
    names = m["entry"] + [m[k] for k in ("guarantee", "writer_contract", "reader_contract", "scope", "family")] + m["languages"]
    names += [r for x in m["rules"] + m["outputs"] for r in x["refs"]]
    for r in names:
        if not known(r):
            err(f"manifest: no such definition or theorem: {r}")
    status = {x["id"]: x["proof_status"] for x in reg["claims_status"]}
    for k, want in (("claims", "PROVED"), ("partial", "PARTIAL"), ("open", "OPEN")):
        for c in m[k]:
            if status.get(c) != want:
                err(f"manifest: {c} is listed as {want} but is {status.get(c)}")
    if sorted(status) != sorted(m["claims"] + m["partial"] + m["open"]):
        err("manifest: the claims listed are not exactly the registered ones")
    if sorted(m["obligations"]) != sorted(x["id"] for x in reg["iv_obligations"]):
        err("manifest: the obligations listed are not exactly the registered ones")
    if m["environment"] != [x["id"] for x in reg["environment"]]:
        err("manifest: the environment assumptions are not the registered ones")
    if m["evidence_states"] != [x["state"] for x in reg["evidence_states"]]:
        err("manifest: the evidence states are not the registered ones")
    if sorted(m["files"]) != sorted(f"theories/{x}.v" for x in FROZEN):
        err("manifest: the frozen files are not " + ", ".join(FROZEN))
    for f, h in m["files"].items():
        if (c := code_hash(f)) is None:
            err(f"manifest: the frozen file {f} is missing")
        elif c != h:
            err(f"manifest: {f} changed since the freeze; a change of the candidate is a new version (docs/td-v1.0.md)")


def check(reg, template, docs):
    """The errors and the notes; reg holds the lists of FIELDS by name."""
    errs, notes = [], []
    err = errs.append
    doc, alldocs = docs[0], "".join(docs)
    ids = {k: [x["id"] for x in reg[k] if "id" in x] for k in FIELDS}
    flat = [i for v in ids.values() for i in v]
    for i in sorted({i for i in flat if flat.count(i) > 1}, key=str):
        err(f"{i}: used twice")
    for k, fields in FIELDS.items():
        for x in reg[k]:
            for f in fields:
                if x.get(f) in (None, "", [], {}) and not (k == "constraints" and f == "assumptions"):
                    err(f"{label(x)}: {f} is missing or empty")
    if errs:
        return errs, notes

    def among(who, xs, kind):
        for x in xs:
            if x not in ids[kind]:
                err(f"{who}: {x} is not registered in {kind}")

    def refs(who, rs):
        for r in rs:
            if not known(r):
                err(f"{who}: no such theorem or file: {r}")

    round1 = {f"TA-{n:02}" for n in range(1, 15)}
    for a in reg["assumptions"]:
        who = a["id"]
        for c in [a["class"]] + [p["class"] for p in a["parts"]]:
            if c not in CLASS:
                err(f"{who}: unknown class {c}")
        if a["necessity"].get("status") not in {"PROVED", "NONE", "PARTIAL", "REFUTED"} or not a["necessity"].get("note"):
            err(f"{who}: necessity needs a registered status and a note")
        if a["class"] == "MATHEMATICAL_NECESSITY" and a["necessity"]["status"] != "PROVED":
            err(f"{who}: classed as necessary without a proof")
        if a["necessity"]["status"] != "NONE" and not a["necessity"]["refs"]:
            err(f"{who}: necessity {a['necessity']['status']} names no theorem")
        if a["jd_compatible"].get("status") not in {"YES", "PARTIAL", "NEEDS_JD"} or not a["jd_compatible"].get("note"):
            err(f"{who}: jd_compatible needs a registered status and a note")
        refs(who, a["sources"]["refs"] + a["dependents"] + a["necessity"]["refs"])
        among(who, a["directions"], "directions")
        for c in a.get("claims", []):
            if c.get("status") not in {"PROVED", "OPEN"} or (c["status"] == "PROVED") != bool(c.get("refs")):
                err(f"{who}: a claim is PROVED with its theorems, or OPEN without")
            refs(who, c.get("refs", []))
        row = re.search(rf"^\| {who} \|[^|]*\| ([^|]*)\|", doc, re.M)
        if a["id"] in round1 and (not row or CLASS.get(a["class"], "?") not in row[1]):
            err(f"{who}: {DOC} does not give its class {CLASS.get(a['class'])}")
    for c in reg["constraints"]:
        refs(c["id"], c["refs"])
        among(c["id"], c["assumptions"], "assumptions")
    for x in reg["assumptions"] + reg["constraints"]:
        for p in x.get("pending", []):
            if not p.get("source"):
                err(f"{x['id']}: pending {p.get('ref')} names no source")
            if known(p["ref"]):
                notes.append(f"{x['id']}: pending {p['ref']} is now in theories/; move it to the references")
    for d in reg["directions"]:
        refs(d["id"], d["existing_assets"])
        among(d["id"], d["relaxes"], "assumptions")
        among(d["id"], d["limited_by"], "constraints")
        among(d["id"], d["questions"], "questions")
        if d["status"] != "HYPOTHESIS":
            err(f"{d['id']}: a direction is a hypothesis in this round")
    for q in reg["questions"]:
        among(q["id"], q["directions"], "directions")
        among(q["id"], q["depends_on"], "constraints")
        for d in reg["directions"]:
            if (d["id"] in q["directions"]) != (q["id"] in d["questions"]):
                err(f"{q['id']} and {d['id']} disagree on their link")
    if sorted(q["priority"] for q in reg["questions"]) != list(range(1, len(reg["questions"]) + 1)):
        err("the priorities of the questions are not 1, 2, ...")
    for q in reg["questions"]:
        if q.get("tier") not in {"P0", "P1", "DEFERRED"}:
            err(f"{q['id']}: tier is P0, P1 or DEFERRED")
        if o := q.get("outcome"):
            refs(q["id"], o["refs"])
            if o.get("status") not in {"PARTIAL", "CONFIRMED", "REFUTED"} or not o["refs"]:
                err(f"{q['id']}: an outcome has a registered status and theorems")
    for c in reg["classes"]:
        refs(c["id"], [c["definition"]] + c["refs"])
        if c["independent_basis"] not in {"YES", "PARTIAL", "NO"}:
            err(f"{c['id']}: independent_basis is YES, PARTIAL or NO")
    for x in [x for k in ("levels", "matrix", "quotient", "layers", "faithfulness", "reuse", "review", "coverage") for x in reg[k]]:
        refs(label(x), x["refs"])
    for x in reg["quotient"]:
        if x["status"] not in {"PROVED", "PARTIAL", "OPEN"} or (x["status"] != "OPEN" and not x["refs"]):
            err(f"{x['aspect']}: a status other than OPEN names its theorems")
    for x in reg["matrix"]:
        if x["source"] not in {"GOAL", "CONTINUATION", "SIDE_SPLIT", "PARTNER_RANGE"}:
            err(f"{x['information']}: unknown source {x['source']}")
    for o in reg["obligations"]:
        refs(o["id"], o["refs"])
        if o["status"] not in {"OPEN", "PARTIAL", "DONE"} or (o["status"] != "OPEN") != bool(o["refs"]):
            err(f"{o['id']}: an obligation is OPEN, or PARTIAL or DONE with its theorems")
    for x in reg["reuse"]:
        if not {x["per_component"], x["per_pair"], x["per_execution"]} <= {"NONE", "OBSERVE", "PROVE", "COMPARE", "COMPUTE", "ALL"}:
            err(f"{x['method']}: unknown kind of work")
    for x in reg["review"]:
        if x["status"] not in {"CHECKED", "PROVED", "PARTIAL", "FOR_JD"}:
            err(f"{x['level']}: unknown status {x['status']}")
    for x in reg["evidence_levels"]:
        refs(x["id"], x["refs"])
    for c in reg["concepts"]:
        who = c["id"]
        for part, keys in {**PARTS, "nondegeneracy": ids["nondegeneracy"]}.items():
            if set(c[part]) != set(keys) or not all(c[part].values()):
                err(f"{who}: {part} does not have exactly its entries, filled")
        for f, v in c["fields"].items():
            if v.startswith("NOT_APPLICABLE") and f not in {"C1", "C3"}:
                err(f"{who}: {f} cannot be NOT_APPLICABLE")
        for part, statuses in [("independence", INDEPENDENCE), ("nondegeneracy", FINDING), ("acceptance", FINDING)]:
            for k, x in c[part].items():
                if x.get("status") not in statuses or not x.get("text") or not x.get("refs"):
                    err(f"{who}: {k} needs a registered status, a text and a reference")
                if part == "independence" and x.get("status") == "CONDITIONAL" and not x.get("condition"):
                    err(f"{who}: {k} is CONDITIONAL without its condition")
                if part == "independence" and x.get("status") == "OPEN" and not x.get("obligation"):
                    err(f"{who}: {k} is OPEN without its remaining obligation")
                refs(f"{who} {k}", x.get("refs", []))
        refs(who, c["roots"])
        if c["decision"] not in {"ADVANCE", "HOLD", "DROP"}:
            err(f"{who}: a concept is to ADVANCE, HOLD or DROP")
        if c["definition"] not in DOCS or (c["decision"] == "ADVANCE" and c["definition"] != LAST):
            err(f"{who}: an advancing concept is defined by the latest report {LAST}")
        text = json.dumps([c["fields"], c["system"], c["complexity"], c["conditions"]], ensure_ascii=False)
        for m, n in sorted(set(NAME.findall(text))):
            if os.path.isfile(os.path.join(REPO, f"theories/{m}.v")) and not known(f"{m}.{n}"):
                err(f"{who}: the text names {m}.{n}, which is not in theories/")
    for x in [x for k in ("guarantee_levels", "evidence_states", "explanations", "rfc_correspondence") for x in reg[k]]:
        refs(label(x), x["refs"])
    versions = {"v1.0", "两个版本共用"}
    for x in reg["claims_status"]:
        if x["version"] not in versions and not x["version"].startswith("全历史合同"):
            err(f"{x['id']}: the version is not v1.0, shared or the full-history contract")
    for x in reg["claims_status"]:
        refs(x["id"], x["refs"])
        if x["proof_status"] not in PROOF or x["evidence_level"] not in EVIDENCE or x["direction"] not in DIRECTION:
            err(f"{x['id']}: a claim has a registered proof status, evidence level and direction")
        if x["proof_status"] != "OPEN" and not any(NAME.fullmatch(r) for r in x["refs"]):
            err(f"{x['id']}: only a claim with its theorems is PROVED or PARTIAL")
    claim = {x["id"]: x["proof_status"] for x in reg["claims_status"]}
    task = {o["id"]: o["status"] for o in reg["obligations"]}
    for x in reg["updates"]:
        refs(x["id"], x["refs"])
        t = x["target"]
        if x["after"] not in SETTLED | {"POSITION", "METHOD", "OPEN"}:
            err(f"{x['id']}: the state after an update is not registered")
        if x["after"] in SETTLED and not any(NAME.fullmatch(r) for r in x["refs"]):
            err(f"{x['id']}: a settled update has its theorem")
        if re.fullmatch(r"CS-\d\d", t):
            if claim.get(t) != x["before"]:
                err(f"{x['id']}: {t} keeps its state at the freeze, {x['before']}, in alpha.json")
        elif re.fullmatch(r"TO-\d\d", t):
            if task.get(t) != x["after"]:
                err(f"{x['id']}: {t} is registered as {task.get(t)}, not {x['after']}")
        elif x["before"] != "NONE":
            err(f"{x['id']}: only a registered claim or obligation has a state before")
    if sorted(x["td"] for x in reg["fix_mapping"]) != [f"TD-F{n}" for n in range(21, 42)]:
        err("the fixes of TD-IV-B to TD-V are not TD-F21 to TD-F41")
    for x in reg["fix_mapping"]:
        if x["status"] not in {"DONE", "PARTIAL", "DEFERRED"} or not all(re.fullmatch(r"R1-F0[1-8]", j) for j in x["jdc"]):
            err(f"{x['td']}: a fix is DONE, PARTIAL or DEFERRED and maps to R1-F01 to R1-F08")
    if {j for x in reg["fix_mapping"] for j in x["jdc"]} != {f"R1-F0{n}" for n in range(1, 9)}:
        err("the fixes of TD-IV-B do not cover R1-F01 to R1-F08")
    for x in reg["reach_levels"] + reg["explanation_matrix"] + reg["iv_obligations"]:
        refs(label(x), x["refs"])
    if [x["level"] for x in reg["reach_levels"]] != ["语言级", "环境级", "写方级", "执行级"]:
        err("the levels of reachability are not the four of TD64")
    for x in reg["iv_obligations"]:
        if x["status"] not in IV_STATUS or (x["status"] == "PROVED") == bool(x["remaining"].strip()):
            err(f"{x['id']}: an obligation is PROVED without a remainder, or CONDITIONAL, UNKNOWN or UNREPRESENTED with one")
    frozen(reg, err)
    for x in reg["guarantee_levels"]:
        if x["status"] not in {"PROVED", "CONDITIONAL", "OPEN"} or (x["status"] != "PROVED") != bool(x.get("condition")):
            err(f"{x['id']}: a level is PROVED, or CONDITIONAL or OPEN with its condition")
    if [x["state"] for x in reg["evidence_states"]] != ["ESTABLISHED", "REFUTED", "UNKNOWN", "OUT_OF_SCOPE", "UNREPRESENTED"]:
        err("the evidence states are not the five of TD45")
    for s in reg["interface_suggestions"]:
        among(s["id"], s["touches"], "directions")

    if re.findall(r"^## (\d+)\. (\S+)$", template, re.M)[1:] != [(str(i), x) for i, x in enumerate(ITEMS, 1)]:
        err("the template does not have the eleven items in order")
    for i in flat + [f"TD{n:02}" for n in range(1, LAST_TD + 1)]:
        if i in ids["constraints"] or i in ids["levels"] or i in ids["layers"]:
            continue
        if not re.search(rf"\b{i}\b", alldocs):
            err(f"the reports do not name {i}")
    grouped = set(re.findall(r"TC-\d\d", doc.split("## 5.")[1].split("## 6.")[0]))
    for c in reg["constraints"]:
        if (i := c["id"]) not in grouped and not all(r in "".join(docs[1:]) for r in c["refs"][:1]):
            err(f"{i} is neither in section 5 of {DOC} nor, by its first theorem, in a later report")
    for i in set(re.findall(r"\b(?:TA|TC|TQ|TI|TO|RC|EV|NG|RD|GL|EA|CS|IO|TU)-\d\d?\b", alldocs + template)) - set(flat):
        err(f"{i} is named but not registered")
    for name, text in [(DIR, json.dumps(reg, ensure_ascii=False)), ("the template", template)] + list(zip(DOCS, docs)):
        for i in sorted(set(CASE.findall(text))):
            err(f"{name} names the case identifier {i}")
    return errs, notes


def load():
    reg = {}
    for f in ("assumptions", "constraints", "design-space", "contexts", "layers", "concepts", "alpha", "updates"):
        reg.update({k: v for k, v in json.loads(read(f"{DIR}/{f}.json")).items() if k in FIELDS})
    reg["manifest"] = json.loads(read(MANIFEST))
    return reg, read(f"{DIR}/candidate-template.md"), [read(d) for d in DOCS]


def measured(closure):
    """The error of the measurement with the given closure, or None, and what was reached."""
    root, targets = POSITIVE
    if root in FORBIDDEN or not targets <= closure([root]):
        return f"the measurement does not follow {root} to the targets", {}
    if bad := FORBIDDEN & closure([NEGATIVE]):
        return f"the measurement sees {', '.join(sorted(bad))} in {NEGATIVE}, where there is none", {}
    reached = {m: closure([m]) for m in MEASURED}
    for m, s in reached.items():
        if bad := s & FORBIDDEN:
            return f"{m} rests on {', '.join(sorted(bad))}", reached
    return None, reached


def strays(concept, closure):
    """The modules the definitions of a concept lie in, against the registered ones."""
    found = {x.split(".")[0] for x in closure(concept["roots"])}
    return sorted(found ^ set(concept["modules"]))


def measure():
    spec = importlib.util.spec_from_file_location("check_jdc", os.path.join(REPO, "scripts", "check-jdc.py"))
    jdc = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(jdc)
    error, reached = measured(jdc.closure)
    if error:
        sys.exit("check-td: " + error)
    for c in load()[0]["concepts"]:
        s = jdc.closure(c["roots"])
        if bad := s & FORBIDDEN:
            sys.exit(f"check-td: {c['id']} rests on {', '.join(sorted(bad))}")
        if bad := strays(c, lambda _: s):
            sys.exit(f"check-td: {c['id']}: the modules differ from the registered ones in {', '.join(bad)}")
        print(f"check-td: {c['id']} rests on {len(s)} definitions, no target or verdict, in {', '.join(c['modules'])}")
    for m, s in reached.items():
        print(f"check-td: {m} rests on {len(s)} definitions, no target or verdict: {', '.join(sorted(s))}")


def main():
    if sys.argv[1:] == ["--measure"]:
        return measure()
    if sys.argv[1:] == ["--freeze"]:
        m = json.loads(read(MANIFEST))
        m["files"] = {f"theories/{x}.v": code_hash(f"theories/{x}.v") for x in FROZEN}
        with open(os.path.join(REPO, MANIFEST), "w", encoding="utf-8") as f:
            f.write(json.dumps(m, ensure_ascii=False, indent=1) + "\n")
        return print(f"check-td: recorded {len(m['files'])} frozen files in {MANIFEST}")
    errs, notes = check(*load())
    for n in notes:
        print("check-td: note: " + n)
    if errs:
        sys.exit("\n".join("check-td: " + e for e in errs))
    reg = load()[0]
    print("check-td: " + ", ".join(f"{len(reg[k])} {k.replace('_', ' ')}" for k in FIELDS))


if __name__ == "__main__":
    main()
