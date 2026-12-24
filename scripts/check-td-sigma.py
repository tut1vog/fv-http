#!/usr/bin/env python3
"""Check the TD-Σ-I registries (evidence/td-sigma/).

This checks the consistency of the registries and the integrity of their
references, nothing else.  It does not run, simulate or score any evaluation.
It never reads evidence/eb/: a reference into that directory is an error.

  - every registry has its fields; every value of a closed field is registered;
  - every id is unique across the registries; every cross-reference resolves;
  - every reference is a definition Module.name of theories/ or an existing
    file of the repository;
  - the evidence rules LV-2 .. LV-7 of evidence-levels.json hold (LV-1 is
    a reading rule: no level is inferred from another);
  - a relation that is PROVED cites a theorem; an OPEN or UNDETERMINED one
    names a registered obligation; theory.relations equals the relations the
    theory takes part in;
  - the historical classes partition the main EVAL denominator exactly once,
    and their counts equal those recomputed from the matrix of
    docs/eval-final.md;
  - case ids appear only in historical-correspondence.json (Σ-P1);
  - no registry carries a score;
  - the report and the template name what they must.

With --report it prints a summary of the registries.
"""
import functools, json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR = "evidence/td-sigma"
FILES = ["charter", "theories", "historical-correspondence", "evidence-levels", "relations", "obligations", "ii-a", "v01", "v02", "v03", "v04", "v05", "v06", "l2-ii-a", "l2-r1", "l2-ii-b", "l2-ii-c", "l2-ii-d", "c1/manifest"]
REPORT = "docs/td-sigma-v1.md"
REPORT2 = "docs/td-sigma-ii-a-v1.md"
REPORT3 = "docs/td-sigma-v0.1.md"
REPORT4 = "docs/td-sigma-v0.2.md"
REPORT5 = "docs/td-sigma-v0.3.md"
REPORT6 = "docs/td-sigma-v0.4.md"
REPORT7 = "docs/td-sigma-v0.5.md"
REPORT8 = "docs/td-sigma-v0.6.md"
REPORT9 = "docs/td-sigma-l2-ii-a.md"
REPORT10 = "docs/td-sigma-l2-r1.md"
REPORT11 = "docs/td-sigma-l2-ii-b.md"
REPORT12 = "docs/td-sigma-l2-ii-c.md"
REPORT13 = "docs/td-sigma-l2-ii-d.md"
EVALV = "theories/TSEval.v"
CAND = "theories/TSCand.v"
TEMPLATE = f"{DIR}/theory-template.md"
EVAL = "docs/eval-final.md"
BENCH = "evidence/eval/benchmark.json"
SEALED = "evidence/eb/"

CASE = re.compile(r"\b(?:PH-\d+|CVE-\d+(?:-\d+)?|GHSA-\w+|F-\d{2,})\b")
LEVELS = ["H1", "H2", "H3", "H4", "H5"]
TASKS = [f"TDS{i:02d}" for i in range(1, 11)]
INDEPENDENCE = ["label", "parameters", "evaluation"]
IND_STATUS = ["YES", "PARTIAL", "NO", "OPEN", "NOT_APPLICABLE"]
TEMPLATE_SECTIONS = ["标识与类别", "语义依据", "研究域", "基本对象与观察", "性质与量词",
                     "前提", "定理", "证据状态", "证据来源等级与独立性", "关系、限制与义务"]
SCORE_KEYS = re.compile(r"score|rating|points|得分|评分", re.I)

FIELDS = {
    "relation": ["id", "a", "b", "kind", "status", "refs", "same_question", "domain_overlap", "compatibility", "note"],
    "domain": ["id", "name", "definition", "relation_to_d1"],
    "class": ["id", "kettle_row", "name", "legacy_status", "formal_assets", "result_kinds", "phenomena",
              "eval_counts", "levels", "note"],
    "obligation": ["id", "question", "phase", "owner", "text", "refs", "depends_on", "status"],
    "degeneracy": ["id", "risk", "text", "observed", "refs", "mitigation", "status"],
}
COUNTS = ["phenomena", "L1", "L2", "joint", "judged", "conditional", "independent"]


def read(p):
    with open(os.path.join(REPO, p), encoding="utf-8") as f:
        return f.read()


# The tests call check() hundreds of times on the same sources.  What is
# derived from a text is kept per text, never per file name: a file that
# changes, or a test that replaces read(), is seen.
cached = functools.lru_cache(maxsize=None)


@cached
def without_comments(t):
    return re.sub(r"\(\*.*?\*\)", "", t, flags=re.S)


@cached
def top_level(t):
    """t without its nested modules."""
    return re.sub(r"^\s*Module\s+(?!Type\b)(\w+)\b[^.]*\.\s*$.*?^\s*End\s+\1\s*\.", "", t, flags=re.S | re.M)


@cached
def declares(t, kinds, name):
    return re.search(rf"\b({kinds})\s+{re.escape(name)}\b", t) is not None


@cached
def imports_of(t):
    first = [x.split(".")[0] for x in re.findall(r"^\s*Import\s+([A-Z][\w.]*)\s*\.", t, re.M)]
    rest = [y for x in re.findall(r"From FvHttp Require (?:Import |Export )?([^.]*)\.", t) for y in x.split()]
    return tuple(first + rest)


@cached
def body_of(t, name):
    b = re.search(rf"^\s*(?:Definition|Fixpoint|Inductive|Record|Let)\s+{re.escape(name)}\b(.*?)\.\s*$", t, re.M | re.S)
    return b[1] if b else None


KINDS = "Theorem|Lemma|Corollary|Proposition|Definition|Fixpoint|Record|Inductive|Example|Class"
THMS = "Theorem|Lemma|Corollary|Proposition"
REF = re.compile(r"([A-Z]\w*)\.(?:([A-Z]\w*)\.)?(\w+)")


def is_rocq(r):
    return REF.fullmatch(r) is not None and not os.path.exists(os.path.join(REPO, r))


VDIRS = ["theories", "implementations/td-sigma", "implementations/interfaces",
         # TD-Σ v0.6: the C contract of nginx's request assembly, which CX-1 cites
         "implementations/nginx/bridge", "implementations/nginx/model",
         "implementations/nginx/proofs/ngx_http_proxy_create_request-proof"]


def vfile(m):
    """The file of module m: theories/, then the candidate's links with IV, then IV's interfaces (TD-Σ v0.5)."""
    for d in VDIRS:
        if os.path.isfile(os.path.join(REPO, f"{d}/{m}.v")):
            return f"{d}/{m}.v"
    return None


def scope(m, sub):
    """The text of theories/m.v in which a name of m (sub None) or of its
    submodule sub is declared: the top level without nested modules, or the
    body of Module sub."""
    p = vfile(m)
    if p is None:
        return None
    t = read(p)
    if sub is None:
        return top_level(t)
    b = re.search(rf"^\s*Module\s+{re.escape(sub)}\b[^.]*\.\s*$(.*?)^\s*End\s+{re.escape(sub)}\s*\.", t, re.S | re.M)
    return b.group(1) if b else None


def declared(r, kinds):
    m = REF.fullmatch(r)
    if not m:
        return False
    t = scope(m[1], m[2])
    return t is not None and declares(t, kinds, m[3])


def known(r):
    """A definition Module.name or Module.Sub.name of theories/, or a file of the repository."""
    if REF.fullmatch(r) and vfile(REF.fullmatch(r)[1]):
        return declared(r, KINDS)
    return os.path.exists(os.path.join(REPO, r))


DECL = "Definition|Fixpoint|Record|Inductive|Theorem|Lemma|Corollary|Proposition|Example"


def decl_text(r):
    """TDL2-F20: the source text of the declaration Module.name, from its
    keyword to the end of its proof (Qed. or Defined.) for a theorem, else to
    the first full stop followed by white space; "" when not found."""
    m = REF.fullmatch(r)
    p = vfile(m[1]) if m else None
    if p is None:
        return ""
    t = read(p)
    a = re.search(rf"(?m)^[ \t]*(?:Local\s+)?({DECL})\s+{re.escape(m[3])}\b", t)
    if not a:
        return ""
    if a[1] in THMS.split("|") + ["Example"]:
        e = re.search(r"\b(?:Qed|Defined)\.", t[a.end():])
    else:
        e = re.search(r"\.(?=\s|$)", t[a.end():])
    return t[a.start():a.end() + e.end()] if e else ""


def sha(text):
    import hashlib
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


C1_SECTIONS = [("l2-ii-d", k) for k in ["catalog", "parameters", "basis_kinds", "pr4_cases", "comparison", "principles",
                                        "outcomes", "missing_kinds", "sd_limits", "permissions", "spec"]] + \
              [("l2-ii-c", k) for k in ["boundary", "explanation", "rules", "phase_actions", "phase_values", "decided_by"]]


def c1_hashes(reg):
    """The hashes the freeze manifest of TD-Σ-L2-C1 records (TDL2-F20): the
    source text of every candidate definition and of every theorem a
    parameter rests on, and the canonical JSON of the sections that make up
    the candidate."""
    ld = reg.get("l2-ii-d", {})
    comp = {x["id"]: {"ref": x["ref"], "sha256": sha(decl_text(x["ref"]))}
            for x in ld.get("catalog", []) if x.get("status") == "CANDIDATE"}
    thm = sorted({x["theorem"] for x in ld.get("parameters", []) if x.get("theorem")} |
                 {r for x in ld.get("recheck", []) for r in x.get("refs", []) if r.startswith("TSL2D.")})
    secs = {f"{f}/{k}": sha(json.dumps(reg.get(f, {}).get(k), ensure_ascii=False, sort_keys=True)) for f, k in C1_SECTIONS}
    return {"components": comp, "theorems": {r: sha(decl_text(r)) for r in thm}, "sections": secs}


def is_theorem(r):
    return declared(r, THMS)


def load():
    reg = {n: json.loads(read(f"{DIR}/{n}.json")) for n in FILES}
    return reg, read(TEMPLATE), read(REPORT), read(REPORT2), read(REPORT3), read(REPORT4), read(REPORT5), read(REPORT6), read(REPORT7), read(REPORT8), read(REPORT9), read(REPORT10), read(REPORT11), read(REPORT12), read(REPORT13)


def constructors(path, name):
    """The constructors of Inductive name in path."""
    m = re.search(rf"\bInductive {name}\s*:=(.*?)\.\s", read(path), re.S)
    if not m:
        return []
    body = re.sub(r"\(\*.*?\*\)", "", m[1], flags=re.S)
    return re.findall(r"\|\s*(\w+)", body)


def proof_text(path, name):
    """The statement and proof of a theorem of path, up to its Qed."""
    m = re.search(rf"\b(?:{THMS})\s+{re.escape(name)}\b(.*?)\bQed\.", read(path), re.S)
    return m[1] if m else ""


def statement(r):
    """The statement of theorem Module.name, up to its Proof."""
    m = REF.fullmatch(r)
    p = vfile(m[1]) if m else None
    if p is None:
        return ""
    t = re.search(rf"\b(?:{THMS})\s+{re.escape(m[3])}\b(.*?)\bProof\.", read(p), re.S)
    return t[1] if t else ""


def proof_deps(r):
    """The theorems of other modules that the proof of Module.name uses (TDL2-F09):
    qualified names, and bare names resolved through the file's imports."""
    m = REF.fullmatch(r)
    p = vfile(m[1]) if m else None
    if p is None:
        return []
    t = read(p)
    body = re.search(rf"\b(?:{THMS})\s+{re.escape(m[3])}\b.*?\bProof\.(.*?)\b(?:Qed|Defined)\.", t, re.S)
    if not body:
        return []
    imps = [x for line in re.findall(r"From FvHttp Require Import ([^.]*)\.", t) for x in line.split()]
    out = []
    for q in re.findall(r"\b[A-Z]\w*\.\w+\b", body[1]):
        if q.split(".")[0] != m[1] and declared(q, THMS + "|Example") and q not in out:
            out.append(q)
    for b in re.findall(r"(?<![\w.])([A-Za-z_]\w*)\b(?!\.\w)", body[1]):
        for i in imps:
            q = f"{i}.{b}"
            if declared(q, THMS + "|Example"):
                if q not in out:
                    out.append(q)
                break
    return sorted(out)


def matrix():
    rows = {p: [x.strip() for x in r.split("|")]
            for p, r in re.findall(r"^\| (PH-\d+) \| (.*)\|$", read(EVAL), re.M)}
    bench = json.loads(read(BENCH))
    main = [p["id"] for p in bench["phenomena"] if p.get("scope") == "in" and not p.get("control")]
    return rows, main


def counts(rows, ph):
    c = lambda i, v: sum(1 for p in ph if p in rows and rows[p][i] == v)
    return {"phenomena": len(ph), "L1": c(0, "MET"), "L2": c(1, "MET"), "joint": c(9, "✓"),
            "judged": c(10, "✓"), "conditional": c(11, "✓"), "independent": c(12, "✓")}


def check(reg, template, report, report2="", report3="", report4="", report5="", report6="", report7="", report8="", report9="", report10="", report11="", report12="", report13=""):
    errs = []
    err = errs.append
    ch, th, hc, lv, rl, ob, ia, v1, v2 = (reg[n] for n in FILES[:9])
    md = ch.get("minimum_description", {})
    classes = [c["id"] if isinstance(c, dict) else c for c in md.get("classes", [])]
    quants = md.get("quantifiers", [])
    required = md.get("required_fields", [])
    statuses = lv.get("statuses", [])
    kinds = [k["id"] for k in lv.get("result_kinds", [])]
    grades = lv.get("grades", [])
    rkinds, rstatus, cstatus = rl.get("kinds", []), rl.get("statuses", []), rl.get("compatibility_statuses", [])
    phases = ob.get("phases", [])
    rqs = [q["id"] for q in ch.get("research_questions", [])]

    theories = th.get("theories", [])
    domains = rl.get("domains", [])
    rels = rl.get("relations", [])
    hcs = hc.get("classes", [])
    obls = ob.get("obligations", [])
    dgs = ch.get("degeneracy", [])

    # ids, unique across registries
    ids = {}
    for kind, xs, key in [("theory", theories, "theory_id"), ("domain", domains, "id"), ("relation", rels, "id"),
                          ("class", hcs, "id"), ("obligation", obls, "id"), ("degeneracy", dgs, "id")]:
        for x in xs:
            i = x.get(key)
            if not i:
                err(f"a {kind} has no {key}")
            elif i in ids:
                err(f"{i}: the id is used twice ({ids[i]} and {kind})")
            else:
                ids[i] = kind
    TH = {x["theory_id"]: x for x in theories if "theory_id" in x}
    DM = {x["id"] for x in domains if "id" in x}
    OB = {x["id"] for x in obls if "id" in x}
    RL = {x["id"]: x for x in rels if "id" in x}

    def refs(who, rs, need=False):
        if need and not rs:
            err(f"{who}: no references")
        for r in rs or []:
            if r.startswith(SEALED):
                err(f"{who}: {r} is under {SEALED}, which this line must not read")
            elif not known(r):
                err(f"{who}: {r}: no such theorem, definition or file")

    def among(who, xs, allowed, what):
        for x in xs if isinstance(xs, list) else [xs]:
            if x not in allowed:
                err(f"{who}: {x} is not a registered {what}")

    def level(who, e, rules=True):
        if not isinstance(e, dict) or "status" not in e or "basis" not in e or "refs" not in e:
            err(f"{who}: needs status, basis and refs")
            return
        among(who, e["status"], statuses, "evidence status")
        if not e["basis"].strip():
            err(f"{who}: the basis is empty")
        refs(who, e["refs"], need=e["status"] not in ("OPEN", "NOT_APPLICABLE"))

    EVALS = {}
    for ev in lv.get("independent_evaluations", []):
        i = ev.get("id")
        for f in lv.get("independent_evaluation_fields", {}):
            if f not in ev or ev[f] in ("", None, []):
                err(f"independent evaluation {i}: {f} is missing")
        among(f"independent evaluation {i}", ev.get("tasks", []), lv.get("evaluation_tasks", []), "evaluation task")
        for o in ev.get("objects", []):
            if not isinstance(o, dict) or not o.get("id") or not o.get("version"):
                err(f"independent evaluation {i}: each object needs id and version")
        for r in ev.get("records", []):
            if is_rocq(r):
                err(f"independent evaluation {i}: {r}: a record is not a Rocq definition (LV-4)")
        refs(f"independent evaluation {i}", ev.get("records", []))
        if i in EVALS or i in ids:
            err(f"{i}: the id is used twice")
        EVALS[i] = ev

    def freeze_check(tag, fz, needs_refs):
        """F13 and F16: exactly FZ-1 .. FZ-5; each with a role; the blocking
        set is the required criteria that are not met, in order; YES exactly
        when it is empty.  Returns the criterion ids."""
        among(f"{tag} freeze", fz.get("answer"), ["YES", "NO"], "answer")
        cr = fz.get("criteria", [])
        ids = [x.get("id") for x in cr]
        if ids != [f"FZ-{i}" for i in range(1, 6)]:
            err(f"{tag} freeze: the criteria are not FZ-1 .. FZ-5, each once")
        for x in cr:
            among(f"{tag} {x.get('id')}", x.get("status"), ["MET", "PARTIAL", "UNMET"], "criterion status")
            among(f"{tag} {x.get('id')}", x.get("role"), ["REQUIRED", "ADVISORY"], "criterion role")
            refs(f"{tag} {x.get('id')}", x.get("refs", []), need=x.get("status") == "MET" and needs_refs(x))
        want = [x.get("id") for x in cr if x.get("role") == "REQUIRED" and x.get("status") != "MET"]
        bl = fz.get("blocking")
        if not isinstance(bl, list) or bl != want:
            err(f"{tag} freeze: the blocking criteria are {bl}, the roles and statuses give {want}")
        ok = bool(cr) and ids == [f"FZ-{i}" for i in range(1, 6)] and not want
        if (fz.get("answer") == "YES") != ok:
            err(f"{tag} freeze: ready exactly when no required criterion is unmet")
        return ids

    def outside(who, es):
        # LV-3: H3 .. H5 rest on a record outside the Rocq sources
        for h in ["H3", "H4", "H5"]:
            e = es.get(h, {})
            if e.get("status") in ("ESTABLISHED", "PARTIAL") and not any(
                    r.startswith(("docs/", "evidence/")) and not r.startswith(SEALED) for r in e.get("refs", [])):
                err(f"{who} {h}: {e['status']} needs a record under docs/ or evidence/ (LV-3)")
        # LV-4: H5 only through a registered independent evaluation of this object, version and task
        e = es.get("H5", {})
        if e.get("status") in ("ESTABLISHED", "PARTIAL"):
            a = e.get("evaluation")
            if not isinstance(a, dict) or not all(a.get(k) for k in ("id", "version", "task")):
                err(f"{who} H5: {e['status']} needs evaluation {{id, version, task}} (LV-4)")
                return
            ev = EVALS.get(a["id"])
            if ev is None:
                err(f"{who} H5: {a['id']} is not a registered independent evaluation (LV-4)")
                return
            if not any(isinstance(o, dict) and o.get("id") == who and o.get("version") == a["version"]
                       for o in ev.get("objects", [])):
                err(f"{who} H5: {a['id']} does not evaluate {who} at version {a['version']} (LV-4)")
            if a["task"] not in ev.get("tasks", []):
                err(f"{who} H5: {a['id']} does not cover the task {a['task']} (LV-4)")
            if not ev.get("records"):
                err(f"{who} H5: {a['id']} has no evaluation record (LV-4)")

    # charter
    for k in ["base_principle", "goal", "research_questions", "principles", "local_theory_record",
              "scope", "exit_conditions", "phases", "tasks", "minimum_description", "degeneracy"]:
        if k not in ch:
            err(f"charter: {k} is missing")
    if [q.get("order") for q in ch.get("research_questions", [])] != list(range(1, len(rqs) + 1)):
        err("charter: the research questions are not numbered in order")
    if sorted(p.get("id") for p in ch.get("principles", [])) != ["Σ-P1", "Σ-P2", "Σ-P3"]:
        err("charter: the principles are not Σ-P1, Σ-P2, Σ-P3")
    if [t.get("id") for t in ch.get("tasks", [])] != TASKS:
        err("charter: the tasks are not TDS01 .. TDS10")
    for t in ch.get("tasks", []):
        if t.get("status") != "DONE":
            err(f"charter: {t.get('id')} is not DONE")
    for d in dgs:
        who = d.get("id", "?")
        for f in FIELDS["degeneracy"]:
            if f not in d:
                err(f"{who}: {f} is missing")
        among(who, d.get("status"), ch.get("degeneracy_statuses", []), "degeneracy status")
        refs(who, d.get("refs", []), need=d.get("status") == "OBSERVED")

    # theories
    for x in theories:
        who = x.get("theory_id", "?")
        for f in required:
            if f not in x or x[f] in ("", None):
                err(f"{who}: {f} is missing")
        cls = x.get("asset_class")
        among(who, cls, classes, "asset class")
        among(who, x.get("domain", []), DM, "domain")
        if not x.get("domain"):
            err(f"{who}: no domain")
        among(who, x.get("quantifiers", []), quants, "quantifier")
        among(who, x.get("evidence_grade", []), grades, "grade")
        for t in x.get("theorems", []):
            among(who, t.get("kind"), kinds, "result kind")
            refs(who, [t.get("ref", "")])
            if t.get("kind") == "HISTORICAL_EVALUATION" and is_rocq(t.get("ref", "")):
                err(f"{who}: {t['ref']}: a historical evaluation is not a Rocq theorem (LV-6)")
        if cls == "FULL_THEORY" and not x.get("theorems"):
            err(f"{who}: a full local theory needs at least one theorem")
        es = x.get("evidence_status", {})
        if sorted(es) != LEVELS:
            err(f"{who}: evidence_status must have exactly H1 .. H5")
        for h in LEVELS:
            if h in es:
                level(f"{who} {h}", es[h])
        outside(who, es)
        # LV-5: a proof tool is not classified, matched or evaluated
        if cls == "PROOF_TOOL":
            for h in ["H1", "H3", "H5"]:
                if es.get(h, {}).get("status") != "NOT_APPLICABLE":
                    err(f"{who} {h}: a proof tool takes NOT_APPLICABLE (LV-5)")
        # LV-7: a correspondence is one of an existing formal object (a precondition, not an inference)
        if cls in ("FULL_THEORY", "SEMANTIC_MODULE") and es.get("H2", {}).get("status") != "ESTABLISHED":
            for h in ["H3", "H4"]:
                if es.get(h, {}).get("status") == "ESTABLISHED":
                    err(f"{who} {h}: ESTABLISHED while H2 is not (LV-7)")
        ind = x.get("independence", {})
        for k in INDEPENDENCE:
            e = ind.get(k)
            if not isinstance(e, dict) or "status" not in e or "basis" not in e:
                err(f"{who}: independence.{k} is missing")
                continue
            among(f"{who} independence.{k}", e["status"], IND_STATUS, "independence status")
            refs(f"{who} independence.{k}", e.get("refs", []))
        among(who, x.get("open_obligations", []), OB, "obligation")
        mine = sorted(r for r, v in RL.items() if who in (v.get("a"), v.get("b")))
        if sorted(x.get("relations", [])) != mine:
            err(f"{who}: relations {sorted(x.get('relations', []))} differ from relations.json {mine}")

    # domains and relations
    for d in domains:
        for f in FIELDS["domain"]:
            if f not in d:
                err(f"{d.get('id', '?')}: {f} is missing")
    for r in rels:
        who = r.get("id", "?")
        for f in FIELDS["relation"]:
            if f not in r:
                err(f"{who}: {f} is missing")
        among(who, [r.get("a"), r.get("b")], TH, "theory")
        if r.get("a") == r.get("b"):
            err(f"{who}: a relation needs two theories")
        among(who, r.get("kind"), rkinds, "relation kind")
        among(who, r.get("status"), rstatus, "relation status")
        among(who, r.get("domain_overlap", []), DM, "domain")
        refs(who, r.get("refs", []), need=r.get("status") != "OPEN")
        if r.get("status") == "PROVED" and not any(is_theorem(x) for x in r.get("refs", [])):
            err(f"{who}: PROVED needs a Rocq theorem among the references")
        if (r.get("status") == "OPEN" or r.get("kind") == "UNDETERMINED") and r.get("obligation") not in OB:
            err(f"{who}: an open or undetermined relation needs a registered obligation")
        if "obligation" in r and r["obligation"] not in OB:
            err(f"{who}: {r['obligation']} is not a registered obligation")
        c = r.get("compatibility", {})
        among(f"{who} compatibility", c.get("status"), cstatus, "compatibility status")
        refs(f"{who} compatibility", c.get("refs", []))
        if c.get("status") == "PROVED" and not any(is_theorem(x) for x in c.get("refs", [])):
            err(f"{who}: compatibility PROVED needs a Rocq theorem")

    # obligations
    for o in obls:
        who = o.get("id", "?")
        for f in FIELDS["obligation"]:
            if f not in o:
                err(f"{who}: {f} is missing")
        among(who, o.get("question"), rqs, "research question")
        among(who, o.get("phase"), phases, "phase")
        among(who, o.get("depends_on", []), OB, "obligation")
        if who in o.get("depends_on", []):
            err(f"{who}: depends on itself")
        refs(who, o.get("refs", []))
        st = o.get("status")
        among(who, st, ob.get("statuses", ["OPEN"]), "obligation status")
        res = o.get("resolution")
        if st != "OPEN":
            if not isinstance(res, dict) or not res.get("text"):
                err(f"{who}: {st} needs a resolution")
            else:
                refs(f"{who} resolution", res.get("refs", []))
                if st == "PROVED" and not any(is_theorem(x) for x in res.get("refs", [])):
                    err(f"{who}: PROVED needs a Rocq theorem in its resolution")

    # historical correspondence
    rows, main = matrix()
    seen = {}
    for c in hcs:
        who = c.get("id", "?")
        for f in FIELDS["class"]:
            if f not in c:
                err(f"{who}: {f} is missing")
        among(who, c.get("formal_assets", []), TH, "theory")
        among(who, c.get("result_kinds", []), kinds, "result kind")
        for p in c.get("phenomena", []):
            if p in seen:
                err(f"{p}: in both {seen[p]} and {who}")
            seen[p] = who
            if p not in main:
                err(f"{who}: {p} is not in the main denominator")
        want = counts(rows, c.get("phenomena", []))
        got = c.get("eval_counts", {})
        for k in COUNTS:
            if got.get(k) != want[k]:
                err(f"{who}: eval_counts.{k} is {got.get(k)}, the matrix gives {want[k]}")
        lvs = c.get("levels", {})
        if sorted(lvs) != LEVELS:
            err(f"{who}: levels must have exactly H1 .. H5")
        for h in LEVELS:
            if h in lvs:
                level(f"{who} {h}", lvs[h])
        if want["joint"] + want["conditional"] == 0 and lvs.get("H3", {}).get("status") in ("ESTABLISHED", "PARTIAL"):
            err(f"{who} H3: {lvs['H3']['status']} without a joint or conditional derivation in the matrix")
        if want["independent"] == 0 and lvs.get("H4", {}).get("status") in ("ESTABLISHED", "PARTIAL"):
            err(f"{who} H4: {lvs['H4']['status']} without an independent premise in the matrix")
        outside(who, lvs)
    missing = [p for p in main if p not in seen]
    if missing:
        err(f"historical-correspondence: {', '.join(missing)} not in any class")
    if hc.get("main_denominator") != len(main):
        err(f"historical-correspondence: main_denominator is {hc.get('main_denominator')}, the benchmark has {len(main)}")
    for s in hc.get("sources", []):
        refs("historical-correspondence sources", [s])

    # TD-Σ-II-A
    TASKS2 = [f"TDS{i}" for i in range(11, 21)]
    FIXES = [f"TDS-F{i:02d}" for i in range(1, 11)]
    if [t.get("id") for t in ia.get("tasks", [])] != TASKS2:
        err("ii-a: the tasks are not TDS11 .. TDS20")
    if [t.get("id") for t in ia.get("review_fixes", [])] != FIXES:
        err("ii-a: the review fixes are not TDS-F01 .. TDS-F10")
    for t in ia.get("tasks", []) + ia.get("review_fixes", []):
        if t.get("status") != "DONE":
            err(f"ii-a: {t.get('id')} is not DONE")
        refs(f"ii-a {t.get('id')}", t.get("refs", []), need=True)
    for p in ia.get("propositions", []):
        who = f"ii-a {p.get('id')}"
        among(who, p.get("status"), ["PROVED", "OPEN", "REFUTED"], "proposition status")
        refs(who, p.get("refs", []))
        if p.get("status") == "PROVED" and not any(is_theorem(x) for x in p.get("refs", [])):
            err(f"{who}: PROVED needs a Rocq theorem")
    if sorted(p.get("id") for p in ia.get("propositions", [])) != ["Σ-A", "Σ-B", "Σ-C"]:
        err("ii-a: the propositions are not Σ-A, Σ-B, Σ-C")
    pr = ia.get("prototype", {})
    among("ii-a prototype", [pr.get("carrier", {}).get("asset")] + [m.get("asset") for m in pr.get("members", [])]
          + [m.get("asset") for m in pr.get("external", [])], TH, "theory")
    for m in [pr.get("carrier", {}), pr.get("applicable", {})] + pr.get("members", []) + pr.get("questions", []):
        refs("ii-a prototype", [m.get("ref")] if m.get("ref") else [], need=True)
    qs = [q.get("id") for q in pr.get("questions", [])]
    rs = ia.get("recoverability_statuses", [])
    cells = set()
    for c in ia.get("recoverability", []):
        who = f"ii-a recoverability {c.get('asset')} {c.get('question')}"
        if (c.get("asset"), c.get("question")) in cells:
            err(f"{who}: the cell is registered twice")
        among(who, c.get("asset"), TH, "theory")
        among(who, c.get("question"), qs, "prototype question")
        cells.add((c.get("asset"), c.get("question")))
        for k in ["by_says", "by_observation"]:
            e = c.get(k, {})
            among(f"{who} {k}", e.get("status"), rs, "recoverability status")
            refs(f"{who} {k}", e.get("refs", []))
            if e.get("status") in ("ANSWERS", "EXPRESSIBLE", "NOT_RECOVERABLE") and not any(is_theorem(x) for x in e.get("refs", [])):
                err(f"{who} {k}: {e.get('status')} needs a Rocq theorem")
    for m in pr.get("members", []):
        for q in qs:
            if (m.get("asset"), q) not in cells:
                err(f"ii-a recoverability: {m.get('asset')} {q} is missing")
    cmp_ids = [c.get("id") for c in ia.get("comparison", [])]
    if cmp_ids != [f"CMP-{i:02d}" for i in range(1, len(cmp_ids) + 1)] or not cmp_ids:
        err(f"ii-a: the comparisons are not CMP-01 .. CMP-NN in order: {cmp_ids}")
    for k in ia.get("comparison_results", []):
        if k not in [c.get("result") for c in ia.get("comparison", [])]:
            err(f"ii-a: no comparison has the result {k}")
    for c in ia.get("comparison", []):
        among(f"ii-a {c.get('id')}", c.get("result"), ia.get("comparison_results", []), "comparison result")
        refs(f"ii-a {c.get('id')}", c.get("refs", []), need=True)
        if not any(is_theorem(x) for x in c.get("refs", [])):
            err(f"ii-a {c.get('id')}: a comparison needs a Rocq theorem")
    for b in ia.get("bridge", []):
        who = f"ii-a {b.get('id')}"
        among(who, b.get("status"), ia.get("bridge_statuses", []), "bridge status")
        refs(who, b.get("refs", []))
        if b.get("status") in ("PROVED", "REFUTED") and not any(is_theorem(x) for x in b.get("refs", [])):
            err(f"{who}: {b.get('status')} needs a Rocq theorem")
        if b.get("status") == "OPEN" and b.get("obligation") not in OB:
            err(f"{who}: OPEN needs a registered obligation")
    for c in ia.get("contributions", []):
        among(f"ii-a {c.get('id')}", c.get("status"), ia.get("contribution_statuses", []), "contribution status")
        refs(f"ii-a {c.get('id')}", c.get("refs", []), need=c.get("status") != "NOT_ACHIEVED")
    for x in ia.get("external_tools", []):
        among(f"ii-a {x.get('id')}", x.get("status"), ["NOT_REVIEWED", "REVIEWED", "MERGED"], "external tool status")
    among("ii-a decision", ia.get("decision", {}).get("next", []), OB, "obligation")
    ext = {n for x in ia.get("external_tools", []) if x.get("status") != "MERGED" for n in x.get("names", [])}
    def nodep(o, path):
        if isinstance(o, dict):
            for k, v in o.items():
                if k != "external_tools":
                    nodep(v, f"{path}.{k}")
        elif isinstance(o, list):
            for v in o:
                nodep(v, path)
        elif isinstance(o, str) and o in ext:
            err(f"{path}: {o} is an unmerged external tool; name it only in external_tools")
    for n in FILES:
        nodep(reg[n], n)
    for i in TASKS2 + FIXES + [p.get("id") for p in ia.get("propositions", [])] + \
             [c.get("id") for k in ["comparison", "contributions", "external_tools", "bridge"] for c in ia.get(k, [])] + \
             [o for o in ia.get("decision", {}).get("next", [])]:
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report2):
            err(f"{REPORT2}: does not name {i}")

    # TD-Σ v0.1
    TASKS3 = [f"TDS{i}" for i in range(31, 41)]
    WITHDRAWN = [f"TDS{i}" for i in range(21, 31)]
    if [t.get("id") for t in v1.get("tasks", [])] != TASKS3:
        err("v01: the tasks are not TDS31 .. TDS40")
    for t in v1.get("tasks", []):
        if t.get("status") != "DONE":
            err(f"v01: {t.get('id')} is not DONE")
        refs(f"v01 {t.get('id')}", t.get("refs", []), need=True)
    if v1.get("withdrawn", {}).get("ids") != WITHDRAWN:
        err("v01: the withdrawn tasks are not TDS21 .. TDS30")
    for t in ia.get("tasks", []) + v1.get("tasks", []):
        if t.get("id") in WITHDRAWN:
            err(f"v01: {t.get('id')} is withdrawn and cannot be a task")
    full = [x["theory_id"] for x in theories if x.get("asset_class") == "FULL_THEORY"]
    roles = v1.get("roles", [])
    mems = v1.get("members", [])
    MEM = {}
    for m in mems:
        if m.get("id") in MEM:
            err(f"v01 member {m.get('id')}: registered twice")
        MEM[m.get("id")] = m
    ctors = constructors(CAND, "mem")
    if sorted(MEM) != sorted(ctors) or not ctors:
        err(f"v01: the members {sorted(MEM)} are not the constructors of TSCand.mem {sorted(ctors)}")
    rv = [r.get("theory") for r in v1.get("review", [])]
    if sorted(rv) != sorted(full) or len(set(rv)) != len(rv):
        err("v01: the review does not cover each full local theory exactly once")
    for r in v1.get("review", []):
        who = f"v01 review {r.get('theory')}"
        if not r.get("roles"):
            err(f"{who}: no role")
        among(who, r.get("roles", []), roles, "role")
        if not r.get("reason", "").strip():
            err(f"{who}: no reason")
        k = r.get("member")
        if k is not None:
            if k not in MEM:
                err(f"{who}: {k} is not a member")
            elif MEM[k].get("theory") != r.get("theory"):
                err(f"{who}: the member {k} belongs to {MEM[k].get('theory')}")
            if "PROFILE_SUBSPACE" not in r.get("roles", []):
                err(f"{who}: a member needs the role PROFILE_SUBSPACE")
    reviewed = {r.get("member") for r in v1.get("review", [])}
    for k in MEM:
        if k not in reviewed:
            err(f"v01 member {k}: no review names it")
    cd = v1.get("candidate", {})
    for k in ["index", "profile", "system", "interface", "safety", "union_profile", "union_system", "union_safety"]:
        if not cd.get(k) or not known(cd[k]):
            err(f"v01 candidate {k}: {cd.get(k)}: no such definition")
    for r in cd.get("embedding", []) + [cd.get("nonuniform", "")]:
        if not is_theorem(r):
            err(f"v01 candidate: {r} is not a Rocq theorem")
    if cd.get("composition") != "UNDEFINED":
        err("v01 candidate: composition across members must stay UNDEFINED")
    modes = v1.get("embed_modes", [])
    for k, m in MEM.items():
        who = f"v01 member {k}"
        among(who, m.get("theory"), full, "full local theory")
        for f in ["profile", "system"]:
            e = m.get(f, {})
            if not e.get("type", "").strip() or not e.get("text", "").strip():
                err(f"{who} {f}: needs type and text")
            refs(f"{who} {f}", e.get("refs", []), need=True)
        sd = m.get("sd", {})
        refs(f"{who} sd", [sd.get("ref")] if sd.get("ref") else [], need=True)
        for f in ["object", "scope", "difference"]:
            if not sd.get(f, "").strip():
                err(f"{who} sd: {f} is missing")
        if not m.get("embedded"):
            err(f"{who}: no embedded result")
        for e in m.get("embedded", []):
            r = e.get("ref", "")
            if not r.startswith("TSCand.") or not is_theorem(r):
                err(f"{who}: {r} is not a theorem of TSCand")
                continue
            among(f"{who} {r}", e.get("mode"), modes, "embedding mode")
            refs(f"{who} {r}", e.get("from", []), need=e.get("mode") in ("DIRECT", "RESTATED", "COMPOSED", "WITNESS"))
            body = proof_text(CAND, r.split(".", 1)[1])
            for x in e.get("from", []):
                if x not in body:
                    err(f"{who} {r}: the proof does not use {x}")
        # TDS-F11: the semantic layer of the elements
        la = m.get("layer", {})
        among(f"{who} layer", [la.get("profile")] + la.get("parts", []), list(v1.get("layers", {})), "semantic layer")
        if not la.get("parts") or not la.get("text", "").strip():
            err(f"{who} layer: needs parts and text")
        # TDS-F12: the common questions SD_i answers
        al = m.get("alignment", {})
        among(f"{who} alignment", al.get("level"), ["COMPONENT", "EXECUTION", "SYSTEM"], "level")
        if not al.get("native_property", "").strip():
            err(f"{who} alignment: native_property is missing")
        if not al.get("targets"):
            err(f"{who} alignment: no target")
        for g in al.get("targets", []):
            w = f"{who} alignment {g.get('target')}"
            among(w, g.get("target"), [t.get("id") for t in v1.get("common_targets", [])], "common question")
            among(w, g.get("direction"), list(v1.get("directions", {})), "direction")
            if not g.get("assumptions", "").strip():
                err(f"{w}: assumptions is missing")
            if g.get("evidence") == "OPEN":
                if g.get("direction") != "NONE":
                    err(f"{w}: {g.get('direction')} needs a theorem or definition, not OPEN")
            else:
                refs(w, [g["evidence"]] if g.get("evidence") else [], need=True)
        for f in ["missing", "tasks"]:
            if not m.get(f) or not all(isinstance(x, str) and x.strip() for x in m[f]):
                err(f"{who}: {f} is empty")
    for c in v1.get("correspondences", []):
        who = f"v01 {c.get('id')}"
        among(who, [c.get("a"), c.get("b")], list(MEM), "member")
        if not is_theorem(c.get("ref", "")) or not c.get("ref", "").startswith("TSCand."):
            err(f"{who}: {c.get('ref')} is not a theorem of TSCand")
    cs = v1.get("capability_statuses", {})
    HCS = {c["id"]: c for c in hcs if "id" in c}
    cap = [c.get("id") for c in v1.get("capability", [])]
    if sorted(cap) != sorted(HCS) or len(set(cap)) != len(cap):
        err("v01: the capability register does not cover each historical class exactly once")
    for c in v1.get("capability", []):
        who = f"v01 capability {c.get('id')}"
        among(who, c.get("members", []), list(MEM), "member")
        ev = c.get("evidence", {})
        for d, e in [(d, c.get(d)) for d in ["formal", "connected", "explained", "independent"]] + \
                    [(d, ev.get(d)) for d in ["historical", "candidate"]]:
            if not isinstance(e, dict):
                err(f"{who}: {d} is missing")
                continue
            among(f"{who} {d}", e.get("status"), cs.get(d, []), f"{d} status")
            refs(f"{who} {d}", e.get("refs", []) + ([e["ref"]] if e.get("ref") else []))
        f, n, x = c.get("formal", {}), c.get("connected", {}), c.get("explained", {})
        if f.get("status") in ("REPRESENTED", "PARTIAL") and not any(r.startswith("TSCand.") for r in f.get("refs", [])):
            err(f"{who} formal: {f.get('status')} needs a definition of TSCand")
        # TDS-F14: what is cited belongs to the members named here
        own = [k for k in c.get("members", []) if k in MEM]
        thms = {e.get("ref") for k in own for e in MEM[k].get("embedded", [])} | \
               {x2.get("ref") for x2 in v1.get("correspondences", []) if x2.get("a") in own}
        sds = {MEM[k].get("sd", {}).get("ref") for k in own}
        if not own:
            err(f"{who}: no member")
        for r in f.get("refs", []):
            if r not in sds:
                err(f"{who} formal: {r} is not the safety predicate of a member named here")
        for d, e in [("connected", n), ("explained", x)]:
            for r in e.get("refs", []):
                if r not in thms:
                    err(f"{who} {d}: {r} is not a theorem or correspondence of a member named here")
        for e, ok in [(n, ("CONNECTED",)), (x, ("EXPLAINED", "PARTIAL"))]:
            if e.get("status") in ok and not any(r.startswith("TSCand.") and is_theorem(r) for r in e.get("refs", [])):
                err(f"{who}: {e.get('status')} needs a theorem of TSCand")
        if x.get("status") in ("EXPLAINED", "PARTIAL") and n.get("status") != "CONNECTED":
            err(f"{who}: explained without being connected to the candidate")
        if n.get("status") == "CONNECTED" and f.get("status") == "NOT_REPRESENTED":
            err(f"{who}: connected without a formal representation")
        bs = x.get("basis", [])
        among(f"{who} basis", bs, list(v1.get("basis_kinds", {})), "basis kind")
        explains = {"MODEL_EXPLANATION", "CONDITIONAL_EXPLANATION"} & set(bs)
        if not bs or len(set(bs)) != len(bs) or ("NO_EXPLANATION" in bs) != (x.get("status") == "NOT_EXPLAINED") or \
           ("NO_EXPLANATION" in bs and len(bs) > 1):
            err(f"{who}: the basis {bs} does not fit {x.get('status')}")
        if explains and not x.get("target", "").strip():
            err(f"{who}: an explanation names what it explains")
        cand = ev.get("candidate", {})
        if ("EVIDENCE_LINKED" in bs or cand.get("status") == "LINKED") and not (
                "EVIDENCE_LINKED" in bs and cand.get("status") == "LINKED" and
                any(not is_rocq(r) for r in cand.get("refs", []))):
            err(f"{who}: linked evidence needs a record of the candidate's own")
        if x.get("status") == "EXPLAINED" and not (explains and "EVIDENCE_LINKED" in bs):
            err(f"{who}: EXPLAINED needs an explanation and linked evidence, not a guarantee alone")
        h3 = HCS.get(c.get("id"), {}).get("levels", {}).get("H3", {}).get("status")
        if ev.get("historical", {}).get("inherited_h3") != h3:
            err(f"{who} evidence: inherited_h3 is not the registered H3 {h3} (no rescoring)")
        if c.get("independent", {}).get("status") != "PENDING" and not EVALS:
            err(f"{who} independent: only PENDING without a registered independent evaluation")
    ADOPT = [f"LE-{i:02d}" for i in range(9, 18)] + ["LE-19"]
    if [a.get("id") for a in v1.get("adoptions", [])] != ADOPT:
        err(f"v01: the adoptions are not {', '.join(ADOPT)}")
    for a in v1.get("adoptions", []):
        who = f"v01 {a.get('id')}"
        if a.get("status") != "ADOPTED":
            err(f"{who}: not ADOPTED")
        for f in ["object", "text", "source", "use"]:
            if not a.get(f, "").strip():
                err(f"{who}: {f} is missing")
        refs(who, a.get("refs", []))
        for r in a.get("refs", []):
            if not r.startswith("LR") or not is_theorem(r):
                err(f"{who}: {r} is not an existing LR theorem (an adoption brings no new proof)")
    among("v01 later", v1.get("later", []), OB, "obligation")
    # TDS-F15
    FIX3 = [f"TDS-F{i}" for i in range(11, 16)]
    if [t.get("id") for t in v1.get("review_fixes", [])] != FIX3:
        err("v01: the review fixes are not TDS-F11 .. TDS-F15")
    for t in v1.get("review_fixes", []):
        if t.get("status") != "DONE":
            err(f"v01: {t.get('id')} is not DONE")
        refs(f"v01 {t.get('id')}", t.get("refs", []), need=True)
    cq = v1.get("core_questions", [])
    if [q.get("id") for q in cq] != ["TD-Q1", "TD-Q2", "TD-Q3"] or not all(q.get("answer", "").strip() for q in cq):
        err("v01: the core questions are not TD-Q1 .. TD-Q3, each answered")
    ag = v1.get("admission_gaps", {})
    want = [f"C{i}" for i in range(1, 11)] + ["ET-VERDICT", "ET-EXPLAIN", "EVIDENCE", "FREEZE"]
    if [g.get("id") for g in ag.get("items", [])] != want:
        err(f"v01: the admission gaps are not {', '.join(want)}")
    for g in ag.get("items", []):
        among(f"v01 gap {g.get('id')}", g.get("status"), ag.get("statuses", []), "gap status")
        if g.get("status") != "READY" and not g.get("gap", "").strip():
            err(f"v01 gap {g.get('id')}: no gap is stated")
        if re.search(r"\bSO-\d+", g.get("gap", "")):
            err(f"v01 gap {g.get('id')}: a research obligation is not an admission requirement")
    for i in FIX3 + [q.get("id") for q in cq] + want + [t.get("id") for t in v1.get("common_targets", [])]:
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report3):
            err(f"{REPORT3}: does not name {i}")
    for i in TASKS3 + WITHDRAWN[:1] + list(MEM) + [c.get("id") for c in v1.get("correspondences", [])] + \
             cap + [a.get("id") for a in v1.get("adoptions", [])] + v1.get("later", []):
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report3):
            err(f"{REPORT3}: does not name {i}")

    # TD-Σ v0.2
    TASKS4 = [f"TDS{i}" for i in range(41, 51)]
    if [t.get("id") for t in v2.get("tasks", [])] != TASKS4:
        err("v02: the tasks are not TDS41 .. TDS50")
    for t in v2.get("tasks", []):
        if t.get("status") != "DONE":
            err(f"v02: {t.get('id')} is not DONE")
        refs(f"v02 {t.get('id')}", t.get("refs", []), need=True)
    if sorted(m.get("id") for m in v2.get("members", [])) != sorted(MEM):
        err("v02: the members are not those of v0.1")
    fams = {f.get("id"): f for f in v2.get("families", [])}
    infam = {}
    for f in v2.get("families", []):
        who = f"v02 {f.get('id')}"
        mod = f.get("module", "")
        if not mod.startswith("TSEval."):
            err(f"{who}: the module is not a module of TSEval")
        for k in ["app", "blind", "sound", "answer", "no_conflict"]:
            r = f.get(k, "")
            if not r.startswith(mod + ".") or not known(r):
                err(f"{who} {k}: {r} is not a definition of {mod}")
            elif k != "app" and not is_theorem(r):
                err(f"{who} {k}: {r} is not a theorem")
        fs = [x.get("id") for x in f.get("facts", [])]
        for x in f.get("facts", []):
            refs(f"{who} {x.get('id')}", [x.get("ref")] if x.get("ref") else [], need=True)
            if not x.get("source", "").strip():
                err(f"{who} {x.get('id')}: the source of the fact is missing")
        qs = [q.get("id") for q in f.get("questions", [])]
        among(f"{who} questions", [q.get("target") for q in f.get("questions", [])],
              [t.get("id") for t in v1.get("common_targets", [])], "common question")
        body = re.search(rf"\bModule {re.escape(mod.split('.', 1)[1])}\b(.*?)\bEnd {re.escape(mod.split('.', 1)[1])}\.", read(EVALV), re.S)
        body = body[1] if body else ""
        for x in f.get("members", []):
            w = f"{who} {x.get('eval')}"
            k = x.get("member")
            if k not in MEM:
                err(f"{w}: {k} is not a member")
                continue
            if k in infam:
                err(f"{w}: {k} is in two evaluation families")
            infam[k] = f.get("id")
            if not re.search(rf"\b{re.escape(x.get('eval', ''))}\s*=>\s*TSCand\.{re.escape(k)}\b", body):
                err(f"{w}: the tag in {mod} does not send {x.get('eval')} to {k}")
            among(w, x.get("facts", []), fs, "fact of the family")
            among(w, x.get("answers", []), qs, "question of the family")
            if not x.get("facts"):
                err(f"{w}: applicability needs a fact")
    for m in v2.get("members", []):
        who = f"v02 member {m.get('id')}"
        if m.get("family") != infam.get(m.get("id")):
            err(f"{who}: family {m.get('family')} is not the one that lists it ({infam.get(m.get('id'))})")
        if m.get("family") is None and not m.get("outside", "").strip():
            err(f"{who}: a member in no family says why")
        if m.get("layer") != MEM.get(m.get("id"), {}).get("layer", {}).get("profile"):
            err(f"{who}: the layer is not the one of v0.1")
    oc = [o.get("id") for o in v2.get("outcomes", [])]
    if oc != ["NOT_APPLICABLE", "NO_ANSWER", "ANSWER", "CONFLICT"]:
        err("v02: the outcomes are not the four of TSFamily")
    for o in v2.get("outcomes", []):
        refs(f"v02 outcome {o.get('id')}", [o.get("ref")] if o.get("ref") else [], need=True)
    if [o.get("jdc") for o in v2.get("output_fields", [])] != ["判断", "用到的事实及其证据等级", "适用域", "与独立结论比对的项目", "解释的证据类别"]:
        err("v02: the output fields are not the five of jdc-contract/1.2 section 4")
    rv = v2.get("rereview", {})
    partial = sorted(c["id"] for c in v1.get("capability", []) if c.get("explained", {}).get("status") == "PARTIAL")
    if sorted(x.get("id") for x in rv.get("items", [])) != partial:
        err(f"v02: the re-review does not cover the PARTIAL classes of v0.1 exactly: {partial}")
    traced = {t.get("cls") for t in v2.get("traces", [])}
    for x in rv.get("items", []):
        who = f"v02 re-review {x.get('id')}"
        among(who, x.get("after"), rv.get("kinds", []), "re-review kind")
        old = next((c for c in v1.get("capability", []) if c.get("id") == x.get("id")), {})
        if x.get("before") != old.get("explained", {}).get("status"):
            err(f"{who}: before is not the v0.1 status")
        own = [k for k in old.get("members", []) if k in MEM]
        thms = {e.get("ref") for k in own for e in MEM[k].get("embedded", [])}
        for r in x.get("refs", []):
            if not is_theorem(r):
                err(f"{who}: {r} is not a theorem")
            elif r.startswith("TSCand.") and r not in thms:
                err(f"{who}: {r} is not a theorem of a member of the class")
        if x.get("after") == "GUARANTEE_ONLY":
            if not x.get("premises"):
                err(f"{who}: the contrapositive keeps all premises, none is listed")
            elif not all(p in x.get("localisation", "") for p in x["premises"]):
                err(f"{who}: the localisation drops a premise")
        if x.get("after") == "MODEL_EXPLANATION" and not x.get("boundary", "").strip():
            err(f"{who}: a model explanation states its boundary")
        if x.get("after") == "MODEL_EXPLANATION" and x.get("id") not in traced:
            err(f"{who}: a model explanation needs a trace")
        if x.get("after") == "GUARANTEE_ONLY" and x.get("localisation") and "OPEN" not in x.get("conditions", "") \
                and "审" not in x.get("conditions", ""):
            err(f"{who}: a localisation stays conditional until its conditions are reviewed")
    for t in v2.get("traces", []):
        who = f"v02 {t.get('id')}"
        kinds = [s2.get("kind") for s2 in t.get("steps", [])]
        for k in ["FACT", "MEMBER_THEOREM", "SOURCE", "OUTPUT"]:
            if k not in kinds:
                err(f"{who}: no {k} step")
        for s2 in t.get("steps", []):
            refs(f"{who} {s2.get('kind')}", [s2.get("ref")] if s2.get("ref") else [], need=True)
        mt = [s2.get("ref") for s2 in t.get("steps", []) if s2.get("kind") == "MEMBER_THEOREM"]
        src = [s2.get("ref") for s2 in t.get("steps", []) if s2.get("kind") == "SOURCE"]
        for m in mt:
            body = proof_text(CAND, m.split(".", 1)[1])
            if not any(x in body for x in src):
                err(f"{who}: {m} uses none of the source theorems")
    for a in v2.get("assumptions", []):
        who = f"v02 {a.get('id')}"
        among(who, a.get("status"), v2.get("assumption_statuses", []), "assumption status")
        among(who, a.get("trace"), [t.get("id") for t in v2.get("traces", [])], "trace")
        refs(who, [a.get("source")] if a.get("source") else [], need=True)
        if not a.get("limit", "").strip():
            err(f"{who}: the limit is missing")
        if a.get("status") == "OVER_APPROXIMATES" and "推广" not in a.get("limit", ""):
            err(f"{who}: an over-approximation says that its conclusions do not transfer")
    seen = set()
    word = {"ANSWER": "Answer", "NO_ANSWER": "NoAnswer", "NOT_APPLICABLE": "NotApplicable"}
    for x in v2.get("instances", []):
        who = f"v02 {x.get('id')}"
        f = fams.get(x.get("family"))
        among(who, x.get("family"), list(fams), "evaluation family")
        among(who, x.get("kind"), list(v2.get("instance_kinds", {})), "instance kind")
        among(who, x.get("outcome"), oc, "outcome")
        if f is None:
            continue
        mod = f.get("module", "")
        ref = x.get("ref", "")
        if not ref.startswith(mod + ".") or not is_theorem(ref):
            err(f"{who}: {ref} is not a theorem of {mod}, the module of {x.get('family')}")
        fm = f.get("members", [])
        among(who, x.get("facts", []), [y.get("id") for y in f.get("facts", [])], "fact of the family")
        used = x.get("members_used") or []
        if x.get("kind") == "SUBFAMILY":
            if not used:
                err(f"{who}: a subfamily instance names the members it uses")
            among(who, used, [m.get("member") for m in fm], "member of the family")
        elif used:
            err(f"{who}: only a SUBFAMILY instance restricts the members")
        pool = [m for m in fm if not used or m.get("member") in used]
        want = sorted(m.get("member") for m in pool if set(m.get("facts", [])) <= set(x.get("facts", [])))
        if sorted(x.get("applicable", [])) != want:
            err(f"{who}: the applicable members {x.get('applicable')} are not those the facts give: {want}")
        if (x.get("outcome") == "NOT_APPLICABLE") != (not x.get("applicable")):
            err(f"{who}: NOT_APPLICABLE exactly when no member applies")
        if x.get("outcome") == "CONFLICT":
            err(f"{who}: CONFLICT is unreachable, there is no instance of it")
        stmt = proof_text(EVALV, ref.rsplit(".", 1)[-1]).split("Proof.", 1)[0]
        if x.get("outcome") in word and not re.search(rf"\b{word[x['outcome']]}\b", stmt):
            err(f"{who}: the statement of {ref} is not about {x.get('outcome')}")
        evs = [m.get("eval") for m in pool]
        scope = "[" + "; ".join(evs) + "]" if used else "all"
        if x.get("outcome") in word and not re.search(rf"(?<![\w\[]){re.escape(scope)}(?![\w\]])", stmt):
            err(f"{who}: the statement of {ref} does not range over {scope}")
        seen.add(x.get("outcome"))
    for o in v2.get("outcomes", []):
        if o.get("id") == "CONFLICT":
            if o.get("reachable") is not False:
                err("v02 outcome CONFLICT: it is excluded, so not reachable")
            if sorted(o.get("refs", [])) != sorted(f.get("no_conflict") for f in fams.values()):
                err("v02 outcome CONFLICT: the refs are not the no-conflict theorems of the families")
        elif o.get("reachable") is not True:
            err(f"v02 outcome {o.get('id')}: not marked reachable")
        refs(f"v02 outcome {o.get('id')}", o.get("refs", []), need=True)
    if not v2.get("outcome_note", "").strip() or "命题" not in v2.get("outcome_note", ""):
        err("v02: the outcomes are not said to be propositions")
    for x in v2.get("output_fields", []):
        among(f"v02 output {x.get('id')}", x.get("status"), v2.get("output_statuses", []), "output status")
    if any(x.get("status") != "IMPLEMENTED" for x in v2.get("output_fields", [])) and \
            v2.get("submission", {}).get("fields", {}).get("C8", {}).get("note") not in ("PARTIAL", "OPEN"):
        err("v02 submission C8: an output field is only described, C8 stays PARTIAL")
    PROPS = ["适用关系由声明事实计算", "事实满足声明的数学条件", "适用标签决定回答", "事实来源独立于预期答案", "适配程序不存在答案泄漏"]
    for f in fams.values():
        who = f"v02 {f.get('id')} independence"
        ind = f.get("independence", [])
        if [y.get("property") for y in ind] != PROPS:
            err(f"{who}: the properties are not {', '.join(PROPS)}")
        for y in ind:
            among(who, y.get("status"), ["PROVED", "HOLDS", "DOES_NOT_HOLD", "OPEN"], "property status")
            if y.get("status") != "OPEN" and not (y.get("ref") and is_theorem(y["ref"]) and y["ref"].startswith(f.get("module", "") + ".")):
                err(f"{who} {y.get('property')}: a settled property needs a theorem of {f.get('module')}")
        lab = next((y for y in ind if y.get("property") == PROPS[2]), {})
        if lab.get("status") == "HOLDS" and not f.get("independence_note", "").strip():
            err(f"{who}: the label decides the answer, the limit of the family is not stated")
        if any(y.get("status") == "OPEN" for y in ind) and \
                v2.get("submission", {}).get("fields", {}).get("C9", {}).get("note") != "OPEN":
            err("v02 submission C9: an independence property is OPEN, C9 stays OPEN")
    fx = [x.get("id") for x in v2.get("review_fixes", [])]
    if fx != [f"TDS-F{i}" for i in range(16, 22)]:
        err("v02: the review fixes are not TDS-F16 .. TDS-F21")
    for x in v2.get("review_fixes", []):
        refs(f"v02 {x.get('id')}", x.get("refs", []))
    for o in ["NOT_APPLICABLE", "NO_ANSWER", "ANSWER"]:
        if o not in seen:
            err(f"v02: no instance shows {o}")
    sub = v2.get("submission", {})
    if [k for k in sub.get("fields", {})] != [f"C{i}" for i in range(1, 11)]:
        err("v02 submission: the fields are not C1 .. C10")
    for k, f in sub.get("fields", {}).items():
        if not f.get("value", "").strip():
            err(f"v02 submission {k}: empty")
        if f.get("note") == "NOT_APPLICABLE" and k not in ("C1", "C3"):
            err(f"v02 submission {k}: only C1 and C3 may be NOT_APPLICABLE")
    if list(sub.get("system", {})) != ["semantics", "target_relation", "consistency"]:
        err("v02 submission: the system field is not semantics, target_relation, consistency (TI-01)")
    for k, e in sub.get("system", {}).items():
        among(f"v02 submission system {k}", e.get("status"), ["PROVED", "PARTIAL", "OPEN"], "system status")
        if not e.get("text", "").strip():
            err(f"v02 submission system {k}: empty")
    if sorted(sub.get("complexity", {})) != sorted(["描述", "观察", "组合", "域识别", "判定", "证明"]):
        err("v02 submission: the complexity is not the six dimensions")
    if sorted(sub.get("independence", {})) != sorted(["定义", "参数", "研究域", "机制事实", "评价数据"]):
        err("v02 submission: the independence is not the five kinds")
    for k, e in sub.get("independence", {}).items():
        among(f"v02 submission {k}", e.get("status"), ["PROVED", "CONDITIONAL", "REFUTED", "OPEN", "NOT_APPLICABLE"], "independence status")
        if not e.get("basis", "").strip():
            err(f"v02 submission {k}: no basis")
    if sub.get("status") != "DRAFT":
        err("v02 submission: only a DRAFT before the pre-review")
    gaps1 = {g.get("id"): g.get("status") for g in v1.get("admission_gaps", {}).get("items", [])}
    for g in v2.get("gap_changes", []):
        if gaps1.get(g.get("id")) != g.get("before"):
            err(f"v02 gap {g.get('id')}: before is not the v0.1 status {gaps1.get(g.get('id'))}")
        among(f"v02 gap {g.get('id')}", g.get("after"), v1.get("admission_gaps", {}).get("statuses", []), "gap status")
    if [q.get("id") for q in v2.get("core_questions", [])] != ["TD-Q1", "TD-Q2", "TD-Q3"] or \
            not all(q.get("answer", "").strip() for q in v2.get("core_questions", [])):
        err("v02: the core questions are not TD-Q1 .. TD-Q3, each answered")
    dec = v2.get("decision", {})
    among("v02 decision", dec.get("pre_review"), ["READY", "NOT_READY"], "pre-review decision")
    if dec.get("pre_review") == "READY" and any(f.get("note") == "OPEN" for f in sub.get("fields", {}).values()):
        err("v02 decision: READY with OPEN fields")
    for a in v2.get("adoptions", []):
        among(f"v02 {a.get('id')}", a.get("status"), ["PENDING_MERGE", "ADOPTED"], "adoption status")
        if a.get("refs"):
            err(f"v02 {a.get('id')}: an adoption brings no new proof")
    for i in TASKS4 + list(fams) + [x.get("id") for x in rv.get("items", [])] + [t.get("id") for t in v2.get("traces", [])] + \
             [a.get("id") for a in v2.get("assumptions", [])] + [x.get("id") for x in v2.get("instances", [])] + \
             [a.get("id") for a in v2.get("adoptions", [])] + ["TD-Q1", "TD-Q2", "TD-Q3"] + oc + fx:
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report4):
            err(f"{REPORT4}: does not name {i}")

    # TD-Σ v0.3
    v3 = reg.get("v03", {})
    OUTV = "theories/TSOut.v"
    TASKS5 = [f"TDS{i}" for i in range(51, 61)]
    if [t.get("id") for t in v3.get("tasks", [])] != TASKS5:
        err("v03: the tasks are not TDS51 .. TDS60")
    for t in v3.get("tasks", []):
        if t.get("status") != "DONE":
            err(f"v03: {t.get('id')} is not DONE")
        refs(f"v03 {t.get('id')}", t.get("refs", []), need=True)

    def ctors(name):
        m = re.search(rf"\bInductive {name}\s*:=(.*?)\.\s", read(OUTV), re.S)
        return [re.match(r"\s*(\w+)", p)[1] for p in m[1].split("|") if p.strip()] if m else []

    rec = v3.get("record", {})
    refs("v03 record", [rec.get("function"), rec.get("correct"), rec.get("converse"), rec.get("no_conflict"), rec.get("said")], need=True)
    for k in ["correct", "converse", "no_conflict", "said"]:
        if not is_theorem(rec.get(k, "")):
            err(f"v03 record {k}: {rec.get(k)} is not a theorem")
    if [b.get("id") for b in rec.get("bases", [])] != ctors("basis"):
        err("v03 record: the bases are not the constructors of TSOut.Out.basis")
    for b in rec.get("bases", []):
        if not is_theorem(b.get("ref", "")):
            err(f"v03 basis {b.get('id')}: {b.get('ref')} is not a theorem")
    if [x.get("id") for x in rec.get("reasons", [])] != ctors("reason"):
        err("v03 record: the reasons are not the constructors of TSOut.Out.reason")
    if [x.get("id") for x in rec.get("verdicts", [])] != ctors("verdict"):
        err("v03 record: the verdicts are not the constructors of TSOut.Out.verdict")
    if [x.get("outcome") for x in rec.get("verdicts", [])] != [o.get("id") for o in v2.get("outcomes", [])]:
        err("v03 record: the verdicts are not the outcomes of v0.2, in order")
    out_fields = re.search(r"Record out := Out \{(.*?)\}", read(OUTV), re.S)
    if not out_fields or [f.get("id") for f in rec.get("fields", [])] != re.findall(r"(\w+)\s*:", out_fields[1]):
        err("v03 record: the fields are not those of TSOut.Out.out")
    ens = {e.get("id"): e for e in v3.get("entries", [])}
    if sorted(e.get("kind") for e in ens.values()) != ["EXEC", "SYS"]:
        err("v03: the entries are not one EXEC and one SYS entry")
    for e in ens.values():
        refs(f"v03 {e.get('id')}", [e.get("ref")] + e.get("isolation", []) + ([e["refuses"]] if e.get("refuses") else []), need=True)
        for r in e.get("isolation", []):
            if not is_theorem(r):
                err(f"v03 {e.get('id')}: {r} is not a theorem")
        if e.get("kind") == "EXEC" and not e.get("refuses"):
            err(f"v03 {e.get('id')}: the execution entry names the theorem by which it refuses illegal input")

    # TDS54: recompute each instance
    jd = read("theories/JDDomain.v")
    tw = re.search(r"Definition two : list \(nat \* nat\) := \[(.*?)\]\.", jd)
    two = [list(map(int, p)) for p in re.findall(r"\((\d+), (\d+)\)", tw[1])] if tw else []

    def jdex(name):
        m = re.search(rf"Definition {re.escape(name)} : exec := Ex two \[(.*?)\]\.", jd)
        return (two, [list(map(int, p)) for p in re.findall(r"\((\d+), (\d+), (\d+)\)", m[1])]) if m else None

    def legal(w, r):
        p = 0
        for a, b in w:
            if a != p or not a < b:
                return False
            p = b
        p = 0
        for s, m, c in r:
            if s != p or not s < m or not m <= c:
                return False
            p = c
        end = w[-1][1] if w else 0
        return all(c <= end for _, _, c in r)

    def qcross(w, r):
        return any(not any(a == s and m <= b for a, b in w) for s, m, _ in r)

    def qend(w, r):
        return any(a == s and m != b for s, m, _ in r for a, b in w)

    def combine(apps, vals):
        if not apps:
            return "V_NOT_APPLICABLE"
        t, f = True in vals, False in vals
        return "V_CONFLICT" if t and f else f"V_ANSWER {'true' if t else 'false'}" if t or f else "V_NO_ANSWER"

    def rocq_entry(e):
        if e.get("said") is not None:
            st = f"(Said {str(e['said']).lower()} {e.get('basis')})"
        else:
            rs = e.get("reason", "")
            st = f"(Unsaid ({rs}))" if " " in rs else f"(Unsaid {rs})"
        return f"En {e.get('who')} {str(e.get('applies')).lower()} {st}"

    def rv(s):
        return f"({s})" if " " in s else s

    seen3 = set()
    for x in v3.get("instances", []):
        who = f"v03 {x.get('id')}"
        ref = x.get("ref", "")
        if not ref.startswith("TSOut.Out.") or not is_theorem(ref):
            err(f"{who}: {ref} is not a theorem of TSOut.Out")
            continue
        stmt = re.sub(r"\s+", " ", proof_text(OUTV, ref.rsplit(".", 1)[1]).split("Proof.", 1)[0])
        among(who, x.get("entry") or None, list(ens) + [None], "entry")
        inp = x.get("input")
        # TDS-F26: kind, input, entry and the function the theorem calls
        among(who, x.get("kind"), ["CONCRETE", "PARAMETRIC"], "instance kind")
        if x.get("kind") == "CONCRETE" and not (inp and "wr" in inp and "rd" in inp):
            err(f"{who}: a concrete instance gives its input")
        if x.get("kind") == "PARAMETRIC" and inp:
            err(f"{who}: a parametric instance has no fixed input")
        calls = {"ENTRY-EXEC": "explain_exec", "ENTRY-SYS": "explain_sys"}
        f_called = calls.get(x.get("entry") or "", "explain")
        if not re.search(rf"\b{f_called}\b", stmt) or any(re.search(rf"\b{g}\b", stmt) for g in calls.values() if g != f_called):
            err(f"{who}: the statement of {ref} does not go through {f_called}, the function of entry {x.get('entry') or 'none'}")
        if x.get("entry") == "ENTRY-EXEC" and x.get("kind") != "CONCRETE":
            err(f"{who}: the execution entry takes a concrete input")
        if x.get("refused") and (x.get("entries") or any(x.get(k) for k in ["v_exec", "v_sys", "v_all"])):
            err(f"{who}: a refused input has no record")
        if inp:
            w, r = inp.get("wr", []), inp.get("rd", [])
            if inp.get("rocq"):
                if jdex(inp["rocq"].split(".")[-1]) != (w, r):
                    err(f"{who}: the input is not {inp['rocq']} of theories/JDDomain.v")
                if inp["rocq"] not in stmt:
                    err(f"{who}: the statement of {ref} is not about {inp['rocq']}")
            if x.get("refused"):
                if legal(w, r):
                    err(f"{who}: the input is legal, it is not refused")
                if "= None" not in stmt:
                    err(f"{who}: the statement of {ref} does not refuse the input")
                continue
            if not legal(w, r):
                err(f"{who}: the input is not a legal execution of D1")
            target = qcross(w, r) if x.get("asked") == "CQC" else qend(w, r)
            want = f"V_ANSWER {'true' if target else 'false'}"
            if x.get("v_all") != want:
                err(f"{who}: v_all is {x.get('v_all')}, the target recomputed on the input gives {want}")
            marks = [[s, m] for s, m, _ in r]
            aligned = all(mk in w for mk in marks)
            exp = {"E_T1": (True, target, "B_T1_EXACT", None),
                   "E_TDB": (True, False, "B_TDB_ALIGNED", None) if aligned else (True, None, None, "R_SILENT"),
                   "E_SD": (True, None, None, "R_PROPOSITIONAL" if x.get("asked") == "CQC" else "R_OUTSIDE"),
                   "E_TDA": (False, None, None, "R_NO_FACT F_SYS")}
            for e in x.get("entries", []):
                if (e.get("applies"), e.get("said"), e.get("basis"), e.get("reason")) != exp.get(e.get("who")):
                    err(f"{who}: the entry of {e.get('who')} is not the one recomputed on the input")
        es = x.get("entries", [])
        if [e.get("who") for e in es] != ["E_T1", "E_TDB", "E_SD", "E_TDA"]:
            err(f"{who}: the entries are not those of E_T1, E_TDB, E_SD, E_TDA")
        for e in es:
            if (e.get("said") is None) == (e.get("reason") is None):
                err(f"{who}: the entry of {e.get('who')} says something or gives a reason, not both")
            if not e.get("applies") and not (e.get("reason") or "").startswith("R_NO_FACT"):
                err(f"{who}: {e.get('who')} does not apply, so its reason is a missing fact")
            if rocq_entry(e) not in stmt:
                err(f"{who}: the statement of {ref} does not have {rocq_entry(e)}")
        ex_ = [e for e in es if e.get("who") != "E_TDA"]
        sy_ = [e for e in es if e.get("who") == "E_TDA"]
        for k, part in [("v_exec", ex_), ("v_sys", sy_), ("v_all", es)]:
            if x.get(k) != combine(any(e.get("applies") for e in part), [e["said"] for e in part if e.get("said") is not None]):
                err(f"{who}: {k} is not the verdict of its entries")
        if x.get("v_all") == "V_CONFLICT":
            err(f"{who}: a conflict is unreachable")
        if " ".join(rv(x.get(k, "")) for k in ["v_exec", "v_sys", "v_all"]) not in stmt:
            err(f"{who}: the statement of {ref} does not end with the three verdicts")
        seen3.add(x.get("v_all"))
    for vv in ["V_NOT_APPLICABLE", "V_NO_ANSWER", "V_ANSWER true", "V_ANSWER false"]:
        if vv not in seen3:
            err(f"v03: no instance shows {vv}")
    if not any(x.get("refused") for x in v3.get("instances", [])):
        err("v03: no instance shows a refused input")

    # TDS55: C6
    gr = {g.get("id"): g for g in v3.get("grades", [])}
    facts2 = {f.get("id"): fam.get("id") for fam in v2.get("families", []) for f in fam.get("facts", [])}
    for f in v3.get("facts", []):
        who = f"v03 {f.get('id')}"
        if facts2.get(f.get("fact")) != f.get("family"):
            err(f"{who}: {f.get('fact')} is not a fact of {f.get('family')}")
        among(who, f.get("grade"), list(gr) + ["OPEN"], "evidence grade")
        among(who, f.get("direction"), v3.get("directions", []), "direction")
        for k in ["source", "version", "used_for"]:
            if not f.get(k, "").strip():
                err(f"{who}: {k} is missing")
        g = gr.get(f.get("grade"), {})
        ok = g.get({"EXACT": "exact", "UPPER": "upper", "LOWER": "lower"}.get(f.get("direction"), ""), "NO")
        among(who, f.get("conclusion"), ["UNCONDITIONAL", "CONDITIONAL"], "conclusion")
        if f.get("conclusion") == "UNCONDITIONAL" and ok != "YES":
            err(f"{who}: {f.get('grade')} does not support {f.get('direction')}, the conclusion is conditional")
    if sorted({f.get("fact") for f in v3.get("facts", [])}) != sorted(facts2):
        err("v03: the C6 register does not cover every fact of v0.2")

    # TDS56: C9
    KINDS9 = ["定义", "参数", "研究域", "机制事实", "评价数据"]
    if [x.get("kind") for x in v3.get("independence", [])] != KINDS9:
        err(f"v03: the independence audit is not {', '.join(KINDS9)}")
    for x in v3.get("independence", []):
        if sorted(x.get("families", {})) != sorted(fams):
            err(f"v03 independence {x.get('kind')}: not one row per family")
        for fid, e in x.get("families", {}).items():
            among(f"v03 independence {x.get('kind')} {fid}", e.get("status"), v3.get("independence_statuses", []), "independence status")
            if not e.get("basis", "").strip():
                err(f"v03 independence {x.get('kind')} {fid}: no basis")
    # TDS-F24: a label that decides the answer does not by itself refute independence
    ASPECTS = ["label_decides", "implementation_model", "same_source", "circular", "prior_contact"]
    for x in v3.get("independence", []):
        e = x.get("families", {}).get("EF-PAIR", {})
        if sorted(e.get("aspects", {})) != sorted(ASPECTS):
            err(f"v03 independence {x.get('kind')} EF-PAIR: the aspects are not {', '.join(ASPECTS)}")
        if e.get("status") == "REFUTED" and re.search(r"标签决定回答|label", e.get("basis", "")) and \
                not re.search(r"不是否定的理由|不推出", e.get("basis", "")):
            err(f"v03 independence {x.get('kind')} EF-PAIR: a label that decides the answer is not a reason to refute independence")
        if e.get("status") == "REFUTED" and "同源" in e.get("basis", "") and not e.get("aspects", {}).get("circular", "").strip("—"):
            err(f"v03 independence {x.get('kind')} EF-PAIR: same source and circularity are kept apart")
    d1def = next((x["families"].get("EF-D1", {}) for x in v3.get("independence", []) if x.get("kind") == "定义"), {})
    if d1def.get("status") in ("PROVED", "CONDITIONAL"):
        for path, name in [(OUTV, "step"), (EVALV, "t1_judge"), (EVALV, "alignedb"), ("theories/JCLocal.v", "t1_cross"), ("theories/JCLocal.v", "t1_end")]:
            m = re.search(rf"\bDefinition {name}\b(.*?)\.\s*$", read(path), re.S | re.M)
            if not m:
                err(f"v03 independence 定义: no definition {name} in {path}")
            elif re.search(r"\b(QCross|QEnd|qcrossb|qendb|truth|decide)\b", m[1]):
                err(f"v03 independence 定义 EF-D1: the definition {name} mentions a target")
    for p in [OUTV, EVALV, CAND]:
        for m in sorted(set(CASE.findall(read(p)))):
            err(f"{p}: names the case {m}")

    # TDS57
    as2 = {a.get("id"): a for a in v2.get("assumptions", [])}
    for x in v3.get("assumption_review", []):
        who = f"v03 {x.get('id')}"
        a = as2.get(x.get("assumption"))
        if a is None:
            err(f"{who}: {x.get('assumption')} is not an assumption of v0.2")
            continue
        if x.get("before") != a.get("status"):
            err(f"{who}: before is not the v0.2 status {a.get('status')}")
        among(who, x.get("after"), v2.get("assumption_statuses", []), "assumption status")
        refs(who, [x.get("material", "").split(" ")[0]], need=True)
        if "若" not in x.get("conditional", ""):
            err(f"{who}: only a conditional conclusion")
    if sorted(x.get("assumption") for x in v3.get("assumption_review", [])) != sorted(as2):
        err("v03: the review does not cover every assumption of v0.2")

    # TDS58
    ivs = {s.get("id"): s for s in v3.get("iv_sources", [])}
    for s in ivs.values():
        if s.get("merged"):
            refs(f"v03 {s.get('id')}", s.get("refs", []), need=True)
        elif not re.search(r"@[0-9a-f]{7,}", s.get("version", "")):
            err(f"v03 {s.get('id')}: unmerged material is cited with its branch and commit")
    for m in v3.get("missing", []):
        who = f"v03 {m.get('id')}"
        among(who, m.get("iv", "").split("、"), list(ivs), "IV source")
        among(who, m.get("status"), ["MISSING", "NO_SOURCE", "PROVED"], "correspondence status")
        if m.get("status") == "PROVED":
            err(f"{who}: no correspondence is proved in this round")
        if not m.get("gap", "").strip():
            err(f"{who}: the gap is not stated")

    # TDS59: C7, recomputed
    def cnt(path, kinds):
        return len(re.findall(rf"^\s*(?:{kinds})\s+\w", read(path), re.M))
    cb = re.search(r"Definition combine\b(.*?)\.\s*$", read(OUTV), re.S | re.M)
    cb = cb[1] if cb else ""
    meas = {"描述": cnt(CAND, "Definition|Fixpoint|Inductive|Record"),
            "组合": len(re.findall(r"\|[^|=]*=>", cb)) + len(re.findall(r"\bif\b", cb)),
            "证明": cnt(EVALV, "Theorem|Lemma|Corollary") + cnt(OUTV, "Theorem|Lemma|Corollary")}
    cx = v3.get("complexity", [])
    if [x.get("dim") for x in cx] != ["描述", "观察", "组合", "域识别", "判定", "证明"]:
        err("v03: the complexity is not the six dimensions")
    for x in cx:
        among(f"v03 complexity {x.get('dim')}", x.get("status"), ["MEASURED", "PARTIAL", "OPEN", "NOT_APPLICABLE"], "complexity status")
        if x.get("dim") in meas and x.get("value") != meas[x["dim"]]:
            err(f"v03 complexity {x.get('dim')}: {x.get('value')} is not the recomputed {meas[x['dim']]}")
    sub3 = v3.get("submission", {})
    if list(sub3.get("system", {})) != ["semantics", "target_relation", "consistency"]:
        err("v03 submission: the system field is not semantics, target_relation, consistency (TI-01)")
    for k, e in sub3.get("system", {}).items():
        among(f"v03 submission system {k}", e.get("status"), ["PROVED", "PARTIAL", "OPEN", "NOT_APPLICABLE"], "system status")
        if e.get("status") == "PROVED" and not (e.get("refs") and all(is_theorem(r) or known(r) for r in e["refs"])):
            err(f"v03 submission system {k}: PROVED needs its theorems")
        refs(f"v03 submission system {k}", e.get("refs", []))
    if [k for k in sub3.get("fields", {})] != [f"C{i}" for i in range(1, 11)]:
        err("v03 submission: the fields are not C1 .. C10")
    if sub3.get("status") != "DRAFT":
        err("v03 submission: only a DRAFT")
    if [x.get("jdc") for x in v3.get("outputs", [])] != ["判断", "用到的事实及其证据等级", "适用域", "与独立结论比对的项目", "解释的证据类别"]:
        err("v03: the outputs are not the five of jdc-contract/1.2 section 4")
    for x in v3.get("outputs", []):
        among(f"v03 output {x.get('jdc')}", x.get("status"), ["IMPLEMENTED", "PARTIAL", "DESCRIBED"], "output status")
        if x.get("status") != "DESCRIBED":
            refs(f"v03 output {x.get('jdc')}", [x.get("ref")] if x.get("ref") else [], need=True)
    if any(x.get("status") != "IMPLEMENTED" for x in v3.get("outputs", [])) and sub3.get("fields", {}).get("C8", {}).get("note") == "READY":
        err("v03 submission C8: an output is not implemented")

    # TDS60
    rd3 = v3.get("readiness", [])
    if [r.get("task") for r in rd3] != ["ET-VERDICT", "ET-EXPLAIN"]:
        err("v03: readiness is not judged for ET-VERDICT and ET-EXPLAIN separately")
    for r in rd3:
        among(f"v03 readiness {r.get('task')}", r.get("status"), ["READY", "NOT_READY"], "readiness")
        if r.get("status") == "NOT_READY" and not r.get("blockers"):
            err(f"v03 readiness {r.get('task')}: NOT_READY names its blockers")
    dec3 = v3.get("decision", {})
    if dec3.get("pre_review") != "NOT_READY":
        err("v03 decision: this round does not enter the formal pre-review")
    if [q.get("id") for q in v3.get("core_questions", [])] != ["TD-Q1", "TD-Q2", "TD-Q3"] or \
            not all(q.get("answer", "").strip() for q in v3.get("core_questions", [])):
        err("v03: the core questions are not TD-Q1 .. TD-Q3, each answered")

    # LE-27: reuse of the LR model witnesses
    rr2 = {x.get("id"): x for x in v2.get("rereview", {}).get("items", [])}
    infam2 = {m.get("id"): m.get("family") for m in v2.get("members", [])}
    for x in v3.get("reevaluation", []):
        who = f"v03 re-evaluation {x.get('id')}"
        old = rr2.get(x.get("id"))
        if old is None or x.get("before") != old.get("after"):
            err(f"{who}: before is not the v0.2 result")
        among(who, x.get("after"), v2.get("rereview", {}).get("kinds", []), "re-review kind")
        mem3 = MEM.get(x.get("member"), {})
        if x.get("safe") not in {e.get("ref") for e in mem3.get("embedded", [])}:
            err(f"{who}: {x.get('safe')} is not a theorem of {x.get('member')}")
        for k in ["refuted", "pair"]:
            if not is_theorem(x.get(k, "")):
                err(f"{who}: {x.get(k)} is not a theorem")
        if x.get("pair") and x.get("refuted"):
            body = proof_text(f"theories/{x['pair'].split('.')[0]}.v", x["pair"].split(".")[-1])
            if x["safe"].split(".")[-1] not in body or x["refuted"].split(".")[-1] not in body:
                err(f"{who}: {x['pair']} does not join {x['safe']} and {x['refuted']}")
            if f"TSCand.{x.get('member')}" not in body:
                err(f"{who}: {x['pair']} is not about the member {x.get('member')}")
        refs(who, [x.get("source")] if x.get("source") else [], need=True)
        if x.get("after") == "MODEL_EXPLANATION" and not x.get("boundary", "").strip():
            err(f"{who}: a model explanation states its boundary")
        if x.get("interface") == "NONE" and infam2.get(x.get("member")):
            err(f"{who}: {x.get('member')} is in {infam2[x['member']]}, it has an interface")
    for a in v3.get("adoptions", []):
        among(f"v03 {a.get('id')}", a.get("status"), ["ADOPTED", "ADOPTED_REVISED", "PARTIAL", "PENDING_MERGE"], "adoption status")
    for i in TASKS5 + list(ens) + [x.get("id") for x in v3.get("instances", [])] + [f.get("id") for f in v3.get("facts", [])] + \
             [x.get("id") for x in v3.get("assumption_review", [])] + list(ivs) + [m.get("id") for m in v3.get("missing", [])] + \
             [a.get("id") for a in v3.get("adoptions", [])] + [x.get("id") for x in v3.get("reevaluation", [])] + ["ET-VERDICT", "ET-EXPLAIN"]:
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report5):
            err(f"{REPORT5}: does not name {i}")

    # TD-Σ v0.4
    v4 = reg.get("v04", {})
    IVV = "theories/TSIV.v"
    TASKS6 = [f"TDS{i}" for i in range(61, 71)]
    if [t.get("id") for t in v4.get("tasks", [])] != TASKS6:
        err("v04: the tasks are not TDS61 .. TDS70")
    for t in v4.get("tasks", []):
        if t.get("status") != "DONE":
            err(f"v04: {t.get('id')} is not DONE")
        refs(f"v04 {t.get('id')}", t.get("refs", []), need=True)

    IVB = "implementations/interfaces/IVBoth.v"
    ivb = open(IVBOTH).read() if IVBOTH else read(IVB) if os.path.isfile(os.path.join(REPO, IVB)) else None

    def ivref(who, r):
        """IVBoth.name: checked in the file when it is present, else the snapshot names its commit."""
        if ivb is not None:
            if not re.search(rf"\b(?:Theorem|Lemma|Definition)\s+{re.escape(r.split('.', 1)[1])}\b", ivb):
                err(f"{who}: {r} is not in {IVB}")
        elif not re.search(r"@[0-9a-f]{7,}", v4.get("iv_snapshot", {}).get("version", "")):
            err(f"{who}: {r} is cited from unmerged material without its commit")

    def anyref(who, rs, need=False):
        own = [r for r in rs if not r.startswith("IVBoth.")]
        refs(who, own, need=need and not rs)
        for r in rs:
            if r.startswith("IVBoth."):
                ivref(who, r)

    # TDS61: the record format and the sample records
    fm = v4.get("record_format", {})
    if fm.get("keys") != ["wr", "rd"] or [f.get("key") for f in fm.get("fields", [])] != ["wr", "rd"]:
        err("v04 record format: the keys are not wr, rd")
    refs("v04 record format", [fm.get("refuses")] if fm.get("refuses") else [], need=True)
    recs = {}
    try:
        sample = json.loads(read(fm.get("file", "")))
    except (OSError, ValueError):
        sample = {}
        err(f"v04 record format: {fm.get('file')} is not a JSON file")
    if sample.get("format") != fm.get("id"):
        err("v04 records: the format is not the registered one")
    for x in sample.get("records", []):
        who = f"v04 record {x.get('id')}"
        if sorted(k for k in x if k != "id") != ["rd", "wr"]:
            err(f"{who}: a record has only wr and rd")
        if not isinstance(x.get("wr"), list) or not isinstance(x.get("rd"), list) or \
                not all(isinstance(p, list) and len(p) == 2 and all(map(isnat, p)) for p in x["wr"]) or \
                not all(isinstance(p, list) and len(p) == 3 and all(map(isnat, p)) for p in x["rd"]):
            err(f"{who}: wr is a list of pairs and rd of triples of numbers")
            continue
        recs[x.get("id")] = (x["wr"], x["rd"])
    for m in sorted(set(CASE.findall(json.dumps(sample, ensure_ascii=False)))):
        err(f"{fm.get('file')}: names the case {m}")
    for x in v4.get("record_outputs", []):
        who = f"v04 output {x.get('record')} {x.get('asked')}"
        if x.get("record") not in recs:
            err(f"{who}: no such record")
            continue
        if not is_theorem(x.get("ref", "")):
            err(f"{who}: {x.get('ref')} is not a theorem")
            continue
        if x.get("asked") not in ("CQC", "CQE"):
            err(f"{who}: the question is CQC or CQE")
            continue
        w, r = recs[x["record"]]
        stmt = re.sub(r"\s+", " ", proof_text(f"theories/{x['ref'].split('.')[0]}.v", x["ref"].rsplit(".", 1)[1]).split("Proof.", 1)[0])
        lit = "JDDomain.Ex [" + "; ".join(f"({a}, {b})" for a, b in w) + "] [" + "; ".join(f"({s}, {m}, {c})" for s, m, c in r) + "]"
        if lit not in stmt and not (x["ref"].startswith("TSOut.") and any(
                n in stmt and jdex(n) == (w, r) for n in ["skip2", "close4", "agree", "split4"])):
            err(f"{who}: the statement of {x['ref']} is not about this record")
        if not legal(w, r):
            if x.get("v_all") != "REFUSED":
                err(f"{who}: the record is not legal, it is refused")
            continue
        t = qcross(w, r) if x.get("asked") == "CQC" else qend(w, r)
        if x.get("v_all") != f"V_ANSWER {'true' if t else 'false'}":
            err(f"{who}: {x.get('v_all')} is not what the target gives on the record")

    # TDS62: the closure of the execution path, recomputed
    cl = v4.get("closure", {})
    ctext = {}

    def ctxt(m):
        if m not in ctext:
            p = f"theories/{m}.v"
            ctext[m] = without_comments(read(p)) if os.path.isfile(os.path.join(REPO, p)) else None
        return ctext[m]

    def cimports(m):
        return list(imports_of(ctxt(m) or ""))

    def cbody(m, n):
        t = ctxt(m)
        return None if t is None else body_of(t, n)

    seenc, todo = set(), [tuple(r.split(".")[0::len(r.split(".")) - 1]) for r in cl.get("roots", [])]
    while todo:
        m, n = todo.pop()
        if (m, n) in seenc:
            continue
        b = cbody(m, n)
        if b is None:
            continue
        seenc.add((m, n))
        for M, _, x, y in re.findall(r"\b([A-Z]\w*)\.(?:([A-Z]\w*)\.)?([A-Za-z_][\w']*)|\b([A-Za-z_][\w']*)\b", b):
            if M and ctxt(M) is not None:
                todo.append((M, x))
                continue
            nm = x if M else y
            for cm in [m] + cimports(m):
                if cbody(cm, nm) is not None:
                    todo.append((cm, nm))
                    break
    if not seenc:
        err("v04 closure: the roots are not definitions")
    for f in cl.get("forbidden", []):
        if tuple(f.split(".")) in seenc:
            err(f"v04 closure: the execution path reaches {f}")
    for m, n in seenc:
        if CASE.search(cbody(m, n) or ""):
            err(f"v04 closure: {m}.{n} names a case")
    if cl.get("status") == "PROVED":
        err("v04 closure: a textual closure is at most CONDITIONAL")

    # TDS63
    pk = v4.get("package", {})
    if pk.get("task") != "ET-VERDICT" or pk.get("status") not in ("PREPARED", "DRAFT"):
        err("v04 package: an ET-VERDICT package, prepared, not submitted by TD")
    for x in pk.get("items", []):
        refs(f"v04 package {x.get('item')}", x.get("refs", []), need=True)
    if not pk.get("limits"):
        err("v04 package: the limits are missing")

    # TDS64, TDS65
    infam2 = {m.get("id"): m.get("family") for m in v2.get("members", [])}
    me_cls = sorted(x.get("cls") for x in v4.get("model_explanations", []))
    want_me = sorted([x.get("id") for x in v3.get("reevaluation", []) if x.get("after") == "MODEL_EXPLANATION"] +
                     [x.get("id") for x in v2.get("rereview", {}).get("items", []) if x.get("after") == "MODEL_EXPLANATION"])
    if me_cls != want_me:
        err(f"v04: the model explanations are not {want_me}")
    for x in v4.get("model_explanations", []):
        who = f"v04 model explanation {x.get('cls')}"
        if x.get("family") != infam2.get(x.get("member")):
            err(f"{who}: {x.get('member')} is in {infam2.get(x.get('member'))}")
        among(who, x.get("interface"), ["COMPUTED", "PROPOSITIONAL", "NONE"], "interface")
        if (x.get("interface") == "NONE") != (x.get("family") is None):
            err(f"{who}: a member has an interface exactly when it is in a family")
        if x.get("interface") == "COMPUTED" and x.get("family") != "EF-D1":
            err(f"{who}: only EF-D1 has a computed record")
        if not is_theorem(x.get("native", "")):
            err(f"{who}: {x.get('native')} is not a theorem")
        if x.get("output"):
            refs(who, [x["output"]], need=True)
    for x in v4.get("expressibility", []):
        who = f"v04 {x.get('id')}"
        among(who, x.get("status"), ["EXPRESSED", "NOT_EXPRESSIBLE", "MODULE_ONLY"], "expressibility")
        refs(who, [x.get("ref")], need=True)
        if (x.get("status") == "EXPRESSED") != bool(x.get("via")):
            err(f"{who}: an expressed conclusion names the output it goes through, and only then")

    # TDS66
    sn = v4.get("iv_snapshot", {})
    norm = lambda t: re.sub(r"\s+", " ", t or "").strip()
    for k in ["Leaves", "Settled"]:
        m = re.search(rf"^Definition {k}\b.*?\.\s*$", read(IVV), re.M | re.S)
        if not m or norm(m[0]) != norm(sn.get(k)):
            err(f"v04 iv snapshot: TSIV.{k} is not the text of {IVB}")
        if ivb is not None:
            m2 = re.search(rf"^Definition {k}\b.*?\.\s*$", ivb, re.M | re.S)
            if not m2 or norm(m2[0]) != norm(sn.get(k)):
                err(f"v04 iv snapshot: {k} is not the text of {IVB}")
    if not re.search(r"@[0-9a-f]{7,}", sn.get("version", "")):
        err("v04 iv snapshot: the version names a branch and commit")
    if not re.fullmatch(r"[0-9a-f]{40}", sn.get("sha", "")) or not sn["sha"].startswith(sn.get("version", "@").rsplit("@", 1)[-1]):
        err("v04 iv snapshot: the full hash of the version is missing")
    if sn.get("sha", "x") not in sn.get("verify", "") or "--ivboth" not in sn.get("verify", ""):
        err("v04 iv snapshot: how to verify the snapshot against the file is not stated")
    mids = [m.get("id") for m in v4.get("missing_iv", [])]
    for x in v4.get("iv_correspondence", []):
        who = f"v04 {x.get('id')}"
        anyref(who, x.get("iv", []) + x.get("td", []), need=True)
        among(who, x.get("status"), ["PROVED", "CONDITIONAL", "OPEN"], "correspondence status")
        for r in x.get("td", []):
            if not (r.startswith("TSIV.") and is_theorem(r)):
                err(f"{who}: {r} is not a theorem of TSIV")
        if x.get("status") != "PROVED" and not x.get("conditions"):
            err(f"{who}: a conditional correspondence states its conditions")
        for m in re.findall(r"\bMI-\d+", " ".join(x.get("conditions", []))):
            among(who, m, mids, "missing IV theorem")
        if "reads_unique" in " ".join(x.get("td", [])) and not any("settled" in r.lower() for r in x.get("iv", [])):
            err(f"{who}: uniqueness needs Settled from IV")
        if "reads_bytes" in " ".join(x.get("td", [])) and not any("leaves" in r.lower() for r in x.get("iv", [])):
            err(f"{who}: the octets need Leaves from IV")
        lv = x.get("levels", {})
        if sorted(lv) != ["bridge", "definitions", "instantiation"]:
            err(f"{who}: the levels are bridge, definitions and instantiation")
        elif not lv["instantiation"].startswith("OPEN") and not re.search(r"Require[^.]*\bIVBoth\b", read(IVV)):
            err(f"{who}: the instantiation is not mechanized here")
        elif lv["instantiation"].startswith("OPEN") and x.get("status") == "PROVED":
            err(f"{who}: an open instantiation is not a proved correspondence")
    for x in v4.get("scope", []):
        who = f"v04 {x.get('id')}"
        among(who, x.get("status"), ["PROVED", "NOT_ESTABLISHED"], "scope status")
        if x.get("status") == "PROVED" and not is_theorem(x.get("ref", "")):
            err(f"{who}: {x.get('ref')} is not a theorem")
        if x.get("status") != "PROVED" and x.get("ref"):
            err(f"{who}: what is not established cites no theorem")
    if not any(x.get("ref") == "TSIV.reads_scope" for x in v4.get("scope", [])):
        err("v04 scope: the domain of Reads is not stated")
    ei = v4.get("evaluator_input", {})
    if [(m.get("v"), m.get("answer")) for m in ei.get("mapping", [])] != [
            ("V_ANSWER true", "UNSAFE"), ("V_ANSWER false", "SAFE"), ("V_NO_ANSWER", "UNKNOWN"), ("V_NOT_APPLICABLE", "UNKNOWN"), ("REFUSED", "UNKNOWN")]:
        err("v04 evaluator input: the mapping of verdicts to answers is not the registered one")
    if not is_theorem(ei.get("ref", "")):
        err("v04 evaluator input: the ref is not a theorem")
    for k in ["verdict", "independence"]:
        for r in re.findall(r"TSET\.\w+", ei.get(k, "")) or [None]:
            if not r or not is_theorem(r):
                err(f"v04 evaluator input: {k} cites no theorem of TSET")
    if not os.path.isfile(os.path.join(REPO, "scripts/td-sigma-verdict.py")):
        err("v04 evaluator input: scripts/td-sigma-verdict.py is missing")
    if not v4.get("example", {}).get("grade"):
        err("v04 example: the grade of the example is missing")
    for m in v4.get("missing_iv", []):
        for k in ["theorem", "impl", "needed_by", "known", "decision"]:
            if not m.get(k, "").strip():
                err(f"v04 {m.get('id')}: {k} is missing")

    # TDS67, TDS68
    for f in v4.get("component_facts", []):
        who = f"v04 {f.get('id')}"
        among(who, f.get("grade"), [g.get("id") for g in v3.get("grades", [])], "evidence grade")
        for k in ["source", "scope", "grade_condition", "direction"]:
            if not f.get(k, "").strip():
                err(f"{who}: {k} is missing")
        if not f.get("premises"):
            err(f"{who}: the premises are missing")
    for a in v4.get("assumptions", []):
        who = f"v04 {a.get('id')}"
        among(who, a.get("status"), v4.get("assumption_statuses", []), "assumption status")
        if not a.get("basis", "").strip():
            err(f"{who}: no basis")
        if a.get("status") == "UNKNOWN" and re.search(r"\b(?:hap|ngx)_\w+", a.get("basis", "")) and "N8u2" not in a.get("basis", ""):
            err(f"{who}: an unknown assumption does not cite a proof")

    # TDS69
    ex4 = v4.get("example", {})
    kinds4 = [s.get("kind") for s in ex4.get("steps", [])]
    for k in ["INDEPENDENT_FACT", "CANDIDATE_THEOREM", "CANDIDATE_OUTPUT", "MISSING"]:
        if k not in kinds4:
            err(f"v04 example: no {k} step")
    for s in ex4.get("steps", []):
        if s.get("ref"):
            anyref(f"v04 example {s.get('kind')}", [s["ref"]], need=True)
    among("v04 example", ex4.get("result"), ["ANSWERED", "UNDECIDED"], "example result")
    if ex4.get("result") == "ANSWERED" and "MISSING" in kinds4:
        err("v04 example: an answer with a missing fact")

    if [x.get("id") for x in v4.get("review_fixes", [])] != [f"TDS-F{i}" for i in range(27, 32)]:
        err("v04: the review fixes are not TDS-F27 .. TDS-F31")
    for x in v4.get("review_fixes", []):
        refs(f"v04 {x.get('id')}", x.get("refs", []), need=True)

    # TDS70
    if [q.get("id") for q in v4.get("core_questions", [])] != ["TD-Q1", "TD-Q2", "TD-Q3"] or \
            not all(q.get("answer", "").strip() for q in v4.get("core_questions", [])):
        err("v04: the core questions are not TD-Q1 .. TD-Q3, each answered")
    if [p.get("task") for p in v4.get("plan", [])] != ["ET-VERDICT", "ET-EXPLAIN"]:
        err("v04: the plan is not decided for ET-VERDICT and ET-EXPLAIN separately")
    if v4.get("decision", {}).get("pre_review") != "NOT_READY":
        err("v04 decision: this round does not enter the formal pre-review")
    for i in TASKS6 + [x.get("id") for x in v4.get("iv_correspondence", [])] + mids + \
             [f.get("id") for f in v4.get("component_facts", [])] + [a.get("id") for a in v4.get("assumptions", [])] + \
             [x.get("id") for x in v4.get("expressibility", [])] + [ex4.get("id", "")] + [pk.get("id", "")] + list(recs) + \
             [x.get("id") for x in v4.get("review_fixes", [])] + [x.get("id") for x in v4.get("scope", [])]:
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report6):
            err(f"{REPORT6}: does not name {i}")

    # TD-Σ v0.5
    v5 = reg.get("v05", {})
    TASKS7 = [f"TDS{i}" for i in range(71, 81)]
    if [t.get("id") for t in v5.get("tasks", [])] != TASKS7:
        err("v05: the tasks are not TDS71 .. TDS80")
    for t in v5.get("tasks", []):
        among(f"v05 {t.get('id')}", t.get("status"), ["DONE", "WAITING"], "task status")
        refs(f"v05 {t.get('id')}", t.get("refs", []), need=True)
    jd5 = v5.get("jd_review")
    t79 = next((t.get("status") for t in v5.get("tasks", []) if t.get("id") == "TDS79"), None)
    if (t79 == "DONE") != bool(jd5):
        err("v05 TDS79: done exactly when JD's pre-review is registered")
    if jd5:
        if not os.path.isfile(os.path.join(REPO, jd5.get("source", ""))):
            pass  # JD's file arrives with JD's PR
        for x in jd5.get("conditions", []):
            who = f"v05 {x.get('id')}"
            among(who, x.get("owner"), ["JD", "TD"], "owner")
            among(who, x.get("status"), ["WITH_JD", "OPEN", "MET"], "condition status")
            if (x.get("owner") == "JD") != (x.get("status") == "WITH_JD"):
                err(f"{who}: a condition of JD's is with JD, and only that")
            if not x.get("response", "").strip():
                err(f"{who}: no response")
        if not jd5.get("findings") or not all(f.get("response", "").strip() for f in jd5["findings"]):
            err("v05 jd review: every finding has a response")
    iv5 = v5.get("iv", {})
    if not re.fullmatch(r"[0-9a-f]{40}", iv5.get("sha", "")) or not iv5["sha"].startswith(iv5.get("version", "@").rsplit("@", 1)[-1]):
        err("v05 iv: the full hash of the version is missing")
    link = iv5.get("link", "")
    ltext = read(link) if os.path.isfile(os.path.join(REPO, link)) else ""
    if not ltext:
        err(f"v05 iv: {link} is missing")
    for f in iv5.get("files", []):
        if not os.path.isfile(os.path.join(REPO, f)):
            err(f"v05 iv: {f} is missing")
    if not os.path.isfile(os.path.join(REPO, iv5.get("check", ""))):
        err("v05 iv: the check of the link is missing")
    if re.search(r"Require[^.]*\b(TSIV|JDDomain|TSOut|TSET)\b", "".join(read(f) for f in iv5.get("files", []) if os.path.isfile(os.path.join(REPO, f)))):
        err("v05 iv: IV's interfaces load the candidate")
    if not re.search(r"From IVClients Require[^.]*\bIVBoth\b", ltext) or not re.search(r"From FvHttp Require[^.]*\bTSIV\b", ltext):
        err(f"v05 iv: {link} does not load both IV's interfaces and the candidate")
    if iv5.get("levels", {}).get("instantiation", "").startswith("PROVED") and "Axiom" in ltext:
        err(f"v05 iv: {link} declares an axiom")
    # the definitions that IV's proofs prove by conversion: same text
    for k in v5.get("ivdefs", []):
        mine = re.search(rf"^Definition {k}\b.*?\.\s*$", read(IVV), re.M | re.S)
        theirs = [re.search(rf"^Definition {k}\b.*?\.\s*$", read(f), re.M | re.S) for f in iv5.get("files", []) if os.path.isfile(os.path.join(REPO, f))]
        theirs = [t for t in theirs if t]
        if not mine or len(theirs) != 1 or norm(mine[0]) != norm(theirs[0][0]):
            err(f"v05 iv: TSIV.{k} is not the text of IV's definition")
    for x in v5.get("links", []):
        who = f"v05 {x.get('id')}"
        if not is_theorem(x.get("td", "")) or not x["td"].startswith("TSIVLink."):
            err(f"{who}: {x.get('td')} is not a theorem of TSIVLink")
        for r in x.get("iv", []):
            if not is_theorem(r):
                err(f"{who}: {r} is not a theorem of IV's interfaces")
            elif r.split(".")[1] and not re.search(rf"\b{re.escape(r)}\b", ltext):
                err(f"{who}: {link} does not use {r}")
        if not x.get("premises"):
            err(f"{who}: the premises are missing")
    for x in v5.get("scope", []):
        who = f"v05 {x.get('id')}"
        among(who, x.get("status"), ["COVERED", "CONDITION", "NOT_COVERED"], "scope status")
        if x.get("ref"):
            refs(who, [x["ref"]])
    if not any(x.get("status") == "CONDITION" and "存在" in x.get("case", "") for x in v5.get("scope", [])):
        err("v05 scope: the existence of a chain of acceptances is not kept as a condition")
    wr5 = v5.get("writer", {})
    for x in wr5.get("uses", []):
        if not is_theorem(x.get("ref", "")):
            err(f"v05 writer: {x.get('ref')} is not a theorem")
    if wr5.get("level") != "W1":
        err("v05 writer: the level needed is W1")
    s0 = wr5.get("s0", {})
    if s0.get("status") != "CONDITIONAL" or len(s0.get("premises", [])) < 3:
        err("v05 writer: S0 is CONDITIONAL, with its three premises")
    if "未合入" in s0.get("pr", "") and not s0.get("linked", "").startswith("OPEN"):
        err("v05 writer: an unmerged S0 is not linked")
    ex5 = v5.get("example", {})
    kinds5 = [s.get("kind") for s in ex5.get("steps", [])]
    for k in ["INDEPENDENT_FACT", "KERNEL_LINK", "CANDIDATE_THEOREM", "PREMISE"]:
        if k not in kinds5:
            err(f"v05 example: no {k} step")
    for s in ex5.get("steps", []):
        refs(f"v05 example {s.get('kind')}", [s.get("ref")], need=True)
    among("v05 example", ex5.get("result"), ["ANSWERED", "CONDITIONAL_ANSWER", "UNDECIDED"], "example result")
    if ex5.get("result") == "ANSWERED" and "PREMISE" in kinds5:
        err("v05 example: an answer with premises is conditional")
    if sorted(x.get("cls") for x in v5.get("losses", [])) != sorted(x.get("cls") for x in v4.get("model_explanations", [])):
        err("v05 losses: not the model explanations of v0.4")
    for x in v5.get("losses", []):
        among(f"v05 loss {x.get('cls')}", x.get("loss"), ["INPUT", "OUTPUT", "INPUT_AND_OUTPUT", "CORRESPONDENCE"], "loss")
    # TDS-F32: from v0.5 on, the five core questions of TD-L2
    if [q.get("id") for q in v5.get("core_questions", [])] != [f"TD-Q{i}" for i in range(1, 6)] or \
            not all(q.get("question", "").strip() and q.get("answer", "").strip() for q in v5.get("core_questions", [])):
        err("v05: the core questions are not TD-Q1 .. TD-Q5, each asked and answered")
    prog = {x.get("item"): x.get("count") for x in v5.get("progress", [])}
    if prog.get("新增实现语义桥接实例") != len(v5.get("links", [])):
        err("v05 progress: the bridge instances are not the links")
    if prog.get("新增完整实现级解释", 0) and v5.get("first", {}).get("answer") != "YES":
        err("v05 progress: a complete implementation-level explanation that the first answer does not have")
    for x in v5.get("strengthened", []):
        refs(f"v05 strengthened {x.get('claim')}", x.get("refs", []), need=True)
    for x in v5.get("claims", []):
        among(f"v05 claim {x.get('claim')}", x.get("status"), ["MODEL_EXPLANATION", "PROVED", "CONDITION", "OPEN", "NO_INSTANCE"], "claim status")
    if [x.get("id") for x in v5.get("review_fixes", [])] != [f"TDS-F{i}" for i in range(32, 37)]:
        err("v05: the review fixes are not TDS-F32 .. TDS-F36")
    # TDS-F33: a parametric theorem is not an answered instance
    if ex5.get("result") == "CONDITIONAL_ANSWER" and (ex5.get("counted") is not False or not ex5.get("result_means")):
        err("v05 example: a parametric conditional answer is not counted as an answered instance")
    # TDS-F34: W1's sufficiency apart from its source and the transport
    obl = {x.get("id"): x.get("status") for x in wr5.get("obligations", [])}
    if len(obl) < 3 or list(obl.values()).count("ACCEPTED") > 1 or ("未合入" in s0.get("pr", "") and "ACCEPTED" in list(obl.values())[1:]):
        err("v05 writer: W1's sufficiency, its source and the transport are separate obligations")
    # TDS-F35: native explanation apart from the interface
    for x in v5.get("losses", []):
        if x.get("native") != "MODEL_EXPLANATION" or not is_theorem(x.get("native_ref", "")):
            err(f"v05 loss {x.get('cls')}: the member's own explanation and its theorem are missing")
    # TDS-F36
    rp = v5.get("reproduce", [])
    if not any("TSET.vo" in r for r in rp) or not any("check-td-sigma-iv" in r for r in rp) or not any("build-semantics" in r for r in rp):
        err("v05 reproduce: the order in a clean environment is not complete")
    if not any(x.get("status") == "NOT_ESTABLISHED" and "CI" in x.get("check", "") for x in v5.get("checks", [])):
        err("v05 checks: the local check of the link is not told apart from CI")
    among("v05 first", v5.get("first", {}).get("answer"), ["YES", "PARTIAL", "NO"], "answer")
    for i in TASKS7 + [x.get("id") for x in v5.get("links", [])] + [x.get("id") for x in v5.get("scope", [])] + [ex5.get("id", "")]:
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report7):
            err(f"{REPORT7}: does not name {i}")

    # TD-Σ v0.6 (TD-L2-I): one published claim, item by item
    v6 = reg.get("v06", {})
    if [g.get("id") for g in v6.get("goals", [])] != ["GA", "GB", "GC"]:
        err("v06: the goals are not GA, GB, GC")
    for g in v6.get("goals", []):
        among(f"v06 {g.get('id')}", g.get("status"), ["DONE", "PARTIAL", "OPEN"], "goal status")
        refs(f"v06 {g.get('id')}", g.get("refs", []), need=True)
    LV6 = ["DESCRIPTION", "MODEL_EXPLANATION", "CONDITIONAL_EXPLANATION", "INDEPENDENT_EXPLANATION"]

    def claim_report(tag, rp, prefixes=("TSL2", "TSL2Link")):
        """One L2 claim report (TD-Σ v0.6, reused by TD-L2-II-A): claim, facts,
        assumptions, conclusions, correspondence, conditions, joint
        satisfiability, level, open parts."""
        if sorted(rp.get("levels_defined", {})) != sorted(LV6):
            err(f"{tag}: the four explanation levels are not defined")
        cl6 = rp.get("claim", {})
        parts6 = [p.get("id") for p in cl6.get("parts", [])]
        if not parts6 or not cl6.get("text", "").strip() or not cl6.get("source", "").startswith("SRC-"):
            err(f"{tag} claim: the claim, its source and its parts are missing")
        tr6 = [t for t in hc.get("l2_traces", []) if t.get("id") == cl6.get("trace")]
        if len(tr6) != 1:
            err(f"{tag} claim: its trace is not in the historical correspondence")
        facts6 = {f.get("id"): f for f in rp.get("facts", [])}
        if tr6 and sorted(x.get("id") for x in tr6[0].get("facts", [])) != sorted(facts6):
            err(f"{tag} facts: not the facts of the trace in the historical correspondence")
        for f in facts6.values():
            among(f"{tag} {f.get('id')}", f.get("use"), ["PREMISE", "TARGET", "CONTEXT"], "fact use")
            if f.get("use") == "PREMISE" and f.get("same_source") and "inferred_from_outcome" in f and not f.get("inference_note", "").strip():
                err(f"{tag} {f.get('id')}: whether it is inferred from the outcome is not explained")
            if not isinstance(f.get("same_source"), bool) or not f.get("source", "").startswith("SRC-"):
                err(f"{tag} {f.get('id')}: its source and whether it shares the claim's are missing")
            elif f["same_source"] != (f["source"] == cl6.get("source")):
                err(f"{tag} {f.get('id')}: same_source does not match the sources")
        ass6 = {a.get("id"): a for a in rp.get("assumptions", [])}
        for a in ass6.values():
            among(f"{tag} {a.get('id')}", a.get("status"), ["ACCEPTED_FROM_SOURCE", "MODEL_ONLY", "C_CONTRACT_CONDITIONAL", "SPECIAL_CASE", "CONDITION", "OVER_APPROXIMATES", "MATCHED"], "assumption status")
            refs(f"{tag} {a.get('id')}", a.get("refs", []), need=True)
            if not a.get("limit", "").strip():
                err(f"{tag} {a.get('id')}: its limit is missing")
        mcs6 = {m.get("id"): m for m in rp.get("conclusions", [])}
        for m in mcs6.values():
            who = f"{tag} {m.get('id')}"
            for r in [m.get("ref", "")] + m.get("also", []):
                if not is_theorem(r):
                    err(f"{who}: {r} is not a theorem")
            if m.get("new") is True and not m.get("ref", "").split(".")[0] in prefixes:
                err(f"{who}: a new conclusion is not in this round's files")
        for c in rp.get("correspondence", []):
            who = f"{tag} correspondence {c.get('part')}"
            among(who, c.get("kind"), ["ACCEPTED_PREMISE", "DERIVED", "DESCRIBED", "NOT_COVERED"], "correspondence kind")
            if c.get("part") not in parts6:
                err(f"{who}: not a part of the claim")
            for x, pool in [("premises", facts6), ("targets", facts6), ("conclusions", mcs6), ("assumptions", ass6)]:
                for i in c.get(x, []):
                    if i not in pool:
                        err(f"{who}: {i} is not registered")
            if c.get("kind") == "DERIVED" and not c.get("conclusions"):
                err(f"{who}: a derived part without a conclusion")
            # TDL2-F01: what is to be explained is not a premise of it
            for i in c.get("premises", []):
                if i in c.get("targets", []) or facts6.get(i, {}).get("use") == "TARGET":
                    err(f"{who}: {i} is a target used as a premise")
        if sorted(c.get("part") for c in rp.get("correspondence", [])) != sorted(parts6):
            err(f"{tag} correspondence: not every part of the claim")
        # JDC 4.4: each added condition, five items
        items = rp.get("review_items", [])
        if items != ["SEMANTICS", "GROUND", "NON_CIRCULAR", "SATISFIABLE", "SCOPE"]:
            err(f"{tag} conditions: the review items are not the five of JDC 4.4")
        for c in rp.get("conditions", []):
            who = f"{tag} {c.get('id')}"
            if c.get("assumption") not in ass6:
                err(f"{who}: {c.get('assumption')} is not a registered assumption")
            rv = c.get("review", {})
            for k, x in rv.items():
                if x.get("status") == "CHANGED" and k != "SCOPE":
                    err(f"{who} {k}: CHANGED applies only to SCOPE")
            if sorted(rv) != sorted(items):
                err(f"{who}: not reviewed on the five items")
            for k, x in rv.items():
                among(f"{who} {k}", x.get("status"), ["MET", "PARTIAL", "NOT_MET", "CHANGED"], "review status")
                if not x.get("note", "").strip():
                    err(f"{who} {k}: no note")
            if rv.get("GROUND"):
                among(f"{who} GROUND", rv["GROUND"].get("independence"), ["SAME_SOURCE", "CROSS_SOURCE", "IMPLEMENTATION"], "independence")
        # TDL2-F02: every assumption reviewed, and the conditions satisfiable together
        for a in ass6:
            if not any(c.get("assumption") == a for c in rp.get("conditions", [])):
                err(f"{tag} {a}: no condition reviews it")
        jt = rp.get("joint")
        if jt:
            among(f"{tag} joint", jt.get("level"), ["MODEL", "C_EXECUTION"], "joint level")
            if not is_theorem(jt.get("ref", "")):
                err(f"{tag} joint: {jt.get('ref')} is not a theorem")
            if sorted(jt.get("conditions", [])) != sorted(c.get("id") for c in rp.get("conditions", [])):
                err(f"{tag} joint: not all the conditions together")
            if jt.get("level") == "MODEL" and not jt.get("limit", "").strip():
                err(f"{tag} joint: a model-level witness without its limit")
        lv6 = rp.get("level", {})
        among(f"{tag} level", lv6.get("overall"), LV6, "explanation level")
        for x in lv6.get("parts", []):
            among(f"{tag} level {x.get('part')}", x.get("level"), LV6 + ["ACCEPTED_PREMISE", "NOT_COVERED"], "part level")
        if sorted(x.get("part") for x in lv6.get("parts", [])) != sorted(parts6):
            err(f"{tag} level: not every part of the claim")
        conds = rp.get("conditions", [])
        if lv6.get("overall") == "CONDITIONAL_EXPLANATION" and not conds:
            err(f"{tag} level: a conditional explanation without its conditions")
        if lv6.get("overall") == "CONDITIONAL_EXPLANATION" and not jt:
            err(f"{tag} level: a conditional explanation without joint satisfiability")
        # the overall level is the highest level of a part that is not a premise
        ranked = [LV6.index(x.get("level")) for x in lv6.get("parts", []) if x.get("level") in LV6]
        if lv6.get("overall") in LV6 and (not ranked or LV6.index(lv6["overall"]) != max(ranked)):
            err(f"{tag} level: the overall level does not match the parts")
        if lv6.get("overall") == "INDEPENDENT_EXPLANATION" and (conds or any(f.get("same_source") for f in facts6.values())):
            err(f"{tag} level: an independent explanation with added conditions or same-source facts")
        if lv6.get("overall") in ("CONDITIONAL_EXPLANATION", "INDEPENDENT_EXPLANATION") and any(
                x.get("review", {}).get(k, {}).get("status") == "NOT_MET" for x in conds for k in items):
            err(f"{tag} level: a condition fails one of the five items")
        if lv6.get("overall") != "INDEPENDENT_EXPLANATION" and not lv6.get("not_independent"):
            err(f"{tag} level: why the explanation is not independent is missing")
        for o in rp.get("open", []):
            if o.get("part") and o["part"] not in parts6:
                err(f"{tag} {o.get('id')}: not a part of the claim")
        if not rp.get("open"):
            err(f"{tag}: the open parts are missing")
        return cl6, parts6, facts6, ass6, mcs6, conds

    cl6, parts6, facts6, ass6, mcs6, conds = claim_report("v06", v6)
    jt = v6.get("joint")

    # goal B: native conclusions and what the interface loses
    for x in v6.get("native", []):
        who = f"v06 {x.get('id')}"
        if not is_theorem(x.get("ref", "")):
            err(f"{who}: {x.get('ref')} is not a theorem")
        for k in ["semantics", "kept_conditions", "kept_dependency"]:
            among(f"{who} {k}", x.get(k), ["KEPT", "PARTIAL", "LOST"], "loss")
        if not isinstance(x.get("interface_only"), bool) or not x.get("note", "").strip():
            err(f"{who}: whether the loss is the interface's alone is not said")
    # goal C: every connection names what it strengthens
    for x in v6.get("connections", []):
        who = f"v06 {x.get('id')}"
        if x.get("strengthens") not in ass6 and x.get("strengthens") not in mcs6:
            err(f"{who}: {x.get('strengthens')} is not a registered assumption or conclusion")
        if not x.get("conclusion", "").strip() or x.get("before") == x.get("after") or not x.get("premises"):
            err(f"{who}: which conclusion it strengthens, from what to what, and on which premises")
        for r in x.get("refs", []):
            if not is_theorem(r):
                err(f"{who}: {r} is not a theorem")
    if [q.get("id") for q in v6.get("core_questions", [])] != [f"TD-Q{i}" for i in range(1, 6)] or \
            not all(q.get("question", "").strip() and q.get("answer", "").strip() for q in v6.get("core_questions", [])):
        err("v06: the core questions are not TD-Q1 .. TD-Q5, each asked and answered")
    if not any(x.get("status") == "NOT_ESTABLISHED" and "CI" in x.get("check", "") for x in v6.get("checks", [])):
        err("v06 checks: the local check of the link is not told apart from CI")
    if v6 and not any("check-td-sigma-iv" in r for r in v6.get("reproduce", [])):
        err("v06 reproduce: the local check of the link is missing")
    if v6:
        for i in ["GA", "GB", "GC", cl6.get("id", ""), cl6.get("source", "")] + parts6 + list(facts6) + list(ass6) + list(mcs6) + \
                [c.get("id") for c in conds] + [o.get("id") for o in v6.get("open", [])] + [x.get("id") for x in v6.get("review_fixes", [])] + [x.get("id") for x in v6.get("native", [])] + \
                [x.get("id") for x in v6.get("connections", [])] + [q.get("id") for q in v6.get("core_questions", [])]:
            if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report8):
                err(f"{REPORT8}: does not name {i}")

    # TD-L2-II-A: the method of the first report on three more claims
    la = reg.get("l2-ii-a", {})
    if [t.get("id") for t in la.get("tasks", [])] != [f"TDL2-{i}" for i in range(11, 21)]:
        err("l2-ii-a: the tasks are not TDL2-11 .. TDL2-20")
    for t in la.get("tasks", []):
        among(f"l2-ii-a {t.get('id')}", t.get("status"), ["DONE", "PARTIAL", "OPEN"], "task status")
    if la.get("review_items") != v6.get("review_items") or la.get("levels_defined") != v6.get("levels_defined"):
        err("l2-ii-a: not the review items and levels of the first report")
    names = []
    lids = {cl6.get("id")}
    for rp in la.get("reports", []):
        rid = rp.get("claim", {}).get("id", "?")
        if rid in lids:
            err(f"l2-ii-a: {rid} is registered twice")
        lids.add(rid)
        c, ps, fs, as_, ms, cs = claim_report(f"l2-ii-a {rid}", dict(rp, levels_defined=la.get("levels_defined", {}), review_items=la.get("review_items", [])), prefixes=("TSL2X",))
        names += [rid, c.get("source", "")] + list(fs) + list(as_) + list(ms) + [x.get("id") for x in cs] + [o.get("id") for o in rp.get("open", [])]
    if len(la.get("reports", [])) not in (2, 3):
        err("l2-ii-a: not two or three reports")
    if la and sorted(u.get("report") for u in la.get("usage", [])) != sorted(lids):
        err("l2-ii-a usage: not every report")
    for u in la.get("usage", []):
        if not u.get("definitions") or not isinstance(u.get("new_definitions"), list):
            err(f"l2-ii-a usage {u.get('report')}: the definitions it uses and the new ones are missing")
    for x in la.get("reuse", []):
        among(f"l2-ii-a reuse {x.get('component')}", x.get("kind"), ["METHOD", "THEORY", "CASE_SPECIFIC", "MISSING"], "reuse kind")
        for r in x.get("used_by", []):
            if r not in lids:
                err(f"l2-ii-a reuse {x.get('component')}: {r} is not a report")
    fc = la.get("failure_classes", {})
    if la and sorted(fc) != ["EXPRESSION", "INTERFACE", "MATERIAL", "UNPROVED"]:
        err("l2-ii-a: the failure classes are not material, expression, interface and unproved")
    for x in la.get("failures", []):
        among(f"l2-ii-a failure {x.get('report')} {x.get('part')}", x.get("cls"), list(fc), "failure class")
        if x.get("report") not in lids:
            err(f"l2-ii-a failure: {x.get('report')} is not a report")
    for rp in la.get("reports", []):
        rid = rp.get("claim", {}).get("id")
        for pt in rp.get("level", {}).get("parts", []):
            if pt.get("level") == "NOT_COVERED" and not any(x.get("report") == rid and x.get("part") == pt.get("part") for x in la.get("failures", [])):
                err(f"l2-ii-a {rid} {pt.get('part')}: an uncovered part without the class of its failure")
    for key, n in [("round_questions", "RQ-"), ("core_questions", "TD-Q")]:
        if [q.get("id") for q in la.get(key, [])] != [f"{n}{i}" for i in range(1, 6)] or \
                not all(q.get("question", "").strip() and q.get("answer", "").strip() for q in la.get(key, [])):
            err(f"l2-ii-a: the {key} are not {n}1 .. {n}5, each asked and answered")
    among("l2-ii-a assessment", la.get("assessment", {}).get("answer"), ["YES", "PARTIAL", "NO"], "answer")
    if la:
        for i in [t.get("id") for t in la.get("tasks", [])] + names + [q.get("id") for q in la.get("round_questions", [])]:
            if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report9):
                err(f"{REPORT9}: does not name {i}")

    # TD-L2-R1: the four dimensions D, M, E, G and the SD correspondence
    r1 = reg.get("l2-r1", {})
    if [t.get("id") for t in r1.get("tasks", [])] != [f"TDL2-R0{i}" for i in range(1, 7)]:
        err("l2-r1: the tasks are not TDL2-R01 .. TDL2-R06")
    for t in r1.get("tasks", []):
        among(f"l2-r1 {t.get('id')}", t.get("status"), ["DONE", "PARTIAL", "OPEN"], "task status")
    DIMS = {d.get("id"): d for d in r1.get("dimensions", [])}
    if r1 and sorted(DIMS) != ["D", "E", "G", "M"]:
        err("l2-r1: the dimensions are not D, M, E and G")
    MLV = [m.get("id") for m in r1.get("m_levels", [])]
    if r1 and (MLV != ["M0", "M1", "M2", "M3"] or DIMS.get("M", {}).get("values") != MLV):
        err("l2-r1: the mechanism levels are not M0 .. M3")
    EVR = r1.get("evidence_required", {})
    for m in r1.get("m_levels", []):
        for q in m.get("requires", []):
            if q not in EVR:
                err(f"l2-r1 {m.get('id')}: requires {q}, which is not defined")
    for lo, hi in zip(r1.get("m_levels", []), r1.get("m_levels", [])[1:]):
        if not set(lo.get("requires", [])) <= set(hi.get("requires", [])):
            err(f"l2-r1 {hi.get('id')}: does not require what {lo.get('id')} requires")
    MREQ = {m.get("id"): set(m.get("requires", [])) for m in r1.get("m_levels", [])}
    REQS = [x.get("id") for x in r1.get("requirements", [])]
    if r1 and REQS != ["LOCALITY", "PROPERTY_INDEPENDENCE", "NON_CIRCULAR", "JOINT_SAT", "SCOPE"]:
        err("l2-r1: not the five requirements")
    DKS = list(r1.get("dependence_kinds", {}))
    if r1 and sorted(DKS) != ["CONTRAST", "EQUIVALENCE", "IFF", "IMPOSSIBLE", "NECESSARY", "SUFFICIENT"]:
        err("l2-r1: the dependence kinds are not necessary, sufficient, iff, equivalence, impossible and contrast")
    PF = r1.get("proved_forms", {})
    if r1 and (sorted({k for v in PF.values() for k in v}) != sorted(DKS) or PF.get("B=>Q") != ["SUFFICIENT"]):
        err("l2-r1: the proved forms do not give every dependence kind, with B=>Q only sufficient")
    M3C = r1.get("m3_rule", {}).get("counting", [])
    if r1 and (not set(M3C) <= set(DKS) or "SUFFICIENT" in M3C or "EQUIVALENCE" in M3C or not r1.get("m3_rule", {}).get("rule", "").strip()):
        err("l2-r1 m3_rule: a sufficient condition or an equivalence alone must not give M3")
    ABT = list(r1.get("abouts", {}))
    if r1 and sorted(ABT) != ["MECHANISM", "SAFE_SIDE", "TARGET"]:
        err("l2-r1: the dependence subjects are not target, mechanism and safe side")
    TRO, TRS = list(r1.get("target_roles", {})), list(r1.get("target_results", {}))
    if r1 and (sorted(TRO) != ["BACKGROUND", "MECHANISM", "PRE_REGISTERED", "REGISTERED_UNCOVERED"] or
               sorted(TRS) != ["DERIVED", "FORMALIZED", "RESTATEMENT", "UNCOVERED"]):
        err("l2-r1: the target roles and results are not the registered ones")
    SCS = list(r1.get("scopes", {}))
    if r1 and sorted(SCS) != ["FIXED_INSTANCE", "GENERAL", "IMPLEMENTATION", "MODEL_FAMILY"]:
        err("l2-r1: the scopes are not fixed instance, model family, general and implementation")
    ORG = {o.get("id"): o for o in r1.get("origins", [])}
    if r1 and sorted(ORG) != ["EXTERNAL_ASSUMPTION", "INFERRED_FROM_OUTCOME", "OBSERVED", "REPORTED"]:
        err("l2-r1: the origins are not observed, reported, inferred from outcome and external assumption")
    SDS = list(r1.get("sd_status", {}))
    if r1 and sorted(SDS) != ["OBSERVATION_ONLY", "SAME_INSTANCE", "SAME_SYSTEM", "SHAPE_ONLY"]:
        err("l2-r1: the SD statuses are not same instance, same system, shape only and observation only")
    jr = r1.get("jdc", {})
    if r1 and (jr.get("changed") is not False or jr.get("rows") != [{"cls": x.get("cls"), "status": x.get("status")} for x in v6.get("jdc", {}).get("rows", [])]):
        err("l2-r1 jdc: not the unchanged JDC 1.2 table of the first report")

    if r1 and [x.get("id") for x in r1.get("review_fixes", [])] != [f"TDL2-F0{i}" for i in range(5, 10)]:
        err("l2-r1: the review fixes are not TDL2-F05 .. TDL2-F09")
    for x in r1.get("review_fixes", []):
        among(f"l2-r1 {x.get('id')}", x.get("status"), ["DONE", "PARTIAL", "OPEN"], "fix status")

    def assess(tag, a, facts, ass, mcs, lvl, parts=(), pre=None, uncovered=()):
        """One claim on the four dimensions (TD-L2-R1, with the review fixes TDL2-F05..F09)."""
        for k in ["D", "E", "G"]:
            among(f"{tag} {k}", a.get(k, {}).get("value"), DIMS.get(k, {}).get("values", []), f"{k} value")
        if a.get("G", {}).get("value") != "NOT_TESTED":
            err(f"{tag} G: generalization is evaluated only after the freeze (TD-L2-III)")
        if a.get("td_level") != lvl:
            err(f"{tag}: the TD level is not the one of its report")
        if lvl == "DESCRIPTION" and a.get("D", {}).get("value") == "FAIL":
            err(f"{tag}: a described claim cannot fail D")
        m = a.get("M", {})
        ml = m.get("level")
        among(f"{tag} M", ml, MLV, "mechanism level")
        need = MREQ.get(ml, set())
        among(f"{tag} M", m.get("scope"), SCS, "scope")
        if "WITNESS" in need:
            refs_ = m.get("witness", [])
            if not refs_:
                err(f"{tag} M: {ml} needs a model witness")
            for r in refs_:
                if r not in mcs:
                    err(f"{tag} M witness: {r} is not a conclusion of the report")
        if "DERIVATION" in need:
            if not m.get("derivation"):
                err(f"{tag} M: {ml} needs a derivation of the outcome")
            for r in m.get("derivation", []):
                if r not in mcs:
                    err(f"{tag} M derivation: {r} is not a conclusion of the report")
        if "REQUIREMENTS" in need:
            rq = {x.get("id"): x for x in m.get("requirements", [])}
            for q in REQS:
                if rq.get(q, {}).get("status") != "PASS" or not rq.get(q, {}).get("note", "").strip():
                    err(f"{tag} M: {ml} needs the requirement {q} to pass, with a note")
        def dep(w, x, about):
            among(w, x.get("kind"), DKS, "dependence kind")
            among(w, x.get("scope"), SCS, "scope")
            among(w, x.get("about"), about, "dependence subject")
            if x.get("kind") not in PF.get(x.get("proved"), []):
                err(f"{w}: a theorem of the form {x.get('proved')} does not give a {x.get('kind')} dependence")
            c = mcs.get(x.get("ref"))
            if c is None:
                err(f"{w}: not a conclusion of the report")
                return
            if c.get("kind") == "WITNESS" and x.get("kind") not in ("SUFFICIENT", "CONTRAST"):
                err(f"{w}: a witness carries no {x.get('kind')} dependence")
            if not x.get("behaviour", "").strip() or not x.get("outcome", "").strip():
                err(f"{w}: which component behaviour and which observation it is about is missing")
            if x.get("kind") == "CONTRAST":
                oc = x.get("outcomes", [])
                if not x.get("held") or not x.get("varied", "").strip() or len(oc) < 2 or \
                        not any(o.get("q") is True for o in oc) or not any(o.get("q") is False for o in oc):
                    err(f"{w}: a contrast without the conditions it holds, what it varies, and one outcome with and one without the observation")
            if x.get("scope") == "MODEL_FAMILY":
                st = statement(c.get("ref", ""))
                fp = x.get("family_pred", [])
                if not fp or not x.get("family", "").strip():
                    err(f"{w}: a model family without its predicates")
                for q in fp:
                    if not re.search(rf"(?<![\w.]){re.escape(q)}\b", st):
                        err(f"{w}: {q} is not in the statement of {c.get('ref')}: the family goes beyond what the theorem quantifies")
        for x in m.get("dependence", []):
            dep(f"{tag} M dependence {x.get('ref')}", x, ["TARGET", "MECHANISM"])
        for x in m.get("safe_side", []):
            dep(f"{tag} M safe side {x.get('ref')}", x, ["SAFE_SIDE"])
        if "mechanism_only" in m:
            err(f"{tag} M: mechanism_only is now a dependence about MECHANISM")
        tdep = [x for x in m.get("dependence", []) if x.get("about") == "TARGET" and x.get("kind") in M3C]
        if "DEPENDENCE" in need and not tdep:
            err(f"{tag} M: {ml} needs a dependence on the target beyond the witness ({', '.join(M3C)}); a witness alone does not give M3")
        if ml == "M0" and (m.get("witness") or m.get("derivation") or any(x.get("about") == "TARGET" for x in m.get("dependence", []))):
            err(f"{tag} M: M0 with a witness, derivation or dependence")
        tg = a.get("targets", [])
        if [t.get("part") for t in tg] != list(parts):
            err(f"{tag} targets: not each part of the claim once, in order")
        for t in tg:
            w = f"{tag} target {t.get('part')}"
            among(w, t.get("role"), TRO, "target role")
            among(w, t.get("result"), TRS, "target result")
            if (t.get("part") in uncovered) != (t.get("result") == "UNCOVERED"):
                err(f"{w}: uncovered here and in the report differ")
        if pre is not None:
            for role, key in [("PRE_REGISTERED", "targets"), ("REGISTERED_UNCOVERED", "uncovered"), ("BACKGROUND", "background")]:
                if sorted(t.get("part") for t in tg if t.get("role") == role) != sorted(pre.get(key, [])):
                    err(f"{tag} targets: the {role} parts are not the ones registered in advance")
        qs = [t.get("part") for t in tg if t.get("role") in ("PRE_REGISTERED", "REGISTERED_UNCOVERED")]
        if sorted(a.get("q", [])) != sorted(qs):
            err(f"{tag} q: the target is not the parts registered in advance as targets")
        der = [t.get("part") for t in tg if t.get("result") == "DERIVED"]
        if any(p not in qs for p in der):
            err(f"{tag} targets: a derived part outside the target")
        if ml in ("M2", "M3") and not der:
            err(f"{tag} M: {ml}, but no part of the target is derived")
        if ml == "M0" and der:
            err(f"{tag} M: M0, but a part of the target is derived")
        if tg and (a.get("D", {}).get("value") == "PASS") != (not any(t.get("result") == "UNCOVERED" for t in tg)):
            err(f"{tag} D: PASS exactly when no part is uncovered")
        if ml == "M0" and not m.get("note", "").strip():
            err(f"{tag} M: M0 without saying why")
        og = {o.get("id"): o for o in a.get("origins", [])}
        if sorted(og) != sorted(list(facts) + list(ass)):
            err(f"{tag} origins: not every fact and assumption of the report")
        for i, o in og.items():
            among(f"{tag} origin {i}", o.get("origin"), list(ORG), "origin")
            if ORG.get(o.get("origin"), {}).get("hypothesis") == "REQUIRED" and o.get("hypothesis") is not True:
                err(f"{tag} origin {i}: {o.get('origin')} is used only as a hypothesis")
            if i in ass and o.get("origin") != "EXTERNAL_ASSUMPTION":
                err(f"{tag} origin {i}: an assumption is an external assumption")
            f = facts.get(i)
            if f is not None:
                if f.get("inferred_from_outcome") == "LIKELY" and o.get("origin") != "INFERRED_FROM_OUTCOME":
                    err(f"{tag} origin {i}: likely inferred from the outcome, but not registered so")
                if f.get("use") == "PREMISE" and f.get("inferred_from_outcome") in ("POSSIBLE", "UNKNOWN") and o.get("hypothesis") is not True:
                    err(f"{tag} origin {i}: possibly inferred from the outcome, but not a hypothesis")
                if f.get("use") == "TARGET" and o.get("hypothesis"):
                    err(f"{tag} origin {i}: a target is not a hypothesis")
        weak = [i for i, f in facts.items() if f.get("use") == "PREMISE" and (f.get("same_source") or og.get(i, {}).get("hypothesis"))]
        if a.get("E", {}).get("value") == "INDEPENDENT" and (weak or ass):
            err(f"{tag} E: independent, but {', '.join(weak + list(ass))} are hypotheses or from the source of the outcome")
        if not a.get("E", {}).get("note", "").strip():
            err(f"{tag} E: no reason")
        sdr = {x.get("ref"): x for x in a.get("sd", [])}
        for r in m.get("derivation", []):
            if r not in sdr:
                err(f"{tag} sd: the derivation {r} has no SD correspondence")
        for r, x in sdr.items():
            w = f"{tag} sd {r}"
            among(w, x.get("status"), SDS, "SD status")
            if r not in mcs:
                err(f"{w}: not a conclusion of the report")
            if not x.get("note", "").strip():
                err(f"{w}: no note")
            refs(w, x.get("refs", []), need=x.get("status") != "OBSERVATION_ONLY")
            if x.get("status") in ("SAME_INSTANCE", "SAME_SYSTEM") and not any(q.startswith(("TSCand.", "TSL2R.")) for q in x.get("refs", [])):
                err(f"{w}: {x.get('status')} without a theorem on a TS-Σ member")
        return ml

    if r1 and [x.get("claim") for x in r1.get("assessments", [])] != [cl6.get("id")]:
        err("l2-r1: the assessments are not the first report alone")
    for a in r1.get("assessments", []):
        assess(f"l2-r1 {a.get('claim')}", a, facts6, ass6, mcs6, v6.get("level", {}).get("overall"), parts6, a.get("preregistered"),
               [x.get("part") for x in v6.get("level", {}).get("parts", []) if x.get("level") == "NOT_COVERED"])
        if len(a.get("reservations", [])) < 2 or len(a.get("verdict", [])) < 5:
            err(f"l2-r1 {a.get('claim')}: the verdict and its two reservations are missing")
    reps = {rp.get("claim", {}).get("id"): rp for rp in la.get("reports", [])}
    if la and sorted(x.get("claim") for x in la.get("assessments", [])) != sorted(reps):
        err("l2-ii-a assessments: not every report, by the method of TD-L2-R1")
    for a in la.get("assessments", []):
        rp = reps.get(a.get("claim"), {})
        assess(f"l2-ii-a assessment {a.get('claim')}", a, {f.get("id"): f for f in rp.get("facts", [])},
               {x.get("id"): x for x in rp.get("assumptions", [])}, {c.get("id"): c for c in rp.get("conclusions", [])},
               rp.get("level", {}).get("overall"), [x.get("id") for x in rp.get("claim", {}).get("parts", [])],
               la.get("preregistered", {}).get(a.get("claim"), {}),
               [x.get("part") for x in rp.get("level", {}).get("parts", []) if x.get("level") == "NOT_COVERED"])
    for x in la.get("metrics", []):
        rp = reps.get(x.get("report"))
        if rp is None:
            err(f"l2-ii-a metrics: {x.get('report')} is not a report")
            continue
        u = next((y for y in la.get("usage", []) if y.get("report") == x.get("report")), {})
        th = []
        for c in rp.get("conclusions", []):
            for t in [c.get("ref")] + c.get("also", []):
                if t not in th:
                    th.append(t)
        new = [t for t in th if t.startswith("TSL2X.")]
        got = {"theorems_new": new, "theorems_reused": [t for t in th if t not in new],
               "proof_deps": sorted({d for t in new for d in proof_deps(t)} - set(th)),
               "assumptions": len(rp.get("assumptions", [])), "definitions_new": len(u.get("new_definitions", []))}
        for k, v in got.items():
            if x.get(k) != v:
                err(f"l2-ii-a metrics {x.get('report')}: {k} is {x.get(k)}, the report has {v}")
    if la and sorted(x.get("report") for x in la.get("metrics", [])) != sorted(reps):
        err("l2-ii-a metrics: not every report")
    allA = r1.get("assessments", []) + la.get("assessments", [])
    sm = la.get("summary", {})
    if la and allA:
        got = {"claims": len(allA), "described": sum(1 for x in allA if x.get("D", {}).get("value") in ("PASS", "PARTIAL")),
               "mechanistic": sum(1 for x in allA if x.get("M", {}).get("level") in ("M2", "M3")),
               "m3": sum(1 for x in allA if x.get("M", {}).get("level") == "M3"),
               "sd_same_instance": sum(1 for x in allA if any(y.get("status") == "SAME_INSTANCE" for y in x.get("sd", []))),
               "generalized": sum(1 for x in allA if x.get("G", {}).get("value") != "NOT_TESTED")}
        for k, v in got.items():
            if sm.get(k) != v:
                err(f"l2-ii-a summary: {k} is {sm.get(k)}, the assessments give {v}")
    if la and not la.get("metrics_unit", "").strip():
        err("l2-ii-a metrics: the unit of counting is not stated")
    if la:
        among("l2-ii-a unified semantics", la.get("unified_semantics", {}).get("answer"), ["YES", "PARTIAL", "NO"], "answer")
    if r1:
        for i in [t.get("id") for t in r1.get("tasks", [])] + MLV + REQS + list(ORG) + SDS + ["TSL2R.skip_sd", "TSL2R.sd_contrast"] + [x.get("id") for x in r1.get("review_fixes", [])] + M3C:
            if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report10):
                err(f"{REPORT10}: does not name {i}")
        for a in la.get("assessments", []):
            if not re.search(rf"{re.escape(a.get('claim', ''))}.*{a.get('M', {}).get('level')}", report9):
                err(f"{REPORT9}: does not give the mechanism level of {a.get('claim')}")

    # TD-L2-II-B: how much the four local theories share
    lb = reg.get("l2-ii-b", {})
    CLS = [x.get("claim") for x in allA]
    if lb and [t.get("id") for t in lb.get("tasks", [])] != [f"TDL2-{i}" for i in range(21, 31)]:
        err("l2-ii-b: the tasks are not TDL2-21 .. TDL2-30")
    for t in lb.get("tasks", []):
        among(f"l2-ii-b {t.get('id')}", t.get("status"), ["DONE", "PARTIAL", "OPEN"], "task status")
    for x in lb.get("profiles", []):
        w = f"l2-ii-b profile {x.get('ref')}"
        among(w, x.get("kind"), list(lb.get("kinds", {})), "kind")
        refs(w, [x.get("ref")], need=True)
        among(w, x.get("used_by", []), CLS, "claim")
    for k in lb.get("kinds", {}) if lb else []:
        if not any(x.get("kind") == k for x in lb.get("profiles", [])):
            err(f"l2-ii-b profiles: no definition of kind {k}")
    conds = {cl6.get("id"): [c.get("id") for c in v6.get("conditions", [])]}
    for rp in la.get("reports", []):
        conds[rp.get("claim", {}).get("id")] = [c.get("id") for c in rp.get("conditions", [])]
    ecl = list(lb.get("element_classes", {}))
    if lb and sorted(ecl) != ["COMPONENT", "ENVIRONMENT", "INPUT", "OBSERVATION"]:
        err("l2-ii-b: the element classes are not component, environment, input and observation")
    if lb and sorted(x.get("claim") for x in lb.get("elements", [])) != sorted(CLS):
        err("l2-ii-b elements: not every claim")
    for x in lb.get("elements", []):
        w = f"l2-ii-b elements {x.get('claim')}"
        cs = x.get("conditions", {})
        if sorted(cs) != sorted(conds.get(x.get("claim"), [])):
            err(f"{w}: not each condition of the report once")
        for c, k in cs.items():
            among(f"{w} {c}", k, ecl, "element class")
            if k == "OBSERVATION":
                err(f"{w} {c}: an observation is computed, not a condition")
        if not any(k == "COMPONENT" for k in cs.values()):
            err(f"{w}: no component behaviour")
        refs(w, x.get("observation", []), need=True)
        for r in x.get("observation", []):
            if not is_theorem(r):
                err(f"{w}: the observation {r} is not a theorem")
    iv = lb.get("interface_values", {})
    if lb and sorted(x.get("claim") for x in lb.get("interfaces", [])) != sorted(CLS):
        err("l2-ii-b interfaces: not every claim")
    for x in lb.get("interfaces", []):
        w = f"l2-ii-b interface {x.get('claim')}"
        refs(w, [x.get("reader")], need=True)
        among(w, x.get("close"), iv.get("close", []), "close value")
        among(w, x.get("schedule"), iv.get("schedule", []), "schedule value")
        a = next((y for y in allA if y.get("claim") == x.get("claim")), {})
        if x.get("control") is None and a.get("M", {}).get("level") == "M3":
            err(f"{w}: an M3 claim without a control")
    for x in lb.get("differences", []):
        among(f"l2-ii-b {x.get('id')}", x.get("kind"), ["MODEL", "INTERFACE"], "difference kind")
        among(f"l2-ii-b {x.get('id')}", x.get("claims", []), CLS, "claim")
    for x in lb.get("correspondences", []):
        w = f"l2-ii-b {x.get('id')}"
        among(w, x.get("scope"), ["GENERAL", "FIXED_INSTANCE"], "scope")
        refs(w, [x.get("from"), x.get("to"), x.get("ref")], need=True)
        if not is_theorem(x.get("ref", "")):
            err(f"{w}: {x.get('ref')} is not a theorem")
    execs = [x.get("ref") for x in lb.get("profiles", []) if x.get("kind") == "EXECUTION" and x.get("ref") != "CompStream.mstream"]
    for e in execs:
        if lb and not any(c.get("from") == e for c in lb.get("correspondences", [])):
            err(f"l2-ii-b correspondences: the execution {e} has no registered correspondence")
    ABS = {x.get("id"): x for x in lb.get("abstractions", [])}
    for i, x in ABS.items():
        w = f"l2-ii-b {i}"
        among(w, x.get("status"), ["SHARED", "PARTIAL", "MISSING"], "abstraction status")
        refs(w, x.get("refs", []), need=x.get("status") != "MISSING")
        among(w, x.get("used_by", []), CLS, "claim")
        if x.get("status") == "SHARED" and sorted(x.get("used_by", [])) != sorted(CLS):
            err(f"{w}: shared, but not by every claim")
    for x in lb.get("information", []):
        w = f"l2-ii-b {x.get('id')}"
        among(w, x.get("status"), ["RETAINED", "LOST"], "information status")
        if x.get("abstraction") not in ABS:
            err(f"{w}: {x.get('abstraction')} is not an abstraction")
        refs(w, x.get("refs", []))
    if lb and not any(x.get("status") == "LOST" for x in lb.get("information", [])):
        err("l2-ii-b information: nothing lost is registered")
    # TDL2-F10: a count predicate keeps only how the length compares with n
    preds = [i for i, x in ABS.items() if any(r in ("TSL2B.Excess", "TSL2B.Exact") for r in x.get("refs", []))]
    for i in preds:
        if any(r == "CompStream.mstream" for r in ABS[i].get("refs", [])):
            err(f"l2-ii-b {i}: the execution result and the count predicate are one abstraction")
        for x in lb.get("information", []):
            if x.get("abstraction") == i and x.get("status") == "RETAINED":
                err(f"l2-ii-b {x.get('id')}: the count predicate {i} retains nothing but how the length compares with n")
    if lb and not preds:
        err("l2-ii-b: no abstraction for the count predicate")
    # TDL2-F11: where n comes from
    srcs = list(lb.get("count_sources", {}))
    if lb and sorted(srcs) != ["REFERENCE_COUNT", "WRITER_DERIVED"]:
        err("l2-ii-b: the sources of n are not a reference count and a writer-derived count")
    if lb and sorted(x.get("claim") for x in lb.get("counts", [])) != sorted(CLS):
        err("l2-ii-b counts: not every claim")
    sdB = {x.get("claim"): x for x in lb.get("sd", [])}
    for x in lb.get("counts", []):
        w = f"l2-ii-b counts {x.get('claim')}"
        among(w, x.get("source"), srcs, "source of n")
        if not x.get("note", "").strip():
            err(f"{w}: no note")
        if x.get("source") == "WRITER_DERIVED":
            refs(w, x.get("refs", []), need=True)
            if not sdB.get(x.get("claim"), {}).get("via_excess") or not any("excess_refutes" in " ".join(proof_text(vfile("TSL2B") or "", r.split(".")[-1]).split()) for r in x.get("refs", []) if r.startswith("TSL2B.")):
                err(f"{w}: derived from the writer, but not through excess_refutes")
    sdA = {y.get("claim"): [z.get("status") for z in y.get("sd", [])] for y in allA}
    if lb and sorted(x.get("claim") for x in lb.get("sd", [])) != sorted(CLS):
        err("l2-ii-b sd: not every claim")
    for x in lb.get("sd", []):
        w = f"l2-ii-b sd {x.get('claim')}"
        st = sdA.get(x.get("claim"), [])
        if (x.get("status") == "NONE" and st) or (x.get("status") != "NONE" and x.get("status") not in st):
            err(f"{w}: {x.get('status')} is not the SD status of its assessment {st}")
        refs(w, x.get("refs", []), need=x.get("status") in ("SAME_INSTANCE", "SAME_SYSTEM", "SHAPE_ONLY"))
        if x.get("via_excess") and not any(r.startswith("TSL2B.") for r in x.get("refs", [])):
            err(f"{w}: through Excess, but no theorem of TSL2B")
    for x in lb.get("evaluation", []):
        among(f"l2-ii-b {x.get('id')}", x.get("value"), lb.get("evaluation_values", []), "evaluation value")
    if lb and [x.get("id") for x in lb.get("fixes", [])] != [f"TDL2-F{i}" for i in range(10, 14)]:
        err("l2-ii-b: the review fixes are not TDL2-F10 .. TDL2-F13")
    fz = lb.get("freeze", {})
    if lb:
        among("l2-ii-b freeze", fz.get("answer"), ["YES", "NO"], "answer")
        fids = [x.get("id") for x in fz.get("criteria", [])]
        if fids != [f"FZ-{i}" for i in range(1, 6)]:
            err(f"l2-ii-b freeze: the criteria are not FZ-1 .. FZ-5, each once ({', '.join(map(str, fids)) or 'none'})")
        for x in fz.get("criteria", []):
            among(f"l2-ii-b {x.get('id')}", x.get("status"), ["MET", "PARTIAL", "UNMET"], "criterion status")
            refs(f"l2-ii-b {x.get('id')}", x.get("refs", []), need=x.get("status") == "MET")
        if (fz.get("answer") == "YES") != (fids == [f"FZ-{i}" for i in range(1, 6)] and all(x.get("status") == "MET" for x in fz.get("criteria", []))):
            err("l2-ii-b freeze: ready exactly when every criterion is met")
        for i in [t.get("id") for t in lb.get("tasks", [])] + list(ABS) + [x.get("id") for x in lb.get("fixes", []) + lb.get("correspondences", []) + lb.get("missing", []) + lb.get("differences", []) + lb.get("information", []) + lb.get("evaluation", []) + fz.get("criteria", [])] + ["TSL2B.excess_refutes"]:
            if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report11):
                err(f"{REPORT11}: does not name {i}")

    # TD-L2-II-C: a method that can be frozen
    lc = reg.get("l2-ii-c", {})
    if lc and [t.get("id") for t in lc.get("tasks", [])] != [f"TDL2-{i}" for i in range(31, 41)]:
        err("l2-ii-c: the tasks are not TDL2-31 .. TDL2-40")
    for t in lc.get("tasks", []):
        among(f"l2-ii-c {t.get('id')}", t.get("status"), ["DONE", "PARTIAL", "OPEN"], "task status")
    OUTS = list(lc.get("boundary", {}).get("out", {}))
    if lc and (not lc.get("boundary", {}).get("rule", "").strip() or "RESPONSE" not in OUTS):
        err("l2-ii-c boundary: the request-direction rule or its exclusions are missing")
    tgA = {y.get("claim"): {t.get("part"): t.get("result") for t in y.get("targets", [])} for y in allA}
    if lc and sorted(x.get("claim") for x in lc.get("scope", [])) != sorted(CLS):
        err("l2-ii-c scope: not every claim")
    for x in lc.get("scope", []):
        w = f"l2-ii-c scope {x.get('claim')}"
        tg = tgA.get(x.get("claim"), {})
        if sorted(x.get("parts", {})) != sorted(tg):
            err(f"{w}: not each part of the claim once")
        # F15: the scope is fixed by the boundary rule alone; inside it a
        # part may be explained, partly explained or uncovered, the last two
        # with a registered reason
        EXP = {v: k for k, vs in lc.get("explanation", {}).items() for v in vs.split(" 或 ")}
        rsn = x.get("reasons", {})
        for pt, v in x.get("parts", {}).items():
            among(f"{w} {pt}", v, ["IN"] + OUTS, "scope value")
            ex = EXP.get(tg.get(pt))
            if ex is None:
                err(f"{w} {pt}: the result {tg.get(pt)} has no explanation class")
            if v != "IN" and ex != "UNCOVERED":
                err(f"{w} {pt}: outside the request direction, but TD claims to explain it")
            if v == "IN" and ex in ("PARTIAL", "UNCOVERED") and not str(rsn.get(pt, "")).strip():
                err(f"{w} {pt}: inside the request direction and {ex.lower()}, without a registered reason")
        for pt in rsn:
            if x.get("parts", {}).get(pt) != "IN" or EXP.get(tg.get(pt)) == "EXPLAINED":
                err(f"{w} {pt}: a reason for a part that is outside the scope or explained")
    WR = {x.get("id"): x for x in lc.get("writers", [])}
    wcl = sorted(c for x in WR.values() for c in x.get("claims", []))
    if lc and wcl != sorted(CLS):
        err("l2-ii-c writers: not each claim once")
    for i, x in WR.items():
        w = f"l2-ii-c {i}"
        among(w, x.get("output"), list(lc.get("writer_outputs", {})), "writer output")
        among(w, x.get("origin"), list(lc.get("writer_origins", {})), "writer origin")
        if (x.get("origin") == "ABSENT") != (x.get("ref") is None) or (x.get("origin") == "ABSENT") != (x.get("output") == "NONE"):
            err(f"{w}: absent exactly when there is no writer and no output")
        if x.get("ref"):
            refs(w, [x.get("ref")], need=True)
    wa = lc.get("writer_abstraction", {})
    if lc:
        refs("l2-ii-c writer abstraction", [wa.get("candidate", "")], need=True)
        qcl = sorted(c for x in WR.values() if x.get("output") == "QWRITE" for c in x.get("claims", []))
        if sorted(wa.get("covers", [])) != qcl:
            err("l2-ii-c writer abstraction: covers is not the claims whose writer outputs a qwrite")
        if sorted(list(wa.get("covers", [])) + list(wa.get("not_covered", {}))) != sorted(CLS):
            err("l2-ii-c writer abstraction: not every claim covered or explained")
    cntB = {x.get("claim"): x.get("source") for x in lb.get("counts", [])}
    OK_ = list(lc.get("observation_kinds", {}))
    if lc and sorted(x.get("claim") for x in lc.get("observations", [])) != sorted(CLS):
        err("l2-ii-c observations: not every claim")
    for x in lc.get("observations", []):
        w = f"l2-ii-c observation {x.get('claim')}"
        among(w, x.get("kind"), OK_, "observation kind")
        refs(w, x.get("refs", []), need=True)
        want = {"WRITER_GROUNDED": "WRITER_DERIVED", "REFERENCE": "REFERENCE_COUNT"}.get(x.get("kind"))
        if cntB.get(x.get("claim")) != want:
            err(f"{w}: {x.get('kind')}, but the source of n is {cntB.get(x.get('claim'))}")
        wr = WR.get(x.get("writer"), {})
        if x.get("claim") not in wr.get("claims", []):
            err(f"{w}: {x.get('writer')} is not its writer")
        if x.get("kind") == "WRITER_GROUNDED" and wr.get("output") != "QWRITE":
            err(f"{w}: grounded in the writer, but the writer does not output a qwrite")
    IRS = [r.get("id") for r in lc.get("rules", [])]
    if lc and IRS != [f"IR-{i}" for i in range(1, 8)]:
        err("l2-ii-c: the instantiation rules are not IR-1 .. IR-7")
    for x in lc.get("adjustments", []):
        w = f"l2-ii-c {x.get('id')}"
        among(w, x.get("cls"), list(lc.get("adjustment_classes", {})), "adjustment class")
        among(w, x.get("when"), list(lc.get("adjustment_when", {})), "adjustment time")
        among(w, x.get("claims", []), CLS, "claim")
    ir7 = next((r for r in lc.get("rules", []) if r.get("id") == "IR-7"), {})
    PA, PV = list(lc.get("phase_actions", {})), list(lc.get("phase_values", {}))
    if lc:
        # F17: two phases for IR-7
        among("l2-ii-c", lc.get("phase"), ["DEVELOPMENT", "FROZEN"], "phase")
        ph = ir7.get("phases", {})
        if sorted(ph) != sorted(PA) or not PA:
            err("l2-ii-c IR-7: not each action once in the phases")
        for a, v in ph.items():
            if sorted(v) != ["DEVELOPMENT", "FROZEN"]:
                err(f"l2-ii-c IR-7 {a}: not the two phases")
            among(f"l2-ii-c IR-7 {a}", list(v.values()), PV, "permission")
        for a in ["MODEL_DEFINITION", "DEFAULT_RULE"]:
            if ph.get(a, {}).get("FROZEN") != "FORBIDDEN":
                err(f"l2-ii-c IR-7 {a}: allowed in the frozen evaluation phase")
        if ph.get("POST_RESULT_RECHOICE", {}).get("FROZEN") not in ("FORBIDDEN", "NOT_COUNTED"):
            err("l2-ii-c IR-7: a choice after the result counts in the frozen evaluation phase")
        for a in ["PREREGISTERED_INSTANCE", "PREREGISTERED_CONTRAST"]:
            if ph.get(a, {}).get("FROZEN") != "ALLOWED":
                err(f"l2-ii-c IR-7 {a}: not allowed in the frozen evaluation phase")
    for i, x in WR.items():
        if x.get("origin") == "HANDWRITTEN" and not any(a.get("cls") == "MODEL_CHANGE" and x.get("ref", "").split(".")[-1] in a.get("what", "") for a in lc.get("adjustments", [])):
            err(f"l2-ii-c {i}: a hand-written writer without its model change")
    RV, DB = lc.get("retrospective_values", []), list(lc.get("decided_by", {}))
    if lc and sorted(x.get("claim") for x in lc.get("retrospective", [])) != sorted(CLS):
        err("l2-ii-c retrospective: not every claim")
    fr = {}
    for x in lc.get("retrospective", []):
        w = f"l2-ii-c retrospective {x.get('claim')}"
        rs = x.get("results", {})
        if list(rs) != IRS:
            err(f"{w}: not each rule once, in order")
        for k, v in rs.items():
            among(f"{w} {k}", v.get("value"), RV, "result")
            among(f"{w} {k}", v.get("decided"), DB, "decided by")
            if (v.get("value") == "NA") != (v.get("decided") == "NA"):
                err(f"{w} {k}: not applicable in one field only")
            if (k == "IR-7") != (v.get("decided") == "CONSTRAINT"):
                err(f"{w} {k}: only IR-7 is a constraint")
            if not v.get("note", "").strip():
                err(f"{w} {k}: no note")
        ds = [v.get("decided") for v in rs.values()]
        fr[x.get("claim")] = freedom(ds)
    nas = {cl6.get("id"): len(v6.get("assumptions", []))}
    for rp in la.get("reports", []):
        nas[rp.get("claim", {}).get("id")] = len(rp.get("assumptions", []))
    for x in lc.get("freedom", []):
        w = f"l2-ii-c freedom {x.get('claim')}"
        got = dict(fr.get(x.get("claim"), {}), assumptions=nas.get(x.get("claim")))
        for k, v in got.items():
            if x.get(k) != v:
                err(f"{w}: {k} is {x.get(k)}, the retrospective and the report give {v}")
    if lc:
        T = {k: sum(f.get(k, 0) for f in fr.values()) for k in FREEDOM_KEYS}
        e1 = next((e for e in lc.get("evaluation", []) if e.get("aspect") == "FREEDOM"), {})
        if any(str(v) not in e1.get("text", "") for v in T.values()):
            err(f"l2-ii-c freedom: the evaluation does not give the counts {T}")
        fz2 = lc.get("freeze", {})
        among("l2-ii-c freeze", fz2.get("answer"), ["YES", "NO"], "answer")
        f2 = freeze_check("l2-ii-c", fz2, lambda x: x.get("id") != "FZ-5")
        srcs_ = {x.get("id") for x in lb.get("missing", [])} | {x.get("id") for x in wa.get("limits", [])} | set(f2)
        for h in lc.get("handoff", []):
            if h.get("from") not in srcs_:
                err(f"l2-ii-c {h.get('id')}: {h.get('from')} is not a registered gap")
        if {x.get("id") for x in lb.get("missing", [])} - {h.get("from") for h in lc.get("handoff", [])}:
            err("l2-ii-c handoff: not every missing correspondence of TD-L2-II-B goes to SC")
        for i in [t.get("id") for t in lc.get("tasks", [])] + IRS + list(WR) + [x.get("id") for x in lc.get("adjustments", []) + lc.get("evaluation", []) + lc.get("handoff", []) + wa.get("limits", [])] + f2:
            if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report12):
                err(f"{REPORT12}: does not name {i}")

    # TD-L2-II-D: the candidate freeze specification
    ld = reg.get("l2-ii-d", {})
    if ld and [t.get("id") for t in ld.get("tasks", [])] != [f"TDL2-{i}" for i in range(41, 51)]:
        err("l2-ii-d: the tasks are not TDL2-41 .. TDL2-50")
    for t in ld.get("tasks", []):
        among(f"l2-ii-d {t.get('id')}", t.get("status"), ["DONE", "PARTIAL", "OPEN"], "task status")
    if ld and [f.get("id") for f in ld.get("fixes", [])] != [f"F{i}" for i in range(14, 21)]:
        err("l2-ii-d: the fixes are not F14 .. F20")
    LV, RL = list(ld.get("evidence_levels", {})), list(ld.get("roles", {}))
    CAT = {}
    for x in ld.get("catalog", []):
        w = f"l2-ii-d {x.get('id')}"
        if x.get("id") in CAT:
            err(f"{w}: listed twice")
        CAT[x.get("id")] = x
        among(w, x.get("role"), RL, "role")
        among(w, x.get("evidence"), LV, "evidence level")
        among(w, x.get("status"), ["CANDIDATE", "WITNESS"], "catalog status")
        refs(w, [x.get("ref", "")], need=True)
        for k in ["domain", "input", "output"]:
            if not str(x.get(k) or "").strip():
                err(f"{w}: no {k}")
        if (x.get("status") == "WITNESS") != (x.get("evidence") == "WITNESS"):
            err(f"{w}: a witness exactly when its evidence level is WITNESS")
        if x.get("status") == "WITNESS" and x.get("params"):
            err(f"{w}: a fixed witness with parameters")
    # TDL2-43: the writers of TD-L2-II-C are in the catalog, hand-written ones as witnesses
    cref = {x.get("ref"): x for x in CAT.values()}
    for i, x in WR.items():
        if x.get("ref") and ld:
            y = cref.get(x.get("ref"))
            if y is None:
                err(f"l2-ii-d catalog: the writer {x.get('ref')} ({i}) is not listed")
            elif (x.get("origin") == "HANDWRITTEN") != (y.get("status") == "WITNESS"):
                err(f"l2-ii-d {y.get('id')}: {x.get('origin')} in TD-L2-II-C, {y.get('status')} here")
    for x in ld.get("witnesses", []):
        refs(f"l2-ii-d witness {x.get('ref')}", [x.get("ref", "")], need=True)
        among(f"l2-ii-d witness {x.get('ref')}", x.get("claim"), CLS, "claim")
        if cref.get(x.get("ref"), {}).get("status") == "CANDIDATE":
            err(f"l2-ii-d witness {x.get('ref')}: also a candidate definition")
    # TDL2-44: parameters
    PAR = {}
    for x in ld.get("parameters", []):
        w = f"l2-ii-d {x.get('id')}"
        if x.get("id") in PAR:
            err(f"{w}: listed twice")
        PAR[x.get("id")] = x
        if CAT.get(x.get("of"), {}).get("status") != "CANDIDATE":
            err(f"{w}: {x.get('of')} is not a candidate definition")
        if not str(x.get("space") or "").strip() or not str(x.get("basis") or "").strip():
            err(f"{w}: no space or no basis")
        among(w, x.get("rule"), [f"IR-{i}" for i in range(1, 8)], "rule")
        if x.get("default") is None and x.get("rule") not in ("IR-2", "IR-5"):
            err(f"{w}: no default, but not fixed by evidence (IR-2) or by the count rule (IR-5)")
        # F18: the case of PR-4 follows from the basis kind and the finiteness alone
        among(w, x.get("basis_kind"), list(ld.get("basis_kinds", {})), "basis kind")
        if not isinstance(x.get("finite"), bool):
            err(f"{w}: finite is not true or false")
        bk = x.get("basis_kind")
        want = "PC-1" if bk in ("DOCUMENTED", "SPEC", "RULE") else "PC-2" if bk == "THEOREM" else "PC-3" if x.get("finite") else "PC-4"
        if x.get("pr4") != want:
            err(f"{w}: PR-4 case {x.get('pr4')}, the basis kind and the space give {want}")
        if bk == "THEOREM":
            refs(w, [x["theorem"]] if x.get("theorem") else [], need=True)
        if bk == "EVIDENCE" and x.get("rule") != "IR-2":
            err(f"{w}: fixed by evidence, but not by IR-2")
        if bk in ("DOCUMENTED", "SPEC", "RULE", "THEOREM") and x.get("default") is None and x.get("rule") != "IR-5":
            err(f"{w}: a basis for a default, but no default")
    for i, x in CAT.items():
        for pa in x.get("params", []):
            if pa not in PAR:
                err(f"l2-ii-d {i}: {pa} is not a registered parameter")
    for i, x in PAR.items():
        if i not in CAT.get(x.get("of"), {}).get("params", []):
            err(f"l2-ii-d {i}: not among the parameters of {x.get('of')}")
    # TDL2-45: principles and outcomes
    OUTC, MK = list(ld.get("outcomes", {})), list(ld.get("missing_kinds", {}))
    if ld and sorted(OUTC) != ["INSTANTIATED", "UNDERDETERMINED"]:
        err("l2-ii-d outcomes: not INSTANTIATED and UNDERDETERMINED")
    PRS = [x.get("id") for x in ld.get("principles", [])]
    if ld and PRS != [f"PR-{i}" for i in range(1, len(PRS) + 1)]:
        err("l2-ii-d principles: not numbered PR-1 .. in order")
    cases = {x.get("case") for x in ld.get("principles", [])}
    for k in ["INSUFFICIENT", "CONFLICT", "MULTIPLE_MODELS", "NO_WRITER"]:
        if ld and k not in cases:
            err(f"l2-ii-d principles: no principle for {k}")
    # F18: the five cases of PR-4 and what PR-2 .. PR-4 compare
    if ld:
        pcs = ld.get("pr4_cases", [])
        if [x.get("id") for x in pcs] != [f"PC-{i}" for i in range(1, 6)]:
            err("l2-ii-d pr4_cases: not PC-1 .. PC-5")
        for x in pcs:
            among(f"l2-ii-d {x.get('id')}", x.get("outcome"), OUTC, "outcome")
            if x.get("outcome") == "UNDERDETERMINED":
                among(f"l2-ii-d {x.get('id')}", x.get("missing"), MK, "missing kind")
            else:
                among(f"l2-ii-d {x.get('id')}", x.get("decided"), DB, "decided by")
        cmp_ = ld.get("comparison", {})
        if cmp_.get("applies_to") != ["PR-2", "PR-3", "PR-4"] or not str(cmp_.get("observation", "")).strip():
            err("l2-ii-d comparison: not the observation that PR-2 .. PR-4 compare")
    # TDL2-46: permissions follow IR-7
    if ld:
        el = [x.get("rule") for x in ld.get("permissions", {}).get("elements", [])]
        if el != [f"IR-{i}" for i in range(1, 7)]:
            err("l2-ii-d permissions: not IR-1 .. IR-6, each once")
        for x in ld.get("permissions", {}).get("elements", []):
            if not str(x.get("DEVELOPMENT", "")).strip() or not str(x.get("FROZEN", "")).strip():
                err(f"l2-ii-d permissions {x.get('rule')}: not both phases")
        if not ir7.get("phases"):
            err("l2-ii-d permissions: IR-7 of TD-L2-II-C has no phases")
    # TDL2-47: recheck under the frozen rules
    DBD = DB + ["OPEN"]
    if ld and sorted(x.get("claim") for x in ld.get("recheck", [])) != sorted(CLS):
        err("l2-ii-d recheck: not every claim")
    sdA = {y.get("claim"): [s_.get("status") for s_ in y.get("sd", [])] for y in allA}
    SDO = list(reg.get("l2-r1", {}).get("sd_status", {}))
    frz = {}
    for x in ld.get("recheck", []):
        w = f"l2-ii-d recheck {x.get('claim')}"
        el = x.get("elements", {})
        if list(el) != [f"IR-{i}" for i in range(1, 7)]:
            err(f"{w}: not IR-1 .. IR-6, in order")
        for k, v in el.items():
            among(f"{w} {k}", v.get("decided"), DBD, "decided by")
            if v.get("decided") == "CONSTRAINT":
                err(f"{w} {k}: only IR-7 is a constraint")
            if not str(v.get("note", "")).strip():
                err(f"{w} {k}: no note")
        opn = [k for k, v in el.items() if v.get("decided") == "OPEN"]
        among(w, x.get("outcome"), OUTC, "outcome")
        if (x.get("outcome") == "UNDERDETERMINED") != bool(opn):
            err(f"{w}: UNDERDETERMINED exactly when an element is open, here {opn}")
        if (x.get("outcome") == "UNDERDETERMINED") != bool(x.get("missing")):
            err(f"{w}: UNDERDETERMINED without the missing evidence, or missing evidence on an instantiated claim")
        among(w, x.get("missing", []), MK, "missing kind")
        wr_ = x.get("writer")
        d1 = el.get("IR-1", {}).get("decided")
        if wr_ == "OPEN":
            if d1 != "OPEN":
                err(f"{w}: the writer is open, but IR-1 is {d1}")
        elif wr_ == "NOT_APPLICABLE":
            if d1 != "NA":
                err(f"{w}: no writer, but IR-1 is {d1}")
            lim = ld.get("sd_limits", {}).get("NOT_APPLICABLE")
            if x.get("sd_limit") != lim or lim not in SDO:
                err(f"{w}: no writer, but the SD rating is not limited to {lim}")
            elif any(SDO.index(s_) < SDO.index(lim) for s_ in sdA.get(x.get("claim"), []) if s_ in SDO):
                err(f"{w}: the SD rating is above the limit {lim} for a claim without a writer")
        elif CAT.get(wr_, {}).get("status") != "CANDIDATE" or CAT.get(wr_, {}).get("role") != "WRITER":
            err(f"{w}: the writer {wr_} is not a candidate writer of the catalog")
        refs(w, x.get("refs", []))
        frz[x.get("claim")] = dict(freedom([v.get("decided") for v in el.values()]), open=len(opn))
    # TDL2-48: freedom, development and frozen
    for x in ld.get("freedom", []):
        w = f"l2-ii-d freedom {x.get('claim')}"
        dv = {k: v for k, v in fr.get(x.get("claim"), {}).items()}
        for k, v in dv.items():
            if x.get("development", {}).get(k) != v:
                err(f"{w}: development {k} is {x.get('development', {}).get(k)}, TD-L2-II-C gives {v}")
        for k, v in frz.get(x.get("claim"), {}).items():
            if x.get("frozen", {}).get(k) != v:
                err(f"{w}: frozen {k} is {x.get('frozen', {}).get(k)}, the recheck gives {v}")
    if ld:
        if sorted(x.get("claim") for x in ld.get("freedom", [])) != sorted(CLS):
            err("l2-ii-d freedom: not every claim")
        TF = {k: sum(f.get(k, 0) for f in frz.values()) for k in FREEDOM_KEYS + ["open"]}
        for k in ["choices", "by_researcher", "by_hypothesis", "open"]:
            if str(TF[k]) not in ld.get("freedom_summary", ""):
                err(f"l2-ii-d freedom: the summary does not give the frozen {k} {TF[k]}")
    # TDL2-49: the specification lists exactly the candidates, parameters, rules and principles
    sp = ld.get("spec", {})
    if ld:
        if sorted(sp.get("components", [])) != sorted(i for i, x in CAT.items() if x.get("status") == "CANDIDATE"):
            err("l2-ii-d spec: the components are not the candidate definitions")
        if sorted(sp.get("parameters", [])) != sorted(PAR):
            err("l2-ii-d spec: the parameters are not the registered ones")
        if sp.get("rules") != IRS:
            err("l2-ii-d spec: the rules are not IR-1 .. IR-7")
        if sp.get("principles") != PRS:
            err("l2-ii-d spec: the principles are not the registered ones")
        if sorted(sp.get("outcomes", [])) != sorted(OUTC):
            err("l2-ii-d spec: the outcomes are not the registered ones")
        if not sp.get("limits"):
            err("l2-ii-d spec: no limits")
    # TDL2-50: freeze with roles
    fzd = ld.get("freeze", {})
    if ld:
        f3 = freeze_check("l2-ii-d", fzd, lambda x: x.get("id") != "FZ-5")
        c3 = next((x for x in fzd.get("criteria", []) if x.get("id") == "FZ-3"), {})
        if c3.get("status") == "MET":
            bad = [x.get("claim") for x in ld.get("recheck", []) if x.get("writer") not in ("OPEN", "NOT_APPLICABLE") and CAT.get(x.get("writer"), {}).get("status") != "CANDIDATE"]
            if bad:
                err(f"l2-ii-d FZ-3: met, but the writer of {bad} is not chosen from the candidates")
        if fzd.get("answer") == "YES" and any(x.get("blocking") for x in ld.get("open_issues", [])):
            err("l2-ii-d freeze: YES with a blocking open issue")
        hs = set(ld.get("handoff", {}).get("SC", []))
        if hs != {h.get("id") for h in lc.get("handoff", [])}:
            err("l2-ii-d handoff: not every handoff of TD-L2-II-C goes to SC")
        names = [t.get("id") for t in ld.get("tasks", [])] + [f.get("id") for f in ld.get("fixes", [])] + list(CAT) + list(PAR) + PRS + f3 + [x.get("id") for x in ld.get("open_issues", [])] + list(MK) + [sp.get("name", "")]
        for i in names:
            if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report13):
                err(f"{REPORT13}: does not name {i}")

    # TDL2-F20: the freeze manifest of TD-Σ-L2-C1
    mf = reg.get("c1/manifest", {})
    if ld:
        among("c1 manifest", mf.get("status"), ["APPROVED", "FROZEN"], "manifest status")
        if mf.get("name") != sp.get("name"):
            err(f"c1 manifest: the name is {mf.get('name')}, the specification is {sp.get('name')}")
        bl_ = mf.get("baseline", {})
        cm = bl_.get("commit")
        if mf.get("status") == "FROZEN" and not (isinstance(cm, str) and re.fullmatch(r"[0-9a-f]{40}", cm)):
            err("c1 manifest: frozen without the full commit of its baseline")
        if mf.get("status") == "APPROVED" and cm is not None:
            err("c1 manifest: a baseline commit before the freeze")
        got = c1_hashes(reg)
        for k in ["components", "theorems", "sections"]:
            have = mf.get(k, {})
            if sorted(have) != sorted(got[k]):
                err(f"c1 manifest: the {k} are not " + ", ".join(sorted(got[k])))
            for i, v in got[k].items():
                if i in have and have[i] != v:
                    err(f"c1 manifest: {i} changed since the freeze; a change of the candidate is a new version (C2), see migration")
        for x in got["components"].values():
            if x["sha256"] == sha(""):
                err(f"c1 manifest: no source text for {x['ref']}")
        dev = mf.get("development_set", {})
        if sorted(dev.get("claims", [])) != sorted(CLS):
            err("c1 manifest: the development set is not the four claims")
        srcs = {f.get("source") for f in v6.get("facts", [])} | {f.get("source") for r in la.get("reports", []) for f in r.get("facts", [])}
        if sorted(dev.get("sources", [])) != sorted(srcs):
            err(f"c1 manifest: the development sources are not {sorted(srcs)}")
        if not mf.get("independent_material") or not mf.get("migration"):
            err("c1 manifest: no rule for the independent material or for the migration")

    # Σ-P1: case ids only in the historical correspondence
    for n in FILES:
        if n == "historical-correspondence":
            continue
        for m in sorted(set(CASE.findall(json.dumps(reg[n], ensure_ascii=False)))):
            err(f"{n}.json: names the case {m}")
    for name, text in [(REPORT, report), (TEMPLATE, template), (REPORT2, report2), (REPORT3, report3), (REPORT4, report4), (REPORT5, report5), (REPORT6, report6), (REPORT7, report7), (REPORT8, report8), (REPORT9, report9), (REPORT10, report10), (REPORT11, report11), (REPORT12, report12), (REPORT13, report13)]:
        for m in sorted(set(CASE.findall(text))):
            err(f"{name}: names the case {m}")

    # no scores
    def keys(o, path):
        if isinstance(o, dict):
            for k, v in o.items():
                if SCORE_KEYS.search(k):
                    err(f"{path}: the key {k} is a score (LV-2)")
                keys(v, f"{path}.{k}")
        elif isinstance(o, list):
            for v in o:
                keys(v, path)
    for n in FILES:
        keys(reg[n], n)

    # the report names every id and task; the template has its sections
    for i in list(ids) + TASKS + LEVELS + ["Σ-P1", "Σ-P2", "Σ-P3"] + rqs:
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", report):
            err(f"{REPORT}: does not name {i}")
    for s in TEMPLATE_SECTIONS:
        if not re.search(rf"^## \d+\. {re.escape(s)}$", template, re.M):
            err(f"{TEMPLATE}: section {s} is missing")
    return errs


FREEDOM_KEYS = ["choices", "by_fact", "by_hypothesis", "by_derived", "by_default", "by_researcher", "repeatable", "independent"]


def freedom(ds):
    """F14: the freedom counts of one claim from the decided-by values of its
    rules.  A choice fixed by a hypothesis is repeatable, not independent;
    an element the frozen rules leave open (OPEN) is not a choice."""
    f = {"choices": sum(1 for d in ds if d not in ("CONSTRAINT", "NA", "OPEN"))}
    for k in ["FACT", "HYPOTHESIS", "DERIVED", "DEFAULT", "RESEARCHER"]:
        f["by_" + k.lower()] = ds.count(k)
    f["repeatable"] = f["choices"] - f["by_researcher"]
    f["independent"] = f["by_fact"] + f["by_derived"] + f["by_default"]
    return f


def summary(reg):
    th, hc, rl, ob = reg["theories"], reg["historical-correspondence"], reg["relations"], reg["obligations"]
    out = []
    by = {}
    for x in th["theories"]:
        by.setdefault(x["asset_class"], []).append(x["theory_id"])
    for k, v in by.items():
        out.append(f"{k}: {len(v)} ({', '.join(v)})")
    rs = {}
    for r in rl["relations"]:
        rs[r["status"]] = rs.get(r["status"], 0) + 1
    out.append(f"relations: {len(rl['relations'])} {rs}")
    out.append(f"domains: {len(rl['domains'])}; obligations: {len(ob['obligations'])}")
    for c in hc["classes"]:
        k = c["eval_counts"]
        out.append(f"{c['id']}: {k['phenomena']} phenomena; " +
                   " ".join(f"{h} {c['levels'][h]['status']}" for h in LEVELS))
    return out


IVBOTH = None


def isnat(n):
    """A JSON number that is a natural number: not a boolean (TDS-F30)."""
    return isinstance(n, int) and not isinstance(n, bool) and n >= 0


def main():
    global IVBOTH
    if "--ivboth" in sys.argv:
        IVBOTH = sys.argv[sys.argv.index("--ivboth") + 1]
    reg, template, report, report2, report3, report4, report5, report6, report7, report8, report9, report10, report11, report12, report13 = load()
    if "--freeze-c1" in sys.argv:
        # TDL2-F20: record the hashes of TD-Σ-L2-C1; refused once frozen
        mf = reg["c1/manifest"]
        if mf.get("status") == "FROZEN":
            sys.exit("check-td-sigma: TD-Σ-L2-C1 is frozen; a change is a new version (C2)")
        mf.update(c1_hashes(reg))
        with open(os.path.join(REPO, DIR, "c1", "manifest.json"), "w", encoding="utf-8") as f:
            f.write(json.dumps(mf, ensure_ascii=False, indent=1) + "\n")
        return print(f"check-td-sigma: recorded {len(mf['components'])} definitions, {len(mf['theorems'])} theorems and {len(mf['sections'])} sections of {mf['name']}")
    errs = check(reg, template, report, report2, report3, report4, report5, report6, report7, report8, report9, report10, report11, report12, report13)
    if "--report" in sys.argv:
        print("\n".join(summary(reg)))
    for e in errs:
        print("error:", e)
    print(f"check-td-sigma: {len(errs)} error(s)")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
