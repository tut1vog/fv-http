#!/usr/bin/env python3
"""EV（Empirical Validation）证据文件的一致性检查（EV09）。

检查 evidence/ev/ 下的五个数据文件与冻结清单，规则见 docs/ev-protocol.md 第 7 节：

  1. 标识唯一，引用完整（来源、案例、事实、对照、主张、定理名）；
  2. 事实基准只引用外部来源，陈述中不出现 fv-http 的定义名与判定词；
  3. 历史版本与模型版本不一致、又没有桥接证据时，关于历史实现的结论只能是
     UNKNOWN 或 OUT_OF_SCOPE；
  4. 每条结论都有证据引用；UNKNOWN 必须写明缺少什么证据；
  5. 创新类别与证据等级一致（EMPIRICAL 需要第三方确认，THEORETICAL 需要 M 级
     与优先性核查记录，等等）；
  6. 五维可信基未全部 Established 的结论不能标为无条件实现保证；
  7. 冻结的文件与已冻结的评价轮次没有被修改或删除；
  8. docs/ev-v1.md 中的汇总表与数据一致（--write-summary 重新生成）。

EV-II（docs/ev-protocol-v2.md）另加：
  9. 来源与主张按条目冻结，主张改变须以新标识登记（supersedes），每轮登记
     所评价主张的哈希快照（EV-F01）；
 10. 每一轮登记四维独立性；annotator、evaluator 不是 yes 时不能有 EMPIRICAL（EV-F02）；
 11. theorems.json：第二轮起引用的每条定理都要有量词、前提与实例化范围的登记（EV14）；
 12. remediation.json：R1–R4 不自动升级，R2 需要定理与非空真记录，R3 需要版本一致或
     桥接证据（EV11–EV19）；docs/ev-v2.md 的汇总块与数据一致。

EV-III（docs/ev-protocol-v3.md）另加：
 13. facts-3.json 的外部知识基准：每条事实标 lit.kind，关系另标 relation 与 math_level；
 14. contributions.json：形式引用已登记范围，对应强度，N0–N4 的最低证据，N4 需要外部审阅；
 15. v3 轮次的创新类别与贡献的 N 等级一致；
 16. EV-F03：theorems.json、remediation.json、contributions.json 按条目冻结；EV-F04：R2、R3、R4
     分别评价，不比较高低，系统保证由 min 组合得到；docs/ev-v3.md 的汇总块与数据一致。

EV-IV（docs/ev-protocol-v4.md）另加：
 17. implementation.json：层、依赖边、合同统计（与 nginx 的 tsv 一致）、路径上有非内核边时组合层
     不得 ESTABLISHED；整文件冻结；
 18. EV-F06：R3 = min(R3a, R3b, R3c, R3d)，R3 至少 CONDITIONAL 时须登记四个维度；
 19. 来源可以 supersedes 旧来源；
 20. docs/ev-v4.md 的汇总块与数据一致。

用法：
  python3 scripts/check-ev.py                 # 检查
  python3 scripts/check-ev.py --write-summary # 重新生成 docs/ev-v1.md 的汇总块
  python3 scripts/check-ev.py --freeze        # 把尚未登记的冻结项写入 freeze.json（不改已有项）
"""

import hashlib
import json
import os
import re
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
EV = os.path.join(ROOT, "evidence", "ev")
THEORIES = os.path.join(ROOT, "theories")
REPORT = os.path.join(ROOT, "docs", "ev-v1.md")
REPORT2 = os.path.join(ROOT, "docs", "ev-v2.md")
REPORT3 = os.path.join(ROOT, "docs", "ev-v3.md")
REPORT4 = os.path.join(ROOT, "docs", "ev-v4.md")
NGX = os.path.join(ROOT, "implementations", "nginx")


def frozen_files():
    out = []
    for rel in ["docs/ev-protocol.md", "docs/ev-protocol-v2.md", "docs/ev-protocol-v3.md", "docs/ev-protocol-v4.md"]:
        if os.path.exists(os.path.join(ROOT, rel)):
            out.append(rel)
    for name in sorted(os.listdir(EV)):
        if re.fullmatch(r"(facts|controls|implementation)(-\d+)?\.json", name):
            out.append("evidence/ev/" + name)
    return out


INDEP_DIMS = ["material", "sample_not_in_design", "annotator", "evaluator"]
INDEP_VALUES = ["yes", "partial", "no", "unverified"]
LAYER_STATUS = ["ESTABLISHED", "CONDITIONAL", "UNKNOWN", "NONE", "NA"]
LAYER_RANK = {"ESTABLISHED": 3, "CONDITIONAL": 2, "UNKNOWN": 1, "NONE": 0, "NA": 0}
STMT_CLASS = ["version", "behaviour", "local_property", "system_guarantee"]
SUFF = ["SUFFICIENT_IN_MODEL", "NOT_SUFFICIENT", "UNKNOWN", "NA"]
THM_SCOPE = ["general", "instance", "witness"]
LIT_KIND = ["principle", "relation"]
LIT_REL = ["implies", "equivalent", "independent", "strict", "decomposes", "unifies"]
LIT_MATH = ["mathematical", "natural_language"]
CT_REL = ["equivalence", "implication", "strict_inclusion", "independence", "decomposition",
          "characterization", "conservative_extension"]
NLEVELS = ["N0", "N1", "N2", "N3", "N4", "NA"]
N_TO_NOVELTY = {"N0": "KNOWN", "N1": "FORMALIZED", "N2": "EXPLANATORY", "N3": "THEORETICAL",
                "N4": "THEORETICAL", "NA": "UNASSESSED"}


def thm_key(t):
    return t.get("ref", "") + (f"@{t['rev']}" if t.get("rev") else "")


def compose(*vals):
    """EV-F04: a system guarantee is the weakest of the layers it needs."""
    order = ["NONE", "UNKNOWN", "CONDITIONAL", "ESTABLISHED"]
    vs = ["NONE" if v == "NA" else v for v in vals]
    return min(vs, key=lambda v: order.index(v) if v in order else 0)

VERDICTS = ["SUPPORTED", "REFUTED", "UNKNOWN", "OUT_OF_SCOPE"]
NOVELTY = ["KNOWN", "FORMALIZED", "EXPLANATORY", "THEORETICAL", "EMPIRICAL", "UNASSESSED"]
LEVELS = ["M", "C", "I", "U"]
STATUSES = ["Established", "Assumed", "Supported", "OpenS", "NA"]
DIMS = ["logic", "adequacy", "refine", "evidence", "deploy"]
ORIGINS = ["formal", "vendor", "researcher", "inferred"]
SUBJECTS = ["framework", "sd_definition", "current_model", "historical_impl", "fix", "implementation_proof"]
EDGE_KINDS = ["kernel", "source_scan", "shared_source", "manual", "premise"]
R3_PARTS = ["R3a", "R3b", "R3c", "R3d"]
ALIGN = ["same", "different", "unknown", "n/a", "bridged"]
GUARANTEES = ["none", "model_only", "conditional_impl", "unconditional_impl"]
EXPECTED = ["normal", "not_boundary_problem", "boundary_problem", "undetermined", "out_of_scope"]
SD_READING = ["BV", "not_BV", "U", "n/a"]
SD_STRENGTH = ["machine", "composed", "interpretive"]

# Words that tie a statement to fv-http's own definitions or verdicts.  A fact
# statement must be readable without them (EV-P3 in docs/ev-protocol.md).
FORBIDDEN = [
    "Hidden", "Overread", "DupRead", "BoundaryViolation", "HopSI", "Exclusive",
    "WellAnchored", "MsgViolation", "Desync", "SD", "DA", "profile", "Profile",
    "fv-http", "走私", "偏差", "见证", "边界违反",
]

errors = []


def err(msg):
    errors.append(msg)


def load(name):
    path = os.path.join(EV, name)
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError) as e:
        err(f"{name}: cannot read ({e})")
        return {}


def sha256_file(rel):
    with open(os.path.join(ROOT, rel), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def sha256_obj(obj):
    data = json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


_decl_cache = {}


def formal_exists(ref):
    """Module.name must be declared in theories/Module.v."""
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*\.[A-Za-z_][A-Za-z0-9_']*", ref):
        return False
    mod, name = ref.split(".", 1)
    path = os.path.join(THEORIES, mod + ".v")
    if not os.path.exists(path):
        path = _impl_index().get(mod, path)
    if path not in _decl_cache:
        try:
            with open(path, encoding="utf-8") as f:
                _decl_cache[path] = f.read()
        except OSError:
            _decl_cache[path] = None
    src = _decl_cache[path]
    if src is None:
        return False
    kw = r"(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example|Definition|Fixpoint|Inductive|Record|CoInductive|Variant)"
    return re.search(r"^\s*" + kw + r"\s+" + re.escape(name) + r"\b", src, re.M) is not None


_impl_files = None


def _impl_index():
    """Module name -> .v file under implementations/ (first one in sorted order)."""
    global _impl_files
    if _impl_files is None:
        _impl_files = {}
        base = os.path.join(ROOT, "implementations")
        for d, _, fs in sorted(os.walk(base)):
            if "/_build" in d or "/.git" in d:
                continue
            for f in sorted(fs):
                if f.endswith(".v"):
                    _impl_files.setdefault(f[:-2], os.path.join(d, f))
    return _impl_files


def check_r3_parts(where, r3_status, parts):
    """EV-F06 (protocol v4 §4): R3 is the minimum of R3a-R3d."""
    rank = LAYER_RANK
    if rank.get(r3_status, 0) < 2 and not parts:
        return
    if not parts:
        err(f"{where}: R3 {r3_status} needs r3_parts R3a-R3d (EV-F06)")
        return
    for k in R3_PARTS:
        pt = parts.get(k)
        if not pt:
            err(f"{where}: r3_parts.{k} missing")
            continue
        if pt.get("status") not in LAYER_STATUS:
            err(f"{where}: r3_parts.{k} status {pt.get('status')} not in {LAYER_STATUS}")
        if pt.get("status") in ("ESTABLISHED", "CONDITIONAL") and not pt.get("evidence"):
            err(f"{where}: r3_parts.{k} {pt.get('status')} needs evidence")
        if pt.get("status") == "ESTABLISHED":
            if pt.get("evidence_status") != "Established" or pt.get("open_assumptions"):
                err(f"{where}: r3_parts.{k} ESTABLISHED needs Established evidence and no open assumptions")
        if pt.get("status") == "CONDITIONAL" and not pt.get("open_assumptions"):
            err(f"{where}: r3_parts.{k} CONDITIONAL must list its open assumptions")
    m = compose(*[parts.get(k, {}).get("status", "NONE") for k in R3_PARTS])
    if rank.get(r3_status, 0) > rank.get(m, 0):
        err(f"{where}: R3 {r3_status} above min(R3a-R3d) = {m}")


def unique(items, what, ids):
    for it in items:
        i = it.get("id")
        if not i:
            err(f"{what}: entry without id")
            continue
        if i in ids:
            err(f"duplicate id {i} ({what})")
        ids[i] = what


def check_formal(refs, where):
    for ref in refs:
        if not formal_exists(ref):
            err(f"{where}: formal reference {ref} not declared in theories/")


def main():
    write_summary = "--write-summary" in sys.argv
    freeze = "--freeze" in sys.argv

    sources = load("sources.json").get("sources", [])
    cases, facts = [], []
    for name in sorted(os.listdir(EV)):
        if re.fullmatch(r"facts(-\d+)?\.json", name):
            fdoc = load(name)
            cases += fdoc.get("cases", [])
            facts += fdoc.get("facts", [])
    controls = load("controls.json").get("controls", [])
    claims = load("claims.json").get("claims", [])
    rdoc = load("results.json")
    rounds = rdoc.get("rounds", [])
    indep = rdoc.get("independence", {})
    thms = load("theorems.json").get("theorems", []) if os.path.exists(os.path.join(EV, "theorems.json")) else []
    rems = load("remediation.json").get("items", []) if os.path.exists(os.path.join(EV, "remediation.json")) else []
    cts = load("contributions.json").get("contributions", []) if os.path.exists(os.path.join(EV, "contributions.json")) else []
    impl = load("implementation.json") if os.path.exists(os.path.join(EV, "implementation.json")) else {}

    ids = {}
    unique(sources, "sources", ids)
    unique(cases, "cases", ids)
    unique(facts, "facts", ids)
    unique(controls, "controls", ids)
    unique(claims, "claims", ids)
    for rd in rounds:
        unique(rd.get("results", []), "results " + rd.get("round", "?"), ids)
    unique([{"id": thm_key(t)} for t in thms], "theorems", ids)
    unique(rems, "remediation", ids)
    unique(cts, "contributions", ids)
    prefixes = {"sources": "SRC-", "facts": "F-", "controls": "CTL-", "claims": "CLM-", "remediation": "RM-",
                "contributions": "CT-"}
    for i, what in ids.items():
        p = prefixes.get(what)
        if p and not i.startswith(p):
            err(f"{i}: id in {what} must start with {p}")
        if what.startswith("results") and not i.startswith("RES-"):
            err(f"{i}: result id must start with RES-")

    src = {s["id"]: s for s in sources if "id" in s}
    case = {c["id"]: c for c in cases if "id" in c}
    fact = {f["id"]: f for f in facts if "id" in f}
    ctl = {c["id"]: c for c in controls if "id" in c}
    clm = {c["id"]: c for c in claims if "id" in c}

    # --- sources (EV02) ---
    for s in sources:
        for k in ["title", "publisher", "kind", "url", "published", "retrieved", "retrieval", "independence", "role"]:
            if not s.get(k):
                err(f"{s.get('id')}: source field {k} missing")
        if s.get("independence") not in ("external", "internal"):
            err(f"{s.get('id')}: independence must be external or internal")
        if s.get("independence") == "internal" and s.get("role") != "prior_sample":
            err(f"{s.get('id')}: an internal source can only be a prior sample")
        if "prior_use" not in s:
            err(f"{s.get('id')}: prior_use must be recorded (empty list if none)")
        if s.get("supersedes") and s["supersedes"] not in src:
            err(f"{s.get('id')}: supersedes unknown source {s['supersedes']}")

    # --- facts (EV03) ---
    for f in facts:
        fid = f.get("id")
        cs = [f.get("case")] + f.get("also_cases", [])
        for c in cs:
            if c not in case:
                err(f"{fid}: unknown case {c}")
        st = f.get("statement", "")
        if not st:
            err(f"{fid}: empty statement")
        for w in FORBIDDEN:
            if re.search(r"(?<![A-Za-z])" + re.escape(w) + r"(?![A-Za-z])", st):
                err(f"{fid}: statement uses '{w}' (fact statements must not use fv-http definitions or verdicts)")
        ev = f.get("evidence", [])
        if not ev:
            err(f"{fid}: no evidence")
        for e in ev:
            s = src.get(e.get("source"))
            if s is None:
                err(f"{fid}: unknown source {e.get('source')}")
            elif s.get("independence") != "external":
                err(f"{fid}: cites internal source {s['id']} (the fact base must be independent of fv-http)")
            if not e.get("locator") or not e.get("quote"):
                err(f"{fid}: evidence needs a locator and a quote")
        lit = f.get("lit")
        if f.get("case") == "CASE-LIT" and not lit:
            err(f"{fid}: a literature fact needs lit (EV21, EV22)")
        if lit:
            if lit.get("kind") not in LIT_KIND:
                err(f"{fid}: lit.kind {lit.get('kind')} not in {LIT_KIND}")
            if lit.get("kind") == "relation":
                if lit.get("relation") not in LIT_REL:
                    err(f"{fid}: lit.relation {lit.get('relation')} not in {LIT_REL}")
                if lit.get("math_level") not in LIT_MATH:
                    err(f"{fid}: lit.math_level {lit.get('math_level')} not in {LIT_MATH}")
    for c in cases:
        if not c.get("independent_sample"):
            continue
        kinds = {f.get("kind") for f in facts if c["id"] in [f.get("case")] + f.get("also_cases", [])}
        if "event" not in kinds:
            err(f"{c['id']}: no event fact")
        if not kinds & {"affected_versions", "fix_statement"}:
            err(f"{c['id']}: no version fact (affected or fixed versions must be recorded)")

    # --- controls (EV05) ---
    for c in controls:
        cid = c.get("id")
        if c.get("expected") not in EXPECTED:
            err(f"{cid}: expected label {c.get('expected')} not in {EXPECTED}")
        if c.get("sd_reading") not in SD_READING:
            err(f"{cid}: sd_reading {c.get('sd_reading')} not in {SD_READING}")
        if c.get("sd_strength") not in SD_STRENGTH:
            err(f"{cid}: sd_strength {c.get('sd_strength')} not in {SD_STRENGTH}")
        for b in c.get("expected_basis", []):
            if b not in fact or fact[b].get("case") != "NORM":
                err(f"{cid}: expected_basis {b} is not a normative fact")
        if c.get("origin") == "rfc":
            if c.get("prior_sample") is not False:
                err(f"{cid}: an RFC control is not a prior sample")
            if not c.get("expected_basis"):
                err(f"{cid}: an RFC control needs a normative basis")
        elif c.get("origin") == "DA78":
            if c.get("prior_sample") is not True:
                err(f"{cid}: DA78 cases must be marked prior_sample")
        else:
            err(f"{cid}: unknown origin {c.get('origin')}")
        check_formal(c.get("sd_refs", []), cid)
        if c.get("sd_strength") == "machine" and not c.get("sd_refs"):
            err(f"{cid}: a machine reading needs a theorem")

    # --- claims (EV04, EV06, EV07) ---
    for c in claims:
        cid = c.get("id")
        if c.get("origin") not in ORIGINS:
            err(f"{cid}: origin {c.get('origin')} not in {ORIGINS}")
        if c.get("subject") not in SUBJECTS:
            err(f"{cid}: subject {c.get('subject')} not in {SUBJECTS}")
        if c.get("version_alignment") not in ALIGN:
            err(f"{cid}: version_alignment {c.get('version_alignment')} not in {ALIGN}")
        if c.get("guarantee") not in GUARANTEES:
            err(f"{cid}: guarantee {c.get('guarantee')} not in {GUARANTEES}")
        for k in ["text", "claimed_in", "model_version", "historical_version"]:
            if not c.get(k):
                err(f"{cid}: field {k} missing")
        for x in c.get("cases", []):
            if x not in case:
                err(f"{cid}: unknown case {x}")
        check_formal(c.get("formal_refs", []), cid)
        if c.get("version_alignment") == "bridged" and not c.get("bridge_evidence"):
            err(f"{cid}: version_alignment bridged needs bridge_evidence")
        if "supersedes" in c and c["supersedes"] not in clm:
            err(f"{cid}: supersedes unknown claim {c['supersedes']}")
        if c.get("subject") == "historical_impl" and c.get("version_alignment") in ("n/a", None):
            err(f"{cid}: a claim about a historical implementation must state the version alignment")

    # --- theorems (EV14) ---
    thm = {}
    tkeys = {thm_key(t) for t in thms}
    superseded = {t.get("supersedes") for t in thms if t.get("supersedes")}
    for t in thms:
        ref = t.get("ref", "")
        if t.get("supersedes") and t["supersedes"] not in tkeys:
            err(f"theorems.json: {thm_key(t)} supersedes unknown entry {t['supersedes']}")
        if t.get("supersedes") and t["supersedes"].split("@")[0] != ref:
            err(f"theorems.json: {thm_key(t)} supersedes an entry about another theorem")
        if thm_key(t) not in superseded:
            if ref in thm:
                err(f"theorems.json: two active entries for {ref}")
            thm[ref] = t
        if not formal_exists(ref):
            err(f"theorems.json: {ref} not declared in theories/")
        if t.get("scope") not in THM_SCOPE:
            err(f"theorems.json: {ref} scope {t.get('scope')} not in {THM_SCOPE}")
        for k in ["quantifies", "premises", "conclusion", "does_not_say", "coverage_premise"]:
            if not t.get(k):
                err(f"theorems.json: {ref} field {k} missing")

    # --- remediation (EV11-EV19) ---
    for m in rems:
        mid = m.get("id")
        for x in [m.get("case")] + m.get("also_cases", []):
            if x not in case:
                err(f"{mid}: unknown case {x}")
        for st in m.get("statements", []):
            if st.get("fact") not in fact:
                err(f"{mid}: statement cites unknown fact {st.get('fact')}")
            if st.get("class") not in STMT_CLASS:
                err(f"{mid}: statement class {st.get('class')} not in {STMT_CLASS}")
        for x in m.get("spec", {}).get("facts", []):
            if x not in fact:
                err(f"{mid}: spec cites unknown fact {x}")
        for pr in m.get("properties", []):
            check_formal(pr.get("formal_refs", []), mid)
            if pr.get("level") not in LEVELS:
                err(f"{mid}: property level {pr.get('level')} not in {LEVELS}")
        lay = m.get("layers", {})
        st = {}
        for L in ("R1", "R2", "R3", "R4"):
            v = lay.get(L, {}).get("status")
            if v not in LAYER_STATUS:
                err(f"{mid}: {L} status {v} not in {LAYER_STATUS}")
            st[L] = LAYER_RANK.get(v, 0)
            if not lay.get(L, {}).get("evidence") and v not in ("NONE", "NA", "UNKNOWN"):
                err(f"{mid}: {L} {v} needs evidence")
        # EV-F04 (protocol v3 §6): R2, R3, R4 are judged separately; no order
        # between them is required.  Each needs its own evidence.
        ie = m.get("impl_evidence", {})
        if st["R3"] >= 2 and all(ie.get(k, {}).get("status") in ("OpenS", "NA", None)
                                 for k in ("model_satisfies", "source_refinement")):
            err(f"{mid}: R3 {lay['R3']['status']} needs model_satisfies or source_refinement evidence")
        if st["R4"] >= 2 and ie.get("deployment", {}).get("status") in ("OpenS", "NA", None):
            err(f"{mid}: R4 {lay['R4']['status']} needs deployment evidence")
        check_r3_parts(mid, lay.get("R3", {}).get("status"), m.get("r3_parts"))
        if "supersedes" in m and m["supersedes"] not in {x.get("id") for x in rems}:
            err(f"{mid}: supersedes unknown remediation entry {m['supersedes']}")
        if lay.get("R2", {}).get("status") == "ESTABLISHED":
            err(f"{mid}: R2 is at most CONDITIONAL (the correspondence to a remediation is at most C)")
        if st["R2"] >= 2:
            suf = m.get("sufficiency", {})
            if suf.get("verdict") != "SUFFICIENT_IN_MODEL" or not suf.get("formal_refs") or not suf.get("conditions"):
                err(f"{mid}: R2 CONDITIONAL needs a SUFFICIENT_IN_MODEL record with theorems and conditions")
            for ref in suf.get("formal_refs", []):
                if ref not in thm:
                    err(f"{mid}: sufficiency theorem {ref} not audited in theorems.json")
                elif thm[ref].get("scope") != "general":
                    err(f"{mid}: sufficiency theorem {ref} is a {thm[ref].get('scope')}, not a general theorem")
            nv = m.get("nonvacuity", {})
            for k in ("premises_satisfiable", "normal_accepted", "exclusion_harmful"):
                e = nv.get(k, {})
                if not e.get("refs") and not e.get("missing"):
                    err(f"{mid}: nonvacuity.{k} needs refs or an explicit missing note")
                check_formal(e.get("refs", []), mid)
        if m.get("sufficiency", {}).get("verdict") not in SUFF:
            err(f"{mid}: sufficiency verdict not in {SUFF}")
        check_formal(m.get("sufficiency", {}).get("formal_refs", []), mid)
        if st["R3"] >= 2 and m.get("impl_evidence", {}).get("version_alignment") not in ("same", "bridged"):
            err(f"{mid}: R3 needs a model of the same version or bridge evidence")
        if lay.get("R1", {}).get("status") == "ESTABLISHED" and not any(
                src.get(e.get("source"), {}).get("kind") in ("vendor_report", "vendor_advisory", "vulnerability_record", "vendor_commit")
                for x in lay.get("R1", {}).get("evidence", []) for e in fact.get(x, {}).get("evidence", [])):
            err(f"{mid}: R1 ESTABLISHED needs a vendor fact")
        for k in ("spec_holds", "model_satisfies", "source_refinement", "deployment"):
            if m.get("impl_evidence", {}).get(k, {}).get("status") not in STATUSES:
                err(f"{mid}: impl_evidence.{k} status not in {STATUSES}")
        inc = m.get("increment", {})
        if not inc.get("vendor_only") or not inc.get("with_fvhttp") or inc.get("value") not in NOVELTY:
            err(f"{mid}: increment needs vendor_only, with_fvhttp and a value in {NOVELTY}")

    # --- contributions (EV23-EV29) ---
    ctm = {c.get("id"): c for c in cts}
    for c in cts:
        cid = c.get("id")
        if "supersedes" in c and c["supersedes"] not in ctm:
            err(f"{cid}: supersedes unknown contribution {c['supersedes']}")
        if c.get("relation_type") not in CT_REL:
            err(f"{cid}: relation_type {c.get('relation_type')} not in {CT_REL}")
        for k in ("branch", "statement", "novelty_basis"):
            if not c.get(k):
                err(f"{cid}: field {k} missing")
        refs = c.get("formal_refs", [])
        if not refs:
            err(f"{cid}: no formal reference")
        check_formal(refs, cid)
        for ref in refs:
            if ref not in thm:
                err(f"{cid}: {ref} has no scope entry in theorems.json")
        corr = c.get("correspondence", {})
        if corr.get("level") not in LEVELS:
            err(f"{cid}: correspondence level {corr.get('level')} not in {LEVELS}")
        ext = c.get("principles", []) + c.get("known_relations", [])
        for x in ext:
            if x not in fact or fact[x].get("case") != "CASE-LIT":
                err(f"{cid}: {x} is not a literature fact")
        n = c.get("novelty_n")
        if n not in NLEVELS:
            err(f"{cid}: novelty_n {n} not in {NLEVELS}")
        if n == "N0" and not any(fact.get(x, {}).get("lit", {}).get("math_level") == "mathematical"
                                 for x in c.get("known_relations", [])):
            err(f"{cid}: N0 needs a known relation stated mathematically in the literature")
        if n in ("N1", "N2", "N3", "N4") and corr.get("level") == "U":
            err(f"{cid}: {n} needs a correspondence better than U")
        if n == "N1" and not ext:
            err(f"{cid}: N1 needs an external principle or relation that is being formalized")
        if n == "N2" and len(set(ext)) < 2:
            err(f"{cid}: N2 needs at least two external items unified by the theorem")
        if n in ("N3", "N4"):
            pa = c.get("prior_art", {})
            for k in ("scope", "keywords", "sources_examined", "closest", "semantic_difference", "limitations"):
                if not pa.get(k):
                    err(f"{cid}: {n} needs prior_art.{k}")
            if len(pa.get("keywords", [])) < 3:
                err(f"{cid}: {n} needs at least three search keywords")
            if len(pa.get("sources_examined", [])) < 2:
                err(f"{cid}: {n} needs at least two examined sources")
            for x in pa.get("sources_examined", []):
                if x not in src:
                    err(f"{cid}: prior_art source {x} unknown")
            if not any(thm.get(r, {}).get("scope") == "general" for r in refs):
                err(f"{cid}: {n} needs a general theorem")
        if n == "N4":
            rv = c.get("external_review", [])
            if not rv or any(not r.get("independent") or src.get(r.get("source"), {}).get("kind") != "external_review"
                             for r in rv):
                err(f"{cid}: N4 needs independent external review evidence (N3 is never promoted automatically)")
        elif c.get("external_review"):
            err(f"{cid}: external_review recorded but novelty_n is {n}; register a new version")

    # --- implementation assurance (EV31-EV40) ---
    iaids = set()
    if impl:
        items = (impl.get("inventory", []) + impl.get("layers", []) + impl.get("chain", []) + impl.get("joint_sat", [])
                 + impl.get("composition", []) + impl.get("increment", []))
        for it in items:
            i = it.get("id", "")
            if not i.startswith("IA-"):
                err(f"implementation.json: id {i!r} must start with IA-")
            if i in iaids:
                err(f"implementation.json: duplicate id {i}")
            iaids.add(i)
        tg = impl.get("target", {})
        for k in ("software", "version", "config", "source_scope", "toolchain", "property_refs", "eval_commit", "vst_ci"):
            if not tg.get(k):
                err(f"implementation.json: target.{k} missing (EV31)")
        check_formal(tg.get("property_refs", []), "implementation.json target")
        for it in items:
            check_formal(it.get("refs", []), it.get("id"))
        for e in impl.get("chain", []):
            if e.get("kind") not in EDGE_KINDS:
                err(f"{e.get('id')}: edge kind {e.get('kind')} not in {EDGE_KINDS}")
            if not e.get("evidence"):
                err(f"{e.get('id')}: edge needs evidence")
        nonkernel = [e["id"] for e in impl.get("chain", []) if e.get("on_main_path") and e.get("kind") != "kernel"]
        for L_ in impl.get("layers", []):
            lid = L_.get("id")
            if L_.get("rating") not in LAYER_STATUS:
                err(f"{lid}: rating {L_.get('rating')} not in {LAYER_STATUS}")
            mc = L_.get("machine_check", {})
            if mc.get("status") not in STATUSES:
                err(f"{lid}: machine_check status {mc.get('status')} not in {STATUSES}")
            if L_.get("rating") == "ESTABLISHED" and (mc.get("status") != "Established" or L_.get("external_assumptions")):
                err(f"{lid}: ESTABLISHED needs an Established machine check and no external assumptions")
            if L_.get("rating") == "CONDITIONAL" and not L_.get("external_assumptions"):
                err(f"{lid}: CONDITIONAL must list its external assumptions")
            if L_.get("composed") and L_.get("rating") == "ESTABLISHED" and nonkernel:
                err(f"{lid}: a composed layer cannot be ESTABLISHED while the main path has non-kernel edges ({', '.join(nonkernel)})")
        # contract statistics must match the nginx registers (EV35)
        ct = impl.get("contracts", {})
        try:
            rows = [l.rstrip("\n").split("\t") for l in open(os.path.join(NGX, "callee-contracts.tsv"), encoding="utf-8")
                    if l.strip() and not l.startswith("#")]
            hdr, rows = rows[0], rows[1:]
            pb = [r[hdr.index("where")] for r in rows]  # where: in_port | fv-nginx | -
            got = {"ideals_total": len(rows), "proved_in_port": pb.count("in_port"),
                   "proved_fv_nginx_not_ported": pb.count("fv-nginx"), "unproved": pb.count("-")}
            for k, v in got.items():
                if ct.get(k) != v:
                    err(f"implementation.json: contracts.{k} = {ct.get(k)}, callee-contracts.tsv gives {v}")
            links = [l.rstrip("\n").split("\t") for l in open(os.path.join(NGX, "contract-links.tsv"), encoding="utf-8") if l.strip()]
            lh, links = links[0], links[1:]
            bylevel = {}
            for r in links:
                bylevel.setdefault(r[lh.index("level")], []).append(r[lh.index("edge")])
            for lv_, es in bylevel.items():
                if sorted(ct.get("links", {}).get(lv_, [])) != sorted(es):
                    err(f"implementation.json: contracts.links.{lv_} does not match contract-links.tsv ({', '.join(es)})")
            if ct.get("links", {}).get("L3"):
                if sorted(ct["links"]["L3"]) != sorted(bylevel.get("L3", [])):
                    err("implementation.json: contracts.links.L3 does not match contract-links.tsv")
        except (OSError, ValueError, IndexError) as e:
            err(f"implementation.json: cannot read the nginx contract registers ({e})")
        r3 = impl.get("r3", {})
        if r3.get("R3") not in LAYER_STATUS:
            err(f"implementation.json: r3.R3 {r3.get('R3')} not in {LAYER_STATUS}")
        check_r3_parts("implementation.json", r3.get("R3"), r3.get("r3_parts"))

    # --- independence (EV-F02) ---
    for rd in rounds:
        iv = indep.get(rd.get("round"))
        if iv is None:
            err(f"round {rd.get('round')}: independence not recorded")
            continue
        for d in INDEP_DIMS:
            if iv.get(d) not in INDEP_VALUES:
                err(f"round {rd.get('round')}: independence.{d} must be one of {INDEP_VALUES}")
        if not iv.get("protocol_precedence"):
            err(f"round {rd.get('round')}: independence.protocol_precedence missing")

    # --- results ---
    evaluated = set()
    for rd in rounds:
        rname = rd.get("round", "?")
        seen = {}
        for r in rd.get("results", []):
            rid = r.get("id")
            c = clm.get(r.get("claim"))
            if c is None:
                err(f"{rid}: unknown claim {r.get('claim')}")
                continue
            if r["claim"] in seen:
                err(f"{rid}: claim {r['claim']} already evaluated in {rname} by {seen[r['claim']]}")
            seen[r["claim"]] = rid
            v, n, lv = r.get("verdict"), r.get("novelty"), r.get("evidence_level")
            if v not in VERDICTS:
                err(f"{rid}: verdict {v} not in {VERDICTS}")
            if n not in NOVELTY:
                err(f"{rid}: novelty {n} not in {NOVELTY}")
            if lv not in LEVELS:
                err(f"{rid}: evidence_level {lv} not in {LEVELS}")
            ev = r.get("evidence", {})
            fs, cs, fm = ev.get("facts", []), ev.get("controls", []), ev.get("formal", [])
            if not (fs or cs or fm or ev.get("audit")):
                err(f"{rid}: no evidence")
            for x in fs:
                if x not in fact:
                    err(f"{rid}: unknown fact {x}")
            for x in cs:
                if x not in ctl:
                    err(f"{rid}: unknown control {x}")
            check_formal(fm, rid)
            if rd.get("protocol") in ("v2", "v3", "v4"):
                for ref in list(fm) + list(c.get("formal_refs", [])):
                    if ref not in thm:
                        err(f"{rid}: {ref} is cited in a v2 round but has no entry in theorems.json")
            if not r.get("justification"):
                err(f"{rid}: no justification")
            if rd.get("protocol") in ("v3", "v4") and r.get("contribution"):
                ct = ctm.get(r["contribution"])
                if ct is None:
                    err(f"{rid}: unknown contribution {r['contribution']}")
                elif N_TO_NOVELTY.get(ct.get("novelty_n")) != n:
                    err(f"{rid}: novelty {n} does not match {ct['id']} {ct.get('novelty_n')} (expected {N_TO_NOVELTY.get(ct.get('novelty_n'))})")
            if rd.get("protocol") in ("v3", "v4") and n == "THEORETICAL" and not r.get("contribution"):
                err(f"{rid}: THEORETICAL in a v3 round needs an N3/N4 contribution record")
            # Rule 3: versions.
            hist = c.get("subject") == "historical_impl" or c.get("version_alignment") == "different"
            if hist and c.get("version_alignment") != "bridged" and v in ("SUPPORTED", "REFUTED"):
                err(f"{rid}: {c['id']} concerns a version the model does not cover and has no bridge; verdict must be UNKNOWN or OUT_OF_SCOPE")
            # Rule 4: evidence for decided verdicts, open question for UNKNOWN.
            aud = ev.get("audit", [])
            for x in aud:
                if x not in iaids:
                    err(f"{rid}: unknown implementation audit entry {x}")
            if v in ("SUPPORTED", "REFUTED") and not fs and not (c.get("subject") == "implementation_proof" and aud):
                err(f"{rid}: {v} needs at least one fact from the independent fact base"
                    + (" or, for an implementation_proof claim, an audit entry" if c.get("subject") == "implementation_proof" else ""))
            if v == "UNKNOWN" and not r.get("open_question"):
                err(f"{rid}: UNKNOWN must say what evidence is missing (open_question)")
            if fs and lv == "M":
                err(f"{rid}: a comparison with historical facts cannot be level M")
            # Rule 5: novelty against evidence.
            if n != "UNASSESSED" and not r.get("novelty_basis"):
                err(f"{rid}: novelty {n} needs novelty_basis")
            formal_any = fm or c.get("formal_refs")
            if n in ("FORMALIZED", "EXPLANATORY", "THEORETICAL") and not formal_any:
                err(f"{rid}: novelty {n} needs a formal reference")
            if n == "KNOWN" and not fs:
                err(f"{rid}: KNOWN needs the external fact that shows the knowledge")
            if n == "THEORETICAL":
                if lv != "M" and not r.get("theorem_level") == "M":
                    err(f"{rid}: THEORETICAL needs a level-M theorem (theorem_level)")
                if not r.get("priority_check"):
                    err(f"{rid}: THEORETICAL needs a priority_check record")
            if n == "EMPIRICAL":
                iv = indep.get(rname, {})
                if iv.get("annotator") != "yes" or iv.get("evaluator") != "yes":
                    err(f"{rid}: EMPIRICAL requires an independent annotator and evaluator for {rname}")
                conf = r.get("independent_confirmation", [])
                if v != "SUPPORTED":
                    err(f"{rid}: EMPIRICAL requires SUPPORTED")
                if not conf or any(src.get(x, {}).get("kind") != "third_party_confirmation" for x in conf):
                    err(f"{rid}: EMPIRICAL requires independent_confirmation by third_party_confirmation sources")
            # Rule 6: trusted base.
            tb = r.get("trusted_base", {})
            for d in DIMS:
                st = tb.get(d, {}).get("status")
                if st not in STATUSES:
                    err(f"{rid}: trusted_base.{d} status {st} not in {STATUSES}")
            if c.get("guarantee") == "unconditional_impl":
                bad = [d for d in DIMS if tb.get(d, {}).get("status") != "Established"]
                if bad:
                    err(f"{rid}: {c['id']} is marked as an unconditional implementation guarantee but {', '.join(bad)} not Established")
            if c.get("guarantee") == "conditional_impl" and tb.get("refine", {}).get("status") == "NA":
                err(f"{rid}: an implementation guarantee cannot have refine NA")
        evaluated.update(seen)
    # Every claim is evaluated in some round; a round evaluates the claims it
    # lists, and its snapshot (freeze.json round_claims) pins their text.
    missing = [x for x in clm if x not in evaluated]
    if missing:
        err(f"claims without a result in any round: {', '.join(missing)}")

    # --- freeze (Rule 7) ---
    fpath = os.path.join(EV, "freeze.json")
    try:
        with open(fpath, encoding="utf-8") as f:
            frz = json.load(f)
    except (OSError, ValueError):
        frz = {"files": {}, "rounds": {}}
    changed = False
    frz.setdefault("entries", {})
    frz.setdefault("round_claims", {})
    for kind, items, key in (("sources", sources, None), ("claims", claims, None),
                             ("theorems", thms, thm_key), ("remediation", rems, None),
                             ("contributions", cts, None)):
        reg = frz["entries"].setdefault(kind, {})
        cur = {(key(x) if key else x.get("id")): sha256_obj(x) for x in items}
        for i, h in reg.items():
            if i not in cur:
                err(f"{kind} entry {i} is frozen but was removed")
            elif cur[i] != h:
                err(f"{kind} entry {i} is frozen but changed; register a new entry (supersedes) instead")
        for i, h in cur.items():
            if i not in reg:
                if freeze:
                    reg[i] = h
                    changed = True
                else:
                    err(f"{kind} entry {i} not registered in freeze.json (run --freeze)")
    for rd in rounds:
        if not rd.get("frozen"):
            continue
        snap = frz["round_claims"].get(rd["round"])
        cur = {r.get("claim"): sha256_obj(clm[r["claim"]]) for r in rd.get("results", []) if r.get("claim") in clm}
        if snap is None:
            if freeze:
                frz["round_claims"][rd["round"]] = cur
                changed = True
            else:
                err(f"round {rd['round']}: claim snapshot not registered")
        else:
            for c, h in snap.items():
                if cur.get(c) != h:
                    err(f"round {rd['round']}: claim {c} differs from the snapshot taken when the round was frozen")
    for rel in frozen_files():
        h = sha256_file(rel)
        old = frz["files"].get(rel)
        if old is None:
            if freeze:
                frz["files"][rel] = h
                changed = True
            else:
                err(f"{rel}: not registered in freeze.json")
        elif old != h:
            err(f"{rel}: frozen content changed (sha256 {h[:12]} != {old[:12]}); a change needs a new version, see docs/ev-protocol.md §6")
    present = {rd.get("round") for rd in rounds}
    for name in frz["rounds"]:
        if name not in present:
            err(f"round {name} is frozen but no longer in results.json (earlier results must be kept)")
    for rd in rounds:
        if not rd.get("frozen"):
            continue
        h = sha256_obj(rd)
        old = frz["rounds"].get(rd["round"])
        if old is None:
            if freeze:
                frz["rounds"][rd["round"]] = h
                changed = True
            else:
                err(f"round {rd['round']}: frozen but not registered in freeze.json")
        elif old != h:
            err(f"round {rd['round']}: frozen results changed; add a new round instead")
    if changed:
        with open(fpath, "w", encoding="utf-8") as f:
            json.dump(frz, f, ensure_ascii=False, indent=2, sort_keys=True)
            f.write("\n")

    # --- summary (Rule 8) ---
    summary = make_summary(rounds, claims, controls, case, clm)
    try:
        with open(REPORT, encoding="utf-8") as f:
            doc = f.read()
    except OSError:
        doc = None
    begin, end = "<!-- ev-summary:begin -->\n", "<!-- ev-summary:end -->"
    if doc is None:
        err("docs/ev-v1.md missing")
    elif begin not in doc or end not in doc:
        err("docs/ev-v1.md: summary markers missing")
    else:
        pre, rest = doc.split(begin, 1)
        cur, post = rest.split(end, 1)
        if cur != summary:
            if write_summary:
                with open(REPORT, "w", encoding="utf-8") as f:
                    f.write(pre + begin + summary + end + post)
            else:
                err("docs/ev-v1.md: summary block out of date (run scripts/check-ev.py --write-summary)")

    if rems or len(rounds) > 1:
        s2 = make_summary2(rounds, rems, thms, clm)
        try:
            with open(REPORT2, encoding="utf-8") as f:
                doc2 = f.read()
        except OSError:
            doc2 = None
        b2, e2 = "<!-- ev2-summary:begin -->\n", "<!-- ev2-summary:end -->"
        if doc2 is None or b2 not in doc2 or e2 not in doc2:
            err("docs/ev-v2.md: missing or without summary markers")
        else:
            pre, rest = doc2.split(b2, 1)
            cur, post = rest.split(e2, 1)
            if cur != s2:
                if write_summary:
                    with open(REPORT2, "w", encoding="utf-8") as f:
                        f.write(pre + b2 + s2 + e2 + post)
                else:
                    err("docs/ev-v2.md: summary block out of date (run scripts/check-ev.py --write-summary)")

    if cts:
        s3 = make_summary3(rounds, cts, rems, fact, thm, clm)
        try:
            with open(REPORT3, encoding="utf-8") as f:
                doc3 = f.read()
        except OSError:
            doc3 = None
        b3, e3 = "<!-- ev3-summary:begin -->\n", "<!-- ev3-summary:end -->"
        if doc3 is None or b3 not in doc3 or e3 not in doc3:
            err("docs/ev-v3.md: missing or without summary markers")
        else:
            pre, rest = doc3.split(b3, 1)
            cur, post = rest.split(e3, 1)
            if cur != s3:
                if write_summary:
                    with open(REPORT3, "w", encoding="utf-8") as f:
                        f.write(pre + b3 + s3 + e3 + post)
                else:
                    err("docs/ev-v3.md: summary block out of date (run scripts/check-ev.py --write-summary)")

    if impl:
        s4 = make_summary4(rounds, impl, clm)
        try:
            with open(REPORT4, encoding="utf-8") as f:
                doc4 = f.read()
        except OSError:
            doc4 = None
        b4, e4 = "<!-- ev4-summary:begin -->\n", "<!-- ev4-summary:end -->"
        if doc4 is None or b4 not in doc4 or e4 not in doc4:
            err("docs/ev-v4.md: missing or without summary markers")
        else:
            pre, rest = doc4.split(b4, 1)
            cur, post = rest.split(e4, 1)
            if cur != s4:
                if write_summary:
                    with open(REPORT4, "w", encoding="utf-8") as f:
                        f.write(pre + b4 + s4 + e4 + post)
                else:
                    err("docs/ev-v4.md: summary block out of date (run scripts/check-ev.py --write-summary)")

    if errors:
        for e in errors:
            print("check-ev:", e)
        print(f"check-ev: {len(errors)} error(s)")
        return 1
    n = sum(len(rd.get("results", [])) for rd in rounds)
    print(f"check-ev: ok ({len(sources)} sources, {len(facts)} facts, {len(controls)} controls, {len(claims)} claims, "
          f"{n} results, {len(thms)} theorem entries, {len(rems)} remediation items, {len(cts)} contributions)")
    return 0


def make_summary2(rounds, rems, thms, clm):
    out = ["由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。\n"]
    out.append("\n**修复保证的四层状态**（R2、R3、R4 分别评价；版本保证 = min(R2, R3)，部署保证 = min(R2, R3, R4)，R1 不参与组合，EV-F04）\n\n"
               "| 条目 | 案例 | R1 | R2 | R3 | R4 | 版本保证 | 部署保证 | 充分性 | 增量 |\n| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |\n")
    for m in rems:
        L = m.get("layers", {})
        g = {k: L.get(k, {}).get("status") for k in ("R1", "R2", "R3", "R4")}
        out.append(f"| {m['id']} | {m.get('case')} | " + " | ".join(f"`{g[k]}`" for k in ("R1", "R2", "R3", "R4"))
                   + f" | `{compose(g['R2'], g['R3'])}` | `{compose(g['R2'], g['R3'], g['R4'])}`"
                   + f" | `{m.get('sufficiency', {}).get('verdict')}` | `{m.get('increment', {}).get('value')}` |\n")
    out.append("\n**被引用定理的范围**（EV14）\n\n| 定理 | 范围 |\n| --- | --- |\n")
    for t in thms:
        if t.get("round", "EV-II-r2") == "EV-II-r2":
            out.append(f"| `{thm_key(t)}` | {t.get('scope')} |\n")
    for rd in rounds:
        if rd.get("protocol") != "v2":
            continue
        res = rd.get("results", [])
        out.append(f"\n**评价轮次 `{rd['round']}`**\n\n| | " + " | ".join(f"`{n}`" for n in NOVELTY) + " | 合计 |\n")
        out.append("| --- " * (len(NOVELTY) + 2) + "|\n")
        for v in VERDICTS:
            row = [sum(1 for r in res if r.get("verdict") == v and r.get("novelty") == n) for n in NOVELTY]
            out.append(f"| `{v}` | " + " | ".join(str(x) for x in row) + f" | {sum(row)} |\n")
        out.append("\n| 结果 | 主张 | 取代 | 符合程度 | 等级 | 创新 |\n| --- | --- | --- | --- | --- | --- |\n")
        for r in res:
            c = clm.get(r.get("claim"), {})
            out.append(f"| {r['id']} | {c.get('id')} | {c.get('supersedes', '—')} | `{r.get('verdict')}` | {r.get('evidence_level')} | `{r.get('novelty')}` |\n")
    return "".join(out)


def make_summary4(rounds, impl, clm):
    out = ["由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。\n"]
    tg = impl.get("target", {})
    out.append(f"\n评价对象：{tg.get('software')} {tg.get('version')}；评价提交 `{tg.get('eval_commit')}`；"
               f"代码层证明的 CI 记录：{tg.get('vst_ci', {}).get('summary', '')}\n")
    out.append("\n**实现保证矩阵**（EV40）\n\n| 层 | 证明层次 | 现有成果 | 机器检查 | 外部假设 | 评级 | R3 维度 |\n| --- | --- | --- | --- | --- | --- | --- | --- |\n".replace("| --- | --- | --- | --- | --- | --- | --- | --- |", "| --- | --- | --- | --- | --- | --- | --- |"))
    for L_ in impl.get("layers", []):
        res = "、".join(f"`{r}`" for r in L_.get("refs", [])) or L_.get("results_text", "—")
        mc = L_.get("machine_check", {})
        ea = "；".join(L_.get("external_assumptions", [])) or "—"
        out.append(f"| {L_['id']} | {L_.get('name')} | {res} | {mc.get('status')}：{mc.get('evidence')} | {ea} | `{L_.get('rating')}` | {L_.get('r3_part', '—')} |\n")
    out.append("\n**依赖链**（EV33；`on_main_path` 的边决定组合层能否 ESTABLISHED）\n\n| 边 | 从 | 到 | 种类 | 主路径 |\n| --- | --- | --- | --- | --- |\n")
    for e in impl.get("chain", []):
        out.append(f"| {e['id']} | {e.get('from')} | {e.get('to')} | `{e.get('kind')}` | {'是' if e.get('on_main_path') else '否'} |\n")
    ct = impl.get("contracts", {})
    out.append(f"\n**被调合同**（EV35，由 `callee-contracts.tsv` 核对）：共 {ct.get('ideals_total')} 个理想合同；"
               f"在本仓库已证 {ct.get('proved_in_port')}，在 fv-nginx 已证但未移植 {ct.get('proved_fv_nginx_not_ported')}，"
               f"没有证明 {ct.get('unproved')}。调用边：" + "；".join(f"{k} {len(v)} 条（{'、'.join(v)}）" for k, v in sorted(ct.get('links', {}).items())) + "。\n")
    r3 = impl.get("r3", {})
    out.append(f"\n**R3 分维评级**（EV38，EV-F06；R3 = min）：R3 = `{r3.get('R3')}`\n\n| 维度 | 状态 | 证据状态 | 未解除的假设 |\n| --- | --- | --- | --- |\n")
    for k in R3_PARTS:
        pt = r3.get("r3_parts", {}).get(k, {})
        out.append(f"| {k} | `{pt.get('status')}` | {pt.get('evidence_status')} | {'；'.join(pt.get('open_assumptions', [])) or '—'} |\n")
    for rd in rounds:
        if rd.get("protocol") != "v4":
            continue
        out.append(f"\n**评价轮次 `{rd['round']}`**\n\n| 结果 | 主张 | 取代 | 符合程度 | 等级 | 创新 |\n| --- | --- | --- | --- | --- | --- |\n")
        for r in rd.get("results", []):
            c = clm.get(r.get("claim"), {})
            out.append(f"| {r['id']} | {r.get('claim')} | {c.get('supersedes', '—')} | `{r.get('verdict')}` | {r.get('evidence_level')} | `{r.get('novelty')}` |\n")
    return "".join(out)


def make_summary3(rounds, cts, rems, fact, thm, clm):
    out = ["由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。\n"]
    out.append("\n**知识增量矩阵**（EV29）\n\n| 贡献 | 分支 | 关系 | 形式引用 | 范围 | 对应 | 外部原则与已知关系 | 等级 |\n"
               "| --- | --- | --- | --- | --- | --- | --- | --- |\n")
    for c in cts:
        refs = "、".join(f"`{r}`" for r in c.get("formal_refs", []))
        sc = "、".join(sorted({thm.get(r, {}).get("scope", "?") for r in c.get("formal_refs", [])}))
        ext = "、".join(c.get("principles", []) + c.get("known_relations", [])) or "—"
        out.append(f"| {c['id']} | {c.get('branch')} | {c.get('relation_type')} | {refs} | {sc} | {c.get('correspondence', {}).get('level')} | {ext} | `{c.get('novelty_n')}` |\n")
    out.append("\n| 等级 | 含义 | 条数 |\n| --- | --- | --- |\n")
    names = {"N0": "外部已有同等数学结论", "N1": "自然语言结论获得机器检查", "N2": "已有知识的新统一解释",
             "N3": "检索范围内未找到等价先例的候选", "N4": "经独立专家确认", "NA": "内部结论"}
    for n in NLEVELS:
        out.append(f"| `{n}` | {names[n]} | {sum(1 for c in cts if c.get('novelty_n') == n)} |\n")
    lits = [f for f in fact.values() if f.get("case") == "CASE-LIT"]
    out.append(f"\n外部知识基准：{sum(1 for f in lits if f.get('lit', {}).get('kind') == 'principle')} 条原则，"
               f"{sum(1 for f in lits if f.get('lit', {}).get('kind') == 'relation')} 条已知关系"
               f"（其中 {sum(1 for f in lits if f.get('lit', {}).get('math_level') == 'mathematical')} 条是数学陈述）。\n")
    for rd in rounds:
        if rd.get("protocol") != "v3":
            continue
        res = rd.get("results", [])
        out.append(f"\n**评价轮次 `{rd['round']}`**\n\n| 结果 | 主张 | 贡献 | 符合程度 | 等级 | 创新 |\n| --- | --- | --- | --- | --- | --- |\n")
        for r in res:
            out.append(f"| {r['id']} | {r.get('claim')} | {r.get('contribution', '—')} | `{r.get('verdict')}` | {r.get('evidence_level')} | `{r.get('novelty')}` |\n")
    return "".join(out)


def make_summary(rounds, claims, controls, case, clm):
    if not rounds:
        return ""
    rd = rounds[0]
    res = rd.get("results", [])
    out = [f"评价轮次 `{rd.get('round')}`（由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致）。\n"]
    out.append("\n**两个维度的交叉表**（行：事实符合程度；列：知识创新程度）\n\n")
    out.append("| | " + " | ".join(f"`{n}`" for n in NOVELTY) + " | 合计 |\n")
    out.append("| --- " * (len(NOVELTY) + 2) + "|\n")
    for v in VERDICTS:
        row = [sum(1 for r in res if r.get("verdict") == v and r.get("novelty") == n) for n in NOVELTY]
        out.append(f"| `{v}` | " + " | ".join(str(x) for x in row) + f" | {sum(row)} |\n")
    col = [sum(1 for r in res if r.get("novelty") == n) for n in NOVELTY]
    out.append("| 合计 | " + " | ".join(str(x) for x in col) + f" | {len(res)} |\n")
    out.append("\n**逐条结果**\n\n| 结果 | 主张 | 来源 | 对象 | 案例 | 符合程度 | 等级 | 创新 |\n| --- | --- | --- | --- | --- | --- | --- | --- |\n")
    for r in res:
        c = clm.get(r.get("claim"), {})
        cs = "、".join(c.get("cases", [])) or "—"
        out.append(f"| {r['id']} | {c.get('id')} | {c.get('origin')} | {c.get('subject')} | {cs} | `{r.get('verdict')}` | {r.get('evidence_level')} | `{r.get('novelty')}` |\n")
    out.append("\n**对照**（`prior_sample` 为既有样本，不计入独立对照）\n\n| 对照 | 来源 | 既有样本 | 预期 | fv-http 读法 | 强度 | 比较 |\n| --- | --- | --- | --- | --- | --- | --- |\n")
    agg = {}
    for c in controls:
        e, s = c.get("expected"), c.get("sd_reading")
        if e in ("undetermined", "out_of_scope") or s in ("U", "n/a"):
            cmp_ = "不比较"
        elif e in ("normal", "not_boundary_problem"):
            cmp_ = "一致" if s == "not_BV" else "SD 过宽"
        else:
            cmp_ = "一致" if s == "BV" else "SD 过窄"
        key = ("既有" if c.get("prior_sample") else "独立", cmp_)
        agg[key] = agg.get(key, 0) + 1
        out.append(f"| {c['id']} | {c.get('origin')} | {'是' if c.get('prior_sample') else '否'} | `{e}` | `{s}` | {c.get('sd_strength')} | {cmp_} |\n")
    out.append("\n| 样本 | 一致 | SD 过宽 | SD 过窄 | 不比较 |\n| --- | --- | --- | --- | --- |\n")
    for g in ("独立", "既有"):
        out.append(f"| {g} | " + " | ".join(str(agg.get((g, k), 0)) for k in ("一致", "SD 过宽", "SD 过窄", "不比较")) + " |\n")
    return "".join(out)


if __name__ == "__main__":
    sys.exit(main())
