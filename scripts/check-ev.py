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
 17. implementation.json：层、依赖边、合同统计（未冻结时与 nginx 的 tsv 一致；冻结后是评价时的快照，tsv 只能更强）、路径上有非内核边时组合层
     不得 ESTABLISHED；整文件冻结；
 18. EV-F06：R3 = min(R3a, R3b, R3c, R3d)，R3 至少 CONDITIONAL 时须登记四个维度；
 19. 来源可以 supersedes 旧来源；
 20. docs/ev-v4.md 的汇总块与数据一致。

EV-V（docs/ev-protocol-v5.md）另加：
 21. comparison.json：固定问题 Q01–Q08，每题 B0、B1、B2 三条回答，材料范围按组，强度与精确度
     随组单调，增量类型的最低要求，B2 独有证据与逐行证据互异；整文件冻结；
 22. 否定登记的证据是 REFUTED 结果或被取代的登记；成本是数字或带原因的 UNKNOWN；
 23. EV-F07：R3 各维度证据带类型与对象，一项证据只服务一个维度，维度不高于底层证据；
 24. EV-F08：v5 实现记录中桥接命名空间内的 kernel 边由 term-deps.json（证明项依赖）核对；
 25. EV-V 轮次的主张不得含受控实验或效率表述；
 26. docs/ev-v5.md 的汇总块与数据一致。

EV-VI（docs/ev-protocol-v6.md）另加：
 27. final-6.json、statements-6.json、comparison-2.json 与协议 v6 整文件冻结；
 28. EV51：范围中的协议哈希与冻结登记一致，纳入全部已冻结的早期轮次；
 29. EV52：有效定理、贡献与 EV-V 主张逐条核对；MISSTATED 必须有取代旧条目的更正（EV-F10）；
 30. EV-F09：术语依据存在，全称读法需要 general 定理，B2 有未被支持的术语时增量为 UNKNOWN；
 31. EV-F11：评分维度分开登记、不合计、不要求单调，MACHINE 需要形式引用，变化有 rescoring；
 32. EV53：创新等级不升、不出现 N4、N3 保留优先性限制；
 33. EV56：否定性结果全覆盖，类别与来源一致；
 34. EV57、EV58：四类效度、证据索引覆盖、命令脚本存在、外部审阅状态；
 35. EV59、EV60：对外主张类别、三条暂缓主张、五个最终问题与闭合；
 36. EV-VI 轮次的结果不得依赖被取代的贡献；docs/ev-v6.md 的汇总块与数据一致。

EV-FINAL（docs/ev-protocol-v7.md）另加：
 37. 规则 27–36 作用于最新版本：comparison-3.json、final-7.json，以及合并 statements-7.json 勘误行后的核对；
 38. 勘误行的 amends 指向 statements-6.json 中同一对象的行；
 39. 最终评价的范围与否定覆盖包括它的协议之前的全部已冻结轮次；
 40. 闭合保持 CLOSED / EV v1.0，重开条件不含「其他分支新增定理」。

用法：
  python3 scripts/check-ev.py                 # 检查
  python3 scripts/check-ev.py --write-summary # 重新生成 docs/ev-v1.md 的汇总块
  python3 scripts/check-ev.py --freeze        # 把尚未登记的冻结项写入 freeze.json（不改已有项）
  python3 scripts/check-ev.py --frozen        # 只核对冻结（第 7 条及 9、16 中的条目冻结）：已冻结的内容没有改动、都已登记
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
REPORT5 = os.path.join(ROOT, "docs", "ev-v5.md")
NGX = os.path.join(ROOT, "implementations", "nginx")


def frozen_files():
    out = []
    for rel in ["docs/ev-protocol.md", "docs/ev-protocol-v2.md", "docs/ev-protocol-v3.md", "docs/ev-protocol-v4.md", "docs/ev-protocol-v5.md", "docs/ev-protocol-v6.md", "docs/ev-protocol-v7.md"]:
        if os.path.exists(os.path.join(ROOT, rel)):
            out.append(rel)
    for name in sorted(os.listdir(EV)):
        if re.fullmatch(r"(facts|controls|implementation|comparison|term-deps|statements|final)(-\d+)?\.json", name):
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
SUBJECTS = ["framework", "sd_definition", "current_model", "historical_impl", "fix", "implementation_proof", "comparison"]
# EV-F07 (protocol v5 section 6): typed evidence per R3 dimension
R3_TYPES = {"R3a": ["model_theorem"], "R3b": ["source_proof", "bridge_theorem", "refinement_theorem"],
            "R3c": ["version_record", "build_record", "config_record"], "R3d": ["contract_proof", "environment_proof"]}
R3_NEED = {"R3c": {"version_record", "build_record", "config_record"}, "R3d": {"contract_proof", "environment_proof"}}
STATUS_CAP = {"Established": "ESTABLISHED", "Supported": "CONDITIONAL"}
ES_RANK = {"Established": 3, "Supported": 2, "Assumed": 1, "OpenS": 0, "NA": 0}
# EV-V (protocol v5 sections 2-5)
CMP_GROUPS = ["B0", "B1", "B2"]
B0_KINDS = ["standard", "paper", "preprint", "lecture_notes", "tech_report", "mailing_list", "code_repository",
            "vendor_report", "vendor_advisory", "vulnerability_record", "vendor_commit"]
B1_KINDS = B0_KINDS + ["source_code", "engineering_doc", "test_record"]
B2_KINDS = B1_KINDS + ["internal_doc"]
GROUP_KINDS = {"B0": B0_KINDS, "B1": B1_KINDS, "B2": B2_KINDS}
CMP_QUESTIONS = ["Q01", "Q02", "Q03", "Q04", "Q05", "Q06", "Q07", "Q08"]
STRENGTH = ["NONE", "STATED", "TESTED", "CONDITIONAL_PROOF", "PROOF"]
PRECISION_DIMS = ["quantifier", "scope", "premises", "conclusion"]
INC_TYPES = ["THEORY_CANDIDATE", "EXPLANATORY", "ASSURANCE", "CONDITIONAL_ASSURANCE", "NEGATIVE", "NONE"]
V5_FORBIDDEN = ["受控实验", "效率提升", "更快发现"]
V5PLUS = ("v5", "v6")
LINK_RANK = {"A": 0, "L1": 1, "L2": 2, "L3": 3}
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
        for d, _, fs in sorted(os.walk(base, followlinks=True)):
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


def check_r3_typed(where, parts, caps, need_status=None):
    """EV-F07: typed evidence, one dimension per reference, and no dimension
    above the status of the evidence underneath it (caps)."""
    if not parts:
        return
    used = {}
    for k in R3_PARTS:
        pt = parts.get(k) or {}
        types = set()
        for e in pt.get("evidence", []):
            if not isinstance(e, dict) or not e.get("ref") or not e.get("object"):
                err(f"{where}: r3_parts.{k} evidence must be {{ref, type, object}} (EV-F07)")
                continue
            if e.get("type") not in R3_TYPES[k]:
                err(f"{where}: r3_parts.{k} evidence {e['ref']} has type {e.get('type')}, allowed {R3_TYPES[k]} (EV-F07)")
            types.add(e.get("type"))
            if e["ref"] in used and used[e["ref"]] != k:
                err(f"{where}: {e['ref']} is evidence for both {used[e['ref']]} and {k}; one reference serves one dimension (EV-F07)")
            used.setdefault(e["ref"], k)
        cap = caps.get(k)
        st = pt.get("status")
        if cap is not None and LAYER_RANK.get(st, 0) > LAYER_RANK.get(cap, 0):
            err(f"{where}: r3_parts.{k} {st} above what its underlying evidence allows ({cap}) (EV-F07)")
        es = pt.get("evidence_status")
        ecap = (need_status or {}).get(k)
        if ecap is not None and ES_RANK.get(es, 0) > ES_RANK.get(ecap, 0):
            err(f"{where}: r3_parts.{k} evidence_status {es} stronger than the underlying {ecap} (EV-F07)")
        if st == "ESTABLISHED" and k in R3_NEED and not R3_NEED[k] <= types:
            err(f"{where}: r3_parts.{k} ESTABLISHED needs evidence of every type {sorted(R3_NEED[k])} (EV-F07)")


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
    impls = [(n, load(n)) for n in sorted(os.listdir(EV), key=lambda n: (len(n), n))
             if re.fullmatch(r"implementation(-\d+)?\.json", n)]
    tdeps = load("term-deps.json") if os.path.exists(os.path.join(EV, "term-deps.json")) else {}
    cmp_ = load("comparison.json") if os.path.exists(os.path.join(EV, "comparison.json")) else {}
    opt = lambda n: load(n) if os.path.exists(os.path.join(EV, n)) else {}
    st6, cmp2, fin = opt("statements-6.json"), opt("comparison-2.json"), opt("final-6.json")
    cmp2_sup = cmp2.get("supersedes") == "comparison.json"
    cmp_all = [d for d in (opt("comparison-2.json"), opt("comparison-3.json")) if d]
    # protocol v7 (rule 37): v6 rules act on the latest version of each file.  Errata rows in
    # statements-7.json replace the statements-6.json row they amend (rule 38).
    st7 = opt("statements-7.json")
    if st7:
        by_id = {r.get("id"): r for r in st6.get("rows", [])}
        for r in st7.get("rows", []):
            old = by_id.get(r.get("amends"))
            if old is None or old.get("target") != r.get("target") or old.get("kind") != r.get("kind"):
                err(f"{r.get('id')}: amends {r.get('amends')} is not a statements-6.json row about {r.get('target')} (protocol v7 rule 38)")
        gone = {r.get("amends") for r in st7.get("rows", [])}
        st6 = dict(st6, rows=[r for r in st6.get("rows", []) if r.get("id") not in gone] + st7.get("rows", []))
    c3 = opt("comparison-3.json")
    if c3:
        if c3.get("supersedes") != "comparison-2.json":
            err("comparison-3.json: must supersede comparison-2.json")
        cmp2 = dict(c3, supersedes="comparison.json")
    f7 = opt("final-7.json")
    if f7:
        if f7.get("supersedes") != "final-6.json":
            err("final-7.json: must supersede final-6.json")
        fin = f7
    v6corr = {r.get("correction") for r in st6.get("rows", []) + opt("statements-6.json").get("rows", []) if r.get("correction")}
    sup_pre6 = {c.get("supersedes") for c in cts if c.get("supersedes") and c.get("id") not in v6corr}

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
        if m.get("r3_parts"):
            st_ = {k: ie.get(k, {}).get("status") for k in ("model_satisfies", "source_refinement", "contracts")}
            check_r3_typed(mid, m["r3_parts"],
                           {"R3a": STATUS_CAP.get(st_["model_satisfies"], "UNKNOWN"),
                            "R3b": STATUS_CAP.get(st_["source_refinement"], "UNKNOWN"),
                            "R3c": {"same": "ESTABLISHED", "bridged": "CONDITIONAL"}.get(ie.get("version_alignment"), "UNKNOWN"),
                            "R3d": STATUS_CAP.get(st_["contracts"], "UNKNOWN")},
                           {"R3a": st_["model_satisfies"] or "OpenS", "R3b": st_["source_refinement"] or "OpenS",
                            "R3d": st_["contracts"] or "OpenS"})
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
    try:
        with open(os.path.join(EV, "freeze.json"), encoding="utf-8") as f_:
            frozen_reg = set(json.load(f_).get("files", {}))
    except (OSError, ValueError):
        frozen_reg = set()
    for iname, impl in impls:
        ipref = "IA-" if iname == "implementation.json" else "IA" + re.findall(r"\d+", iname)[0] + "-"
        strict = impl.get("protocol") in V5PLUS
        items = (impl.get("inventory", []) + impl.get("layers", []) + impl.get("chain", []) + impl.get("joint_sat", [])
                 + impl.get("composition", []) + impl.get("increment", []))
        for it in items:
            i = it.get("id", "")
            if not i.startswith(ipref):
                err(f"{iname}: id {i!r} must start with {ipref}")
            if i in iaids:
                err(f"{iname}: duplicate id {i}")
            iaids.add(i)
        tg = impl.get("target", {})
        for k in ("software", "version", "config", "source_scope", "toolchain", "property_refs", "eval_commit", "vst_ci"):
            if not tg.get(k):
                err(f"{iname}: target.{k} missing (EV31)")
        check_formal(tg.get("property_refs", []), f"{iname} target")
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
        # contract statistics against the nginx registers (EV35).  A record that is not yet frozen must match
        # the registers exactly.  A frozen record is a snapshot of the registers when it was evaluated: later
        # proof work may only strengthen them (more contracts proved, call edges at a higher level), and the
        # record keeps its snapshot values; crediting the stronger state needs a new round.  A register that
        # becomes weaker than a frozen record (an edge dropped or demoted, a proof removed) is an error,
        # because the frozen evaluation would then over-claim.
        ct = impl.get("contracts", {})
        snap = "evidence/ev/" + iname in frozen_reg
        try:
            rows = [l.rstrip("\n").split("\t") for l in open(os.path.join(NGX, "callee-contracts.tsv"), encoding="utf-8")
                    if l.strip() and not l.startswith("#")]
            hdr, rows = rows[0], rows[1:]
            pb = [r[hdr.index("where")] for r in rows]  # where: in_port | fv-nginx | -
            got = {"ideals_total": len(rows), "proved_in_port": pb.count("in_port"),
                   "proved_fv_nginx_not_ported": pb.count("fv-nginx"), "unproved": pb.count("-")}
            if not snap:
                for k, v in got.items():
                    if ct.get(k) != v:
                        err(f"{iname}: contracts.{k} = {ct.get(k)}, callee-contracts.tsv gives {v}")
            else:
                rec_proved = (ct.get("proved_in_port") or 0) + (ct.get("proved_fv_nginx_not_ported") or 0)
                if (ct.get("ideals_total") or 0) != rec_proved + (ct.get("unproved") or 0):
                    err(f"{iname}: contracts do not add up: ideals_total != proved_in_port + proved_fv_nginx_not_ported + unproved")
                if got["ideals_total"] < (ct.get("ideals_total") or 0) or got["proved_in_port"] < (ct.get("proved_in_port") or 0) \
                        or got["proved_in_port"] + got["proved_fv_nginx_not_ported"] < rec_proved:
                    err(f"{iname}: callee-contracts.tsv is now weaker than the frozen snapshot ({got} < {ct})")
            links = [l.rstrip("\n").split("\t") for l in open(os.path.join(NGX, "contract-links.tsv"), encoding="utf-8") if l.strip()]
            lh, links = links[0], links[1:]
            live = {r[lh.index("edge")]: r[lh.index("level")] for r in links}
            bylevel = {}
            for e_, lv_ in live.items():
                bylevel.setdefault(lv_, []).append(e_)
            if not snap:
                for lv_ in set(bylevel) | set(ct.get("links", {})):
                    if sorted(ct.get("links", {}).get(lv_, [])) != sorted(bylevel.get(lv_, [])):
                        err(f"{iname}: contracts.links.{lv_} does not match contract-links.tsv ({', '.join(bylevel.get(lv_, []))})")
            else:
                for lv_, es in ct.get("links", {}).items():
                    for e_ in es:
                        if e_ not in live:
                            err(f"{iname}: frozen call edge {e_} no longer in contract-links.tsv")
                        elif LINK_RANK.get(live[e_], -1) < LINK_RANK.get(lv_, -1):
                            err(f"{iname}: call edge {e_} is {live[e_]} in contract-links.tsv, weaker than the frozen {lv_}")
        except (OSError, ValueError, IndexError) as e:
            err(f"{iname}: cannot read the nginx contract registers ({e})")
        r3 = impl.get("r3", {})
        if r3.get("R3") not in LAYER_STATUS:
            err(f"{iname}: r3.R3 {r3.get('R3')} not in {LAYER_STATUS}")
        check_r3_parts(iname, r3.get("R3"), r3.get("r3_parts"))

        if impl.get("supersedes") and impl["supersedes"] not in dict(impls):
            err(f"{iname}: supersedes unknown record {impl['supersedes']}")
        if strict:
            # EV-F07 on implementation records: no dimension above the layers
            # that carry it, R3b not ESTABLISHED over non-kernel edges, R3d not
            # ESTABLISHED while contracts are unproved or only assumed.
            caps = {}
            for k in R3_PARTS:
                rs_ = [L_.get("rating") for L_ in impl.get("layers", []) if L_.get("r3_part") == k]
                caps[k] = compose(*rs_) if rs_ else None
            if nonkernel and caps["R3b"] in ("ESTABLISHED", None):
                caps["R3b"] = "CONDITIONAL"
            if ct.get("unproved") or ct.get("links", {}).get("A"):
                caps["R3d"] = compose(caps["R3d"] or "CONDITIONAL", "CONDITIONAL")
            check_r3_typed(iname, r3.get("r3_parts"), caps)
            # EV-F08: kernel edges inside the bridge namespace rest on the
            # proof-term record, never on a source scan.
            troots = tdeps.get("roots", {})
            for e in impl.get("chain", []):
                if e.get("kind") != "kernel":
                    continue
                vb = e.get("verified_by")
                if vb not in ("term-deps", "vst-build", "dune-build"):
                    err(f"{e.get('id')}: a kernel edge needs verified_by term-deps, vst-build or dune-build (EV-F08)")
                if e.get("namespace") == "FvNgxBridge" and vb != "term-deps":
                    err(f"{e.get('id')}: a kernel edge inside FvNgxBridge must be verified_by term-deps (EV-F08)")
                if vb == "term-deps":
                    tr = troots.get(e.get("term_root"))
                    if tr is None:
                        err(f"{e.get('id')}: term_root {e.get('term_root')} not in term-deps.json")
                        continue
                    reached = set(tr.get("watched_reached", [])) | {b.rsplit('.', 1)[1] for b in tr.get("bridges_reached", [])} \
                        | set(tr.get("nginxfv_modules", []))
                    miss = [t for t in e.get("term_targets", []) if t not in reached]
                    if not e.get("term_targets") or miss:
                        err(f"{e.get('id')}: term_targets {miss or '(none)'} not reached from {e.get('term_root')} in term-deps.json (EV-F08)")
    # --- comparison (EV41-EV50, protocol v5) ---
    cmpids = set()
    if cmp_:
        allres = {r.get("id"): r for rd in rounds for r in rd.get("results", [])}
        superseded = ({x.get("supersedes") for x in cts + rems + claims + sources if x.get("supersedes")}
                      | {t.get("supersedes") for t in thms if t.get("supersedes")})
        for k in ("questions", "answers", "increments", "negatives", "costs"):
            for it in cmp_.get(k, []):
                i = it.get("id")
                if not i or i in cmpids:
                    err(f"comparison.json: missing or duplicate id {i!r}")
                cmpids.add(i)
        qs = [q.get("id") for q in cmp_.get("questions", [])]
        if qs != CMP_QUESTIONS:
            err(f"comparison.json: questions must be exactly {CMP_QUESTIONS} (protocol v5 section 3), got {qs}")
        for q in cmp_.get("questions", []):
            if not q.get("question") or not q.get("topic"):
                err(f"{q.get('id')}: question and topic required")
        ans = {}
        for a in cmp_.get("answers", []):
            aid, g, q = a.get("id"), a.get("group"), a.get("question")
            if g not in CMP_GROUPS or q not in CMP_QUESTIONS:
                err(f"{aid}: group {g} / question {q} unknown")
                continue
            if (q, g) in ans:
                err(f"{aid}: second {g} answer to {q}")
            ans[(q, g)] = a
            if not a.get("answer"):
                err(f"{aid}: answer text missing")
            if a.get("strength") not in STRENGTH:
                err(f"{aid}: strength {a.get('strength')} not in {STRENGTH}")
            pr = a.get("precision", {})
            for d in PRECISION_DIMS:
                if pr.get(d) not in (0, 1, 2):
                    err(f"{aid}: precision.{d} must be 0, 1 or 2")
            ev = a.get("evidence", {})
            if a.get("strength") != "NONE" and not any(ev.get(k) for k in ("sources", "facts", "formal", "audit")):
                err(f"{aid}: {a.get('strength')} needs evidence")
            kinds = GROUP_KINDS[g]
            used_src = set(ev.get("sources", []))
            for x in ev.get("facts", []):
                if x not in fact:
                    err(f"{aid}: unknown fact {x}")
                    continue
                used_src |= {e.get("source") for e in fact[x].get("evidence", [])}
            for x in used_src:
                if x not in src:
                    err(f"{aid}: unknown source {x}")
                elif src[x].get("kind") not in kinds:
                    err(f"{aid}: {g} cannot use source {x} of kind {src[x].get('kind')} (protocol v5 section 2)")
            if g in ("B0", "B1") and (ev.get("formal") or ev.get("audit")):
                err(f"{aid}: {g} cannot cite fv-http theorems or audit entries")
            check_formal(ev.get("formal", []), aid)
            for ref in ev.get("formal", []):
                if ref not in thm:
                    err(f"{aid}: {ref} has no entry in theorems.json")
            for x in ev.get("audit", []):
                if x not in iaids:
                    err(f"{aid}: unknown implementation audit entry {x}")
            if g in ("B0", "B1") and STRENGTH.index(a.get("strength", "NONE")) > STRENGTH.index("TESTED") \
                    and not any(src.get(x, {}).get("kind") == "code_repository" for x in used_src):
                err(f"{aid}: {g} above TESTED needs an external formal artifact (code_repository source)")
        sres = lambda a: STRENGTH.index(a.get("strength")) if a.get("strength") in STRENGTH else 0
        for q in CMP_QUESTIONS:
            for lo, hi in (("B0", "B1"), ("B1", "B2")):
                a, b = ans.get((q, lo)), ans.get((q, hi))
                if not a or not b:
                    err(f"{q}: needs answers from {lo} and {hi}")
                    continue
                if sres(b) < sres(a):
                    err(f"{q}: {hi} strength below {lo} although its material includes {lo}'s")
                for d in PRECISION_DIMS:
                    if b.get("precision", {}).get(d, 0) < a.get("precision", {}).get(d, 0):
                        err(f"{q}: {hi} precision.{d} below {lo}")
        negs = {n.get("id"): n for n in cmp_.get("negatives", [])}
        for n_ in negs.values():
            nid = n_.get("id")
            for k in ("overclaim", "where", "correction"):
                if not n_.get(k):
                    err(f"{nid}: {k} missing")
            ne = n_.get("evidence", {})
            if not ne.get("results") and not ne.get("superseded"):
                err(f"{nid}: needs a REFUTED result or a superseded entry as evidence")
            for x in ne.get("results", []):
                if allres.get(x, {}).get("verdict") != "REFUTED":
                    err(f"{nid}: {x} is not a REFUTED result")
            for x in ne.get("superseded", []):
                if x not in superseded:
                    err(f"{nid}: {x} is not superseded by any registered entry")
        rowsets = {}
        for inc in cmp_.get("increments", []):
            iid, q, ty = inc.get("id"), inc.get("question"), inc.get("type")
            if q not in CMP_QUESTIONS:
                err(f"{iid}: unknown question {q}")
                continue
            if ty not in INC_TYPES:
                err(f"{iid}: type {ty} not in {INC_TYPES}")
            for k in ("b1_supports", "b2_adds"):
                if not inc.get(k):
                    err(f"{iid}: {k} missing")
            a1, a2 = ans.get((q, "B1"), {}), ans.get((q, "B2"), {})
            s1, s2 = sres(a1), sres(a2)
            p1 = sum(a1.get("precision", {}).get(d, 0) for d in PRECISION_DIMS)
            p2 = sum(a2.get("precision", {}).get(d, 0) for d in PRECISION_DIMS)
            ctr_ = [ctm.get(x) for x in inc.get("contributions", [])]
            if any(c is None for c in ctr_):
                err(f"{iid}: unknown contribution in {inc.get('contributions')}")
                ctr_ = [c for c in ctr_ if c]
            # once comparison-2.json supersedes this file (protocol v6), later corrections of a
            # contribution do not reopen the frozen v5 record; liveness is checked in comparison-2
            live = [c for c in ctr_ if c.get("id") not in (sup_pre6 if cmp2_sup else superseded)]
            if ty == "THEORY_CANDIDATE" and not any(c.get("novelty_n") == "N3" for c in live):
                err(f"{iid}: THEORY_CANDIDATE needs a live N3 contribution")
            if ty == "EXPLANATORY" and not any(c.get("novelty_n") in ("N2", "N3", "N4") for c in live):
                err(f"{iid}: EXPLANATORY needs a live contribution of N2 or above")
            if ty == "ASSURANCE" and not s2 > s1:
                err(f"{iid}: ASSURANCE needs B2 strength above B1")
            if ty == "CONDITIONAL_ASSURANCE" and (a2.get("strength") != "CONDITIONAL_PROOF" or not s2 > s1 or not inc.get("conditions")):
                err(f"{iid}: CONDITIONAL_ASSURANCE needs B2 CONDITIONAL_PROOF above B1 and the open conditions")
            if ty == "NEGATIVE" and not inc.get("negatives"):
                err(f"{iid}: NEGATIVE needs a negative record")
            for x in inc.get("negatives", []):
                if x not in negs:
                    err(f"{iid}: unknown negative {x}")
            if ty == "NONE" and (s2 > s1 or p2 > p1):
                err(f"{iid}: NONE although B2 is stronger or more precise than B1")
            e1 = a1.get("evidence", {})
            ev = inc.get("evidence", {})
            b1set = set(e1.get("sources", [])) | set(e1.get("facts", []))
            mine = (set(ev.get("formal", [])) | set(ev.get("audit", [])) | set(ev.get("facts", []))
                    | set(ev.get("sources", [])) | set(ev.get("contributions", [])))
            if not mine - b1set:
                err(f"{iid}: cites nothing that the B1 answer does not already cite")
            for x in ev.get("facts", []):
                if x not in fact:
                    err(f"{iid}: unknown fact {x}")
            check_formal(ev.get("formal", []), iid)
            for x in ev.get("audit", []):
                if x not in iaids:
                    err(f"{iid}: unknown implementation audit entry {x}")
            key = frozenset(mine)
            if key in rowsets:
                err(f"{iid}: same evidence set as {rowsets[key]}; every row needs its own evidence")
            rowsets[key] = iid
        if sorted(i.get("question") for i in cmp_.get("increments", [])) != CMP_QUESTIONS:
            err("comparison.json: one increment per question required")
        for c_ in cmp_.get("costs", []):
            v_ = c_.get("value")
            if not c_.get("metric") or not c_.get("method"):
                err(f"{c_.get('id')}: metric and method required")
            if v_ == "UNKNOWN":
                if not c_.get("reason"):
                    err(f"{c_.get('id')}: UNKNOWN needs a reason")
            elif not isinstance(v_, (int, float)) or not c_.get("commit"):
                err(f"{c_.get('id')}: value must be a number with the commit it was measured at, or UNKNOWN with a reason")

    # --- EV-VI (protocol v6) ---
    check_v6({"thms": thms, "thm": thm, "cts": cts, "ctm": ctm, "claims": claims, "clm": clm, "rounds": rounds,
              "src": src, "fact": fact, "iaids": iaids, "sources": sources, "cmp_": cmp_, "st6": st6, "cmp2": cmp2, "fin": fin,
              "impls": impls, "cmp_all": cmp_all})
    cmpids |= {i.get("id") for d_ in cmp_all for k in ("answers", "increments", "negatives", "rescoring") for i in d_.get(k, [])}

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
            if not (fs or cs or fm or ev.get("audit") or ev.get("comparison")):
                err(f"{rid}: no evidence")
            for x in fs:
                if x not in fact:
                    err(f"{rid}: unknown fact {x}")
            for x in cs:
                if x not in ctl:
                    err(f"{rid}: unknown control {x}")
            check_formal(fm, rid)
            if rd.get("protocol") in ("v2", "v3", "v4", "v5", "v6", "v7"):
                for ref in list(fm) + list(c.get("formal_refs", [])):
                    if ref not in thm:
                        err(f"{rid}: {ref} is cited in a v2 round but has no entry in theorems.json")
            if not r.get("justification"):
                err(f"{rid}: no justification")
            if rd.get("protocol") in ("v3", "v4", "v5", "v6", "v7") and r.get("contribution"):
                ct = ctm.get(r["contribution"])
                if ct is None:
                    err(f"{rid}: unknown contribution {r['contribution']}")
                elif N_TO_NOVELTY.get(ct.get("novelty_n")) != n:
                    err(f"{rid}: novelty {n} does not match {ct['id']} {ct.get('novelty_n')} (expected {N_TO_NOVELTY.get(ct.get('novelty_n'))})")
            # A result may not rest on a contribution that its own (latest) evaluation already superseded;
            # results of earlier frozen rounds keep the contribution they cited when they were frozen.
            if rd.get("protocol") in V6PLUS and rd.get("protocol") == rounds[-1].get("protocol") and r.get("contribution") and r["contribution"] in {x.get("supersedes") for x in cts}:
                err(f"{rid}: a v6 result cannot rest on the superseded contribution {r['contribution']}")
            if rd.get("protocol") in ("v3", "v4", "v5", "v6", "v7") and n == "THEORETICAL" and not r.get("contribution"):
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
            for x in ev.get("comparison", []):
                if x not in cmpids:
                    err(f"{rid}: unknown comparison entry {x}")
            if rd.get("protocol") in V5PLUS:
                bad = [w for w in V5_FORBIDDEN if w in c.get("text", "")]
                if bad:
                    err(f"{rid}: claim {c['id']} uses {', '.join(bad)}; EV-V is a retrospective comparison (protocol v5 section 1)")
            if v in ("SUPPORTED", "REFUTED") and not fs and not (c.get("subject") == "implementation_proof" and aud) \
                    and not (c.get("subject") == "comparison" and ev.get("comparison")):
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
    before = len(errors)
    fpath = os.path.join(EV, "freeze.json")
    try:
        with open(fpath, encoding="utf-8") as f:
            frz = json.load(f)
    except (OSError, ValueError) as e:
        frz = {"files": {}, "rounds": {}}
        if not freeze:
            err(f"freeze.json: cannot read ({e})")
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
    if "--frozen" in sys.argv:
        bad = errors[before:]
        print("".join(f"check-ev: {e}\n" for e in bad) + f"check-ev --frozen: {len(bad)} error(s)")
        return 1 if bad else 0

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

    impl = dict(impls).get("implementation.json", {})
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

    if cmp_:
        s5 = make_summary5(rounds, cmp_, dict(impls), tdeps, clm)
        try:
            with open(REPORT5, encoding="utf-8") as f:
                doc5 = f.read()
        except OSError:
            doc5 = None
        b5, e5 = "<!-- ev5-summary:begin -->\n", "<!-- ev5-summary:end -->"
        if doc5 is None or b5 not in doc5 or e5 not in doc5:
            err("docs/ev-v5.md: missing or without summary markers")
        else:
            pre, rest = doc5.split(b5, 1)
            cur, post = rest.split(e5, 1)
            if cur != s5:
                if write_summary:
                    with open(REPORT5, "w", encoding="utf-8") as f:
                        f.write(pre + b5 + s5 + e5 + post)
                else:
                    err("docs/ev-v5.md: summary block out of date (run scripts/check-ev.py --write-summary)")

    if st6 or fin:
        s6 = make_summary6(rounds, st6, cmp2, fin, clm)
        try:
            with open(REPORT6, encoding="utf-8") as f:
                doc6 = f.read()
        except OSError:
            doc6 = None
        b6, e6 = "<!-- ev6-summary:begin -->\n", "<!-- ev6-summary:end -->"
        if doc6 is None or b6 not in doc6 or e6 not in doc6:
            err("docs/ev-v6.md: missing or without summary markers")
        else:
            pre, rest = doc6.split(b6, 1)
            cur, post = rest.split(e6, 1)
            if cur != s6:
                if write_summary:
                    with open(REPORT6, "w", encoding="utf-8") as f:
                        f.write(pre + b6 + s6 + e6 + post)
                else:
                    err("docs/ev-v6.md: summary block out of date (run scripts/check-ev.py --write-summary)")

    if errors:
        for e in errors:
            print("check-ev:", e)
        print(f"check-ev: {len(errors)} error(s)")
        return 1
    n = sum(len(rd.get("results", [])) for rd in rounds)
    print(f"check-ev: ok ({len(sources)} sources, {len(facts)} facts, {len(controls)} controls, {len(claims)} claims, "
          f"{n} results, {len(thms)} theorem entries, {len(rems)} remediation items, {len(cts)} contributions)")
    return 0



# --- EV-VI (protocol v6) ---
FORMS = ["NL", "MATH", "MACHINE"]
SCORE_DIMS = ["semantic_precision", "evidence_sufficiency", "factual_correctness"]
INC_TYPES6 = INC_TYPES + ["UNKNOWN"]
AUDIT_VERDICTS = ["ACCURATE", "IMPRECISE", "MISSTATED"]
AUDIT_CHECKS = ["quantifier", "premises", "conclusion"]
NEG_CLASSES = {"REFUTED": "refuted", "UNKNOWN": "insufficient_evidence", "OUT_OF_SCOPE": "out_of_model_scope"}
VALIDITY = ["internal", "external", "construct", "evaluator_bias"]
PUBLIC_CLASSES = ["PUBLIC", "CONDITIONAL", "NOT_YET"]
NOT_YET_KEYS = ["original_breakthrough", "full_nginx_verification", "independent_real_finding"]
PUBLIC_FORBIDDEN = ["原创理论突破", "完整验证", "独立确认", "独立专家验证", "首次"]
FINAL_QS = ["FQ1", "FQ2", "FQ3", "FQ4", "FQ5"]
FINAL_ANS = ["YES", "PARTLY", "NO", "UNKNOWN"]
V6PLUS = ("v6", "v7")
NRANK = {"N0": 0, "N1": 1, "N2": 2, "N3": 3, "N4": 4, "NA": -1}
REPORT6 = os.path.join(ROOT, "docs", "ev-v6.md")


def basis_ok(b, thm):
    """A term's basis: a registered theorem, or def:Module.name declared in the sources."""
    if b.startswith("def:"):
        return formal_exists(b[4:])
    return b in thm


def check_v6(ctx):
    thms, thm, cts, ctm, claims, clm, rounds, src, fact, iaids = (
        ctx[k] for k in ("thms", "thm", "cts", "ctm", "claims", "clm", "rounds", "src", "fact", "iaids"))
    st6, cmp2, fin = ctx["st6"], ctx["cmp2"], ctx["fin"]
    tkeys = {thm_key(t) for t in thms}
    t_sup = {t.get("supersedes") for t in thms if t.get("supersedes")}
    c_sup = {c.get("supersedes"): c.get("id") for c in cts if c.get("supersedes")}
    l_sup = {c.get("supersedes"): c.get("id") for c in claims if c.get("supersedes")}
    live_cts = [c for c in cts if c.get("id") not in c_sup]
    allres = {r.get("id"): (rd, r) for rd in rounds for r in rd.get("results", [])}
    cmpdocs = {n: d for n, d in [("comparison.json", ctx["cmp_"])] + [(f"comparison-{i + 2}.json", d_) for i, d_ in enumerate(ctx.get("cmp_all", []))] if d}
    fprot = (fin or {}).get("protocol")

    # EV52 statement audit (rule 29)
    misstated = []
    if st6:
        rows = st6.get("rows", [])
        seen = {}
        for r in rows:
            rid, tg, k = r.get("id"), r.get("target"), r.get("kind")
            if not rid or rid in seen:
                err(f"statements-6.json: missing or duplicate id {rid!r}")
            seen[rid] = r
            if k not in ("theorem", "contribution", "claim"):
                err(f"{rid}: kind {k} unknown")
                continue
            known = {"theorem": tkeys, "contribution": set(ctm), "claim": set(clm)}[k]
            if tg not in known:
                err(f"{rid}: unknown {k} {tg}")
            v = r.get("verdict")
            if v not in AUDIT_VERDICTS:
                err(f"{rid}: verdict {v} not in {AUDIT_VERDICTS}")
            chk = r.get("checks", {})
            if any(chk.get(d) not in ("OK", "ISSUE") for d in AUDIT_CHECKS):
                err(f"{rid}: checks must give OK or ISSUE for {AUDIT_CHECKS}")
            issues = [d for d in AUDIT_CHECKS if chk.get(d) == "ISSUE"]
            if v == "ACCURATE" and issues:
                err(f"{rid}: ACCURATE although {issues} have issues")
            if v in ("IMPRECISE", "MISSTATED"):
                if not issues or not r.get("issue"):
                    err(f"{rid}: {v} needs the failing checks and the issue")
                cor = r.get("correction")
                rb = r.get("refuted_by")
                if rb and not (k == "claim" and allres.get(rb, (None, {}))[1].get("verdict") == "REFUTED"
                               and allres[rb][1].get("claim") == tg):
                    err(f"{rid}: refuted_by {rb} is not a REFUTED result of {tg}")
                if v == "MISSTATED" and not cor and not rb:
                    err(f"{rid}: MISSTATED needs a correction entry (EV-F10) or, for a claim, the REFUTED result")
                if v == "IMPRECISE" and not cor and not r.get("impact"):
                    err(f"{rid}: IMPRECISE needs a correction or an impact note")
                if cor:
                    def chain(sup, x):
                        # follow a supersedes chain forward (an erratum may correct a correction)
                        seen_ = []
                        while x in sup and x not in seen_:
                            seen_.append(x)
                            x = sup[x]
                            yield x
                    t_next = {t.get("supersedes"): thm_key(t) for t in thms if t.get("supersedes")}
                    ok = {"theorem": lambda: cor in chain(t_next, tg),
                          "contribution": lambda: cor in chain(c_sup, tg),
                          "claim": lambda: cor in chain(l_sup, tg)}[k]()
                    if not ok:
                        err(f"{rid}: correction {cor} does not supersede {tg}")
                if v == "MISSTATED":
                    misstated.append(rid)
        covered = {(r.get("kind"), r.get("target")) for r in rows}
        need = [("theorem", thm_key(t)) for t in thms if thm_key(t) not in t_sup and not t.get("audit_round")]
        need += [("contribution", c.get("id")) for c in cts if c.get("id") not in c_sup and not c.get("audit_round")]
        need += [("claim", r.get("claim")) for rd in rounds if rd.get("protocol") == "v5" for r in rd.get("results", [])]
        # the corrections themselves are new entries; they are audited by the row that registers them
        corrs = {r.get("correction") for r in rows if r.get("correction")}
        miss = [f"{k} {t}" for k, t in need if (k, t) not in covered and t not in corrs]
        if miss:
            err(f"statements-6.json: not audited (protocol v6 section 3): {', '.join(miss)}")

    # comparison-2 (rules 30, 31)
    if cmp2:
        ids = set()
        for k in ("questions", "answers", "increments", "negatives", "rescoring"):
            for it in cmp2.get(k, []):
                i = it.get("id")
                if not i or i in ids:
                    err(f"comparison-2.json: missing or duplicate id {i!r}")
                ids.add(i)
        if cmp2.get("supersedes") != "comparison.json":
            err("comparison-2.json: must supersede comparison.json")
        if [q.get("id") for q in cmp2.get("questions", [])] != CMP_QUESTIONS:
            err("comparison-2.json: questions must be Q01-Q08")
        v5ans = {a.get("id"): a for a in ctx["cmp_"].get("answers", [])}
        ans, unsupported = {}, {}
        for a in cmp2.get("answers", []):
            aid, g, q = a.get("id"), a.get("group"), a.get("question")
            if g not in CMP_GROUPS or q not in CMP_QUESTIONS:
                err(f"{aid}: group {g} / question {q} unknown")
                continue
            if (q, g) in ans:
                err(f"{aid}: second {g} answer to {q}")
            ans[(q, g)] = a
            if "precision" in a or "total" in a or "score" in a:
                err(f"{aid}: v6 scores dimensions separately; no precision sum or total (EV-F11)")
            if not a.get("answer"):
                err(f"{aid}: answer text missing")
            if a.get("strength") not in STRENGTH:
                err(f"{aid}: strength {a.get('strength')} not in {STRENGTH}")
            if a.get("form") not in FORMS:
                err(f"{aid}: form {a.get('form')} not in {FORMS}")
            for d in SCORE_DIMS:
                if a.get(d) not in (0, 1, 2):
                    err(f"{aid}: {d} must be 0, 1 or 2")
            if a.get("factual_correctness", 2) < 2 and not a.get("errors"):
                err(f"{aid}: factual_correctness below 2 needs the errors")
            if a.get("semantic_precision", 2) < 2 and not a.get("gaps"):
                err(f"{aid}: semantic_precision below 2 needs the gaps")
            if a.get("v5") not in v5ans or v5ans[a["v5"]].get("question") != q or v5ans[a["v5"]].get("group") != g:
                err(f"{aid}: v5 must name the v5 answer to the same question and group")
            ev = a.get("evidence", {})
            used = set(ev.get("sources", []))
            for x in ev.get("facts", []):
                if x not in fact:
                    err(f"{aid}: unknown fact {x}")
                else:
                    used |= {e.get("source") for e in fact[x].get("evidence", [])}
            for x in used:
                if x not in src:
                    err(f"{aid}: unknown source {x}")
                elif src[x].get("kind") not in GROUP_KINDS[g]:
                    err(f"{aid}: {g} cannot use source {x} of kind {src[x].get('kind')}")
            if g in ("B0", "B1") and (ev.get("formal") or ev.get("audit")):
                err(f"{aid}: {g} cannot cite fv-http theorems or audit entries")
            for ref in ev.get("formal", []):
                if ref not in thm:
                    err(f"{aid}: {ref} has no active entry in theorems.json")
            for x in ev.get("audit", []):
                if x not in iaids:
                    err(f"{aid}: unknown implementation audit entry {x}")
            for x in ev.get("contributions", []):
                if x not in ctm or x in c_sup:
                    err(f"{aid}: contribution {x} unknown or superseded")
            if a.get("strength") != "NONE" and not any(ev.get(k) for k in ("sources", "facts", "formal", "audit")):
                err(f"{aid}: {a.get('strength')} needs evidence")
            if a.get("form") == "MACHINE" and not ev.get("formal") \
                    and not any(src.get(x, {}).get("kind") == "code_repository" for x in used):
                err(f"{aid}: MACHINE form needs a formal reference or an external formal artifact")
            if g in ("B0", "B1") and STRENGTH.index(a.get("strength", "NONE")) > STRENGTH.index("TESTED") \
                    and not any(src.get(x, {}).get("kind") == "code_repository" for x in used):
                err(f"{aid}: {g} above TESTED needs an external formal artifact")
            uns = []
            for t in a.get("terms", []):
                if not t.get("term") or not t.get("reading") or t.get("quantifier") not in ("all", "exists"):
                    err(f"{aid}: term needs term, reading and quantifier all|exists")
                bs = t.get("basis", [])
                for b in bs:
                    if not basis_ok(b, thm):
                        err(f"{aid}: term basis {b} is neither a registered theorem nor a declared definition")
                if g == "B2" and bs and not all(b.startswith("def:") or b in ev.get("formal", []) for b in bs):
                    err(f"{aid}: term basis must be among the answer's formal references")
                tb_ = [b for b in bs if not b.startswith("def:")]
                if t.get("quantifier") == "all" and tb_ and not any(thm.get(b, {}).get("scope") == "general" for b in tb_):
                    err(f"{aid}: term {t.get('term')!r} is read for all histories but rests only on witnesses or instances (EV-F09)")
                    uns.append(t.get("term"))
                if not bs:
                    uns.append(t.get("term"))
            vr = a.get("v5_rescored", {})
            for d in SCORE_DIMS:
                if vr.get(d) not in (0, 1, 2):
                    err(f"{aid}: v5_rescored.{d} must be 0, 1 or 2 (the v5 answer on the v6 scale)")
            if g == "B2" and a.get("strength") != "NONE":
                if not a.get("terms"):
                    err(f"{aid}: a B2 answer must register its key terms (EV-F09)")
                unsupported[q] = uns
                if uns and a.get("semantic_precision") == 2:
                    err(f"{aid}: unsupported terms {uns} but semantic_precision 2")
        for q in CMP_QUESTIONS:
            for g in CMP_GROUPS:
                if (q, g) not in ans:
                    err(f"comparison-2.json: {q} has no {g} answer")
        # rescoring covers every changed dimension
        resc = {(r.get("answer"), r.get("dimension")): r for r in cmp2.get("rescoring", [])}
        for (q, g), a in ans.items():
            old = v5ans.get(a.get("v5"), {})
            pv = old.get("precision", {})
            pairs = {"strength": (old.get("strength"), a.get("strength")),
                     "semantic_precision": (min(pv.values()) if pv else None,
                                            a.get("v5_rescored", {}).get("semantic_precision"))}
            for d, (o, nw) in pairs.items():
                r = resc.get((a.get("id"), d))
                if o is not None and o != nw and r is None:
                    err(f"{a.get('id')}: {d} changed from v5 ({o} -> {nw}) without a rescoring entry")
                if r is not None and (r.get("v5") != o or r.get("v6") != nw):
                    err(f"{r.get('id')}: v5/v6 values {r.get('v5')}/{r.get('v6')} do not match the data ({o}/{nw})")
        for r in cmp2.get("rescoring", []):
            if r.get("direction") not in ("down", "same", "up") or not r.get("reason"):
                err(f"{r.get('id')}: rescoring needs direction down|same|up and a reason")
            if r.get("answer") not in {a.get("id") for a in ans.values()}:
                err(f"{r.get('id')}: unknown answer {r.get('answer')}")
        negs = {n.get("id"): n for n in cmp2.get("negatives", [])}
        for n_ in negs.values():
            for k in ("overclaim", "where", "correction"):
                if not n_.get(k):
                    err(f"{n_.get('id')}: {k} missing")
            ne = n_.get("evidence", {})
            if not (ne.get("results") or ne.get("superseded") or ne.get("statements")):
                err(f"{n_.get('id')}: needs a REFUTED result, a superseded entry or a MISSTATED audit row")
            sup_all = t_sup | set(c_sup) | set(l_sup) | {x.get("supersedes") for x in ctx["sources"] if x.get("supersedes")}
            for x in ne.get("superseded", []):
                if x not in sup_all:
                    err(f"{n_.get('id')}: {x} is not superseded by any registered entry")
            for x in ne.get("results", []):
                if allres.get(x, (None, {}))[1].get("verdict") != "REFUTED":
                    err(f"{n_.get('id')}: {x} is not a REFUTED result")
            for x in ne.get("statements", []):
                if x not in misstated:
                    err(f"{n_.get('id')}: {x} is not a MISSTATED audit row")
        rowsets = {}
        for inc in cmp2.get("increments", []):
            iid, q, ty = inc.get("id"), inc.get("question"), inc.get("type")
            if q not in CMP_QUESTIONS:
                err(f"{iid}: unknown question {q}")
                continue
            if ty not in INC_TYPES6:
                err(f"{iid}: type {ty} not in {INC_TYPES6}")
            if not inc.get("knowledge"):
                err(f"{iid}: knowledge (one sentence, no score) missing")
            a1, a2 = ans.get((q, "B1"), {}), ans.get((q, "B2"), {})
            s1 = STRENGTH.index(a1["strength"]) if a1.get("strength") in STRENGTH else 0
            s2 = STRENGTH.index(a2["strength"]) if a2.get("strength") in STRENGTH else 0
            if unsupported.get(q) and ty != "UNKNOWN":
                err(f"{iid}: the B2 answer has unsupported terms {unsupported[q]}; the increment must be UNKNOWN (EV-F09)")
            if ty == "UNKNOWN" and not inc.get("open_question"):
                err(f"{iid}: UNKNOWN needs open_question")
            live = [ctm[x] for x in inc.get("contributions", []) if x in ctm and x not in c_sup]
            if len(live) != len(inc.get("contributions", [])):
                err(f"{iid}: contribution unknown or superseded in {inc.get('contributions')}")
            if ty == "THEORY_CANDIDATE" and not any(c.get("novelty_n") == "N3" for c in live):
                err(f"{iid}: THEORY_CANDIDATE needs a live N3 contribution")
            if ty == "EXPLANATORY" and not any(c.get("novelty_n") in ("N2", "N3", "N4") for c in live):
                err(f"{iid}: EXPLANATORY needs a live contribution of N2 or above")
            if ty == "ASSURANCE" and not s2 > s1:
                err(f"{iid}: ASSURANCE needs B2 strength above B1")
            if ty == "CONDITIONAL_ASSURANCE" and (a2.get("strength") != "CONDITIONAL_PROOF" or not s2 > s1 or not inc.get("conditions")):
                err(f"{iid}: CONDITIONAL_ASSURANCE needs B2 CONDITIONAL_PROOF above B1 and the open conditions")
            if ty == "NEGATIVE" and not inc.get("negatives"):
                err(f"{iid}: NEGATIVE needs a negative record")
            for x in inc.get("negatives", []):
                if x not in negs:
                    err(f"{iid}: unknown negative {x}")
            if ty == "NONE" and s2 > s1:
                err(f"{iid}: NONE although B2 is stronger than B1")
            ev = inc.get("evidence", {})
            e1 = a1.get("evidence", {})
            b1set = set(e1.get("sources", [])) | set(e1.get("facts", []))
            mine = set().union(*(set(ev.get(k, [])) for k in ("formal", "audit", "facts", "sources", "contributions")))
            if ty != "UNKNOWN" and not mine - b1set:
                err(f"{iid}: cites nothing that the B1 answer does not already cite")
            for ref in ev.get("formal", []):
                if ref not in thm:
                    err(f"{iid}: {ref} has no active entry in theorems.json")
            key = frozenset(mine)
            if mine and key in rowsets:
                err(f"{iid}: same evidence set as {rowsets[key]}")
            rowsets[key] = iid
        if sorted(i.get("question") for i in cmp2.get("increments", [])) != CMP_QUESTIONS:
            err("comparison-2.json: one increment per question required")

    if not fin:
        return
    fname = "final-7.json" if fin.get("protocol") == "v7" else "final-6.json"
    # EV51 scope (rule 28)
    sc = fin.get("scope", {})
    try:
        with open(os.path.join(EV, "freeze.json"), encoding="utf-8") as f:
            frz = json.load(f)
    except (OSError, ValueError):
        frz = {}
    for p in sc.get("protocols", []):
        if frz.get("files", {}).get(p.get("file")) != p.get("sha256"):
            err(f"{fname} scope: {p.get('file')} hash does not match freeze.json")
    frozen_rounds = {rd.get("round") for rd in rounds if rd.get("frozen") and rd.get("protocol") != fprot}
    if set(sc.get("rounds", [])) != frozen_rounds:
        err(f"{fname} scope: rounds must be exactly the frozen earlier rounds {sorted(frozen_rounds)}")
    if not sc.get("versions") or not sc.get("data_files") or not sc.get("research_questions"):
        err(f"{fname} scope: versions, data_files and research_questions required")
    for x in sc.get("data_files", []):
        if not os.path.exists(os.path.join(ROOT, x.get("file", ""))):
            err(f"{fname} scope: {x.get('file')} does not exist")
    # EV53 novelty review (rule 32)
    nr = {r.get("contribution"): r for r in fin.get("novelty_review", [])}
    for c in live_cts:
        r = nr.get(c.get("id"))
        if r is None:
            err(f"{fname} novelty_review: {c.get('id')} not reviewed")
            continue
        nb, na = r.get("n_before"), r.get("n_after")
        if nb != c.get("novelty_n"):
            err(f"{c.get('id')}: n_before {nb} differs from the registered {c.get('novelty_n')}")
        if na not in NLEVELS or na == "N4":
            err(f"{c.get('id')}: n_after {na} not allowed (no N4 without external review)")
        elif NRANK.get(na, -1) > NRANK.get(nb, -1):
            err(f"{c.get('id')}: n_after {na} above n_before {nb}; EV-VI has no new evidence to raise a level")
        if na == "N3" and (not r.get("priority_limits") or not r.get("independent_confirmation") == "none"):
            err(f"{c.get('id')}: N3 must keep its priority limits and state that no independent confirmation exists")
        if not r.get("reason"):
            err(f"{c.get('id')}: reason missing")
    for x in nr:
        if x not in ctm or x in c_sup:
            err(f"{fname} novelty_review: {x} unknown or superseded")
    # EV56 negatives (rule 33)
    negs6 = fin.get("negatives", [])
    cov = {}
    for n_ in negs6:
        if n_.get("class") not in NEG_CLASSES.values():
            err(f"{n_.get('id')}: class {n_.get('class')} not in {sorted(NEG_CLASSES.values())}")
        if not n_.get("summary"):
            err(f"{n_.get('id')}: summary missing")
        cov[n_.get("ref")] = n_
    def want(ref, cls, what):
        n_ = cov.get(ref)
        if n_ is None:
            err(f"{fname} negatives: {what} {ref} not classified (protocol v6 section 6)")
        elif n_.get("class") != cls:
            err(f"{fname} negatives: {ref} must be {cls}, not {n_.get('class')}")
    for rid, (rd, r) in allres.items():
        if rd.get("protocol") == fprot:
            continue
        if r.get("verdict") in NEG_CLASSES:
            want(rid, NEG_CLASSES[r["verdict"]], "result")
    for nme, d in cmpdocs.items():
        for n_ in d.get("negatives", []):
            want(n_.get("id"), "refuted", nme + " negative")
    for inc in cmp2.get("increments", []) if cmp2 else []:
        if inc.get("type") == "UNKNOWN":
            want(inc.get("id"), "insufficient_evidence", "UNKNOWN increment")
    for rid in misstated:
        want(rid, "refuted", "MISSTATED audit row")
    # EV57 validity
    vt = {v.get("type") for v in fin.get("validity", [])}
    for t in VALIDITY:
        if t not in vt:
            err(f"{fname} validity: no {t} row")
    for v in fin.get("validity", []):
        for k in ("threat", "effect", "mitigation", "residual"):
            if not v.get(k):
                err(f"{v.get('id')}: {k} missing")
    # EV58 reproducibility
    rp = fin.get("reproducibility", {})
    idx = {x.get("file") for x in rp.get("evidence_index", [])}
    for name in sorted(os.listdir(EV)):
        if name.endswith(".json") and "evidence/ev/" + name not in idx:
            err(f"{fname} evidence_index: evidence/ev/{name} not indexed")
    for x in rp.get("evidence_index", []):
        if not x.get("purpose") or "frozen" not in x:
            err(f"evidence_index {x.get('file')}: purpose and frozen required")
    for c in rp.get("commands", []):
        if not c.get("checks"):
            err(f"command {c.get('cmd')!r}: checks missing")
        for s in re.findall(r"scripts/[\w.\-]+", c.get("cmd", "")):
            if not os.path.exists(os.path.join(ROOT, s)):
                err(f"command {c.get('cmd')!r}: {s} does not exist")
    if not rp.get("commands") or not rp.get("versions") or not rp.get("review_packet"):
        err(f"{fname} reproducibility: versions, commands and review_packet required")
    er = rp.get("external_review", {})
    if er.get("status") not in ("PERFORMED", "NOT_PERFORMED"):
        err(f"{fname} external_review.status must be PERFORMED or NOT_PERFORMED")
    if er.get("status") == "PERFORMED" and not any(
            src.get(x, {}).get("kind") == "third_party_confirmation" for x in er.get("sources", [])):
        err(f"{fname} external_review: PERFORMED needs third_party_confirmation sources")
    # EV59 public claims
    keys = set()
    for p in fin.get("public_claims", []):
        pid, cl = p.get("id"), p.get("class")
        if cl not in PUBLIC_CLASSES:
            err(f"{pid}: class {cl} not in {PUBLIC_CLASSES}")
        if not p.get("text"):
            err(f"{pid}: text missing")
        if cl in ("PUBLIC", "CONDITIONAL"):
            bad = [w for w in PUBLIC_FORBIDDEN if w in p.get("text", "")]
            if bad:
                err(f"{pid}: {cl} text uses {bad} (protocol v6 section 9)")
            if not p.get("basis"):
                err(f"{pid}: basis missing")
        for x in p.get("basis", []):
            if x not in allres:
                err(f"{pid}: unknown result {x}")
                continue
            r = allres[x][1]
            if cl == "PUBLIC":
                if r.get("verdict") != "SUPPORTED":
                    err(f"{pid}: PUBLIC rests on {x}, which is {r.get('verdict')}")
                if r.get("claim") in l_sup:
                    err(f"{pid}: PUBLIC rests on {x}, whose claim {r.get('claim')} is superseded")
                if r.get("contribution") in c_sup:
                    err(f"{pid}: PUBLIC rests on {x}, whose contribution is superseded")
        if cl == "CONDITIONAL" and not p.get("conditions"):
            err(f"{pid}: CONDITIONAL needs conditions")
        if cl == "NOT_YET":
            if not p.get("missing"):
                err(f"{pid}: NOT_YET must say what evidence is missing")
            keys.add(p.get("key"))
    for k in NOT_YET_KEYS:
        if k not in keys:
            err(f"{fname} public_claims: NOT_YET {k} missing (protocol v6 section 9)")
    # EV60 closure
    cz = fin.get("closure", {})
    fq = {q.get("id"): q for q in cz.get("final_questions", [])}
    if sorted(fq) != FINAL_QS:
        err(f"{fname} closure: final_questions must be {FINAL_QS}")
    for q in fq.values():
        if q.get("answer") not in FINAL_ANS or not q.get("basis") or not q.get("text"):
            err(f"{q.get('id')}: answer in {FINAL_ANS}, text and basis required")
    if fq.get("FQ3", {}).get("answer") == "YES" and not any(c.get("novelty_n") == "N4" for c in live_cts):
        err("FQ3: YES needs an N4 contribution")
    if fq.get("FQ4", {}).get("answer") == "YES" and not any(
            d.get("r3", {}).get("status") == "ESTABLISHED" for _, d in ctx["impls"]):
        err("FQ4: YES needs an implementation record with R3 ESTABLISHED")
    if not cz.get("obligations") or not cz.get("restart_conditions"):
        err(f"{fname} closure: obligations and restart_conditions required")
    if fin.get("protocol") == "v7" and any("其他分支" in x for x in cz.get("restart_conditions", [])):
        err("final-7.json closure: new theorems in other branches are not a restart condition (protocol v7 rule 40)")
    if cz.get("status") != "CLOSED" or cz.get("version") != "EV v1.0" or not cz.get("update_mechanism"):
        err(f"{fname} closure: status CLOSED, version EV v1.0 and update_mechanism required")



def make_summary6(rounds, st6, cmp2, fin, clm):
    esc = lambda s: str(s).replace("|", "\\|").replace("\n", " ")
    out = ["由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。各维度分开列出，不合计（协议 v6 第 5 节）。\n"]
    rows = st6.get("rows", [])
    out.append("\n**EV52 主张与定理逐条核对**\n\n| 对象 | ACCURATE | IMPRECISE | MISSTATED |\n| --- | --- | --- | --- |\n")
    for k, name in (("theorem", "定理登记"), ("contribution", "贡献"), ("claim", "主张")):
        rs = [r for r in rows if r.get("kind") == k]
        out.append(f"| {name} | " + " | ".join(str(sum(r.get("verdict") == v for r in rs)) for v in AUDIT_VERDICTS) + " |\n")
    out.append("\n| 行 | 对象 | 判定 | 问题 | 更正 |\n| --- | --- | --- | --- | --- |\n")
    for r in rows:
        if r.get("verdict") != "ACCURATE":
            fix = r.get("correction") or (("已被 " + r["refuted_by"] + " 否定") if r.get("refuted_by") else "不登记新版本：" + r.get("impact", ""))
            out.append(f"| {r['id']} | `{r['target']}` | `{r['verdict']}` | {esc(r.get('issue', ''))} | {esc(fix)} |\n")
    if fin:
        out.append("\n**EV53 创新等级复核**\n\n| 贡献 | EV-V | EV-VI | 理由 |\n| --- | --- | --- | --- |\n")
        for r in fin.get("novelty_review", []):
            out.append(f"| {r['contribution']} | {r['n_before']} | {r['n_after']} | {esc(r.get('reason', ''))} |\n")
    if cmp2:
        ans = {(a.get("question"), a.get("group")): a for a in cmp2.get("answers", [])}
        out.append("\n**EV54 分维评分**（语义精确性、证据充分性、事实正确性各取 0–2；括号内是 v5 回答原文按新尺度的重评）\n\n"
                   "| 问题 | 组 | 形式 | 强度 | 语义精确性 | 证据充分性 | 事实正确性 |\n| --- | --- | --- | --- | --- | --- | --- |\n")
        for q in CMP_QUESTIONS:
            for g in CMP_GROUPS:
                a = ans.get((q, g), {})
                v = a.get("v5_rescored", {})
                cell = lambda d: f"{a.get(d)}（{v.get(d)}）"
                out.append(f"| {q} | {g} | {a.get('form')} | `{a.get('strength')}` | {cell('semantic_precision')} | {cell('evidence_sufficiency')} | {cell('factual_correctness')} |\n")
        out.append("\n**EV55 增量**\n\n| 问题 | 类型 | B2 相对 B1 新增的知识 |\n| --- | --- | --- |\n")
        for i in cmp2.get("increments", []):
            out.append(f"| {i['question']} | `{i['type']}` | {esc(i.get('knowledge', ''))} |\n")
        dn = [r for r in cmp2.get("rescoring", []) if r.get("direction") == "down"]
        out.append(f"\n重评下调 {len(dn)} 项：" + "；".join(f"{r['answer']} {r['dimension']} {r['v5']} → {r['v6']}" for r in dn) + "。\n")
    if fin:
        from collections import Counter
        cn = Counter(n.get("class") for n in fin.get("negatives", []))
        out.append("\n**EV56 否定性结果分类**\n\n| 类别 | 条数 |\n| --- | --- |\n")
        for k, name in (("refuted", "主张被否定"), ("insufficient_evidence", "证据不足"), ("out_of_model_scope", "超出模型范围")):
            out.append(f"| {name}（`{k}`） | {cn.get(k, 0)} |\n")
        out.append("\n**EV57 效度**\n\n| 编号 | 类型 | 威胁 | 剩余风险 |\n| --- | --- | --- | --- |\n")
        for v in fin.get("validity", []):
            out.append(f"| {v['id']} | {v['type']} | {esc(v['threat'])} | {esc(v['residual'])} |\n")
        er = fin.get("reproducibility", {}).get("external_review", {})
        out.append(f"\n**EV58** 外部审阅：`{er.get('status')}`。证据索引 {len(fin.get('reproducibility', {}).get('evidence_index', []))} 个文件。\n")
        out.append("\n**EV59 对外主张清单**\n\n| 编号 | 类别 | 主张 | 依据 | 条件或缺少的证据 |\n| --- | --- | --- | --- | --- |\n")
        for p in fin.get("public_claims", []):
            extra = "；".join(p.get("conditions", [])) or p.get("missing", "")
            out.append(f"| {p['id']} | `{p['class']}` | {esc(p['text'])} | {'、'.join(p.get('basis', []))} | {esc(extra)} |\n")
        cz = fin.get("closure", {})
        out.append("\n**EV60 最终问题**\n\n| 问题 | 回答 | 说明 |\n| --- | --- | --- |\n")
        for q in cz.get("final_questions", []):
            out.append(f"| {q['id']} {esc(q['question'])} | `{q['answer']}` | {esc(q['text'])} |\n")
        out.append(f"\n状态：`{cz.get('status')}`，{cz.get('version')}。\n")
    for rd in rounds:
        if rd.get("protocol") not in V6PLUS:
            continue
        out.append(f"\n**评价轮次 `{rd['round']}`**\n\n| 结果 | 主张 | 取代 | 符合程度 | 等级 | 创新 |\n| --- | --- | --- | --- | --- | --- |\n")
        for r in rd.get("results", []):
            c = clm.get(r.get("claim"), {})
            out.append(f"| {r['id']} | {r['claim']} | {c.get('supersedes') or '—'} | `{r['verdict']}` | {r['evidence_level']} | `{r['novelty']}` |\n")
    return "".join(out)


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


STRENGTH_ZH = {"NONE": "无", "STATED": "陈述", "TESTED": "测试", "CONDITIONAL_PROOF": "条件证明", "PROOF": "证明"}
INC_ZH = {"THEORY_CANDIDATE": "候选理论贡献", "EXPLANATORY": "解释性贡献", "ASSURANCE": "保证贡献",
          "CONDITIONAL_ASSURANCE": "条件保证", "NEGATIVE": "否定性贡献", "NONE": "无增量"}


def make_summary5(rounds, cmp_, impls, tdeps, clm):
    out = ["由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。\n"]
    qs = {q["id"]: q for q in cmp_.get("questions", [])}
    ans = {(a.get("question"), a.get("group")): a for a in cmp_.get("answers", [])}
    prec = lambda a: sum(a.get("precision", {}).get(d, 0) for d in PRECISION_DIMS)
    out.append("\n**增量知识矩阵**（EV50）。强度：陈述 < 测试 < 条件证明 < 证明；精确度为量词、范围、前提、结论四项之和（0–8）。\n\n"
               "| 问题 | 研究问题 | B0 文献组 | B1 工程组 | B2 形式化组 | 增量类型 | B2 独有证据 |\n| --- | --- | --- | --- | --- | --- | --- |\n")
    for inc in cmp_.get("increments", []):
        q = inc.get("question")
        cell = lambda g: (lambda a: f"{STRENGTH_ZH.get(a.get('strength'), '?')}，{prec(a)}" if a else "—")(ans.get((q, g)))
        ev = inc.get("evidence", {})
        evs = "、".join([f"`{x}`" for x in ev.get("formal", [])] + list(ev.get("audit", [])) + list(ev.get("contributions", []))
                       + list(ev.get("facts", [])) + list(ev.get("sources", [])) + list(inc.get("negatives", [])))
        out.append(f"| {q} | {qs.get(q, {}).get('topic')} | {cell('B0')} | {cell('B1')} | {cell('B2')} | {INC_ZH.get(inc.get('type'))} | {evs} |\n")
    out.append("\n**否定性贡献**（EV48）\n\n| 编号 | 过度主张 | 出处 | 更正 | 证据 |\n| --- | --- | --- | --- | --- |\n")
    for n_ in cmp_.get("negatives", []):
        ne = n_.get("evidence", {})
        out.append(f"| {n_['id']} | {n_.get('overclaim')} | {n_.get('where')} | {n_.get('correction')} | {'、'.join(ne.get('results', []) + ne.get('superseded', []))} |\n")
    out.append("\n**成本与局限**（EV49）\n\n| 编号 | 度量 | 值 | 方法 |\n| --- | --- | --- | --- |\n")
    for c_ in cmp_.get("costs", []):
        v_ = c_.get("value")
        vs = f"{v_} {c_.get('unit', '')}".strip() if v_ != "UNKNOWN" else f"UNKNOWN（{c_.get('reason')}）"
        out.append(f"| {c_['id']} | {c_.get('metric')} | {vs} | {str(c_.get('method')).replace('|', chr(92) + '|')} |\n")
    v5 = [(n, d) for n, d in impls.items() if d.get("protocol") in V5PLUS]
    for n, d in v5:
        r3 = d.get("r3", {})
        out.append(f"\n**EV-F07：`{n}` 的 R3 分维证据**（取代 `{d.get('supersedes')}`）：R3 = `{r3.get('R3')}`\n\n| 维度 | 状态 | 证据（类型：对象） |\n| --- | --- | --- |\n")
        for k in R3_PARTS:
            pt = r3.get("r3_parts", {}).get(k, {})
            evs = "；".join(f"`{e.get('ref')}`（{e.get('type')}：{e.get('object')}）" for e in pt.get("evidence", []) if isinstance(e, dict)) or "—"
            out.append(f"| {k} | `{pt.get('status')}` | {evs} |\n")
        out.append("\n**EV-F08：依赖边的核对方式**\n\n| 边 | 从 | 到 | 种类 | 核对 |\n| --- | --- | --- | --- | --- |\n")
        for e in d.get("chain", []):
            vb = e.get("verified_by", "—")
            if vb == "term-deps":
                vb = f"term-deps：`{e.get('term_root')}` 到达 {'、'.join(e.get('term_targets', []))}"
            out.append(f"| {e['id']} | {e.get('from')} | {e.get('to')} | `{e.get('kind')}` | {vb} |\n")
    if tdeps:
        out.append(f"\n**证明项依赖**（`scripts/ev-term-deps.py`，{tdeps.get('basis', '')}）\n\n| 根定理 | 到达的桥接定理 | 到达的 NginxFV 模块 | 到达 VST/Clight |\n| --- | --- | --- | --- |\n")
        for r, v in tdeps.get("roots", {}).items():
            out.append(f"| `{r}` | {len(v.get('bridges_reached', []))}：{'、'.join(b.rsplit('.', 1)[1] for b in v.get('bridges_reached', [])) or '—'} | "
                       f"{'、'.join(v.get('nginxfv_modules', [])) or '—'} | {'是' if v.get('vst_or_clight_reached') else '否'} |\n")
    for rd in rounds:
        if rd.get("protocol") != "v5":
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
