#!/usr/bin/env python3
"""EVAL 基准的一致性检查（EVAL09），规则见 docs/eval-protocol.md 与 docs/eval-protocol-v2.md。

  1. 每个登记文件符合最新协议版本的 Schema（v2：evidence/eval/schema-2.json）；标识唯一，引用完整；
  2. 冻结的文件没有被修改（freeze.json）；冻结项锚定到历史提交：协议版本先于依据它的基准合并，
     基准版本的合并提交中文件与清单相同；与 --base 的 freeze.json 相比，已冻结项不得原地更新
     （协议 v2 第 6 节）；--require-history 时缺少历史提交即失败；
  3. 事实、主张、现象中不出现 fv-http 的定义名（EF2），也不出现解释（EF3）；
  4. A 层来源逐节处置，处置引用的现象与主张存在（协议 2.3）；取不到的来源不得登记事实；
  5. 现象的五项去重键互异（协议第 3 节）；每个现象至少有一条 phenomenon 主张与证据槽；
  6. 证据充分性与分母由脚本计算，与登记一致（协议第 7、8 节）；
  7. prior-results.json 的陈述散列与源码一致，固定实例不得登记为全称（协议第 7 节）；
  8. 基线：SD v1.0 指纹与 Profile 3.0 核心、陈述的散列等于 baseline.json 的最后一条；
  9. EVAL-I 期间不存在评分文件；以后的评分文件满足等级的单调性与原因规则；
 10. docs/eval-v1.md 的汇总块与数据一致；
 11. 外部判断五维各自绑定事实（协议 v2 第 2 节）；可靠性与充分性分开计算（第 3 节）；
 12. 评价轮次 evidence/eval/round-<n>/（协议 v3）：评价对象与基准、基线、定理清单一致；定理审计逐条齐全，
     前提状态、可满足性与普遍性自洽；现象—定理对应覆盖全部索引，严格蕴含不建立在分类、结果前提或无依据的前提上；
     评分只在声明的范围内判定，范围外为 NOT_ASSESSED；L1 的类别是源码中的定义，L2 引用的定理在对应表中不是 related；
     轮次报告的汇总块与数据一致。

用法：
  check-eval.py                      检查
  check-eval.py --base REF --require-history   另与 REF 的 freeze.json 比较，并要求完整历史（CI）
  check-eval.py --freeze             把尚未登记的冻结项写入 freeze.json（不改已有项）
  check-eval.py --write-summary      重新生成 docs/eval-v1.md 与各轮次报告的汇总块
  check-eval.py --verify-quotes DIR  把引文与 DIR/<来源编号>.txt 逐字比对（正文不入库）
  check-eval.py --statement M.name   打印一条定理的陈述与散列（登记 prior-results 用）
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import Counter

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
SLOTS = ["trigger", "topology", "readings", "outcome", "connection", "consequence"]
PROTOCOLS = {1: ["docs/eval-protocol.md", "evidence/eval/rubric.json", "evidence/eval/schema.json"],
             2: ["docs/eval-protocol-v2.md", "evidence/eval/rubric-2.json", "evidence/eval/schema-2.json"],
             3: ["docs/eval-protocol-v3.md", "evidence/eval/rubric-3.json", "evidence/eval/schema-3.json"]}
PROTOCOL_FILES = [f for v in sorted(PROTOCOLS) for f in PROTOCOLS[v]]
DIMS = ["boundary", "cardinality", "association", "connection", "consequence"]
DIM_NAMES = {"boundary": "边界", "cardinality": "数目", "association": "归属", "connection": "连接", "consequence": "后果"}
VERIFIED = {"html_text", "pdf_text", "repo_extract"}
BENCH_FILES = ["evidence/eval/sources.json", "evidence/eval/claims.json",
               "evidence/eval/evidence.json", "evidence/eval/benchmark.json"]
DATA = ["sources", "claims", "evidence", "benchmark", "prior-results"]
REPORT = "docs/eval-v1.md"
BEGIN, END = "<!-- eval-summary:begin -->", "<!-- eval-summary:end -->"
LEVELS = ["L1", "L2", "L3", "L4", "L5"]
ROUND_DATA = ["object", "audit", "correspondence", "ratings"]
ROUND_REPORTS = {"round-2": "docs/eval-v2.md"}

# EF2：fv-http 自己的定义名与判定词。来源使用的术语（smuggling、desync 等）不在内。
FORBIDDEN = ["Hidden", "Overread", "DupRead", "BoundaryViolation", "ChainSmuggling", "HopSI", "Exclusive",
             "SDsafe", "SmugglingFree", "StructIntegrity", "RequestIntegrity", "WellAnchored", "req_unique",
             "req_sim", "RfcProfile", "BStep", "PFStable", "ObsLe", "Profile 3.0", "Profile v", "fv-http",
             "SD v1.0", "偏差层", "见证", "已证"]
DOTTED = re.compile(r"\b[A-Z][A-Za-z0-9]*[a-z0-9]\.[a-z][A-Za-z0-9]*_[A-Za-z0-9_']+")


def sha(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


# --- Schema（JSON Schema 的子集） ---

TYPES = {"object": dict, "array": list, "string": str, "boolean": bool}


def validate(v, s, where, err):
    t = s.get("type")
    if t and not isinstance(v, TYPES[t]):
        return err(f"{where}: 应为 {t}")
    if "enum" in s and v not in s["enum"]:
        err(f"{where}: 取值 {v!r} 不在 {s['enum']} 中")
    if "pattern" in s and not re.search(s["pattern"], v):
        err(f"{where}: {v!r} 不符合 {s['pattern']}")
    if len(v) < s.get("minLength", 0) if isinstance(v, str) else False:
        err(f"{where}: 不能为空")
    if isinstance(v, dict):
        for k in s.get("required", []):
            if k not in v:
                err(f"{where}: 缺少 {k}")
        props = s.get("properties", {})
        for k, x in v.items():
            if k in props:
                validate(x, props[k], f"{where}.{k}", err)
            elif s.get("additionalProperties", True) is False:
                err(f"{where}: 未定义的键 {k}")
    if isinstance(v, list):
        if len(v) < s.get("minItems", 0):
            err(f"{where}: 至少需要 {s['minItems']} 项")
        for i, x in enumerate(v):
            if "items" in s:
                name = x.get("id", i) if isinstance(x, dict) else i
                validate(x, s["items"], f"{where}[{name}]", err)


# --- 规则的可执行形式 ---

def sufficiency(slot):
    st = {k: slot[k]["status"] for k in SLOTS}
    if "absent" in (st["readings"], st["outcome"]):
        return "INSUFFICIENT"
    if all(st[k] == "stated" for k in ("topology", "readings", "outcome")) and st["trigger"] != "absent":
        return "SUFFICIENT"
    return "PARTIAL"


def in_denominator(p):
    return p["scope"] == "in" and not p["control"]


def phenomenon_sources(bench, claims):
    by = {c["id"]: c for c in claims["claims"]}
    return {p["id"]: sorted({by[c]["source"] for c in p["claims"] if c in by}) for p in bench["phenomena"]}


def reading_class(s):
    """来源的读取状态（协议 v2 第 3 节）。"""
    return "verified_text" if s["retrieval"] in VERIFIED else "summary_only" if s["retrieval"] == "tool_summary" else "not_obtained"


def reliability(d):
    """现象的可靠性：证据槽与外部判断引用的事实来自哪类来源（协议 v2 第 3 节）。"""
    src = {s["id"]: reading_class(s) for s in d["sources"]["sources"]}
    fsrc = {f["id"]: src.get(f["source"]) for f in d["evidence"]["facts"]}
    used = {p["id"]: {f for k in DIMS for f in p["external"][k]["facts"]} for p in d["benchmark"]["phenomena"]}
    for s in d["evidence"]["slots"]:
        used.setdefault(s["phenomenon"], set()).update(f for k in SLOTS for f in s[k]["facts"])
    out = {}
    for i, fs in used.items():
        kinds = {fsrc.get(f) for f in fs}
        out[i] = "VERIFIED" if kinds == {"verified_text"} else "UNVERIFIED" if kinds == {"summary_only"} else "MIXED"
    return out


def denominators(d):
    """分母与分层，全部由登记数据算出。"""
    bench, claims, src = d["benchmark"], d["claims"], {s["id"]: s for s in d["sources"]["sources"]}
    ph = [p for p in bench["phenomena"] if in_denominator(p)]
    srcs = phenomenon_sources(bench, claims)
    fam = {p["id"]: {src[s]["family"] for s in srcs[p["id"]] if s in src} for p in ph}
    used = {p["id"]: any(src[s]["prior_use"] for s in srcs[p["id"]] if s in src) for p in ph}
    slots = {s["phenomenon"]: sufficiency(s) for s in d["evidence"]["slots"]}
    rel = reliability(d)
    n = lambda it: dict(sorted(Counter(it).items()))
    return {
        "D": len(ph),
        "controls": sum(p["control"] for p in bench["phenomena"]),
        "out_of_scope": sum(p["scope"] == "out" for p in bench["phenomena"]),
        "agreement_candidates": {k: sum(p["external"][k]["value"] != "undetermined"
                                        for p in bench["phenomena"] if p["scope"] == "in") for k in ("boundary", "cardinality")},
        "general_claims": sum(c["kind"] == "general" for c in claims["claims"]),
        "by_direction": n(p["key"]["direction"] for p in ph),
        "by_legs": n(p["key"]["legs"] for p in ph),
        "by_family": n("PortSwigger only" if fam[p["id"]] == {"PortSwigger"} else
                       "both" if "PortSwigger" in fam[p["id"]] else "others only" for p in ph),
        "by_exposure": n("prior_use" if used[p["id"]] else "held_out" for p in ph),
        "by_sufficiency": n(slots.get(p["id"], "MISSING") for p in ph),
        "by_reliability": n(rel.get(p["id"], "MISSING") for p in ph),
    }


def metrics(d, ratings, rubric):
    """评分规则第 8 节的可执行形式；EVAL-I 不调用真实评分，只在回归测试中用合成数据检验。"""
    group = {k: v["group"] for k, v in rubric["reasons"].items()}
    D = {p["id"]: p for p in d["benchmark"]["phenomena"] if in_denominator(p)}
    rows = {r["phenomenon"]: r for r in ratings["ratings"]}
    lv = {i: {x["level"]: x for x in rows[i]["levels"]} for i in D}
    block = {}
    for i in D:
        first = next((lv[i][k] for k in LEVELS if lv[i][k]["verdict"] != "MET"), None)
        block[i] = (first["level"], group[first["reason"]]) if first else (None, None)
    out = {}
    for m in rubric["metrics"]:
        if "met" in m:
            k = LEVELS.index(m["met"])
            low = sum(all(lv[i][x]["verdict"] == "MET" for x in LEVELS[:k + 1]) for i in D)
            hi = low + sum(b[1] == "evidence" and LEVELS.index(b[0]) <= k for b in block.values() if b[0])
            out[m["id"]] = (low, hi, len(D))
        elif m.get("conditional"):
            out[m["id"]] = (sum(rows[i].get("conditional", {}).get("verdict") == "MET" for i in D), len(D))
        elif "blocked" in m:
            hit = lambda g: sum(b[1] == g and LEVELS.index(b[0]) <= 3 for b in block.values() if b[0])
            out[m["id"]] = (hit(m["blocked"]), len(D))
            if "report_with" in m:
                out[m["report_with"]] = (hit(m["report_with"]), len(D))
        else:
            for k in m["dimensions"]:
                comp = agree = total = 0
                for p in d["benchmark"]["phenomena"]:
                    lab = p["external"][k]["value"]
                    if p["scope"] != "in" or lab == "undetermined":
                        continue
                    total += 1
                    v = rows.get(p["id"], {}).get("sd_verdict", "none")
                    if v != "none":
                        comp += 1
                        agree += v == lab
                out[f"{m['id']}.{k}"] = (agree, comp, total)
    return out


# --- 源码陈述 ---

def statement(root, name):
    mod, ident = name.split(".", 1)
    for base in ("theories", "implementations/nginx/bridge"):
        path = f"{base}/{mod}.v"
        if os.path.isfile(os.path.join(root, path)):
            break
    else:
        return None
    src = open(os.path.join(root, path), encoding="utf-8").read()
    out, depth, i = [], 0, 0
    while i < len(src):                     # 去掉（可嵌套的）注释
        two = src[i:i + 2]
        if two == "(*":
            depth, i = depth + 1, i + 2
        elif two == "*)" and depth:
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(src[i])
            i += 1
    m = re.search(r"^\s*((?:Theorem|Lemma|Corollary|Example|Fact|Definition|Fixpoint|Record|Inductive|CoInductive|Class)\s+"
                  + re.escape(ident) + r"(?![\w']).*?\.)(?=\s)", "".join(out), re.S | re.M)
    return (path, re.sub(r"\s+", " ", m.group(1)).strip()) if m else None


def p3_hashes(root):
    text = open(os.path.join(root, "docs/p3-v3-frozen.txt"), encoding="utf-8").read()
    pick = lambda tag: "\n".join(f"{n} {h}" for n, t, h in
                                 re.findall(r"^## (\S+)  \[(\w+)[^\]]*\]\nsha256 ([0-9a-f]{64})", text, re.M) if t == tag)
    return sha(pick("core")), sha(pick("statement"))


def sd_fingerprint(root):
    m = re.search(r"v1\.0 fingerprint: `([0-9a-f]{64})`",
                  open(os.path.join(root, "docs/smuggling-core-v1.md"), encoding="utf-8").read())
    return m.group(1) if m else None


# --- 汇总块 ---

LEGS = {"h1_h1": "H1 前端 → H1 后端", "h2_h1": "H2 前端 → H1 后端", "h3_h1": "H3 前端 → H1 后端",
        "h2_h2": "H2 → H2", "browser_server": "浏览器 → 服务器", "single": "单一组件", "any": "不限链路"}


def summary(d, rubric):
    n = denominators(d)
    src = d["sources"]["sources"]
    slots = {s["phenomenon"]: sufficiency(s) for s in d["evidence"]["slots"]}
    srcs = phenomenon_sources(d["benchmark"], d["claims"])
    a = [s for s in src if s["tier"] == "A"]
    rc = Counter(reading_class(s) for s in a)
    rel = reliability(d)
    mark = {"yes": "是", "no": "否", "undetermined": "—"}
    L = ["", f"基准版本 `{d['benchmark']['version']}`（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。", "",
         "| 项 | 数目 |", "| --- | --- |",
         f"| A 层来源：全文取得并逐字核验 / 只经摘要读取 / 没有取得 | {rc['verified_text']} / {rc['summary_only']} / {rc['not_obtained']} |",
         f"| B 层来源（只登记书目） | {sum(s['tier'] == 'B' for s in src)} |",
         f"| 主张 / 事实 / 案例 | {len(d['claims']['claims'])} / {len(d['evidence']['facts'])} / {len(d['benchmark']['cases'])} |",
         f"| **主分母 D（现象）** | **{n['D']}** |",
         f"| 对照 / 范围外 | {n['controls']} / {n['out_of_scope']} |",
         f"| 外部判断确定的现象与对照（一致率的候选分母）：边界 / 数目 | {n['agreement_candidates']['boundary']} / {n['agreement_candidates']['cardinality']} |",
         f"| 一般主张（另计） | {n['general_claims']} |", "", "**主分母的分层**", "", "| 分层 | 分布 |", "| --- | --- |"]
    nice = lambda x: "、".join(f"{LEGS.get(k, k)} {v}" for k, v in x.items())
    for k, t in (("by_direction", "方向"), ("by_legs", "链路形态"), ("by_family", "来源家族"),
                 ("by_exposure", "先验接触"), ("by_sufficiency", "来源侧充分性"), ("by_reliability", "证据可靠性")):
        L.append(f"| {t} | {nice(n[k])} |")
    L += ["", "**现象清单**（外部判断五维：边界、数目、归属、连接、后果；是 / 否 / — 未确定）", "",
          "| 编号 | 现象 | 方向 | 链路 | 来源数 | 充分性 | 可靠性 | 边界 | 数目 | 归属 | 连接 | 后果 |",
          "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
    for p in d["benchmark"]["phenomena"]:
        tag = "（对照）" if p["control"] else "（范围外）" if p["scope"] == "out" else ""
        L.append(f"| {p['id']}{tag} | {p['title']} | {p['key']['direction']} | {LEGS[p['key']['legs']]} | "
                 f"{len(srcs[p['id']])} | {slots.get(p['id'], '—')} | {rel.get(p['id'], '—')} | "
                 + " | ".join(mark[p["external"][k]["value"]] for k in DIMS) + " |")
    L += ["", "**成绩单**", "", "| 核心指标 | 当前结果 | 分母 |", "| --- | --- | --- |"]
    for m in rubric["metrics"]:
        if m.get("special"):
            for k in m["dimensions"]:
                L.append(f"| {m['name']}（{DIM_NAMES[k]}维） | 待评价 | 不超过 {n['agreement_candidates'][k]} |")
            continue
        L.append(f"| {'**' + m['name'] + '**（主指标）' if m.get('primary') else m['name']} | 待评价 | {n['D']} |")
    return "\n".join(L + [""])


# --- 检查 ---

class Checker:
    def __init__(self, root=ROOT, git=True, base=None, require_history=False):
        self.root, self.git, self.errors, self.notes, self.d = root, git, [], [], {}
        self.base, self.require_history = base, require_history
        have = [v for v in sorted(PROTOCOLS) if all(os.path.isfile(self.path(f)) for f in PROTOCOLS[v])]
        self.version = have[-1] if have else None

    def err(self, m):
        self.errors.append(m)

    def path(self, *p):
        return os.path.join(self.root, *p)

    def load(self, name, version=None):
        version = version or self.version
        if name in ("schema", "rubric") and version:
            name = os.path.basename(PROTOCOLS[version][2 if name == "schema" else 1])[:-5]
        p = self.path("evidence", "eval", name + ".json")
        if not os.path.isfile(p):
            return None
        try:
            return json.load(open(p, encoding="utf-8"))
        except ValueError as e:
            self.err(f"{name}.json: {e}")

    def run(self):
        self.schema, self.rubric = self.load("schema"), self.load("rubric")
        if not self.schema or not self.rubric:
            self.err("缺少 schema.json 或 rubric.json")
            return self.errors
        for n in DATA + ["baseline"]:
            v = self.load(n)
            if v is not None:
                before = len(self.errors)
                validate(v, self.schema["$defs"][n], n, self.err)
                if len(self.errors) == before:
                    self.d[n] = v
        if self.errors:
            return self.errors
        self.check_freeze()
        self.check_baseline()
        have = [n for n in DATA if n in self.d]
        if have and len(have) < len(DATA):
            self.err(f"基准文件不齐：只有 {have}")
        elif have:
            self.check_benchmark()
            self.check_prior()
            if not self.errors:
                self.check_report()
        self.check_ratings()
        if not self.errors:
            self.check_rounds()
        return self.errors

    def rounds(self):
        base = self.path("evidence", "eval")
        return sorted(d for d in os.listdir(base) if d.startswith("round-") and os.path.isdir(os.path.join(base, d)))

    def round_files(self, r):
        return [f"evidence/eval/{r}/{n}.json" for n in ROUND_DATA]

    def git_ok(self, *args):
        return not subprocess.run(["git", "-C", self.root, *args], capture_output=True).returncode

    def git_show(self, rev, f):
        r = subprocess.run(["git", "-C", self.root, "show", f"{rev}:{f}"], capture_output=True)
        return None if r.returncode else r.stdout

    def anchored(self, c, what):
        """提交 c 在当前历史中可用；浅克隆时按 --require-history 报错或跳过。"""
        if not self.git_ok("cat-file", "-e", c + "^{commit}"):
            if self.require_history:
                self.err(f"{what} 的提交 {c[:12]} 不在本地历史中（要求完整历史）")
            else:
                self.notes.append(f"提交 {c[:12]} 不在本地历史中（浅克隆），跳过{what}的锚定核对")
            return False
        if not self.git_ok("merge-base", "--is-ancestor", c, "HEAD"):
            self.err(f"{what} 的提交 {c[:12]} 不是当前历史的祖先")
            return False
        return True

    def check_freeze(self):
        fz = self.load("freeze") or {}
        files = fz.get("files", {})
        protocols = fz.get("protocols", {})
        benches = fz.get("benchmarks", [])
        need = [f for v in PROTOCOLS for f in PROTOCOLS[v] if os.path.isfile(self.path(f))]
        need += BENCH_FILES if "benchmark" in self.d else []
        rounds = fz.get("rounds", [])
        for r in self.rounds():
            need += [f for f in self.round_files(r) if os.path.isfile(self.path(f))]
            if not any(x["round"] == r for x in rounds):
                self.err(f"freeze.json 的 rounds 没有登记轮次 {r}")
        for f in need:
            if f not in files:
                self.err(f"{f} 尚未冻结（--freeze）")
        for f, h in files.items():
            if not os.path.isfile(self.path(f)):
                self.err(f"冻结文件 {f} 不存在")
            elif sha(open(self.path(f), "rb").read()) != h:
                self.err(f"冻结文件 {f} 已被修改；改规则或基准须新建版本（协议 v2 第 6 节）")
        for v in PROTOCOLS:
            if all(os.path.isfile(self.path(f)) for f in PROTOCOLS[v]) and str(v) not in protocols:
                self.err(f"freeze.json 的 protocols 缺少协议 v{v}")
        if "benchmark" in self.d and not any(b["files"] == BENCH_FILES for b in benches):
            self.err("freeze.json 的 benchmarks 没有登记当前基准文件")
        for b in benches + rounds:
            pv = str(b["protocol"])
            if not protocols.get(pv):
                self.err(f"{label(b)} 依据的协议 v{pv} 没有登记合并提交：协议必须先于基准与评价轮次合并")
        if self.git:
            for v, c in protocols.items():
                if not c or not self.anchored(c, f"协议 v{v}"):
                    continue
                for f in PROTOCOLS[int(v)]:
                    got = self.git_show(c, f)
                    if got is None or sha(got) != files.get(f):
                        self.err(f"{f} 在协议 v{v} 的提交中的内容与冻结散列不同")
                for b in benches + rounds:
                    if str(b["protocol"]) == v:
                        for f in b["files"]:
                            if self.git_show(c, f) is not None:
                                self.err(f"{f} 在协议 v{v} 的提交中已存在：协议没有先于{label(b)}")
            for b in benches + rounds:
                c = b.get("commit")
                if not c or not self.anchored(c, label(b)):
                    continue
                for f in b["files"]:
                    got = self.git_show(c, f)
                    if got is None or sha(got) != files.get(f):
                        self.err(f"{f} 在{label(b)}的合并提交中的内容与冻结散列不同：已冻结项不能原地更新")
        if self.base:
            self.check_immutable(fz)

    def check_immutable(self, fz):
        """与基准分支的 freeze.json 比较：已冻结项只能新增，null 的提交只能填一次（协议 v2 第 6 节第 5 条）。"""
        raw = self.git_show(self.base, "evidence/eval/freeze.json") if self.git else None
        if raw is None:
            if self.git and not self.git_ok("cat-file", "-e", self.base + "^{commit}"):
                (self.err if self.require_history else self.notes.append)(f"基准分支 {self.base} 不在本地历史中，无法核对冻结项")
            return
        old = json.loads(raw)
        for f, h in old.get("files", {}).items():
            if fz.get("files", {}).get(f) != h:
                self.err(f"冻结项 {f} 的散列被改动或删除：已冻结项不能原地更新")
        oldp = dict(old.get("protocols", {}))
        if "protocol_commit" in old:
            oldp.setdefault("1", old["protocol_commit"])
        for v, c in oldp.items():
            if c and fz.get("protocols", {}).get(v) != c:
                self.err(f"协议 v{v} 已登记的提交被改动或删除")
        now = {label(b): b for b in fz.get("benchmarks", []) + fz.get("rounds", [])}
        for b in old.get("benchmarks", []) + old.get("rounds", []):
            n = now.get(label(b))
            if not n:
                self.err(f"{label(b)} 的冻结条目被删除")
                continue
            if {k: v for k, v in n.items() if k != "commit"} != {k: v for k, v in b.items() if k != "commit"}:
                self.err(f"{label(b)} 的冻结条目被改动")
            if b.get("commit") and n.get("commit") != b["commit"]:
                self.err(f"{label(b)} 已登记的合并提交被改动")

    def check_baseline(self):
        if "baseline" not in self.d:
            return self.err("缺少 baseline.json")
        r = self.d["baseline"]["records"][-1]
        core, stmt = p3_hashes(self.root)
        now = {"sd_fingerprint": sd_fingerprint(self.root), "p3_core_sha256": core, "p3_statement_sha256": stmt}
        for k, v in now.items():
            if r[k] != v:
                self.err(f"被评价对象已改变（{k}，现为 {v}）：在 baseline.json 追加一条记录并写明原因")

    def text(self, where, s):
        for w in FORBIDDEN:
            if w in s:
                self.err(f"{where}: 出现 fv-http 的用语 {w!r}（EF2）")
        for m in DOTTED.findall(s):
            self.err(f"{where}: 出现定理名 {m!r}（EF2）")

    def check_benchmark(self):
        d, err = self.d, self.err
        src = d["sources"]["sources"]
        sets = {"来源": [s["id"] for s in src], "主张": [c["id"] for c in d["claims"]["claims"]],
                "事实": [f["id"] for f in d["evidence"]["facts"]], "现象": [p["id"] for p in d["benchmark"]["phenomena"]],
                "案例": [c["id"] for c in d["benchmark"]["cases"]], "证据槽": [s["phenomenon"] for s in d["evidence"]["slots"]]}
        for k, ids in sets.items():
            for i, c in Counter(ids).items():
                if c > 1:
                    err(f"{k} {i} 重复")
        S = {s["id"]: s for s in src}
        C = {c["id"]: c for c in d["claims"]["claims"]}
        F = {f["id"]: f for f in d["evidence"]["facts"]}
        P = {p["id"]: p for p in d["benchmark"]["phenomena"]}
        def ref(where, ids, table):
            for i in ids:
                if i not in table:
                    err(f"{where}: 引用的 {i} 不存在")

        for s in src:
            w = s["id"]
            if s["tier"] == "B":
                if s["sections"]:
                    err(f"{w}: B 层来源不做抽取")
                if s["routes"] != ["R5"]:
                    err(f"{w}: 经 R1–R4 进入的来源属于 A 层")
                continue
            if s["retrieval"] == "not_obtained":
                if s["sections"]:
                    err(f"{w}: 取不到正文，不应有章节处置")
                if "note" not in s:
                    err(f"{w}: 取不到正文须写明原因")
                continue
            if s["retrieval"] in ("html_text", "pdf_text") and "text_sha256" not in s:
                err(f"{w}: 全文抽取须登记 text_sha256")
            if not s["sections"]:
                err(f"{w}: A 层来源须逐节处置")
            for x in s["sections"]:
                ww = f"{w}「{x['heading']}」"
                if x["disposition"] == "excluded":
                    if "reason" not in x:
                        err(f"{ww}: 排除须写理由")
                    if x.get("reason") == "X-CASE" and not x.get("refs"):
                        err(f"{ww}: X-CASE 须指明现象")
                elif not x.get("refs"):
                    err(f"{ww}: 处置 {x['disposition']} 须列编号")
                ref(ww, x.get("refs", []), {**P, **C})
        for f in F.values():
            ref(f["id"], [f["source"]], S)
            s = S.get(f["source"])
            if s and (s["tier"] == "B" or s["retrieval"] == "not_obtained"):
                err(f"{f['id']}: 来源 {s['id']} 没有取得正文，不能作为事实依据")
            self.text(f["id"], f["statement"])
        for c in C.values():
            w = c["id"]
            ref(w, [c["source"]], S)
            ref(w, c["facts"], F)
            self.text(w, c["statement"])
            for i in c["facts"]:
                if i in F and F[i]["source"] != c["source"]:
                    err(f"{w}: 事实 {i} 来自另一来源")
            if (c["kind"] == "phenomenon") != ("phenomenon" in c):
                err(f"{w}: 只有 phenomenon 类主张指向现象，且必须指向")
            elif "phenomenon" in c:
                ref(w, [c["phenomenon"]], P)
                if c["phenomenon"] in P and w not in P[c["phenomenon"]]["claims"]:
                    err(f"{w}: 现象 {c['phenomenon']} 没有列出它")
        heads = {s["id"]: {x["heading"] for x in s["sections"]} for s in src}
        for c in C.values():
            if c["source"] in heads and c["section"] not in heads[c["source"]]:
                err(f"{c['id']}: 章节「{c['section']}」不在来源的处置表中")
        listed = {(s["id"], r) for s in src for x in s["sections"] for r in x.get("refs", [])}
        keys = {}
        for p in P.values():
            w = p["id"]
            k = tuple(p["key"][x].strip().lower() for x in ("direction", "legs", "upstream_reading", "downstream_reading", "result"))
            if k in keys:
                err(f"{w}: 去重键与 {keys[k]} 相同，应合并（协议第 3 节）")
            keys[k] = w
            self.text(w, " ".join([p["title"], p["description"], *p["key"].values()]))
            ref(w, p["claims"], C)
            own = {C[c]["source"] for c in p["claims"] if c in C}
            for k in DIMS:
                x = p["external"][k]
                ref(f"{w}.{k}", x["facts"], F)
                if x["value"] != "undetermined" and not x["facts"]:
                    err(f"{w}.{k}: 外部判断 {x['value']} 须有事实依据（协议 v2 第 2 节）")
                if x["value"] == "undetermined" and x["facts"]:
                    err(f"{w}.{k}: undetermined 不绑定事实，依据写在 note 中")
                for f in x["facts"]:
                    if f in F and F[f]["source"] not in own:
                        err(f"{w}.{k}: 事实 {f} 的来源没有关于该现象的主张")
                if "note" in x:
                    self.text(f"{w}.{k}", x["note"])
            for c in p["claims"]:
                if c in C and C[c].get("phenomenon") != w:
                    err(f"{w}: 主张 {c} 不指向它")
                if c in C and (C[c]["source"], w) not in listed:
                    err(f"{w}: 来源 {C[c]['source']} 的章节处置没有列出它")
            if p["scope"] == "out" and "scope_note" not in p:
                err(f"{w}: 范围外须写明理由")
        slots = {s["phenomenon"]: s for s in d["evidence"]["slots"]}
        for i in P:
            if i not in slots:
                err(f"{i}: 没有证据槽")
        used = set()
        for i, s in slots.items():
            ref(f"证据槽 {i}", [i], P)
            for k in SLOTS:
                w = f"证据槽 {i}.{k}"
                ref(w, s[k]["facts"], F)
                used |= set(s[k]["facts"])
                if (s[k]["status"] == "absent") != (not s[k]["facts"]):
                    err(f"{w}: absent 当且仅当没有事实")
                for f in s[k]["facts"]:
                    if f in F and i in P and F[f]["source"] not in {C[c]["source"] for c in P[i]["claims"] if c in C}:
                        err(f"{w}: 事实 {f} 的来源没有关于该现象的主张")
        used |= {f for c in C.values() for f in c["facts"]} | {f for c in d["benchmark"]["cases"] for f in c["facts"]}
        used |= {f for p in P.values() for k in DIMS for f in p["external"][k]["facts"]}
        for f in sorted(set(F) - used):
            err(f"{f}: 没有被任何主张、案例或证据槽引用")
        for c in d["benchmark"]["cases"]:
            ref(c["id"], c["phenomena"], P)
            ref(c["id"], c["facts"], F)
            ref(c["id"], [c["source"]], S)
        for m in d["benchmark"]["merge_log"]:
            ref("merge_log", m["phenomena"], P)
        logged = {(m["action"], i) for m in d["benchmark"]["merge_log"] for i in m["phenomena"]}
        for p in P.values():
            if p["control"] and ("control", p["id"]) not in logged:
                err(f"{p['id']}: 对照须在 merge_log 中说明")
            if p["scope"] == "out" and ("out", p["id"]) not in logged:
                err(f"{p['id']}: 范围外须在 merge_log 中说明")
        if not self.errors and d["benchmark"]["denominators"] != denominators(d):
            err(f"登记的分母与计算结果不同：{json.dumps(denominators(d), ensure_ascii=False)}")

    def check_prior(self):
        names = {}
        P = {p["id"] for p in self.d["benchmark"]["phenomena"]}
        for t in self.d["prior-results"]["theorems"]:
            w = t["name"]
            if w in names:
                self.err(f"prior-results: {w} 重复")
            names[w] = t
            got = statement(self.root, w)
            if not got:
                self.err(f"prior-results: 源码中找不到 {w}")
            elif got[0] != t["file"] or sha(got[1]) != t["sha256"]:
                self.err(f"prior-results: {w} 的陈述与登记不同，须重新核对（现为 {got[0]} {sha(got[1])}）")
            if t["fixed_instance"] and t["shape"] == "universal":
                self.err(f"prior-results: {w} 是固定实例，不能登记为全称（IC4）")
            if t["shape"] == "fixed_witness" and not t["fixed_instance"]:
                self.err(f"prior-results: {w} 的 shape 与 fixed_instance 不一致")
            for f in t["prior_docs"]:
                if not os.path.isfile(self.path(f)):
                    self.err(f"prior-results: {w} 引用的 {f} 不存在")
        for l in self.d["prior-results"]["links"]:
            if l["phenomenon"] not in P:
                self.err(f"prior-results: 现象 {l['phenomenon']} 不存在")
            for t in l["theorems"]:
                if t not in names:
                    self.err(f"prior-results: {l['phenomenon']} 引用了未登记的 {t}")
            for f in l["claimed_by"]:
                if not os.path.isfile(self.path(f)):
                    self.err(f"prior-results: {l['phenomenon']} 引用的 {f} 不存在")
        linked = Counter(l["phenomenon"] for l in self.d["prior-results"]["links"])
        for i in sorted(P):
            if linked[i] != 1:
                self.err(f"prior-results: 现象 {i} 须恰有一条索引（没有已有成果也要登记）")

    def check_ratings(self):
        """评分文件 ratings-*.json：EVAL-I 不允许存在；启动后检查单调性与原因。"""
        base = self.path("evidence", "eval")
        files = sorted(f for f in os.listdir(base) if f.startswith("ratings"))
        fz = self.load("freeze") or {}
        if files and not fz.get("rating_opened"):
            return self.err(f"EVAL-I 不允许评分文件：{files}")
        schema, rubric = self.load("schema", 2), self.load("rubric", 2)     # EVAL-I 形式的评分文件按协议 v2
        for f in files:
            r = json.load(open(os.path.join(base, f), encoding="utf-8"))
            before = len(self.errors)
            validate(r, schema["$defs"]["ratings"], f, self.err)
            if len(self.errors) == before:
                check_rating_rows(r, self.d["benchmark"], rubric, self.err)

    def bench_rubric(self):
        """EVAL-I 报告的汇总按基准所依据的协议版本的评分规则生成。"""
        fz = self.load("freeze") or {}
        v = next((b["protocol"] for b in fz.get("benchmarks", []) if b["files"] == BENCH_FILES), self.version)
        return self.load("rubric", v)

    def check_report(self):
        p = self.path(REPORT)
        if not os.path.isfile(p):
            return self.err(f"缺少 {REPORT}")
        t = open(p, encoding="utf-8").read()
        if BEGIN not in t or END not in t:
            return self.err(f"{REPORT} 没有汇总块")
        if t.split(BEGIN)[1].split(END)[0] != summary(self.d, self.bench_rubric()):
            self.err(f"{REPORT} 的汇总块过期（--write-summary）")

    # --- 评价轮次（协议 v3） ---

    def check_rounds(self):
        for r in self.rounds():
            self.check_round(r)

    def round_data(self, r):
        out = {}
        for n in ROUND_DATA:
            p = self.path("evidence", "eval", r, n + ".json")
            if not os.path.isfile(p):
                self.err(f"{r}: 缺少 {n}.json")
                continue
            try:
                out[n] = json.load(open(p, encoding="utf-8"))
            except ValueError as e:
                self.err(f"{r}/{n}.json: {e}")
        return out

    def check_round(self, r):
        err = self.err
        if self.version < 3:
            return err(f"{r}: 评价轮次需要协议 v3")
        if "benchmark" not in self.d:
            return err(f"{r}: 没有基准")
        schema = self.load("schema", 3)
        rd = self.round_data(r)
        before = len(self.errors)
        for n, v in rd.items():
            validate(v, schema["$defs"][n], f"{r}/{n}", err)
        if len(self.errors) != before or len(rd) != len(ROUND_DATA):
            return
        for n in ROUND_DATA[1:]:
            if rd[n]["round"] != r:
                err(f"{r}/{n}: round 应为 {r}")
        if rd["object"]["round"] != r:
            err(f"{r}/object: round 应为 {r}")
        ob, au, co, ra = (rd[n] for n in ROUND_DATA)
        # 第 1 节：评价对象
        fz = self.load("freeze") or {}
        bench = self.d["benchmark"]
        reg = next((b for b in fz.get("benchmarks", []) if b["version"] == ob["benchmark"]["version"]), None)
        if ob["benchmark"]["version"] != bench["version"]:
            err(f"{r}/object: 基准版本 {ob['benchmark']['version']} 不是当前基准 {bench['version']}")
        if not reg or reg.get("commit") != ob["benchmark"]["commit"]:
            err(f"{r}/object: 基准的合并提交与 freeze.json 的登记不同")
        last = self.d["baseline"]["records"][-1]
        for k, v in ob["baseline"].items():
            if last.get(k) != v:
                err(f"{r}/object: 基线 {k} 与 baseline.json 的最后一条不同")
        prior = {t["name"]: t for t in self.d["prior-results"]["theorems"]}
        T = {}
        for t in ob["theorems"]:
            w = t["name"]
            if w in T:
                err(f"{r}/object: 定理 {w} 重复")
            T[w] = t
            if w not in prior:
                err(f"{r}/object: {w} 不在 prior-results.json 中：本轮不得新增定理")
            elif (prior[w]["file"], prior[w]["sha256"]) != (t["file"], t["sha256"]):
                err(f"{r}/object: {w} 的文件或陈述散列与登记不同")
        # 第 2 节：定理审计
        A = {}
        for t in au["theorems"]:
            w = f"{r}/audit {t['name']}"
            if t["name"] in A:
                err(f"{w}: 重复")
            A[t["name"]] = t
            if t["name"] not in T:
                err(f"{w}: 不在评价对象的定理清单中")
            pr = t["premises"]
            for i, x in enumerate(pr):
                if (x["status"] == "case") != (x["kind"] in ("wellformed", "input")):
                    err(f"{w}.premises[{i}]: wellformed 与 input 类前提且只有它们记 case")
                if x["status"] in ("discharged", "external_basis") and "ref" not in x:
                    err(f"{w}.premises[{i}]: {x['status']} 须写明依据")
                if x["status"] == "discharged" and "ref" in x and not statement(self.root, x["ref"]):
                    err(f"{w}.premises[{i}]: 消去前提的 {x['ref']} 在源码中找不到")
            sat = t["satisfiable"]["status"]
            if (sat == "trivial") != (not pr):
                err(f"{w}: 没有前提时且仅在此时可满足性为 trivial")
            if sat == "by_construction" and any(x["kind"] != "wellformed" for x in pr):
                err(f"{w}: by_construction 只适用于只有良构前提的定理")
            if sat == "witnessed":
                ref_ = t["satisfiable"].get("ref")
                if not ref_ or not statement(self.root, ref_):
                    err(f"{w}: witnessed 须写明源码中存在的见证")
            if sat == "none" and not t["satisfiable"].get("why"):
                err(f"{w}: 没有可满足性证据时须说明")
            if t["leak"]["status"] != "none" and not t["leak"].get("why"):
                err(f"{w}: 结论泄漏须写明出处")
            g = t["generality"]
            if g == "universal" and any(x["kind"] not in ("wellformed", "input") for x in pr):
                err(f"{w}: universal 只能有良构前提与输入条件，否则为 parametric")
            if t["name"] in prior and prior[t["name"]]["fixed_instance"] and g in ("universal", "parametric") \
                    and "fixed" not in t["corrections"]:
                err(f"{w}: EVAL-I 登记为固定实例，改为 {g} 须在 corrections 中说明（fixed）")
        for n in T:
            if n not in A:
                err(f"{r}/audit: 定理 {n} 没有审计记录")
        # 第 3 节：现象—定理对应
        P = {p["id"]: p for p in bench["phenomena"]}
        C = {c["id"]: c for c in self.d["claims"]["claims"]}
        need = {(l["phenomenon"], t) for l in self.d["prior-results"]["links"] for t in l["theorems"]}
        rel = {}
        for x in co["rows"]:
            k = (x["phenomenon"], x["theorem"])
            w = f"{r}/correspondence {k[0]}—{k[1]}"
            if k in rel:
                err(f"{w}: 重复")
            rel[k] = x["relation"]
            if k not in need:
                err(f"{w}: 不是 EVAL-I 索引中的现象—定理对")
            for c in x["claims"]:
                if c not in C or C[c].get("phenomenon") != x["phenomenon"]:
                    err(f"{w}: 主张 {c} 不属于该现象")
            a = A.get(x["theorem"])
            if not a:
                continue
            if (x["ic1"] == "n/a") != (not a["premises"]):
                err(f"{w}: 定理没有前提时且仅在此时 IC1 为 n/a")
            if any(p["kind"] == "outcome" for p in a["premises"]) and x["ic1"] != "fail":
                err(f"{w}: 定理的前提直接写入了结果，IC1 须为 fail")
            if x["relation"] == "strict":
                if a["generality"] == "classification":
                    err(f"{w}: 分类计算不能作为严格蕴含")
                if any(p["status"] == "unfounded" for p in a["premises"]):
                    err(f"{w}: 有无依据的前提，不能是严格蕴含（IC5）")
                if x["ic1"] == "fail" or x["ic2"] == "fail":
                    err(f"{w}: IC1 或 IC2 未通过，不能是严格蕴含")
        for k in sorted(need - set(rel)):
            err(f"{r}/correspondence: 缺少 {k[0]}—{k[1]}")
        # 第 4 节：评分
        self.check_round_ratings(r, ra, ob, T, rel, P)
        if not self.errors:
            rep = ROUND_REPORTS.get(r)
            if not rep or not os.path.isfile(self.path(rep)):
                return err(f"{r}: 缺少轮次报告 {rep}")
            t = open(self.path(rep), encoding="utf-8").read()
            if BEGIN not in t or END not in t:
                return err(f"{rep} 没有汇总块")
            if t.split(BEGIN)[1].split(END)[0] != round_summary(self.d, rd, self.load("rubric", 3)):
                err(f"{rep} 的汇总块过期（--write-summary）")

    def check_round_ratings(self, r, ra, ob, T, rel, P):
        err = self.err
        if ra["baseline"] != ob["baseline"]["commit"] or ra["benchmark"] != ob["benchmark"]["version"]:
            err(f"{r}/ratings: 基线或基准与评价对象不同")
        scope = ra["scope"]
        if scope != LEVELS[:len(scope)]:
            err(f"{r}/ratings: 范围须是从 L1 起连续的等级")
        facts = {}
        for s in self.d["evidence"]["slots"]:
            facts.setdefault(s["phenomenon"], set()).update(f for k in SLOTS for f in s[k]["facts"])
        C = {c["id"]: c for c in self.d["claims"]["claims"]}
        for p in P.values():
            facts.setdefault(p["id"], set()).update(f for c in p["claims"] if c in C for f in C[c]["facts"])
        need = {i for i, p in P.items() if in_denominator(p)}
        rows = Counter(x["phenomenon"] for x in ra["ratings"])
        for i in sorted(need):
            if rows[i] != 1:
                err(f"{r}/ratings: 现象 {i} 须恰有一行（分母不可缺行）")
        for x in ra["ratings"]:
            w = f"{r}/ratings {x['phenomenon']}"
            if x["phenomenon"] not in P:
                err(f"{w}: 现象不存在")
                continue
            if rows[x["phenomenon"]] > 1:
                continue
            if [l["level"] for l in x["levels"]] != LEVELS:
                err(f"{w}: 须依次给出 L1–L5")
                continue
            stopped = False
            for l in x["levels"]:
                v, reason, ww = l["verdict"], l.get("reason"), f"{w}.{l['level']}"
                if l["level"] not in scope:
                    if v != "NOT_ASSESSED" or reason:
                        err(f"{ww}: 范围外的等级只能是 NOT_ASSESSED，不带原因（协议 v3 第 4 节）")
                    continue
                if v == "NOT_ASSESSED":
                    err(f"{ww}: 范围内不得使用 NOT_ASSESSED")
                    continue
                if stopped != (v == "NOT_REACHED"):
                    err(f"{ww}: 首个未达到的等级之后必须且只能是 NOT_REACHED")
                if v in ("NOT_MET", "UNKNOWN"):
                    stopped = True
                    if not reason or self.load("rubric", 3)["reasons"][reason]["verdict"] != v:
                        err(f"{ww}: {v} 的原因 {reason} 不符合评分规则")
                    if v == "UNKNOWN" and not l.get("missing"):
                        err(f"{ww}: UNKNOWN 须写明缺少的事实")
                elif reason:
                    err(f"{ww}: {v} 不带原因")
                if v == "MET" and l["level"] == "L1":
                    if not l.get("category") or not statement(self.root, l["category"]):
                        err(f"{ww}: L1 须写出源码中存在的类别定义")
                    if not l.get("facts"):
                        err(f"{ww}: L1 须列出满足类别条件的事实")
                    for f in l.get("facts", []):
                        if f not in facts[x["phenomenon"]]:
                            err(f"{ww}: 事实 {f} 不属于该现象")
                if v == "MET" and l["level"] == "L2":
                    if not l.get("theorems"):
                        err(f"{ww}: L2 须引用定理")
                    for t in l.get("theorems", []):
                        if t not in T:
                            err(f"{ww}: {t} 不在评价对象的定理清单中")
                        elif rel.get((x["phenomenon"], t)) in (None, "related"):
                            err(f"{ww}: {t} 与该现象的对应关系是 {rel.get((x['phenomenon'], t))}，不能支持 L2")
            if "L3" not in scope:
                if x["conditional"]["verdict"] != "NOT_ASSESSED" or x["sd_verdict"] != "not_assessed":
                    err(f"{w}: 范围不含 L3 时条件推导为 NOT_ASSESSED、SD 判定为 not_assessed")


def label(b):
    return f"基准 {b['version']}" if "version" in b else f"评价轮次 {b['round']}"


def check_rating_rows(r, bench, rubric, err):
    need = {p["id"] for p in bench["phenomena"] if in_denominator(p)}
    rows = Counter(x["phenomenon"] for x in r["ratings"])
    for i in need:
        if rows[i] != 1:
            err(f"评分: 现象 {i} 须恰有一行（分母不可缺行）")
    for x in r["ratings"]:
        w = f"评分 {x['phenomenon']}"
        if [l["level"] for l in x["levels"]] != LEVELS:
            err(f"{w}: 须依次给出 L1–L5")
            continue
        stopped = False
        for l in x["levels"]:
            v, reason = l["verdict"], l.get("reason")
            if stopped != (v == "NOT_REACHED"):
                err(f"{w}.{l['level']}: 首个未达到的等级之后必须且只能是 NOT_REACHED")
            if v in ("NOT_MET", "UNKNOWN"):
                stopped = True
                if not reason or rubric["reasons"][reason]["verdict"] != v:
                    err(f"{w}.{l['level']}: {v} 的原因 {reason} 不符合评分规则")
                if v == "UNKNOWN" and not l.get("missing"):
                    err(f"{w}.{l['level']}: UNKNOWN 须写明缺少的事实")
            elif reason:
                err(f"{w}.{l['level']}: {v} 不带原因")
            if v == "MET" and l["level"] != "L1" and not l.get("theorems"):
                err(f"{w}.{l['level']}: 须引用已登记的定理")
        met = {l["level"] for l in x["levels"] if l["verdict"] == "MET"}
        prem = x.get("premises", [])
        if "L4" in met and (not prem or any(p["basis"] != "I" for p in prem)):
            err(f"{w}: L4 的每条前提都须有 I 类依据")
        if "L3" in met and any(p["basis"] == "O" for p in prem):
            err(f"{w}: 前提由结果反推，最高 L2（IC1）")
        for k, c in rubric["independence_checks"].items():
            if c["on_fail"].startswith("cap:") and x.get("checks", {}).get(k) == "fail":
                over = [l for l in met if l > c["on_fail"][4:]]
                if over:
                    err(f"{w}: {k} 未通过，不能达到 {sorted(over)}")
        cv = x["conditional"]["verdict"]
        if "L3" not in met and cv != "NOT_REACHED":
            err(f"{w}: L3 不是 MET，条件推导须为 NOT_REACHED（协议 v2 第 5 节）")
        if "L3" in met and cv == "NOT_REACHED":
            err(f"{w}: L3 为 MET，条件推导须给出判定")
        if "L4" in met and cv != "MET":
            err(f"{w}: L4 为 MET 时条件推导必须为 MET")
        if cv == "MET":
            if not x["conditional"].get("theorems"):
                err(f"{w}: 条件推导须引用已登记的定理")
            if not prem or any(p["basis"] == "O" for p in prem):
                err(f"{w}: 条件推导的前提只能是 I 类或 S 类")
            for k in ("IC1", "IC2", "IC5", "IC6"):
                if x.get("checks", {}).get(k) != "pass":
                    err(f"{w}: 条件推导须通过 {k}")
        elif cv in ("NOT_MET", "UNKNOWN"):
            reason = x["conditional"].get("reason")
            if not reason or rubric["reasons"][reason]["verdict"] != cv:
                err(f"{w}: 条件推导 {cv} 的原因 {reason} 不符合评分规则")
        if "L4" in met:
            for k in ("IC1", "IC2", "IC3", "IC4", "IC5", "IC6"):
                if k not in x.get("checks", {}):
                    err(f"{w}: L4 须登记检查 {k}")


def strata(d):
    """主分母现象的分层标签：来源家族、先验接触、证据可靠性、来源侧充分性（协议 v3 第 5 节）。"""
    bench, src = d["benchmark"], {s["id"]: s for s in d["sources"]["sources"]}
    srcs = phenomenon_sources(bench, d["claims"])
    slots = {s["phenomenon"]: sufficiency(s) for s in d["evidence"]["slots"]}
    rel = reliability(d)
    out = {}
    for p in bench["phenomena"]:
        if not in_denominator(p):
            continue
        fam = {src[s]["family"] for s in srcs[p["id"]] if s in src}
        out[p["id"]] = {
            "family": "PortSwigger only" if fam == {"PortSwigger"} else "both" if "PortSwigger" in fam else "others only",
            "exposure": "prior_use" if any(src[s]["prior_use"] for s in srcs[p["id"]] if s in src) else "held_out",
            "reliability": rel.get(p["id"], "MISSING"),
            "sufficiency": slots.get(p["id"], "MISSING"),
        }
    return out


def round_metrics(d, ratings, rubric):
    """评分轮次的指标（协议 v3 第 5 节）：范围内的等级覆盖率，带上下界，按分层给出。"""
    group = {k: v["group"] for k, v in rubric["reasons"].items()}
    st = strata(d)
    rows = {r["phenomenon"]: {l["level"]: l for l in r["levels"]} for r in ratings["ratings"]}
    out = {}
    for m in rubric["metrics"]:
        lvl = m.get("met")
        if not lvl or lvl not in ratings["scope"]:
            continue
        k = LEVELS.index(lvl)
        def bounds(ids):
            low = hi = 0
            for i in ids:
                lv = rows[i]
                if all(lv[x]["verdict"] == "MET" for x in LEVELS[:k + 1]):
                    low += 1
                    hi += 1
                    continue
                first = next(lv[x] for x in LEVELS[:k + 1] if lv[x]["verdict"] != "MET")
                hi += group.get(first.get("reason"), "") == "evidence"
            return low, hi, len(ids)
        out[m["id"]] = {"all": bounds(list(st))}
        for s in ("family", "exposure", "reliability", "sufficiency"):
            for v in sorted({x[s] for x in st.values()}):
                out[m["id"]][f"{s}={v}"] = bounds([i for i in st if st[i][s] == v])
    return out


def round_summary(d, rd, rubric):
    ob, au, co, ra = (rd[n] for n in ROUND_DATA)
    group = {k: v["group"] for k, v in rubric["reasons"].items()}
    names = {m["id"]: m["name"] for m in rubric["metrics"]}
    met = round_metrics(d, ra, rubric)
    pct = lambda a, b: f"{a}/{b}（{100 * a / b:.1f}%）" if b else "0/0"
    L = ["", f"评价轮次 `{ra['round']}`，基准 `{ob['benchmark']['version']}`（`{ob['benchmark']['commit'][:7]}`），"
         f"被评价对象 `{ob['baseline']['commit'][:7]}`，定理清单 {len(ob['theorems'])} 条，评分范围 {'、'.join(ra['scope'])}"
         "（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。", "",
         "**定理审计**", "", "| 项 | 分布 |", "| --- | --- |"]
    cnt = lambda it: "、".join(f"{k} {v}" for k, v in sorted(Counter(it).items()))
    L.append(f"| 普遍性 | {cnt(t['generality'] for t in au['theorems'])} |")
    L.append(f"| 前提种类 | {cnt(p['kind'] for t in au['theorems'] for p in t['premises'])} |")
    L.append(f"| 前提状态 | {cnt(p['status'] for t in au['theorems'] for p in t['premises'])} |")
    L.append(f"| 可满足性 | {cnt(t['satisfiable']['status'] for t in au['theorems'])} |")
    L.append(f"| 结论泄漏（定理侧） | {cnt(t['leak']['status'] for t in au['theorems'])} |")
    L.append(f"| 陈述复核有更正 | {sum(t['corrections'] != 'none' for t in au['theorems'])} / {len(au['theorems'])} |")
    L += ["", "**现象—定理对应**", "", "| 项 | 分布 |", "| --- | --- |",
          f"| 对应关系（{len(co['rows'])} 对） | {cnt(x['relation'] for x in co['rows'])} |",
          f"| IC1 删除测试 | {cnt(x['ic1'] for x in co['rows'])} |",
          f"| IC2 局部性测试 | {cnt(x['ic2'] for x in co['rows'])} |"]
    best = {}
    order = ["strict", "conditional", "partial", "related"]
    for x in co["rows"]:
        b = best.get(x["phenomenon"])
        best[x["phenomenon"]] = x["relation"] if b is None or order.index(x["relation"]) < order.index(b) else b
    st = strata(d)
    L.append(f"| 主分母现象的最强对应 | {cnt(best.get(i, 'no_theorem') for i in st)} |")
    L += ["", "**指标**（下界只数 MET；上界加上因证据原因未达到的现象）", "", "| 指标 | 下界 | 上界 |", "| --- | --- | --- |"]
    for k, v in met.items():
        lo, hi, n = v["all"]
        L.append(f"| {names[k]} | {pct(lo, n)} | {pct(hi, n)} |")
    nice = {"family": "来源家族", "exposure": "先验接触", "reliability": "证据可靠性", "sufficiency": "来源侧充分性"}
    L += ["", "**分层**（下界 / 该层现象数）", "", "| 分层 | " + " | ".join(names[k] for k in met) + " |",
          "| --- | " + " | ".join("---" for _ in met) + " |"]
    for key in [k for k in next(iter(met.values())) if k != "all"] if met else []:
        s, v = key.split("=", 1)
        L.append(f"| {nice[s]}：{v} | " + " | ".join(f"{met[m][key][0]} / {met[m][key][2]}" for m in met) + " |")
    rows = {r["phenomenon"]: r for r in ra["ratings"]}
    L += ["", "**未达到的原因**（主分母，按首个未达到的等级）", "", "| 等级 | 证据 | 模型范围 | 理论 |", "| --- | --- | --- | --- |"]
    for lvl in ra["scope"]:
        g = Counter(group[l["reason"]] for i in st for l in rows[i]["levels"]
                    if l["level"] == lvl and l["verdict"] in ("NOT_MET", "UNKNOWN"))
        L.append(f"| {lvl} | {g['evidence']} | {g['model_scope']} | {g['theory']} |")
    mark = {"MET": "达到", "NOT_MET": "未达到", "UNKNOWN": "未知", "NOT_REACHED": "—", "NOT_ASSESSED": "本轮不评"}
    L += ["", "**逐现象判定**", "", "| 现象 | " + " | ".join(ra["scope"]) + " | L1 类别 | L2 定理 | 最强对应 |",
          "| --- | " + " | ".join("---" for _ in ra["scope"]) + " | --- | --- | --- |"]
    for i in sorted(st):
        lv = {l["level"]: l for l in rows[i]["levels"]}
        cell = lambda l: mark[l["verdict"]] + (f"（{l['reason']}）" if l.get("reason") else "")
        L.append(f"| {i} | " + " | ".join(cell(lv[x]) for x in ra["scope"]) +
                 f" | {('`' + lv['L1']['category'] + '`') if lv['L1'].get('category') else '—'} | "
                 f"{'、'.join('`' + t + '`' for t in lv['L2'].get('theorems', [])) or '—'} | {best.get(i, '无索引定理')} |")
    L += ["", "**成绩单**", "", "| 核心指标 | 本轮结果 | 分母 |", "| --- | --- | --- |"]
    D = len(st)
    for m in rubric["metrics"]:
        if m["id"] in met:
            lo, hi, n = met[m["id"]]["all"]
            L.append(f"| {m['name']} | {lo}–{hi} | {n} |")
        elif m.get("special"):
            for k in m["dimensions"]:
                L.append(f"| {m['name']}（{DIM_NAMES[k]}维） | 待评价 | — |")
        else:
            L.append(f"| {'**' + m['name'] + '**（主指标）' if m.get('primary') else m['name']} | 待评价 | {D} |")
    return "\n".join(L + [""])


def norm(s):
    s = s.translate({0x2018: "'", 0x2019: "'", 0x201c: '"', 0x201d: '"', 0x2013: "-", 0x2014: "-", 0xa0: " ", 0x2011: "-"})
    return re.sub(r"\s+", " ", s).strip()


def verify_quotes(c, folder):
    bad = n = 0
    texts = {}
    src = {s["id"]: s for s in c.d["sources"]["sources"]}
    for f in c.d["evidence"]["facts"]:
        s = f["source"]
        p = os.path.join(folder, s + ".txt")
        if not os.path.isfile(p):
            print(f"skip: {f['id']} 没有 {s} 的正文")
            continue
        if s not in texts:
            raw = open(p, "rb").read()
            if src[s].get("text_sha256") not in (None, sha(raw)):
                print(f"error: {s} 的正文散列与登记不同")
                bad += 1
            texts[s] = norm(raw.decode())
        for part in re.split(r"\s*\[…\]\s*", f["quote"]):
            n += 1
            if norm(part) not in texts[s]:
                print(f"error: {f['id']} 的引文不在 {s} 中: {part[:80]}")
                bad += 1
    print(f"{n} 段引文，{bad} 处错误")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--freeze", action="store_true")
    ap.add_argument("--write-summary", action="store_true")
    ap.add_argument("--verify-quotes", metavar="DIR")
    ap.add_argument("--statement", nargs="+")
    ap.add_argument("--base", metavar="REF", help="与该提交的 freeze.json 比较，已冻结项不得原地更新")
    ap.add_argument("--require-history", action="store_true", help="缺少历史提交时报错，而不是跳过")
    a = ap.parse_args()
    if a.statement:
        for n in a.statement:
            got = statement(ROOT, n)
            print(f"{n}\n  {got[0]} {sha(got[1])}\n  {got[1]}" if got else f"{n}: 找不到")
        return 0
    mk = lambda: Checker(base=a.base, require_history=a.require_history)
    c = mk()
    if a.freeze:
        p = c.path("evidence", "eval", "freeze.json")
        fz = c.load("freeze") or {"files": {}}
        fz["schema"] = "eval-freeze/2"
        if "protocol_commit" in fz:
            fz.setdefault("protocols", {})["1"] = fz.pop("protocol_commit")
        fz.setdefault("protocols", {})
        fz.setdefault("benchmarks", [])
        for v in PROTOCOLS:
            if all(os.path.isfile(c.path(f)) for f in PROTOCOLS[v]):
                fz["protocols"].setdefault(str(v), None)
        for f in PROTOCOL_FILES + BENCH_FILES:
            if f not in fz["files"] and os.path.isfile(c.path(f)):
                fz["files"][f] = sha(open(c.path(f), "rb").read())
                print("frozen", f)
        for r in c.rounds():
            fs = [f for f in c.round_files(r) if os.path.isfile(c.path(f))]
            for f in fs:
                if f not in fz["files"]:
                    fz["files"][f] = sha(open(c.path(f), "rb").read())
                    print("frozen", f)
            if not any(x["round"] == r for x in fz.setdefault("rounds", [])):
                fz["rounds"].append({"round": r, "protocol": c.version, "files": c.round_files(r), "commit": None})
        if os.path.isfile(c.path(BENCH_FILES[-1])) and not any(b["files"] == BENCH_FILES for b in fz["benchmarks"]):
            bench = json.load(open(c.path(BENCH_FILES[-1]), encoding="utf-8"))
            fz["benchmarks"].append({"version": bench["version"], "protocol": c.version, "files": BENCH_FILES, "commit": None})
        fz = {"schema": fz["schema"], "files": fz["files"], "protocols": fz["protocols"], "benchmarks": fz["benchmarks"],
              **{k: v for k, v in fz.items() if k not in ("schema", "files", "protocols", "benchmarks")}}
        open(p, "w", encoding="utf-8").write(json.dumps(fz, ensure_ascii=False, indent=1) + "\n")
        c = mk()
    if a.write_summary:
        c.run()
        t = open(c.path(REPORT), encoding="utf-8").read()
        h, rest = t.split(BEGIN)
        open(c.path(REPORT), "w", encoding="utf-8").write(h + BEGIN + summary(c.d, c.bench_rubric()) + END + rest.split(END)[1])
        for r in c.rounds():
            rep = ROUND_REPORTS.get(r)
            rd = c.round_data(r)
            if rep and os.path.isfile(c.path(rep)) and len(rd) == len(ROUND_DATA):
                t = open(c.path(rep), encoding="utf-8").read()
                h, rest = t.split(BEGIN)
                open(c.path(rep), "w", encoding="utf-8").write(h + BEGIN + round_summary(c.d, rd, c.load("rubric", 3)) + END + rest.split(END)[1])
        c = mk()
    errors = c.run()
    for n in c.notes:
        print("note:", n)
    for e in errors:
        print("error:", e)
    if errors:
        return 1
    if a.verify_quotes:
        return 1 if verify_quotes(c, a.verify_quotes) else 0
    print("ok: EVAL", f"D = {denominators(c.d)['D']}，{len(c.d['sources']['sources'])} 个来源" if "benchmark" in c.d else "协议已冻结，基准尚未登记")
    return 0


if __name__ == "__main__":
    sys.exit(main())
