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
  7. prior-results.json 的陈述散列与固定提交 EVALUATED 的源码一致，固定实例不得登记为全称（协议第 7 节）；
  8. 基线：SD v1.0 指纹与 Profile 3.0 核心、陈述的散列等于 baseline.json 的最后一条；
  9. EVAL-I 期间不存在评分文件；以后的评分文件满足等级的单调性与原因规则；
 10. docs/eval-v1.md 的汇总块与数据一致；
 11. 外部判断五维各自绑定事实（协议 v2 第 2 节）；可靠性与充分性分开计算（第 3 节）；
 12. 评价轮次 evidence/eval/round-<n>/（协议 v3）：评价对象与基准、基线、定理清单一致；定理审计逐条齐全，
     前提状态、可满足性与普遍性自洽；现象—定理对应覆盖全部索引，严格蕴含不建立在分类、结果前提或无依据的前提上；
     评分只在声明的范围内判定，范围外为 NOT_ASSESSED；L1 的类别是源码中的定义，L2 引用的定理在对应表中不是 related；
     轮次报告的汇总块与数据一致。
 13. 协议 v5 的轮次（EVAL-IV）：评价对象绑定 P3 与 SD 的冻结清单和表示轮次；检索清单由源码重新生成并核对完整；
     由组件推出的对象只用表示轮次中已达到的组件与组合；判定只引用已有定理；可比较性、一致与等级由脚本推出。
 14. 协议 v6 的轮次（EVAL-F13–F16）：对象的四个证据状态按次序、实例是源码中的项、derived 的角色齐全且对应由定理建立；
     hopsi、exclusive 的值与判定值一致；边界性质一致与完整判定一致分开计算；E 级按 K2 分层；审计改动须说明。
 16. 协议 v8 的轮次（EVAL-VI）：I 类依据范围、推导拆分、字节检查与 round-5 一一对应；跨轮次一致性审计、
     最终能力矩阵、原因归类、依赖综合与敏感性分析由脚本推出。
 15. 协议 v7 的轮次（EVAL-V）：联合表示四部分按次序且缺失写明类别（检索失败不升级）；前提与组件设定的依据类
     按事实的家族、角色与覆盖推出；推导候选与 round-2b 一一对应；独立解释、L4 与 L5 两套统计由脚本推出。

用法：
  check-eval.py                      检查
  check-eval.py --base REF --require-history   另与 REF 的 freeze.json 比较，并要求完整历史（CI）
  check-eval.py --freeze             把尚未登记的冻结项写入 freeze.json（不改已有项）
  check-eval.py --write-summary      重新生成 docs/eval-v1.md 与各轮次报告的汇总块
  check-eval.py --verify-quotes DIR  把引文与 DIR/<来源编号>.txt 逐字比对（正文不入库）
  check-eval.py --statement M.name   打印一条定理的陈述与散列（登记 prior-results 用）
  check-eval.py --sd-inventory R     重新生成 evidence/eval/R/inventory.json（协议 v5 第 4 节）
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
SLOTS = ["trigger", "topology", "readings", "outcome", "connection", "consequence"]
PROTOCOLS = {1: ["docs/eval-protocol.md", "evidence/eval/rubric.json", "evidence/eval/schema.json"],
             2: ["docs/eval-protocol-v2.md", "evidence/eval/rubric-2.json", "evidence/eval/schema-2.json"],
             3: ["docs/eval-protocol-v3.md", "evidence/eval/rubric-3.json", "evidence/eval/schema-3.json"],
             4: ["docs/eval-protocol-v4.md", "evidence/eval/rubric-4.json", "evidence/eval/schema-4.json"],
             5: ["docs/eval-protocol-v5.md", "evidence/eval/rubric-5.json", "evidence/eval/schema-5.json"],
             6: ["docs/eval-protocol-v6.md", "evidence/eval/rubric-6.json", "evidence/eval/schema-6.json"],
             7: ["docs/eval-protocol-v7.md", "evidence/eval/rubric-7.json", "evidence/eval/schema-7.json"],
             8: ["docs/eval-protocol-v8.md", "evidence/eval/rubric-8.json", "evidence/eval/schema-8.json"]}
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
ROUND_OPTIONAL = ["embeddings"]
ROUND_DATA_SD = ["object", "inventory", "sd"]          # 协议 v5（EVAL-IV）的轮次文件
ROUND_DATA_INDEP = ["object", "joint", "basis", "derivations", "theorems", "general"]   # 协议 v7（EVAL-V）
ROUND_DATA_FINAL = ["object", "ibasis", "splits", "checks"]                            # 协议 v8（EVAL-VI）
ROUND_REPORTS = {"round-2": "docs/eval-v2.md", "round-2b": "docs/eval-v2b.md", "round-3": "docs/eval-v3.md",
                 "round-4": "docs/eval-v4.md", "round-4b": "docs/eval-v4b.md",
                 "round-5": "docs/eval-v5.md", "round-6": "docs/eval-final.md"}
P3_FROZEN = "docs/p3-v3-frozen.txt"
SD_FROZEN = "docs/smuggling-candidates-frozen.txt"
# EVAL 评价的候选 T0 = (Profile v3, SD v1.0) 已退役（docs/history.md）。陈述、冻结清单与引用的文档从这个固定提交读取。
EVALUATED = "f4c29c61d087354218a584bbc4d657cba691f0ff"
EVALUATED_PATHS = ["theories", "implementations/nginx/bridge", "docs"]


def round_names(pv):
    """协议版本对应的轮次文件：（必需，可选）。"""
    if pv >= 8:
        return ROUND_DATA_FINAL, []
    if pv >= 7:
        return ROUND_DATA_INDEP, []
    return (ROUND_DATA_SD, []) if pv >= 5 else (ROUND_DATA, ROUND_OPTIONAL)
INDEP = ["category", "description", "component", "composition", "observation"]
REPR = ["component", "composition", "observation"]
OBS_DIMS = ["boundary", "cardinality", "association", "connection"]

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

_EVALUATED = []


def evaluated(root):
    """评价对象所在的源码树：自带冻结清单的目录（测试）用自身，否则用固定提交 EVALUATED 的快照。"""
    if os.path.isfile(os.path.join(root, P3_FROZEN)):
        return root
    if not _EVALUATED:
        tmp = tempfile.TemporaryDirectory(prefix="eval-")
        tar = os.path.join(tmp.name, "tree.tar")
        subprocess.run(["git", "-C", ROOT, "archive", "-o", tar, EVALUATED, "--"] + EVALUATED_PATHS, check=True)
        subprocess.run(["tar", "-xf", tar, "-C", tmp.name], check=True)
        _EVALUATED.append(tmp)
    return _EVALUATED[0].name


def statement(root, name):
    root = evaluated(root)
    if "." not in name:
        return None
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
    root = evaluated(root)
    text = open(os.path.join(root, "docs/p3-v3-frozen.txt"), encoding="utf-8").read()
    pick = lambda tag: "\n".join(f"{n} {h}" for n, t, h in
                                 re.findall(r"^## (\S+)  \[(\w+)[^\]]*\]\nsha256 ([0-9a-f]{64})", text, re.M) if t == tag)
    return sha(pick("core")), sha(pick("statement"))


def sd_fingerprint(root):
    root = evaluated(root)
    m = re.search(r"v1\.0 fingerprint: `([0-9a-f]{64})`",
                  open(os.path.join(root, "docs/smuggling-core-v1.md"), encoding="utf-8").read())
    return m.group(1) if m else None


def strip_comments(src):
    out, depth, i = [], 0, 0
    while i < len(src):
        two = src[i:i + 2]
        if two == "(*":
            depth, i = depth + 1, i + 2
        elif two == "*)" and depth:
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(src[i])
            i += 1
    return "".join(out)


_SD_INV = {}


def sd_inventory(root, rub):
    """协议 v5 第 4 节的检索清单：陈述中出现 SD 定义名的全部定理，（名字，文件，陈述散列）。"""
    key = (os.path.realpath(os.path.join(root, rub["dir"])), rub["pattern"], tuple(rub["kinds"]))
    if key not in _SD_INV:
        _SD_INV[key] = _sd_inventory(root, rub)
    return list(_SD_INV[key])


def sd_inventory_text(text, path, rub):
    """一个文件中陈述出现 SD 定义名的定理，（名字，文件，陈述散列）。"""
    pat = re.compile(rub["pattern"])
    decl = re.compile(r"^\s*((?:" + "|".join(rub["kinds"]) + r")\s+([\w']+)(?![\w']).*?\.)(?=\s)", re.S | re.M)
    out, seen, f = [], set(), os.path.basename(path)
    for m in decl.finditer(strip_comments(text)):
        name = f"{f[:-2]}.{m.group(2)}"
        if name in seen:
            continue
        seen.add(name)
        st = re.sub(r"\s+", " ", m.group(1)).strip()
        if pat.search(st):
            out.append((name, path, sha(st)))
    return out


def _sd_inventory(root, rub):
    root = evaluated(root)
    out = []
    base = os.path.join(root, rub["dir"])
    for f in sorted(os.listdir(base)):
        if f.endswith(".v"):
            out += sd_inventory_text(open(os.path.join(base, f), encoding="utf-8").read(), f"{rub['dir']}/{f}", rub)
    return out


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

    def old(self, f):
        return os.path.join(evaluated(self.root), f)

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
        need, opt = round_names(self.round_protocol(r))
        return [f"evidence/eval/{r}/{n}.json" for n in need] + \
            [f"evidence/eval/{r}/{n}.json" for n in opt if os.path.isfile(self.path("evidence", "eval", r, n + ".json"))]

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
                if not os.path.isfile(self.old(f)):
                    self.err(f"prior-results: {w} 引用的 {f} 不存在")
        for l in self.d["prior-results"]["links"]:
            if l["phenomenon"] not in P:
                self.err(f"prior-results: 现象 {l['phenomenon']} 不存在")
            for t in l["theorems"]:
                if t not in names:
                    self.err(f"prior-results: {l['phenomenon']} 引用了未登记的 {t}")
            for f in l["claimed_by"]:
                if not os.path.isfile(self.old(f)):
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
        need, opt = round_names(self.round_protocol(r))
        for n in need + opt:
            p = self.path("evidence", "eval", r, n + ".json")
            if not os.path.isfile(p):
                if n in need:
                    self.err(f"{r}: 缺少 {n}.json")
                continue
            try:
                out[n] = json.load(open(p, encoding="utf-8"))
            except ValueError as e:
                self.err(f"{r}/{n}.json: {e}")
        return out

    def round_protocol(self, r):
        try:
            return int(json.load(open(self.path("evidence", "eval", r, "object.json"), encoding="utf-8"))["protocol"])
        except (OSError, ValueError, KeyError, TypeError):
            return 3

    def phen_facts(self):
        facts = {}
        for s in self.d["evidence"]["slots"]:
            facts.setdefault(s["phenomenon"], set()).update(f for k in SLOTS for f in s[k]["facts"])
        C = {c["id"]: c for c in self.d["claims"]["claims"]}
        for p in self.d["benchmark"]["phenomena"]:
            facts.setdefault(p["id"], set()).update(f for c in p["claims"] if c in C for f in C[c]["facts"])
        return facts

    def check_round(self, r):
        err = self.err
        if self.version < 3:
            return err(f"{r}: 评价轮次需要协议 v3")
        if "benchmark" not in self.d:
            return err(f"{r}: 没有基准")
        pv = self.round_protocol(r)
        if pv not in PROTOCOLS or pv < 3 or pv > self.version:
            return err(f"{r}: 协议版本 {pv} 不可用")
        schema = self.load("schema", pv)
        rd = self.round_data(r)
        before = len(self.errors)
        for n, v in rd.items():
            if n not in schema["$defs"]:
                err(f"{r}/{n}: 协议 v{pv} 没有这类轮次文件")
                continue
            validate(v, schema["$defs"][n], f"{r}/{n}", err)
        if len(self.errors) != before or any(n not in rd for n in round_names(pv)[0]):
            return
        for n in rd:
            if rd[n]["round"] != r:
                err(f"{r}/{n}: round 应为 {r}")
        if pv >= 8:
            return self.check_round_final(r, rd, pv)
        if pv >= 7:
            return self.check_round_indep(r, rd, pv)
        if pv >= 5:
            return self.check_round_sd(r, rd, pv)
        ob, au, co, ra = (rd[n] for n in ROUND_DATA)
        if pv >= 4 and ra["schema"] != "eval-ratings/4":
            err(f"{r}/ratings: 协议 v4 的轮次用 eval-ratings/4")
        if pv < 4 and co["schema"] != "eval-correspondence/1":
            err(f"{r}/correspondence: 协议 v3 的轮次用 eval-correspondence/1")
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
        if "p3_frozen_sha256" in ob:
            p3 = self.old(P3_FROZEN)
            if not os.path.isfile(p3) or sha(open(p3, "rb").read()) != ob["p3_frozen_sha256"]:
                err(f"{r}/object: P3 冻结清单的散列与 {P3_FROZEN} 不同（协议 v4 第 5.1 节）")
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
                if pv >= 4 and (x["status"] == "external_basis") != ("basis" in x):
                    err(f"{w}.premises[{i}]: external_basis 且只有它写明依据类 I 或 S（协议 v4 第 2.1 节）")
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
        rel = (self.check_corr_v3 if pv < 4 else self.check_corr_v4)(r, co, A)
        # 嵌入定理（协议 v4 第 5.4 节）
        E = {}
        if "embeddings" in rd:
            for t in rd["embeddings"]["theorems"]:
                w = f"{r}/embeddings {t['name']}"
                if t["name"] in E:
                    err(f"{w}: 重复")
                E[t["name"]] = t
                st = statement(self.root, t["name"])
                if not st:
                    err(f"{w}: 在源码中找不到")
                elif sha(st[1]) != t["sha256"]:
                    err(f"{w}: 陈述散列与源码不同")
                for i, x in enumerate(t["premises"]):
                    if (x["status"] == "case") != (x["kind"] in ("wellformed", "input")):
                        err(f"{w}.premises[{i}]: wellformed 与 input 类前提且只有它们记 case")
                    if x["status"] in ("discharged", "external_basis") and "ref" not in x:
                        err(f"{w}.premises[{i}]: {x['status']} 须写明依据")
                    if x["status"] == "discharged" and "ref" in x and not statement(self.root, x["ref"]):
                        err(f"{w}.premises[{i}]: 消去前提的 {x['ref']} 在源码中找不到")
        # 第 4 节：评分
        self.check_round_ratings(r, ra, ob, T, rel, P, pv, E, rd)
        if not self.errors:
            rep = ROUND_REPORTS.get(r)
            if not rep or not os.path.isfile(self.path(rep)):
                return err(f"{r}: 缺少轮次报告 {rep}")
            t = open(self.path(rep), encoding="utf-8").read()
            if BEGIN not in t or END not in t:
                return err(f"{rep} 没有汇总块")
            if t.split(BEGIN)[1].split(END)[0] != round_summary(self.d, rd, self.load("rubric", pv)):
                err(f"{rep} 的汇总块过期（--write-summary）")
            check_report_numbers(t, report_numbers(self.d, rd, self.load("rubric", pv)), rep, err)

    def check_round_sd(self, r, rd, pv):
        """协议 v5 的轮次（EVAL-IV）：评价对象、检索清单、SD 判定行；可比较性由脚本推出。"""
        err = self.err
        ob, inv, sd = (rd[n] for n in ROUND_DATA_SD)
        rubric = self.load("rubric", pv)
        R = rubric["sd"]
        fz = self.load("freeze") or {}
        bench = self.d["benchmark"]
        # 第 6 节：评价对象
        reg = next((b for b in fz.get("benchmarks", []) if b["version"] == ob["benchmark"]["version"]), None)
        if ob["benchmark"]["version"] != bench["version"]:
            err(f"{r}/object: 基准版本 {ob['benchmark']['version']} 不是当前基准 {bench['version']}")
        if not reg or reg.get("commit") != ob["benchmark"]["commit"]:
            err(f"{r}/object: 基准的合并提交与 freeze.json 的登记不同")
        last = self.d["baseline"]["records"][-1]
        for k, v in ob["baseline"].items():
            if last.get(k) != v:
                err(f"{r}/object: 基线 {k} 与 baseline.json 的最后一条不同")
        for key, f in (("p3_frozen_sha256", P3_FROZEN), ("sd_frozen_sha256", SD_FROZEN)):
            q = self.old(f)
            if not os.path.isfile(q) or sha(open(q, "rb").read()) != ob[key]:
                err(f"{r}/object: {key} 与 {f} 不同（协议 v5 第 1.1 节）")
        if sd_fingerprint(self.root) != ob["baseline"]["sd_fingerprint"]:
            err(f"{r}/object: SD v1.0 指纹与 docs/smuggling-core-v1.md 不同")
        rep_ = ob["representation"]
        rr = next((x for x in fz.get("rounds", []) if x["round"] == rep_["round"]), None)
        if not rr or rr.get("commit") != rep_["commit"] or rr["protocol"] != 4:
            err(f"{r}/object: 表示轮次 {rep_['round']} 须是已锚定的协议 v4 轮次，合并提交与 freeze.json 相同")
        rp = self.path("evidence", "eval", rep_["round"], "ratings.json")
        reprs = {}
        if os.path.isfile(rp):
            for x in json.load(open(rp, encoding="utf-8"))["ratings"]:
                reprs[x["phenomenon"]] = x.get("independent", {})
        else:
            err(f"{r}/object: 找不到表示轮次的评分 {rep_['round']}/ratings.json")
        # 第 4 节：检索清单
        if inv["pattern"] != R["inventory"]["pattern"]:
            err(f"{r}/inventory: 检索式与评分规则不同")
        want = {n: (f, h) for n, f, h in sd_inventory(self.root, R["inventory"])}
        have = {}
        for x in inv["theorems"]:
            if x["name"] in have:
                err(f"{r}/inventory: {x['name']} 重复")
            have[x["name"]] = x
            if x["name"] not in want:
                err(f"{r}/inventory: {x['name']} 不在检索结果中（或陈述已不含 SD 定义名）")
            elif want[x["name"]] != (x["file"], x["sha256"]):
                err(f"{r}/inventory: {x['name']} 的文件或陈述散列与源码不同（--sd-inventory）")
            if ("object" in x) != (x["use"] in ("instance", "safety")):
                err(f"{r}/inventory: {x['name']} 的 object 当且仅当 use 为 instance 或 safety 时登记")
        # 清单在轮次锚定时完整；锚定之后新增的定理不属于这一轮（冻结的轮次数据不改）
        late = [n for n in want if n not in have]
        anchor = next((x.get("commit") for x in (self.load("freeze") or {}).get("rounds", []) if x["round"] == r), None)
        if late and anchor and self.anchored(anchor, f"{r} 检索清单"):
            then = {}
            for f in {want[n][0] for n in late}:
                src = self.git_show(anchor, f)
                then[f] = {x[0] for x in sd_inventory_text(src.decode("utf-8"), f, R["inventory"])} if src is not None else set()
            late = [n for n in late if n in then[want[n][0]]]
        for n in late:
            err(f"{r}/inventory: 检索结果中的 {n} 没有登记（清单须完整，--sd-inventory）")
        # 第 6 节：判定行
        P = {p["id"]: p for p in bench["phenomena"]}
        facts = self.phen_facts()
        need = {p["id"] for p in bench["phenomena"] if p["scope"] == "in"}
        cnt = Counter(x["phenomenon"] for x in sd["rows"])
        for i in sorted(need | set(cnt)):
            if i not in need:
                err(f"{r}/sd: {i} 不是范围内的现象或对照")
            elif cnt[i] != 1:
                err(f"{r}/sd: {i} 须恰有一行")
        carriers = set(R["carriers"])
        v2 = sd["schema"] == "eval-sd/2"
        if v2 != (pv >= 6):
            err(f"{r}/sd: 协议 v6 的轮次用 eval-sd/2，v5 用 eval-sd/1")
        old = {}
        if pv >= 6:
            c = ob.get("corrects")
            if not c or not os.path.isfile(self.path("evidence", "eval", c, "sd.json")):
                err(f"{r}/object: 协议 v6 的轮次须用 corrects 写明更正的轮次")
            else:
                old = {x["phenomenon"]: x for x in json.load(open(self.path("evidence", "eval", c, "sd.json"), encoding="utf-8"))["rows"]}
        for x in sd["rows"]:
            i = x["phenomenon"]
            w = f"{r}/sd {i}"
            if i not in P:
                continue
            p, o, v = P[i], x["object"], x["verdict"]
            dv = o["derivation"]
            if dv == "none" and any(k in o for k in ("carrier", "instance", "components", "hop")):
                err(f"{w}: 没有对象时不登记 carrier、instance、components、hop")
            if dv != "none" and not v2:
                if o.get("carrier") not in carriers:
                    err(f"{w}: carrier 须是协议 v5 第 1.4 节的构造之一")
                if not o.get("instance") or not o.get("hop"):
                    err(f"{w}: 对象须写明 instance 与 hop（判定的是哪一跳）")
            if dv != "none" and v2 and not o.get("hop"):
                err(f"{w}: 对象须写明 hop（判定的是哪一跳）")
            if v2:
                self.check_sd_states(w, x, reprs.get(i, {}), R, have, old.get(i))
            elif dv == "derived":
                ind = reprs.get(i, {})
                ok = all(ind.get(k, {}).get("verdict") == "MET" for k in ("component", "composition"))
                if not ok:
                    err(f"{w}: derived 要求表示轮次中 component 与 composition 都为 MET（协议 v5 第 1.3 节）")
                terms = {c["term"] for c in ind.get("component", {}).get("components", [])} | \
                    {ind.get("composition", {}).get("term")}
                if not o.get("components"):
                    err(f"{w}: derived 须列出组件项")
                for c in o.get("components", []):
                    if c not in terms:
                        err(f"{w}: 组件项 {c} 不在表示轮次该现象的组件或组合表示中")
            elif "components" in o and not v2:
                err(f"{w}: 只有 derived 登记 components")
            val = v["value"]
            if val == "NONE":
                if any(k in v for k in ("clause", "proof", "premises")):
                    err(f"{w}: NONE 不登记 clause、proof、premises")
            else:
                if dv == "none":
                    err(f"{w}: 没有对象就没有判定值")
                if (val == "VIOLATION") != ("clause" in v):
                    err(f"{w}: clause 当且仅当 VIOLATION 时登记")
                pr = v.get("proof", [])
                if not pr:
                    err(f"{w}: 判定须写明 proof")
                for n in pr:
                    if not statement(self.root, n):
                        err(f"{w}: proof 中的 {n} 在源码中找不到：不得新增定理")
                if pr and not any(n in have for n in pr):
                    err(f"{w}: proof 至少一条须在检索清单中（协议 v5 第 4 节）")
            ext = {k: p["external"][k]["value"] for k in DIMS}
            if ("boundary" in x) != (ext["boundary"] == "yes"):
                err(f"{w}: boundary 审计当且仅当外部 boundary 为 yes 时登记（协议 v5 第 2 节）")
            if "boundary" in x and x["boundary"]["manifest"] == "yes":
                fs = x["boundary"].get("facts", [])
                if not fs:
                    err(f"{w}: manifest 为 yes 须绑定事实")
                for f in fs:
                    if f not in facts.get(i, set()):
                        err(f"{w}: 事实 {f} 不属于该现象")
            if ("cardinality" in x) != (ext["cardinality"] in ("yes", "no")):
                err(f"{w}: cardinality 审计当且仅当外部 cardinality 已确定时登记")
            elif "cardinality" in x and ("direction" in x["cardinality"]) != \
                    (x["cardinality"]["count_stated"] == "yes" and ext["cardinality"] == "yes"):
                err(f"{w}: direction 当且仅当 count_stated 与外部 cardinality 都为 yes 时登记")
            if ("basis" in x) != p["control"]:
                err(f"{w}: basis 当且仅当对照时登记（协议 v5 第 5 节）")
        if self.errors:
            return
        rep = ROUND_REPORTS.get(r)
        if not rep or not os.path.isfile(self.path(rep)):
            return err(f"{r}: 缺少轮次报告 {rep}")
        t = open(self.path(rep), encoding="utf-8").read()
        if BEGIN not in t or END not in t:
            return err(f"{rep} 没有汇总块")
        if t.split(BEGIN)[1].split(END)[0] != sd_summary(self.d, rd, rubric):
            err(f"{rep} 的汇总块过期（--write-summary）")
        check_report_numbers(t, sd_numbers(self.d, rd, rubric), rep, err)

    def check_round_indep(self, r, rd, pv):
        """协议 v7 的轮次（EVAL-V）：联合表示、依据、推导、定理、一般主张；统计由脚本推出。"""
        err = self.err
        rubric = self.load("rubric", pv)
        R = rubric["indep"]
        ob = rd["object"]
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
        for key, f in (("p3_frozen_sha256", P3_FROZEN), ("sd_frozen_sha256", SD_FROZEN)):
            q = self.old(f)
            if not os.path.isfile(q) or sha(open(q, "rb").read()) != ob[key]:
                err(f"{r}/object: {key} 与 {f} 不同")
        for k, want in (("representation", 4), ("sd", 6), ("correspondence", 4)):
            rr = next((x for x in fz.get("rounds", []) if x["round"] == ob[k]["round"]), None)
            if not rr or rr.get("commit") != ob[k]["commit"] or rr["protocol"] != want:
                err(f"{r}/object: {k} 轮次 {ob[k]['round']} 须是已锚定的协议 v{want} 轮次，合并提交与 freeze.json 相同")
        if self.errors:
            return
        ctx = indep_ctx(self.root, ob)
        P = {p["id"]: p for p in bench["phenomena"] if p["scope"] == "in"}
        F = {f["id"]: f for f in self.d["evidence"]["facts"]}
        fam = {s["id"]: s["family"] for s in self.d["sources"]["sources"]}
        C = {c["id"]: c for c in self.d["claims"]["claims"]}
        exists = lambda n: bool(statement(self.root, n))
        rfz = lambda name, xs: [err(f"{name}: {n} 在源码中找不到：不得新增定理或定义") for n in xs if not exists(n)]
        # 第 1 节：联合表示
        cnt = Counter(x["phenomenon"] for x in rd["joint"]["rows"])
        for i in sorted(set(P) | set(cnt)):
            if i not in P:
                err(f"{r}/joint: {i} 不是范围内的现象或对照")
            elif cnt[i] != 1:
                err(f"{r}/joint: {i} 须恰有一行")
        carriers = set(rubric["sd"]["carriers"])
        for x in rd["joint"]["rows"]:
            i, w = x["phenomenon"], f"{r}/joint {x['phenomenon']}"
            r3 = ctx["r3"].get(i, {})
            comp = r3.get("independent", {}).get("composition", {})
            l3 = next((l for l in r3.get("levels", []) if l["level"] == "L3"), {})
            seen_missing = False
            for k in JOINT_PARTS:
                y = x[k]
                st = y["status"]
                if st not in R["joint"]["values"][k]:
                    err(f"{w}: {k} 的取值 {st} 不在 {R['joint']['values'][k]} 中")
                if st == "missing":
                    seen_missing = True
                    kd = y.get("kind")
                    if not kd:
                        err(f"{w}: {k} 缺失须写 kind")
                    if kd == "proved_limit" and not (y.get("ref") and exists(y["ref"])):
                        err(f"{w}: proved_limit 须引用一条已有定理（检索失败只记 not_found，协议 v7 第 0.4 节）")
                    if kd == "scope" and "M-SCOPE" not in {l3.get("reason")} | {v.get("reason") for v in r3.get("independent", {}).values()}:
                        err(f"{w}: kind = scope 要求 round-3 中 L3 或某个独立维的原因为 M-SCOPE")
                    if any(z in y for z in ("refs", "criterion")):
                        err(f"{w}: 缺失的部分不登记 refs、criterion")
                else:
                    if seen_missing:
                        err(f"{w}: {k} 成立而前面的部分缺失（四部分按次序，协议 v7 第 1 节）")
                    if "kind" in y or "ref" in y:
                        err(f"{w}: 成立的部分不登记 kind、ref")
                    if not y.get("refs"):
                        err(f"{w}: {k} 成立须写 refs")
                    rfz(w, y.get("refs", []))
                    if not y.get("why"):
                        err(f"{w}: {k} 成立须写 why")
            if comp.get("verdict") == "MET" and x["carrier"].get("refs") != [comp.get("term")]:
                err(f"{w}: round-3 组合维为 MET 时，载体登记该组合项 {comp.get('term')}（协议 v7 第 1 节）")
            if x["carrier"]["status"] == "established":
                ok = carriers | ({comp.get("term")} if comp.get("verdict") == "MET" else set())
                for n in x["carrier"].get("refs", []):
                    if n not in ok:
                        err(f"{w}: 载体 {n} 不是 round-3 中该现象 MET 的组合项，也不是协议 v5 第 1.4 节的载体构造")
            enc_o, enc_c = x["object"]["status"] == "encoded", x["correspondence"]["status"] == "encoding"
            if enc_c and not enc_o:
                err(f"{w}: correspondence = encoding 只用于 encoded 对象")
            if enc_o and x["correspondence"]["status"] == "theorem":
                err(f"{w}: encoded 对象的对应只能是 encoding（协议 v7 第 1 节）")
            v = x["verdict"]
            if v["status"] == "established":
                if not v.get("criterion"):
                    err(f"{w}: 判定成立须写 criterion")
                sdv = ctx["sd"].get(i, {}).get("verdict", {}).get("value")
                if v.get("criterion") == "SD" and sdv == "NONE" and not enc_o:
                    err(f"{w}: round-4b 中该现象没有 SD 判定值，SD 判定不能记为成立")
        # 第 2 节：依据
        audit = ctx["audit"]
        users = {}
        for x in ctx["cand"]:
            users.setdefault(x["theorem"], set()).add(fam[C[x["claim"]]["source"]])
        seen = set()
        comps = {}
        for i, x in ctx["r3"].items():
            cc = x.get("independent", {}).get("component", {})
            if cc.get("verdict") == "MET":
                for c in cc.get("components", []):
                    comps[(i, c["role"], c["term"])] = c
        for x in rd["basis"]["rows"]:
            w, s = f"{r}/basis {x['id']}", x["subject"]
            if x["id"] in seen:
                err(f"{w}: 编号重复")
            seen.add(x["id"])
            for f in x.get("facts", []):
                if f["id"] not in F:
                    err(f"{w}: 事实 {f['id']} 不存在")
            if x.get("model") and not exists(x["model"]):
                err(f"{w}: model 依据 {x['model']} 在源码中找不到")
            if "theorem" in s:
                t = audit.get(s["theorem"])
                k = int(s.get("premise", "0"))
                if set(s) != {"theorem", "premise"}:
                    err(f"{w}: 前提行的 subject 只写 theorem 与 premise")
                if not t or s["theorem"] not in users:
                    err(f"{w}: {s['theorem']} 不是推导候选的定理")
                    continue
                if not 1 <= k <= len(t["premises"]):
                    err(f"{w}: 前提序号 {k} 超出该定理的 {len(t['premises'])} 条前提")
                    continue
                if x["text"] != t["premises"][k - 1]["text"]:
                    err(f"{w}: 前提文字与 round-2b 审计不同")
                want = basis_class(x, F, fam, users[s["theorem"]])
            else:
                key = (s.get("phenomenon"), s.get("role"), s.get("term"))
                if set(s) != {"phenomenon", "role", "term"} or key not in comps:
                    err(f"{w}: 组件行的 subject 须是 round-3 中组件维 MET 的一个角色（phenomenon、role、term）")
                    continue
                if x["text"] != comps[key]["setting"]:
                    err(f"{w}: 组件设定文字与 round-3 不同")
                want = basis_class(x, F, fam, None)
            if x["basis"] != want:
                err(f"{w}: 依据登记为 {x['basis']}，按事实的家族、角色与覆盖应为 {want}（协议 v7 第 2.2 节）")
        have_comp = {(x["subject"].get("phenomenon"), x["subject"].get("role"), x["subject"].get("term"))
                     for x in rd["basis"]["rows"] if "phenomenon" in x["subject"]}
        for key in comps:
            if key not in have_comp:
                err(f"{r}/basis: round-3 组件 {key[0]} {key[1]}（{key[2]}）没有登记依据")
        # 第 3 节：推导
        B = {x["id"]: x for x in rd["basis"]["rows"]}
        want = {(x["phenomenon"], x["claim"], x["theorem"]): x for x in ctx["cand"]}
        have = Counter((x["phenomenon"], x["claim"], x["theorem"]) for x in rd["derivations"]["rows"])
        for k in sorted(set(want) | set(have)):
            if k not in want:
                err(f"{r}/derivations: {k} 不是 round-2b 的 strict 或 conditional 行")
            elif have[k] != 1:
                err(f"{r}/derivations: {k} 须恰有一行")
        for x in rd["derivations"]["rows"]:
            k = (x["phenomenon"], x["claim"], x["theorem"])
            w = f"{r}/derivations {' '.join(k)}"
            if k not in want:
                continue
            t, c = audit[x["theorem"]], want[k]
            if x["checked"] != x["theorem"] or not exists(x["checked"]):
                err(f"{w}: checked 须是该定理，且存在于源码中")
            if x["conclusion"] != t["conclusion"]:
                err(f"{w}: 结论与 round-2b 审计不同")
            if len(x["premises"]) != len(t["premises"]):
                err(f"{w}: 前提须与审计的 {len(t['premises'])} 条一一对应")
            for j, p in enumerate(x["premises"], 1):
                b = B.get(p)
                if not b or b["subject"] != {"theorem": x["theorem"], "premise": str(j)}:
                    err(f"{w}: 第 {j} 条前提 {p} 不是 basis 中该定理第 {j} 条前提的行")
                if p not in x["implication"]:
                    err(f"{w}: 蕴含式没有写出 {p}")
            if "⇒" not in x["implication"]:
                err(f"{w}: 蕴含式须写成 P1 ∧ … ⇒ Q")
            if x["covers"] != [{"text": q["text"], "by": q["by"]} for q in c.get("parts", [])]:
                err(f"{w}: covers 须与 round-2b 的 parts 相同")
            cr = x["criterion"]
            if cr["value"] == "none" and (cr.get("refs") or cr.get("name")):
                err(f"{w}: criterion 为 none 时不写 name、refs")
            if cr["value"] != "none":
                if not cr.get("refs"):
                    err(f"{w}: criterion 为 {cr['value']} 须写 refs")
                if cr["value"] == "other" and not cr.get("name"):
                    err(f"{w}: criterion 为 other 须写标准的名称")
                rfz(w, cr.get("refs", []))
            if x.get("instance") and not exists(x["instance"]):
                err(f"{w}: instance {x['instance']} 在源码中找不到")
        # 第 4、5、7 节：推导定理
        names = {x["theorem"] for x in rd["derivations"]["rows"]}
        tc = Counter(x["name"] for x in rd["theorems"]["rows"])
        for n in sorted(names | set(tc)):
            if n not in names:
                err(f"{r}/theorems: {n} 不是推导候选的定理")
            elif tc[n] != 1:
                err(f"{r}/theorems: {n} 须恰有一行")
        for x in rd["theorems"]["rows"]:
            w = f"{r}/theorems {x['name']}"
            t = audit.get(x["name"])
            if not t:
                continue
            if x["generality"] != t["generality"] and not x.get("corrections"):
                err(f"{w}: 一般性与 round-2b 审计不同，须写 corrections")
            sp, sa, lk = x["specialization"], x["satisfiable"], x["leak"]
            if (sp["definition"] == "introduced_for_source") != bool(sp.get("commit")):
                err(f"{w}: commit 当且仅当 definition 为 introduced_for_source 时登记")
            if sp.get("commit") and self.git and not self.git_ok("cat-file", "-e", sp["commit"] + "^{commit}"):
                self.notes.append(f"{w}: 引入提交 {sp['commit']} 不在本地历史中")
            if (sp["instance"] == "source_example") != bool(sp.get("facts")):
                err(f"{w}: facts 当且仅当 instance 为 source_example 时登记")
            for f in sp.get("facts", []):
                if f not in F:
                    err(f"{w}: 事实 {f} 不存在")
            if sa["value"] == "formally_satisfiable" and not (sa.get("witness") and exists(sa["witness"])):
                err(f"{w}: formally_satisfiable 须写已有的 witness")
            if sa["value"] == "vacuous" and not (sa.get("ref") and exists(sa["ref"])):
                err(f"{w}: vacuous 须引用证明前提不能同时成立的已有定理（协议 v7 第 5 节）")
            if sa["value"] == "insufficient_evidence" and (sa.get("witness") or sa.get("ref")):
                err(f"{w}: insufficient_evidence 不写 witness、ref")
            if (lk["value"] == "leaked") != bool(lk.get("part")):
                err(f"{w}: part 当且仅当 leak 为 leaked 时登记")
        # 第 8 节：一般主张
        gen = [c["id"] for c in self.d["claims"]["claims"] if c["kind"] == "general"]
        gc = Counter(x["claim"] for x in rd["general"]["rows"])
        for i in sorted(set(gen) | set(gc)):
            if i not in gen:
                err(f"{r}/general: {i} 不是一般主张")
            elif gc[i] != 1:
                err(f"{r}/general: {i} 须恰有一行")
        for x in rd["general"]["rows"]:
            w, st = f"{r}/general {x['claim']}", x["status"]
            if st in R["general"]["need_refs"]:
                if not x.get("refs"):
                    err(f"{w}: {st} 须写 refs")
                if "source_specialized" not in x:
                    err(f"{w}: {st} 须登记 source_specialized")
            elif x.get("refs") or "source_specialized" in x:
                err(f"{w}: {st} 不写 refs、source_specialized（检索失败不升级为不可表达，协议 v7 第 0.4 节）")
            rfz(w, x.get("refs", []))
            if ("generality" in x) != (st in ("formalized", "partial")):
                err(f"{w}: generality 当且仅当 formalized 或 partial 时登记")
        if self.errors:
            return
        rep = ROUND_REPORTS.get(r)
        if not rep or not os.path.isfile(self.path(rep)):
            return err(f"{r}: 缺少轮次报告 {rep}")
        t = open(self.path(rep), encoding="utf-8").read()
        if BEGIN not in t or END not in t:
            return err(f"{rep} 没有汇总块")
        if t.split(BEGIN)[1].split(END)[0] != indep_summary(self.d, rd, rubric, ctx):
            err(f"{rep} 的汇总块过期（--write-summary）")
        check_report_numbers(t, indep_numbers(self.d, rd, rubric, ctx), rep, err)

    def check_round_final(self, r, rd, pv):
        """协议 v8 的轮次（EVAL-VI）：更正行与 round-5 对应；一致性审计、矩阵、敏感性由脚本推出。"""
        err = self.err
        rubric = self.load("rubric", pv)
        F = rubric["final"]
        ob = rd["object"]
        fz = self.load("freeze") or {}
        bench = self.d["benchmark"]
        reg = next((b for b in fz.get("benchmarks", []) if b["version"] == ob["benchmark"]["version"]), None)
        if ob["benchmark"]["version"] != bench["version"] or not reg or reg.get("commit") != ob["benchmark"]["commit"]:
            err(f"{r}/object: 基准版本或合并提交与 freeze.json 的登记不同")
        last = self.d["baseline"]["records"][-1]
        for k, v in ob["baseline"].items():
            if last.get(k) != v:
                err(f"{r}/object: 基线 {k} 与 baseline.json 的最后一条不同")
        for k, want in (("representation", 4), ("sd", 6), ("correspondence", 4), ("indep", 7)):
            rr = next((x for x in fz.get("rounds", []) if x["round"] == ob[k]["round"]), None)
            if not rr or rr.get("commit") != ob[k]["commit"] or rr["protocol"] != want:
                err(f"{r}/object: {k} 轮次 {ob[k]['round']} 须是已锚定的协议 v{want} 轮次，合并提交与 freeze.json 相同")
            if ob[k]["round"] != F["rounds"][k if k != "indep" else "indep"]:
                err(f"{r}/object: {k} 轮次须是 {F['rounds'][k]}（协议 v8 第 1 节）")
        if ob["corrects"] != ob["indep"]["round"]:
            err(f"{r}/object: corrects 须是被更正的 {ob['indep']['round']}")
        if self.errors:
            return
        ctx = final_ctx(self.root, ob)
        B = {x["id"]: x for x in ctx["r5"]["basis"]["rows"]}
        F_ = {f["id"]: f for f in self.d["evidence"]["facts"]}
        seen = Counter(x["id"] for x in rd["ibasis"]["rows"])
        for i in sorted(set(seen) | {k for k, x in B.items() if x["basis"] == "I"}):
            if i not in B or B[i]["basis"] != "I":
                err(f"{r}/ibasis: {i} 在 round-5 中不是 I 类依据")
            elif seen[i] != 1:
                err(f"{r}/ibasis: {i} 须恰有一行（协议 v8 第 3 节）")
        for x in rd["ibasis"]["rows"]:
            b = B.get(x["id"])
            if not b:
                continue
            w = f"{r}/ibasis {x['id']}"
            if x["scope"] == "I-NORMATIVE" and not b.get("standard"):
                err(f"{w}: I-NORMATIVE 须以标准文本为依据")
            if x["scope"] == "I-FORMAL" and not b.get("model"):
                err(f"{w}: I-FORMAL 须以已有定理（model）为依据")
            if x["scope"] in ("I-EXISTENTIAL", "I-INSTANCE") and not any(f["fit"] == "covers" for f in b.get("facts", [])):
                err(f"{w}: {x['scope']} 须有覆盖的事实")
        der = {(x["phenomenon"], x["claim"], x["theorem"]): x for x in ctx["r5"]["derivations"]["rows"]}
        cnt = Counter((x["phenomenon"], x["claim"], x["theorem"]) for x in rd["splits"]["rows"])
        for k in sorted(set(der) | set(cnt)):
            if k not in der:
                err(f"{r}/splits: {k} 不是 round-5 的推导行")
            elif cnt[k] != 1:
                err(f"{r}/splits: {k} 须恰有一行（协议 v8 第 4 节）")
        for x in rd["splits"]["rows"]:
            k = (x["phenomenon"], x["claim"], x["theorem"])
            if k in der and not set(x["accepted"]) <= set(der[k]["premises"]):
                err(f"{r}/splits {' '.join(k)}: accepted 须是该行在 round-5 中的前提编号")
        T = {x["theorem"] for x in ctx["r5"]["derivations"]["rows"]}
        tc = Counter(x["theorem"] for x in rd["checks"]["rows"])
        for t in sorted(T | set(tc)):
            if t not in T:
                err(f"{r}/checks: {t} 不是 round-5 的推导定理")
            elif tc[t] != 1:
                err(f"{r}/checks: {t} 须恰有一行（协议 v8 第 5 节）")
        for x in rd["checks"]["rows"]:
            w = f"{r}/checks {x['theorem']}"
            if (x["status"] == "confirmed_source_example") != bool(x.get("facts")):
                err(f"{w}: facts 当且仅当 confirmed_source_example 时登记")
            for f in x.get("facts", []):
                if f not in F_:
                    err(f"{w}: 事实 {f} 不存在")
        for a, ok, c in final_consistency(self.d, rd, ctx, self.root):
            if not ok:
                err(f"{r}: 跨轮次一致性「{a}」不成立：{c}（协议 v8 第 6 节）")
        unmapped = {v for m in final_rows(self.d, rd, rubric, ctx)[0] for v in m["reasons"].values()
                    if v and v != "NOT_REACHED" and v not in F["reason_map"]}
        if unmapped:
            err(f"{r}: 原因代码没有归类：{sorted(unmapped)}（协议 v8 第 8 节）")
        if self.errors:
            return
        rep = ROUND_REPORTS.get(r)
        if not rep or not os.path.isfile(self.path(rep)):
            return err(f"{r}: 缺少轮次报告 {rep}")
        t = open(self.path(rep), encoding="utf-8").read()
        if BEGIN not in t or END not in t:
            return err(f"{rep} 没有汇总块")
        if t.split(BEGIN)[1].split(END)[0] != final_summary(self.d, rd, rubric, ctx, self.root):
            err(f"{rep} 的汇总块过期（--write-summary）")
        check_report_numbers(t, final_numbers(self.d, rd, rubric, ctx, self.root), rep, err)

    def check_sd_states(self, w, x, ind, R, have, old):
        """协议 v6 第 1、2 节：对象的证据状态、角色齐全、两个性质的值与判定值一致。"""
        err = self.err
        o, v = x["object"], x["verdict"]
        dv, st = o["derivation"], o.get("states", [])
        order = R["states"]
        if st != order[:len(st)]:
            err(f"{w}: states 须按次序 {order} 登记，后一个以前一个为前提")
        if "components" in o:
            err(f"{w}: eval-sd/2 用 roles 代替 components")
        if dv == "none" and (st or any(k in o for k in ("match", "roles"))):
            err(f"{w}: 没有对象时不登记 states、match、roles")
        if dv == "encoded" and (st != order or o.get("match", {}).get("by") != "encoding"):
            err(f"{w}: encoded 的对象由构造具备三个状态，match.by 为 encoding")
        if "carrier_available" in st and o.get("carrier") not in set(R["carriers"]):
            err(f"{w}: carrier_available 须写明 v5 第 1.4 节的载体构造")
        if "object_instantiated" in st and not statement(self.root, o.get("instance", "")):
            err(f"{w}: object_instantiated 须以源码中存在的项为 instance（协议 v6 第 1 节）")
        if ("phenomenon_matched" in st) != ("match" in o):
            err(f"{w}: match 当且仅当 phenomenon_matched 时登记")
        if dv == "derived":
            if o.get("match", {}).get("by", "theorem") != "theorem":
                err(f"{w}: derived 的对应须由定理建立")
            for n in o.get("match", {}).get("refs", []):
                if not statement(self.root, n):
                    err(f"{w}: match 引用的 {n} 在源码中找不到")
            if "phenomenon_matched" in st and not o["match"].get("refs"):
                err(f"{w}: derived 的 phenomenon_matched 须列出定理")
            want = {}
            for c in ind.get("component", {}).get("components", []):
                want.setdefault(c["role"], set()).add(c["term"])
            got = {}
            for q in o.get("roles", []):
                got[q["role"]] = q
                if q["use"] == "used" and q.get("term") not in want.get(q["role"], set()):
                    err(f"{w}: 角色 {q['role']} 所用的项不是表示轮次中该角色的项")
                if q["use"] == "abstracted" and "term" in q:
                    err(f"{w}: 被抽象掉的角色 {q['role']} 不写 term")
            if set(got) != set(want):
                err(f"{w}: roles 须恰好覆盖表示轮次中该现象的每个组件角色 {sorted(want)}（协议 v6 第 1 节）")
        elif "roles" in o:
            err(f"{w}: 只有 derived 登记 roles")
        hs = {k: v.get(k, {}).get("value", "unknown") for k in ("hopsi", "exclusive")}
        for k in ("hopsi", "exclusive"):
            if k not in v:
                err(f"{w}: verdict 须登记 {k}（协议 v6 第 2 节）")
            elif hs[k] != "unknown":
                pr = v[k].get("proof", [])
                if not pr or any(not statement(self.root, n) for n in pr) or not any(n in have for n in pr):
                    err(f"{w}: {k} 的值须有定理链：每条在源码中存在，至少一条在检索清单中")
        val = v["value"]
        if val == "VIOLATION" and hs.get(v.get("clause")) != "fails":
            err(f"{w}: VIOLATION 的 clause 所指性质须为 fails")
        if val == "SAFE" and set(hs.values()) != {"holds"}:
            err(f"{w}: SAFE 要求 hopsi 与 exclusive 都为 holds")
        if val == "NONE" and ("fails" in hs.values() or "unknown" not in hs.values()):
            err(f"{w}: NONE 时两个性质都不是 fails，且至少一个 unknown")
        if val != "NONE" and st != order:
            err(f"{w}: verdict_established 以 phenomenon_matched 为前提")
        if old is not None and not x.get("corrections"):
            for k in ("boundary", "cardinality", "basis"):
                if x.get(k) != old.get(k):
                    err(f"{w}: {k} 与更正前的轮次不同，须在 corrections 中写明")

    def check_corr_v3(self, r, co, A):
        err = self.err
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
        return rel

    def check_corr_v4(self, r, co, A):
        """主张级对应与严格蕴含规则 S1–S8（协议 v4 第 1、2 节）。返回推出的对关系。"""
        err = self.err
        C = {c["id"]: c for c in self.d["claims"]["claims"]}
        of = {}
        for c in self.d["claims"]["claims"]:
            if c.get("phenomenon"):
                of.setdefault(c["phenomenon"], []).append(c["id"])
        facts = self.phen_facts()
        need = {(l["phenomenon"], c, t) for l in self.d["prior-results"]["links"] for t in l["theorems"]
                for c in of.get(l["phenomenon"], [])}
        rows = {}
        for x in co["rows"]:
            k = (x["phenomenon"], x["claim"], x["theorem"])
            w = f"{r}/correspondence {k[0]}·{k[1]}—{k[2]}"
            if k in rows:
                err(f"{w}: 重复")
            rows[k] = x
            if x["claim"] not in C or C[x["claim"]].get("phenomenon") != x["phenomenon"]:
                err(f"{w}: 主张不属于该现象")
            elif k not in need:
                err(f"{w}: 不是 EVAL-I 索引中的现象—定理对")
            a = A.get(x["theorem"])
            if not a:
                continue
            rl, pr, leak = x["relation"], a["premises"], a["leak"]["status"]
            nopre = not pr and leak == "none"
            if (x["ic1"] == "n/a") != nopre or (x["ic2"] == "n/a") != nopre:
                err(f"{w}: IC1、IC2 为 n/a 当且仅当定理没有前提且没有结论泄漏（S7）")
            if leak != "none" and x["ic2"] != "fail":
                err(f"{w}: 定理侧结论泄漏为 {leak}，IC2 须为 fail（S5）")
            if any(p["kind"] == "outcome" for p in pr) and x["ic1"] != "fail":
                err(f"{w}: 定理的前提直接写入了结果，IC1 须为 fail（S5）")
            if rl in ("strict", "conditional") and "fail" in (x["ic1"], x["ic2"]):
                err(f"{w}: IC1 或 IC2 未通过，最多 partial（S6）")
            if rl in ("strict", "conditional") and a["generality"] == "classification":
                err(f"{w}: 分类计算不能是 {rl}（S1）")
            if rl == "strict" and a["generality"] == "fixed_instance" and C.get(x["claim"], {}).get("quantifier") != "exists":
                err(f"{w}: 固定实例只能对存在性主张是 strict（S2）")
            if rl == "strict":
                for p in pr:
                    if p["status"] == "case" or p["status"] == "discharged" or \
                            (p["status"] == "external_basis" and p.get("basis") == "I"):
                        continue
                    err(f"{w}: 前提「{p['text']}」为 {p['status']}{'（' + p['basis'] + ' 类）' if p.get('basis') else ''}，不能是 strict（S3）")
            parts = x.get("parts", [])
            by = [bool(q.get("by")) for q in parts]
            if rl in ("strict", "conditional") and (not parts or not all(by)):
                err(f"{w}: {rl} 须分解主张，且每个合取项写明 by（S4）")
            if rl == "partial" and (not any(by) or all(by)):
                err(f"{w}: partial 须至少一个合取项有 by、一个没有（S4）")
            if rl == "related" and parts:
                err(f"{w}: related 不分解主张")
            acc = x.get("accepted", [])
            if acc and rl != "conditional":
                err(f"{w}: 只有 conditional 登记接受的前提")
            if rl == "conditional":
                got = {q["premise"] for q in acc}
                for p in pr:
                    if p["status"] == "unfounded" and p["text"] not in got:
                        err(f"{w}: 无依据的前提「{p['text']}」须在 accepted 中列出（S8）")
                for q in acc:
                    if q["premise"] not in {p["text"] for p in pr}:
                        err(f"{w}: accepted 中的「{q['premise']}」不是该定理的前提")
                    for f in q["facts"]:
                        if f not in facts.get(x["phenomenon"], set()):
                            err(f"{w}: 事实 {f} 不属于该现象")
        for k in sorted(need - set(rows)):
            err(f"{r}/correspondence: 缺少 {k[0]}·{k[1]}—{k[2]}")
        return pair_relations(co)

    def check_strength(self, ww, e, rubric):
        """未达到的证据强度（协议 v4 第 4 节）。"""
        v, s = e["verdict"], e.get("strength")
        tab = rubric["strength"]
        if s not in tab:
            return self.err(f"{ww}: {v} 须写明证据强度（协议 v4 第 4 节）")
        if v not in tab[s]["verdicts"] or e.get("reason") not in tab[s]["reasons"]:
            self.err(f"{ww}: 强度 {s} 只能配 {tab[s]['verdicts']} 与原因 {tab[s]['reasons']}")
        for k in tab[s].get("requires", []):
            if not e.get(k):
                self.err(f"{ww}: 强度 {s} 须写明 {k}")
        if s == "proven_inexpressible" and e.get("proof") and not statement(self.root, e["proof"]):
            self.err(f"{ww}: 不可表达的证明 {e['proof']} 在源码中找不到")

    def check_round_ratings(self, r, ra, ob, T, rel, P, pv=3, E=None, rd=None):
        err = self.err
        rubric = self.load("rubric", pv)
        if ra["baseline"] != ob["baseline"]["commit"] or ra["benchmark"] != ob["benchmark"]["version"]:
            err(f"{r}/ratings: 基线或基准与评价对象不同")
        scope = ra["scope"]
        if scope != LEVELS[:len(scope)]:
            err(f"{r}/ratings: 范围须是从 L1 起连续的等级")
        facts = self.phen_facts()
        need = {i for i, p in P.items() if in_denominator(p)}
        rows = Counter(x["phenomenon"] for x in ra["ratings"])
        for i in sorted(need):
            if rows[i] != 1:
                err(f"{r}/ratings: 现象 {i} 须恰有一行（分母不可缺行）")
        isc = ra.get("independent_scope", [])
        pnames = p3_names(self.root) if pv >= 4 else set()
        if pv >= 4 and any(k in isc for k in REPR):
            if "p3_frozen_sha256" not in ob:
                err(f"{r}/object: 评价表示维度须记录 P3 冻结清单的散列（协议 v4 第 5.1 节）")
            if E is None or "embeddings" not in (rd or {}):
                err(f"{r}: 评价表示维度须有 embeddings.json（协议 v4 第 5.4 节）")
        inh = None
        if pv >= 4 and ob.get("inherits"):
            src = ob["inherits"]
            if src not in self.rounds() or src == r:
                err(f"{r}/object: 继承的轮次 {src} 不存在")
            else:
                got = self.round_data(src).get("ratings")
                inh = {x["phenomenon"]: x for x in got["ratings"]} if got else None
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
                    if not reason or rubric["reasons"][reason]["verdict"] != v:
                        err(f"{ww}: {v} 的原因 {reason} 不符合评分规则")
                    if v == "UNKNOWN" and not l.get("missing"):
                        err(f"{ww}: UNKNOWN 须写明缺少的事实")
                    if pv >= 4:
                        self.check_strength(ww, l, rubric)
                elif reason:
                    err(f"{ww}: {v} 不带原因")
                if v == "MET" and l["level"] == "L1":
                    self.check_category(ww, l, facts[x["phenomenon"]])
                if v == "MET" and l["level"] == "L2":
                    self.check_description(ww, x["phenomenon"], l, T, rel)
            if pv >= 4:
                self.check_independent(w, x, isc, rubric, facts[x["phenomenon"]], T, rel, pnames, E or {})
                lv = {l["level"]: l["verdict"] for l in x["levels"]}
                iv = {k: x["independent"][k]["verdict"] for k in INDEP}
                if "L1" in scope and "category" in isc and (lv["L1"] == "MET") != (iv["category"] == "MET"):
                    err(f"{w}: L1 与独立的 category 判据相同，判定须一致")
                if "L2" in scope and "description" in isc and lv["L1"] == "MET" and (lv["L2"] == "MET") != (iv["description"] == "MET"):
                    err(f"{w}: L1 达到时，L2 与独立的 description 判定须一致")
                if "L3" in scope and all(k in isc for k in REPR) and lv["L2"] == "MET" and \
                        (lv["L3"] == "MET") != all(iv[k] == "MET" for k in REPR):
                    err(f"{w}: L2 达到时，L3 与独立的 representable 判定须一致")
                if inh is not None:
                    o = inh.get(x["phenomenon"])
                    if not o or [l for l in o["levels"] if l["level"] in ("L1", "L2")] != \
                            [l for l in x["levels"] if l["level"] in ("L1", "L2")] or \
                            any(o.get("independent", {}).get(k) != x["independent"][k] for k in ("category", "description")):
                        err(f"{w}: L1、L2 与独立的 category、description 须与继承的轮次 {ob['inherits']} 相同")
            last = "L4" if pv >= 4 else "L3"
            if last not in scope:
                if x["conditional"]["verdict"] != "NOT_ASSESSED" or x["sd_verdict"] != "not_assessed":
                    err(f"{w}: 范围不含 {last} 时条件推导为 NOT_ASSESSED、SD 判定为 not_assessed")

    def check_category(self, ww, l, facts):
        if not l.get("category") or not statement(self.root, l["category"]):
            self.err(f"{ww}: L1 须写出源码中存在的类别定义")
        if not l.get("facts"):
            self.err(f"{ww}: L1 须列出满足类别条件的事实")
        for f in l.get("facts", []):
            if f not in facts:
                self.err(f"{ww}: 事实 {f} 不属于该现象")

    def check_description(self, ww, ph, l, T, rel):
        if not l.get("theorems"):
            self.err(f"{ww}: L2 须引用定理")
        for t in l.get("theorems", []):
            if t not in T:
                self.err(f"{ww}: {t} 不在评价对象的定理清单中")
            elif rel.get((ph, t)) in (None, "related"):
                self.err(f"{ww}: {t} 与该现象的对应关系是 {rel.get((ph, t))}，不能支持 L2")

    def check_independent(self, w, x, isc, rubric, facts, T, rel, pnames, E):
        """独立维度（协议 v4 第 3、5 节）。"""
        err = self.err
        ph = next((p for p in self.d["benchmark"]["phenomena"] if p["id"] == x["phenomenon"]), {})
        dims = {k: v["value"] for k, v in ph.get("external", {}).items()}
        for k in INDEP:
            e, ww = x["independent"][k], f"{w}.independent.{k}"
            v = e["verdict"]
            if k not in isc:
                if v != "NOT_ASSESSED":
                    err(f"{ww}: 范围外的维度只能是 NOT_ASSESSED")
                continue
            if v == "NOT_ASSESSED":
                err(f"{ww}: 范围内不得使用 NOT_ASSESSED")
                continue
            if v in ("NOT_MET", "UNKNOWN"):
                self.check_strength(ww, e, rubric)
                if v == "UNKNOWN" and e.get("strength") == "evidence" and not e.get("missing"):
                    err(f"{ww}: 证据不足须写明缺少的事实")
                continue
            if e.get("reason"):
                err(f"{ww}: MET 不带原因")
            if k == "category":
                self.check_category(ww, e, facts)
            elif k == "description":
                self.check_description(ww, x["phenomenon"], e, T, rel)
            else:
                if e.get("strength") not in rubric["met_strength"]:
                    err(f"{ww}: 表示须写明强度 existing_term 或 conditional（协议 v4 第 5.3 节）")
                vias = list(e.get("via", []))
                if k == "component":
                    if not e.get("components"):
                        err(f"{ww}: 须逐个登记参与组件的表示")
                    for c in e.get("components", []):
                        if not statement(self.root, c["term"]):
                            err(f"{ww}: 组件 {c['role']} 的项 {c['term']} 在源码中找不到")
                        if c["term"] not in pnames and not c.get("via"):
                            err(f"{ww}: 组件 {c['role']} 的项 {c['term']} 不属于 P3 冻结清单，须经嵌入定理（via）")
                        for f in c["facts"]:
                            if f not in facts:
                                err(f"{ww}: 事实 {f} 不属于该现象")
                        vias += c.get("via", [])
                else:
                    if not e.get("term"):
                        err(f"{ww}: 须写明 {k} 所用的项")
                    elif e["term"] not in pnames:
                        err(f"{ww}: {e['term']} 不属于 P3 冻结清单（协议 v4 第 5.1 节）")
                    if k == "observation":
                        if "dimensions" not in e:
                            err(f"{ww}: 观察须写明覆盖的外部判断维度（基准四维都未确定时为空表）")
                        if "consequence" in e.get("dimensions", []):
                            err(f"{ww}: 后果维不在 P 的观察域中，单独报告（协议 v4 第 5.3 节）")
                        miss = [m for m in OBS_DIMS if dims.get(m) in ("yes", "no") and m not in e.get("dimensions", [])]
                        if miss:
                            err(f"{ww}: 观察漏掉基准已确定的维 {miss}（协议 v4 第 5.3 节）")
                for t in vias:
                    if t not in E:
                        err(f"{ww}: 嵌入定理 {t} 没有在 embeddings.json 中登记")
                open_ = [t for t in vias if t in E and any(p["status"] not in ("case", "discharged") for p in E[t]["premises"])]
                if e.get("strength") == "existing_term" and open_:
                    err(f"{ww}: {open_} 有未消去的前提，强度应为 conditional")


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
    """评分轮次的指标（协议 v3 第 5 节，v4 第 6 节）：范围内的等级与独立维度的覆盖率，带上下界，按分层给出。"""
    group = {k: v["group"] for k, v in rubric["reasons"].items()}
    st = strata(d)
    rows = {r["phenomenon"]: {l["level"]: l for l in r["levels"]} for r in ratings["ratings"]}
    full = {r["phenomenon"]: r for r in ratings["ratings"]}
    isc = ratings.get("independent_scope", [])
    out = {}
    for m in rubric["metrics"]:
        lvl, dim = m.get("met"), m.get("independent")
        if lvl and lvl in ratings["scope"]:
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
        elif dim and (dim in isc or (dim == "representable" and all(x in isc for x in REPR))):
            def bounds(ids, dim=dim):
                low = hi = 0
                for i in ids:
                    v = independent_verdict(full[i], dim)
                    low += v["verdict"] == "MET"
                    hi += v["verdict"] == "MET" or v.get("strength") == "evidence"
                return low, hi, len(ids)
        else:
            continue
        out[m["id"]] = {"all": bounds(list(st))}
        for s in ("family", "exposure", "reliability", "sufficiency"):
            for v in sorted({x[s] for x in st.values()}):
                out[m["id"]][f"{s}={v}"] = bounds([i for i in st if st[i][s] == v])
    return out


def uses_ifs(e):
    """表示是否用到为来源加入的定义（协议 v4 第 5.2 节第 3 条）。"""
    return bool(e.get("introduced_for_source") or any(c.get("introduced_for_source") for c in e.get("components", [])))


NUM = re.compile(r"<!-- n:([\w.\-]+) -->(.*?)<!-- /n -->", re.S)


def report_numbers(d, rd, rubric):
    """报告正文可引用的机器数字（EVAL-F12）：正文中写成 <!-- n:键 -->值<!-- /n -->，脚本核对值与数据一致。"""
    ra = rd["ratings"]
    st = strata(d)
    rows = {r["phenomenon"]: r for r in ra["ratings"]}
    out = {}
    for mid, m in round_metrics(d, ra, rubric).items():
        lo, hi, n = m["all"]
        out.update({f"{mid}.low": lo, f"{mid}.high": hi, f"{mid}.denom": n})
    isc = ra.get("independent_scope", [])
    P_ = {p["id"]: p for p in d["benchmark"]["phenomena"]}
    dims = [k for k in INDEP if k in isc] + (["representable"] if all(x in isc for x in REPR) else [])
    for k in dims:
        vs = {i: independent_verdict(rows[i], k) for i in st}
        for sname, c in Counter(v.get("strength") for v in vs.values() if v["verdict"] in ("NOT_MET", "UNKNOWN")).items():
            out[f"{k}.{sname}"] = c
        if k in REPR:
            out[f"{k}.ifs"] = sum(1 for i in st if vs[i]["verdict"] == "MET" and uses_ifs(rows[i]["independent"][k]))
    if all(x in isc for x in REPR):
        both = [i for i in st if independent_verdict(rows[i], "representable")["verdict"] == "MET"]
        out["representable.ifs"] = sum(1 for i in both if uses_ifs(rows[i]["independent"]["component"]))
        out["observation.undetermined"] = sum(1 for i in st if rows[i]["independent"]["observation"]["verdict"] == "MET"
                                              and all(P_[i]["external"][k]["value"] not in ("yes", "no") for k in OBS_DIMS))
        cq = [i for i in st if P_[i]["external"]["consequence"]["value"] in ("yes", "no")]
        out["consequence.determined"] = len(cq)
        out["consequence.representable"] = sum(1 for i in cq if i in both)
    return {k: str(v) for k, v in out.items()}


def check_report_numbers(text, nums, rep, err):
    """正文中的机器数字须与数据一致；未知的键报错（汇总块之外）。"""
    body = text.split(BEGIN)[0] + (text.split(END)[1] if END in text else "")
    for k, v in NUM.findall(body):
        if k not in nums:
            err(f"{rep}: 正文引用了未定义的数字 {k}")
        elif v.strip() != nums[k]:
            err(f"{rep}: 正文的 {k} 写作 {v.strip()}，数据为 {nums[k]}")


# --- 协议 v5：SD 一致性（EVAL-IV） ---

SD_DIMS = ["boundary", "cardinality"]
SCOPE_DIMS = ["association", "connection", "consequence"]


SD_CMP = ["boundary_property", "boundary_full", "cardinality"]
CMP_NAMES = {"boundary_property": "边界（性质）", "boundary_full": "边界（完整判定）", "cardinality": "数目", **DIM_NAMES}


def sd_dims(rd):
    return SD_CMP if rd["sd"]["schema"] == "eval-sd/2" else SD_DIMS


def sd_eval2(d, rd, rubric):
    """协议 v6：边界性质一致与完整判定一致分开，对象按四个证据状态推出原因（第 1、2 节）。"""
    R = rubric["sd"]
    P = {p["id"]: p for p in d["benchmark"]["phenomena"]}
    order = R["states"]
    out = []
    for x in rd["sd"]["rows"]:
        p = P[x["phenomenon"]]
        o, v = x["object"], x["verdict"]
        st = o.get("states", [])
        hs = v.get("hopsi", {}).get("value", "unknown")
        for k in SD_CMP:
            dim = "cardinality" if k == "cardinality" else "boundary"
            e = p["external"][dim]["value"]
            row = {"ph": p["id"], "dim": k, "control": p["control"], "ext": e, "reason": None, "agree": None, "grade": None}
            if k == "boundary_property":
                known, hit = hs != "unknown", e == "yes" and hs == "fails" or e == "no" and hs == "holds"
            elif k == "boundary_full":
                known, hit = v["value"] != "NONE", e == "yes" and v["value"] == "VIOLATION" or e == "no" and v["value"] == "SAFE"
            else:
                known, hit = v["value"] != "NONE", e == "yes" and v["value"] == "VIOLATION"
            if dim == "boundary":
                corr, has = e == "no" or x.get("boundary", {}).get("manifest") == "yes", True
            else:
                corr = e == "yes" and x.get("cardinality", {}).get("direction") == "more"
                has = corr
            row["K2"] = corr
            if e not in ("yes", "no"):
                row["reason"] = "X-UNDETERMINED"
            elif not has:
                row["reason"] = "X-NO-CORRESPONDENCE"
            elif not corr:
                row["reason"] = "X-NOT-MANIFEST"
            elif o["derivation"] == "none":
                row["reason"] = "X-NO-OBJECT"
            elif o["derivation"] == "encoded":
                row["reason"] = "X-ENCODED"
            elif st != order:
                row["reason"] = {0: "X-NO-CARRIER", 1: "X-NOT-INSTANTIATED", 2: "X-NOT-MATCHED"}[len(st)]
            elif not known:
                row["reason"] = "X-NO-VERDICT"
            else:
                row["agree"] = hit
                row["grade"] = "G2" if any(q["status"] == "open" for q in v.get("premises", [])) else "G1"
            if e in ("yes", "no") and has and o["derivation"] == "encoded" and known:
                row["E"] = hit
            out.append(row)
    return out


def sd_eval(d, rd, rubric):
    """逐（现象，维）推出可比较性、原因、一致与等级（协议 v5 第 3 节）。"""
    if rd["sd"]["schema"] == "eval-sd/2":
        return sd_eval2(d, rd, rubric)
    R = rubric["sd"]
    P = {p["id"]: p for p in d["benchmark"]["phenomena"]}
    out = []
    for x in rd["sd"]["rows"]:
        p = P[x["phenomenon"]]
        o, v = x["object"], x["verdict"]
        for k in SD_DIMS:
            e = p["external"][k]["value"]
            row = {"ph": p["id"], "dim": k, "control": p["control"], "ext": e, "reason": None, "agree": None, "grade": None}
            if k == "boundary":
                hit = e == "yes" and v["value"] == "VIOLATION" and v.get("clause") == "hopsi" or e == "no" and v["value"] == "SAFE"
                corr = e == "no" or x.get(k, {}).get("manifest") == "yes"
            else:                               # 只有下游多于上游的数目分歧有对应（协议 v5 第 2 节）
                hit = e == "yes" and v["value"] == "VIOLATION"
                corr = e == "yes" and x.get(k, {}).get("direction") == "more"
            if e not in ("yes", "no"):
                row["reason"] = "X-UNDETERMINED"
            elif R["correspondence"].get(k) is None or (k == "cardinality" and not corr):
                row["reason"] = "X-NO-CORRESPONDENCE"
            elif not corr:
                row["reason"] = "X-NOT-MANIFEST"
            elif o["derivation"] == "none":
                row["reason"] = "X-NO-OBJECT"
            elif o["derivation"] == "encoded":
                row["reason"] = "X-ENCODED"
            elif v["value"] == "NONE":
                row["reason"] = "X-NO-VERDICT"
            else:
                row["agree"] = hit
                row["grade"] = "G2" if any(q["status"] == "open" for q in v.get("premises", [])) else "G1"
            if e in ("yes", "no") and R["correspondence"].get(k) is not None and (k == "boundary" or corr) \
                    and o["derivation"] == "encoded" \
                    and v["value"] != "NONE":
                row["E"] = hit
            out.append(row)
    return out


def sd_counts(rows):
    det = [r for r in rows if r["ext"] in ("yes", "no")]
    comp = [r for r in det if r["reason"] is None]
    return {"det": len(det), "yes": sum(r["ext"] == "yes" for r in det), "no": sum(r["ext"] == "no" for r in det),
            "comparable": len(comp), "agree": sum(bool(r["agree"]) for r in comp),
            "G1": sum(r["grade"] == "G1" for r in comp), "G2": sum(r["grade"] == "G2" for r in comp),
            "E": sum("E" in r for r in det), "E_consistent": sum(bool(r.get("E")) for r in det),
            "E_K2": sum(bool(r.get("E")) and r.get("K2", False) for r in det),
            "E_noK2": sum(bool(r.get("E")) and not r.get("K2", False) for r in det),
            "reasons": Counter(r["reason"] for r in det if r["reason"])}


def sd_numbers(d, rd, rubric):
    """报告正文可引用的机器数字（协议 v5 第 6、7 节）。"""
    ev = sd_eval(d, rd, rubric)
    P = {p["id"]: p for p in d["benchmark"]["phenomena"]}
    rows = {x["phenomenon"]: x for x in rd["sd"]["rows"]}
    out = {}
    v2 = rd["sd"]["schema"] == "eval-sd/2"
    for grp, ctl in (("", False), ("controls.", True)):
        for k in sd_dims(rd):
            c = sd_counts([r for r in ev if r["dim"] == k and r["control"] == ctl])
            for f in ("det", "yes", "no", "comparable", "agree", "G1", "G2", "E", "E_consistent") + (("E_K2", "E_noK2") if v2 else ()):
                out[f"{grp}{k}.{f}"] = c[f]
            for rs, n in c["reasons"].items():
                out[f"{grp}{k}.{rs}"] = n
        for k in SCOPE_DIMS:
            out[f"{grp}{k}.det"] = sum(P[i]["external"][k]["value"] in ("yes", "no") for i in rows if P[i]["control"] == ctl)
    main = [i for i in rows if not P[i]["control"]]
    for key, k in (("manifest", "boundary"), ("count_stated", "cardinality")):
        for val in rubric["sd"]["audit_values"]:
            out[f"{key}.{val}"] = sum(rows[i].get(k, {}).get(key) == val for i in main)
    for val in rubric["sd"]["directions"]:
        out[f"direction.{val}"] = sum(rows[i].get("cardinality", {}).get("direction") == val for i in main)
    out["manifest.connection"] = sum(rows[i].get("boundary", {}).get("manifest") == "yes"
                                     and P[i]["external"]["connection"]["value"] == "yes" for i in main)
    for val in rubric["sd"]["derivations"]:
        out[f"object.{val}"] = sum(rows[i]["object"]["derivation"] == val for i in main)
    for val in rubric["sd"]["verdicts"]:
        out[f"verdict.{val}"] = sum(rows[i]["verdict"]["value"] == val for i in main)
    inv = rd["inventory"]["theorems"]
    out["inventory.total"] = len(inv)
    for val in rubric["sd"]["inventory"]["uses"]:
        out[f"inventory.{val}"] = sum(x["use"] == val for x in inv)
    for val in ("derived", "encoded"):
        out[f"inventory.object.{val}"] = sum(x.get("object") == val for x in inv)
    if v2:
        for s in rubric["sd"]["states"]:
            out[f"state.{s}"] = sum(s in rows[i]["object"].get("states", []) for i in main)
        for k in ("hopsi", "exclusive"):
            for val in rubric["sd"]["property_values"]:
                out[f"{k}.{val}"] = sum(rows[i]["verdict"].get(k, {}).get("value") == val for i in main)
    out["rows.main"] = len(main)
    out["rows.controls"] = len(rows) - len(main)
    return {k: str(v) for k, v in out.items()}


def sd_summary(d, rd, rubric):
    ob, inv, sd = (rd[n] for n in ROUND_DATA_SD)
    ev = sd_eval(d, rd, rubric)
    P = {p["id"]: p for p in d["benchmark"]["phenomena"]}
    rows = {x["phenomenon"]: x for x in sd["rows"]}
    rate = lambda a, b: f"{a}/{b}（{100 * a / b:.1f}%）" if b else f"{a}/{b}（无定义）"
    cnt = lambda it: "、".join(f"{k} {v}" for k, v in sorted(Counter(it).items())) or "—"
    main = [i for i in rows if not P[i]["control"]]
    ctls = [i for i in rows if P[i]["control"]]
    L = ["", f"评价轮次 `{sd['round']}`（协议 v{ob['protocol']}），基准 `{ob['benchmark']['version']}`（`{ob['benchmark']['commit'][:7]}`），"
         f"被评价对象 `{ob['baseline']['commit'][:7]}`，表示轮次 `{ob['representation']['round']}`（`{ob['representation']['commit'][:7]}`），"
         f"检索清单 {len(inv['theorems'])} 条，判定行 {len(main)} 个现象与 {len(ctls)} 个对照"
         "（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。", ""]
    for title, ctl in (("**一致率与可比较率（主分母）**", False), ("**对照（不进入主分母）**", True)):
        L += [title, "", "| 维 | 外部已确定（yes / no） | 可比较 | 一致 | 一致率 | 可比较率 | G1 / G2 | 不可比较的原因 |",
              "| --- | --- | --- | --- | --- | --- | --- | --- |"]
        for k in sd_dims(rd):
            c = sd_counts([r for r in ev if r["dim"] == k and r["control"] == ctl])
            L.append(f"| {CMP_NAMES[k]} | {c['det']}（{c['yes']} / {c['no']}） | {c['comparable']} | {c['agree']} | "
                     f"{rate(c['agree'], c['comparable'])} | {rate(c['comparable'], c['det'])} | {c['G1']} / {c['G2']} | "
                     f"{cnt(c['reasons'].elements())} |")
        L.append("")
    v2 = sd["schema"] == "eval-sd/2"
    if v2:
        L += ["**定义一致性（E 级，不进入一致率；协议 v6 第 4 节分三层）**", "",
              "| 维 | 对象为 encoded 且有判定、外部已确定 | 标签相合 | 其中满足 K2 | 其中缺少 K2 |", "| --- | --- | --- | --- | --- |"]
    else:
        L += ["**定义一致性（E 级，不进入一致率）**", "", "| 维 | 对象为 encoded 且有判定、外部已确定 | 判定与外部判断相合 |", "| --- | --- | --- |"]
    for k in sd_dims(rd):
        for ctl, nm in ((False, "主分母"), (True, "对照")):
            c = sd_counts([r for r in ev if r["dim"] == k and r["control"] == ctl])
            L.append(f"| {CMP_NAMES[k]}（{nm}） | {c['E']} | {c['E_consistent']} |" + (f" {c['E_K2']} | {c['E_noK2']} |" if v2 else ""))
    L += ["", "**形式对象与 SD 判定（主分母）**", "", "| 项 | 分布 |", "| --- | --- |",
          f"| 对象来源 | {cnt(rows[i]['object']['derivation'] for i in main)} |",
          f"| SD 判定 | {cnt(rows[i]['verdict']['value'] for i in main)} |",
          f"| 载体构造 | {cnt(rows[i]['object']['carrier'] for i in main if 'carrier' in rows[i]['object'])} |",
          *([f"| 证据状态（达到的最后一个） | {cnt((rows[i]['object'].get('states') or ['—'])[-1] for i in main if rows[i]['object']['derivation'] != 'none')} |",
             f"| hopsi | {cnt(rows[i]['verdict']['hopsi']['value'] for i in main)} |",
             f"| exclusive | {cnt(rows[i]['verdict']['exclusive']['value'] for i in main)} |"] if v2 else []),
          f"| 边界维审计 manifest | {cnt(rows[i]['boundary']['manifest'] for i in main if 'boundary' in rows[i])} |",
          f"| 数目维审计 count_stated | {cnt(rows[i]['cardinality']['count_stated'] for i in main if 'cardinality' in rows[i])} |",
          f"| 数目分歧的方向 | {cnt(rows[i]['cardinality']['direction'] for i in main if 'direction' in rows[i].get('cardinality', {}))} |",
          "", "**SD 观察范围之外的维（不比较）**", "", "| 维 | 主分母已确定 | 对照已确定 |", "| --- | --- | --- |"]
    for k in SCOPE_DIMS:
        f = lambda ids: sum(P[i]["external"][k]["value"] in ("yes", "no") for i in ids)
        L.append(f"| {DIM_NAMES[k]} | {f(main)} | {f(ctls)} |")
    mc = sum(rows[i].get("boundary", {}).get("manifest") == "yes" and P[i]["external"]["connection"]["value"] == "yes" for i in main)
    L += ["", f"`manifest` 为 yes 的现象中外部连接维也为 yes 的：{mc} 个。", "",
          "**检索清单**", "", "| use | 条数 | 其中 derived / encoded |", "| --- | --- | --- |"]
    for u in rubric["sd"]["inventory"]["uses"]:
        xs = [x for x in inv["theorems"] if x["use"] == u]
        L.append(f"| {u} | {len(xs)} | {sum(x.get('object') == 'derived' for x in xs)} / {sum(x.get('object') == 'encoded' for x in xs)} |")
    st = strata(d)
    L += ["", "**分层（主分母，" + ("边界性质" if v2 else "边界维") + "）**", "", "| 分层 | 外部已确定 | 可比较 | 一致 |", "| --- | --- | --- | --- |"]
    for s in ("family", "exposure", "reliability", "sufficiency"):
        for val in sorted({x[s] for x in st.values()}):
            c = sd_counts([r for r in ev if r["dim"] == sd_dims(rd)[0] and not r["control"] and st.get(r["ph"], {}).get(s) == val])
            L.append(f"| {s} = {val} | {c['det']} | {c['comparable']} | {c['agree']} |")
    return "\n".join(L) + "\n"


# --- 协议 v7（EVAL-V）：解释的独立性、条件性与普遍性 ---

JOINT_PARTS = ["carrier", "object", "correspondence", "verdict"]
JOINT_OK = {"carrier": ("established",), "object": ("established", "encoded"),
            "correspondence": ("theorem", "encoding"), "verdict": ("established",)}
PART_NAMES = {"carrier": "载体", "object": "对象", "correspondence": "对应", "verdict": "判定"}


def indep_ctx(root, ob):
    """v7 轮次所依据的已冻结轮次：推导候选、定理审计、表示与 SD 判定。"""
    ld = lambda r, n: json.load(open(os.path.join(root, "evidence", "eval", r, n + ".json"), encoding="utf-8"))
    co = ld(ob["correspondence"]["round"], "correspondence")
    au = ld(ob["correspondence"]["round"], "audit")
    return {"cand": [x for x in co["rows"] if x["relation"] in ("strict", "conditional")],
            "audit": {t["name"]: t for t in au["theorems"]},
            "r3": {x["phenomenon"]: x for x in ld(ob["representation"]["round"], "ratings")["ratings"]},
            "sd": {x["phenomenon"]: x for x in ld(ob["sd"]["round"], "sd")["rows"]}}


def joint_result(x):
    """联合表示的结果与停下的部分（协议 v7 第 1 节）。"""
    stop = next((k for k in JOINT_PARTS if x[k]["status"] == "missing"), None)
    if x["object"]["status"] == "encoded":
        return "encoded", stop
    return ("joint" if stop is None else "partial"), stop


def basis_class(x, F, fam, exclude):
    """前提或组件设定的依据类（协议 v7 第 2.2 节）。exclude 为 None 时按组件设定的两家族规则。"""
    cov = [F[f["id"]] for f in x.get("facts", []) if f["fit"] == "covers" and f["id"] in F]
    if x.get("from_outcome") or any(f["role"] == "outcome" for f in cov):
        return "O"
    if x.get("standard") or x.get("model"):
        return "I"
    mech = {fam[f["source"]] for f in cov if f["role"] == "mechanism"}
    if mech and (len(mech) >= 2 if exclude is None else bool(mech - exclude)):
        return "I"
    return "S" if mech else "none"


def indep_eval(d, rd, rubric, ctx):
    """逐行推导的条件、独立性，逐现象的 L4、L5 两套统计；全部由数据推出。"""
    R = rubric["indep"]
    B = {x["id"]: x for x in rd["basis"]["rows"]}
    T = {x["name"]: x for x in rd["theorems"]["rows"]}
    gen = R["generality"]
    rows = []
    for x in rd["derivations"]["rows"]:
        t = T.get(x["theorem"], {})
        cls = [B[p]["basis"] for p in x["premises"] if p in B]
        sp = t.get("specialization", {})
        fails = []
        if x["criterion"]["value"] == "none":
            fails.append("V-NO-CRITERION")
        if x["quantifier"]["value"] != "ok":
            fails.append("V-QUANTIFIER")
        if t.get("satisfiable", {}).get("value") != "formally_satisfiable":
            fails.append("V-UNSAT")
        if t.get("leak", {}).get("value") == "leaked":
            fails.append("V-LEAK")
        if "O" in cls:
            fails.append("V-OUTCOME")
        if (sp.get("definition") == "introduced_for_source" or sp.get("instance") == "source_example") \
                and any(c != "I" for c in cls):
            fails.append("V-SPECIALIZED")
        if "S" in cls:
            fails.append("V-SAME-SOURCE")
        if "none" in cls:
            fails.append("V-NO-BASIS")
        g = gen.get(t.get("generality"), "none")
        l5 = []
        if g == "fixed_instance":
            l5.append("V5-FIXED")
        elif t.get("satisfiable", {}).get("value") != "formally_satisfiable":
            l5.append("V5-UNSAT")
        elif not x.get("instance"):
            l5.append("V5-NO-INSTANCE")
        rows.append({"row": x, "classes": cls, "fails": fails, "independent": not fails, "generality": g, "l5": l5})
    P = {p["id"]: p for p in d["benchmark"]["phenomena"] if p["scope"] == "in"}
    order = R["l4_reasons"]
    phen = {}
    for i, p in P.items():
        mine = [e for e in rows if e["row"]["phenomenon"] == i]
        r3 = ctx["r3"].get(i, {})
        l3 = next((l for l in r3.get("levels", []) if l["level"] == "L3"), {})
        if any(e["independent"] for e in mine):
            ind = None
        elif not mine:
            ind = "V-NO-DERIVATION"
        else:
            ind = max((e["fails"][0] for e in mine), key=order.index)
        cont = ("V-L3" if l3.get("verdict") != "MET" else ind)
        g = max([e["generality"] for e in mine] or ["none"], key=R["generality_order"].index)
        if any(not e["l5"] for e in mine):
            l5 = None
        elif not mine:
            l5 = "V5-NO-DERIVATION"
        else:
            l5 = min((e["l5"][0] for e in mine), key=R["l5_reasons"].index, default="V5-NO-DERIVATION")
        l5c = l5 if l5 else ("V5-L4" if cont else None)
        phen[i] = {"control": p["control"], "l4_ind": ind, "l4_cont": cont, "l3_reason": l3.get("reason"),
                   "l5_ind": l5, "l5_cont": l5c, "generality": g,
                   "conditional": bool(mine), "independent": any(e["independent"] for e in mine)}
    return rows, phen


def indep_numbers(d, rd, rubric, ctx):
    """报告正文可引用的数字（字符串，与 check_report_numbers 比较）。"""
    return {k: str(v) for k, v in indep_counts(d, rd, rubric, ctx).items()}


def indep_counts(d, rd, rubric, ctx):
    rows, phen = indep_eval(d, rd, rubric, ctx)
    R = rubric["indep"]
    n = {}
    jr = [joint_result(x) for x in rd["joint"]["rows"] if not phen.get(x["phenomenon"], {}).get("control")]
    for k in R["joint"]["results"]:
        n[f"joint.{k}"] = sum(a == k for a, _ in jr)
    for k in JOINT_PARTS:
        n[f"joint.stop.{k}"] = sum(a == "partial" and s == k for a, s in jr)
    for x in rd["joint"]["rows"]:
        if phen.get(x["phenomenon"], {}).get("control"):
            continue
        for k in JOINT_PARTS:
            if x[k]["status"] == "missing":
                n[f"joint.missing.{x[k]['kind']}"] = n.get(f"joint.missing.{x[k]['kind']}", 0) + 1
                break
    for kind in ("premise", "component"):
        xs = [x for x in rd["basis"]["rows"] if ("theorem" in x["subject"]) == (kind == "premise")]
        n[f"basis.{kind}"] = len(xs)
        for c in R["basis"]["classes"]:
            n[f"basis.{kind}.{c}"] = sum(x["basis"] == c for x in xs)
    for side, ctl in (("main", False), ("control", True)):
        rs = [e for e in rows if phen.get(e["row"]["phenomenon"], {}).get("control") == ctl]
        n[f"{side}.conditional"] = len(rs)
        n[f"{side}.conditional_phen"] = len({e["row"]["phenomenon"] for e in rs})
        n[f"{side}.independent"] = sum(e["independent"] for e in rs)
        n[f"{side}.independent_phen"] = len({e["row"]["phenomenon"] for e in rs if e["independent"]})
        for c in R["l4_reasons"][1:]:
            n[f"{side}.fail.{c}"] = sum(c in e["fails"] for e in rs)
            n[f"{side}.first.{c}"] = sum(e["fails"][:1] == [c] for e in rs)
        ps = [v for v in phen.values() if v["control"] == ctl]
        n[f"{side}.D"] = len(ps)
        for k in ("l4_ind", "l4_cont", "l5_ind", "l5_cont"):
            n[f"{side}.{k}.MET"] = sum(v[k] is None for v in ps)
            for c, m in Counter(v[k] for v in ps if v[k]).items():
                n[f"{side}.{k}.{c}"] = m
        for g in R["generality_order"]:
            n[f"{side}.generality.{g}"] = sum(v["generality"] == g for v in ps)
    T = rd["theorems"]["rows"]
    n["theorems"] = len(T)
    n["leak.leaked"] = sum(t["leak"]["value"] == "leaked" for t in T)
    B = {x["id"]: x for x in rd["basis"]["rows"]}
    pi = {}
    for e in rows:
        pi.setdefault(e["row"]["theorem"], set()).update(e["classes"])
    n["premise_independence.fail"] = sum("O" in v for v in pi.values())
    n["specialization.definition"] = sum(t["specialization"]["definition"] == "introduced_for_source" for t in T)
    n["specialization.instance"] = sum(t["specialization"]["instance"] == "source_example" for t in T)
    for v in R["satisfiable"]:
        n[f"satisfiable.{v}"] = sum(t["satisfiable"]["value"] == v for t in T)
    G = rd["general"]["rows"]
    n["general"] = len(G)
    for s in R["general"]["status"]:
        n[f"general.{s}"] = sum(x["status"] == s for x in G)
    n["general.formalized.specialized"] = sum(x["status"] == "formalized" and x.get("source_specialized") for x in G)
    for dr in R["general"]["readings"]:
        n[f"general.reading.{dr}"] = sum(x["reading"]["direction"] == dr for x in G)
    return n


def indep_summary(d, rd, rubric, ctx):
    rows, phen = indep_eval(d, rd, rubric, ctx)
    n = indep_counts(d, rd, rubric, ctx)
    R = rubric["indep"]
    ob = rd["object"]
    pct = lambda a, b: f"{a}/{b}（{100 * a / b:.1f}%）" if b else f"{a}/{b}（无定义）"
    dist = lambda pre, keys: "、".join(f"{k} {n[pre + k]}" for k in keys if n.get(pre + k)) or "—"
    D = n["main.D"]
    out = [f"\n\n评价轮次 `{ob['round']}`（协议 v{ob['protocol']}），基准 `{ob['benchmark']['version']}`（`{ob['benchmark']['commit'][:7]}`），"
           f"被评价对象 `{ob['baseline']['commit'][:7]}`；表示 `{ob['representation']['round']}`、SD `{ob['sd']['round']}`、"
           f"推导候选与定理审计 `{ob['correspondence']['round']}`（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。\n",
           "**三种证据等级（主分母 D = %d）**\n" % D,
           "| 等级 | 现象数 | 比例 | 说明 |", "| --- | --- | --- | --- |",
           f"| 联合表示（四部分都成立） | {n['joint.joint']} | {pct(n['joint.joint'], D)} | 编码表示 {n['joint.encoded']} 个另列，不计入 |",
           f"| 条件推导 | {n['main.conditional_phen']} | {pct(n['main.conditional_phen'], D)} | {n['main.conditional']} 行推导候选 |",
           f"| 独立解释 | {n['main.independent_phen']} | {pct(n['main.independent_phen'], D)} | {n['main.independent']} 行 |",
           "", "**联合表示（第 1 节，主分母）**\n",
           "| 结果 | 个数 |", "| --- | --- |"]
    out += [f"| joint | {n['joint.joint']} |", f"| encoded | {n['joint.encoded']} |"]
    out += [f"| partial：停在{PART_NAMES[k]} | {n['joint.stop.' + k]} |" for k in JOINT_PARTS]
    out += ["", f"第一个缺失部分的类别：{dist('joint.missing.', R['joint']['missing_kinds'])}。\n",
            "**前提与组件设定的依据（第 2 节）**\n",
            "| 对象 | 条数 | I | S | O | none |", "| --- | --- | --- | --- | --- | --- |"]
    for k, nm in (("premise", "推导定理的前提"), ("component", "round-3 组件设定")):
        out.append(f"| {nm} | {n['basis.' + k]} | " + " | ".join(str(n[f'basis.{k}.{c}']) for c in R["basis"]["classes"]) + " |")
    out += ["", "**条件推导（第 3 节，逐行；不是独立解释）**\n",
            "| 现象 | 主张 | 蕴含式 | 一般性 | 不满足的条件 |", "| --- | --- | --- | --- | --- |"]
    B = {x["id"]: x for x in rd["basis"]["rows"]}
    for e in sorted(rows, key=lambda e: (e["row"]["phenomenon"], e["row"]["claim"], e["row"]["theorem"])):
        x = e["row"]
        prem = " ∧ ".join(f"{p}[{B[p]['basis']}]" for p in x["premises"] if p in B) or "（无前提）"
        tag = "对照 " if phen.get(x["phenomenon"], {}).get("control") else ""
        out.append(f"| {tag}{x['phenomenon']} | {x['claim']} | {prem} ⇒ `{x['checked']}` | {e['generality']} | "
                   f"{'、'.join(e['fails']) or '无（独立解释成立）'} |")
    out += ["", "**独立解释不满足的条件（主分母的推导行；一行可有多项）**\n",
            "| 条件 | 不满足的行 | 作为主要原因 |", "| --- | --- | --- |"]
    out += [f"| {c} | {n['main.fail.' + c]} | {n['main.first.' + c]} |" for c in R["l4_reasons"][1:]]
    out += ["", "**循环与可满足性（第 4、5 节，每条推导定理一行）**\n",
            "| 项 | 个数 |", "| --- | --- |",
            f"| 推导定理 | {n['theorems']} |", f"| 结果泄漏 | {n['leak.leaked']} |",
            f"| 前提独立不通过（有 O 类前提） | {n['premise_independence.fail']} |",
            f"| 来源特化：为来源引入的定义 | {n['specialization.definition']} |",
            f"| 来源特化：取自来源例子的固定字节 | {n['specialization.instance']} |"]
    out += [f"| 可满足性 {v} | {n['satisfiable.' + v]} |" for v in R["satisfiable"]]
    out += ["", "**L4 与 L5 的两套统计（第 6、7 节）**\n",
            "| 统计 | 主分母 MET | 主分母原因 | 对照 MET | 对照原因 |", "| --- | --- | --- | --- | --- |"]
    keys = {"l4_ind": R["l4_reasons"], "l4_cont": ["V-L3"] + R["l4_reasons"],
            "l5_ind": R["l5_reasons"], "l5_cont": R["l5_reasons"] + ["V5-L4"]}
    names = {"l4_ind": "L4-ind", "l4_cont": "L4-cont", "l5_ind": "L5-ind", "l5_cont": "L5-cont"}
    for k in keys:
        out.append(f"| {names[k]} | {pct(n[f'main.{k}.MET'], n['main.D'])} | {dist(f'main.{k}.', keys[k])} | "
                   f"{n[f'control.{k}.MET']}/{n['control.D']} | {dist(f'control.{k}.', keys[k])} |")
    out += ["", "**每个现象的推导候选中最强的一般性**\n",
            "| 一般性 | 主分母 | 对照 |", "| --- | --- | --- |"]
    out += [f"| {g} | {n['main.generality.' + g]} | {n['control.generality.' + g]} |" for g in R["generality_order"]]
    out += ["", "**一般主张（第 8 节，%d 条）**\n" % n["general"],
            "| 状态 | 条数 |", "| --- | --- |"]
    out += [f"| {s} | {n['general.' + s]} |" for s in R["general"]["status"]]
    out += ["", f"读法：{dist('general.reading.', R['general']['readings'])}。"
            f"`formalized` 中所引项为表达该来源而加入的：{n['general.formalized.specialized']} 条。\n\n"]
    return "\n".join(out)


# --- 协议 v8（EVAL-VI）：综合评价 ---

def final_ctx(root, ob):
    """v8 轮次依据的已冻结轮次与各自的评分规则。"""
    base = os.path.join(root, "evidence", "eval")
    ld = lambda *p: json.load(open(os.path.join(base, *p), encoding="utf-8"))
    rb = lambda v: ld(os.path.basename(PROTOCOLS[v][1]))
    r5 = {n: ld(ob["indep"]["round"], n + ".json") for n in ROUND_DATA_INDEP}
    r4 = {n: ld(ob["sd"]["round"], n + ".json") for n in ROUND_DATA_SD}
    return {"r5": r5, "r4": r4, "ictx": indep_ctx(root, r5["object"]), "rub5": rb(7), "rub4": rb(6),
            "r3": ld(ob["representation"]["round"], "ratings.json"),
            "objects": {r: ld(r, "object.json") for r in (ob["correspondence"]["round"], ob["representation"]["round"],
                                                          ob["sd"]["round"], ob["indep"]["round"])}}


def joint_flags(x):
    c = x["carrier"]["status"] == "established"
    o = x["object"]["status"] == "established"
    m = x["correspondence"]["status"] == "theorem"
    v = x["verdict"]["status"] == "established"
    oe = x["object"]["status"] in ("established", "encoded")
    me = x["correspondence"]["status"] in ("theorem", "encoding")
    return {"joint": c and o and m, "judged": c and o and m and v, "joint_enc": c and oe and me}


def final_rows(d, rd, rubric, ctx):
    """逐现象的最终矩阵与各阶段第一个未达到的原因（协议 v8 第 7、8 节）。"""
    F = rubric["final"]
    rows5, phen5 = indep_eval(d, ctx["r5"], ctx["rub5"], ctx["ictx"])
    sdr = {}
    for e in sd_eval2(d, ctx["r4"], ctx["rub4"]):
        sdr[(e["ph"], e["dim"])] = e
    J = {x["phenomenon"]: x for x in ctx["r5"]["joint"]["rows"]}
    R3 = {x["phenomenon"]: x for x in ctx["r3"]["ratings"]}
    out = []
    for p in d["benchmark"]["phenomena"]:
        if p["scope"] != "in":
            continue
        i = p["id"]
        r3 = R3.get(i, {})
        lv = {l["level"]: l for l in r3.get("levels", [])}
        ind = r3.get("independent", {})
        j = J[i]
        jf = joint_flags(j)
        stop = next((k for k in JOINT_PARTS if j[k]["status"] == "missing"), None)
        ph5 = phen5[i]
        first3 = next((lv[l] for l in ("L1", "L2", "L3") if l in lv and lv[l]["verdict"] != "MET"), None)
        sdb, sdc = sdr[(i, "boundary_property")], sdr[(i, "cardinality")]
        reasons = {
            "L1-L3": None if not r3 else (first3.get("reason") if first3 else None),
            "sd_boundary": sdb["reason"] if sdb["agree"] is None else None,
            "sd_cardinality": sdc["reason"] if sdc["agree"] is None else None,
            "joint": (j[stop]["kind"] if stop else ("X-ENCODED" if j["object"]["status"] == "encoded" else None)),
            "l4_ind": ph5["l4_ind"]}
        if r3 and first3 and not first3.get("reason"):
            reasons["L1-L3"] = "NOT_REACHED"
        out.append({"ph": i, "control": p["control"],
                    "L1": lv.get("L1", {}).get("verdict", "—"), "L2": lv.get("L2", {}).get("verdict", "—"),
                    "L3": lv.get("L3", {}).get("verdict", "—"),
                    "component": ind.get("component", {}).get("verdict", "—"),
                    "composition": ind.get("composition", {}).get("verdict", "—"),
                    "observation": ind.get("observation", {}).get("verdict", "—"),
                    "sd_boundary": sdb["reason"] or ("agree" if sdb["agree"] else "disagree"),
                    "sd_cardinality": sdc["reason"] or ("agree" if sdc["agree"] else "disagree"),
                    "parts": [j[k]["status"] for k in JOINT_PARTS], **jf,
                    "conditional": ph5["conditional"], "independent": ph5["independent"],
                    "l4_ind": ph5["l4_ind"], "l4_cont": ph5["l4_cont"], "l5_ind": ph5["l5_ind"],
                    "generality": ph5["generality"], "reasons": reasons})
    return out, rows5


def final_consistency(d, rd, ctx, root):
    """跨轮次一致性审计（协议 v8 第 6 节）：每项 (名称, 是否一致, 说明)。"""
    obs = ctx["objects"]
    keys = ("commit", "sd_fingerprint", "p3_core_sha256", "p3_statement_sha256")
    out = []
    out.append(("基准版本与合并提交相同", len({(o["benchmark"]["version"], o["benchmark"]["commit"]) for o in obs.values()} |
                                    {(rd["object"]["benchmark"]["version"], rd["object"]["benchmark"]["commit"])}) == 1, f"{len(obs) + 1} 个轮次"))
    out.append(("基线提交、SD 指纹、P3 散列相同", len({tuple(o["baseline"][k] for k in keys) for o in obs.values()} |
                                          {tuple(rd["object"]["baseline"][k] for k in keys)}) == 1, "基线四项"))
    p3 = {o.get("p3_frozen_sha256") for o in obs.values() if "p3_frozen_sha256" in o} | {rd["object"]["p3_frozen_sha256"]}
    out.append(("P3 冻结清单散列相同", len(p3) == 1, f"{len(p3)} 个取值"))
    main = {p["id"] for p in d["benchmark"]["phenomena"] if p["scope"] == "in" and not p["control"]}
    allin = {p["id"] for p in d["benchmark"]["phenomena"] if p["scope"] == "in"}
    r3 = {x["phenomenon"] for x in ctx["r3"]["ratings"]}
    r4 = {x["phenomenon"] for x in ctx["r4"]["sd"]["rows"]}
    r5 = {x["phenomenon"] for x in ctx["r5"]["joint"]["rows"]}
    out.append(("主分母与对照的现象集合一致", r3 == main and r4 == allin and r5 == allin,
                f"round-3 {len(r3)}、round-4b {len(r4)}、round-5 {len(r5)}；主分母 {len(main)}，含对照 {len(allin)}"))
    th = obs[rd["object"]["correspondence"]["round"]].get("theorems", [])
    bad = [t["name"] for t in th if not statement(root, t["name"]) or sha(statement(root, t["name"])[1]) != t["sha256"]]
    out.append(("定理陈述散列与当前源码相同", not bad, f"{len(th)} 条" + (f"，不同：{'、'.join(bad)}" if bad else "")))
    au = ctx["ictx"]["audit"]
    bt = [x for x in ctx["r5"]["basis"]["rows"] if "theorem" in x["subject"]]
    okp = all(x["text"] == au[x["subject"]["theorem"]]["premises"][int(x["subject"]["premise"]) - 1]["text"] for x in bt)
    cand = {(x["phenomenon"], x["claim"], x["theorem"]) for x in ctx["ictx"]["cand"]}
    der = {(x["phenomenon"], x["claim"], x["theorem"]) for x in ctx["r5"]["derivations"]["rows"]}
    out.append(("前提文字与推导候选同 round-2b 一致", okp and cand == der, f"前提 {len(bt)} 条，推导 {len(der)} 行"))
    I = {x["id"] for x in ctx["r5"]["basis"]["rows"] if x["basis"] == "I"}
    T = {x["theorem"] for x in ctx["r5"]["derivations"]["rows"]}
    ok6 = ({x["id"] for x in rd["ibasis"]["rows"]} == I and der == {(x["phenomenon"], x["claim"], x["theorem"]) for x in rd["splits"]["rows"]}
           and T == {x["theorem"] for x in rd["checks"]["rows"]})
    out.append(("round-6 的更正行与 round-5 一一对应", ok6, f"I 类 {len(I)}、推导 {len(der)}、定理 {len(T)}"))
    return out


def final_dependence(d, rd, ctx):
    """依赖的三种状态（协议 v8 第 9 节）：(对象, 项, 状态)。"""
    out = []
    sc = {x["id"]: x for x in rd["ibasis"]["rows"]}
    strong = ("I-INSTANCE", "I-FORMAL")
    for x in ctx["r5"]["basis"]["rows"]:
        kind = "premise" if "theorem" in x["subject"] else "component"
        b = x["basis"]
        if b in ("S", "O"):
            st = "confirmed_dependent"
        elif b == "I" and sc.get(x["id"], {}).get("scope") in strong and sc[x["id"]]["quantifier"] == "match":
            st = "confirmed_independent"
        else:
            st = "unchecked"
        out.append((kind, x["id"], st))
    for x in ctx["r5"]["theorems"]["rows"]:
        out.append(("definition", x["name"], "confirmed_dependent" if x["specialization"]["definition"] == "introduced_for_source"
                    else "unchecked"))
    for x in rd["checks"]["rows"]:
        out.append(("bytes", x["theorem"], {"confirmed_source_example": "confirmed_dependent",
                                            "confirmed_independent": "confirmed_independent"}.get(x["status"], "unchecked")))
    for x in ctx["r3"]["ratings"]:
        for c in x.get("independent", {}).get("component", {}).get("components", []):
            if c.get("introduced_for_source"):
                out.append(("r3_component", f"{x['phenomenon']} {c['role']}", "confirmed_dependent"))
    return out


def final_sensitivity(d, rd, rubric, ctx, mat):
    """敏感性分析（协议 v8 第 10 节）：每个口径下的 L4-ind 现象数与核心结论。"""
    F = rubric["final"]
    rows5, phen5 = indep_eval(d, ctx["r5"], ctx["rub5"], ctx["ictx"])
    sc = {x["id"]: x for x in rd["ibasis"]["rows"]}
    B = {x["id"]: x for x in ctx["r5"]["basis"]["rows"]}
    main = [m for m in mat if not m["control"]]
    cond = len({e["row"]["phenomenon"] for e in rows5 if not phen5[e["row"]["phenomenon"]]["control"]})
    sdcmp = sum(1 for m in mat if m["sd_boundary"] in ("agree", "disagree") or m["sd_cardinality"] in ("agree", "disagree"))
    proved = sum(1 for m in mat for r in m["reasons"].values() if r and F["reason_map"].get(r) == "proved")
    out = {}
    for k, s in F["scenarios"].items():
        drop = set(s["drop"])
        hit = set()
        for e in rows5:
            fails = [f for f in e["fails"] if f not in drop]
            if s.get("strict_i"):
                if any(B[p]["basis"] == "I" and not (sc.get(p, {}).get("scope") in F["i_strong"] and sc[p]["quantifier"] == "match")
                       for p in e["row"]["premises"]):
                    fails.append("V-SAME-SOURCE")
            if not fails and not phen5[e["row"]["phenomenon"]]["control"]:
                hit.add(e["row"]["phenomenon"])
        out[k] = {"l4": len(hit), "phen": sorted(hit), "C1": not hit, "C2": len(hit) < cond}
    js = {"J0": sum(m["judged"] for m in main), "J1": sum(m["joint"] for m in main), "J2": sum(m["joint_enc"] for m in main)}
    return out, js, {"cond": cond, "C3": proved == 0, "C4": sdcmp == 0, "proved": proved}


def final_counts(d, rd, rubric, ctx, root):
    F = rubric["final"]
    mat, rows5 = final_rows(d, rd, rubric, ctx)
    main = [m for m in mat if not m["control"]]
    n = {"D": len(main), "controls": len(mat) - len(main)}
    for k in ("joint", "judged", "joint_enc", "conditional", "independent"):
        n[f"main.{k}"] = sum(bool(m[k]) for m in main)
    n["main.joint_not_judged"] = n["main.joint"] - n["main.judged"]
    for lv in ("L1", "L2", "L3", "component", "composition", "observation"):
        n[f"main.{lv}.MET"] = sum(m[lv] == "MET" for m in main)
    n["main.three"] = sum(all(m[k] == "MET" for k in ("component", "composition", "observation")) for m in main)
    for st in F["stages"]:
        for c in F["reason_classes"] + ["met", "other"]:
            n[f"reason.{st}.{c}"] = 0
        for m in main:
            r = m["reasons"][st]
            c = "met" if r is None else F["reason_map"].get(r, "other")
            n[f"reason.{st}.{c}"] += 1
    sc = rd["ibasis"]["rows"]
    for s in F["i_scopes"]:
        n[f"ibasis.{s}"] = sum(x["scope"] == s for x in sc)
    n["ibasis.strong"] = sum(x["scope"] in F["i_strong"] and x["quantifier"] == "match" for x in sc)
    n["ibasis"] = len(sc)
    sp = rd["splits"]["rows"]
    n["splits"] = len(sp)
    n["splits.premise_only"] = sum(x["direction"] == "premise_only" for x in sp)
    n["splits.uncovered"] = sum(bool(x["uncovered"]) for x in sp)
    for s in F["check_status"]:
        n[f"checks.{s}"] = sum(x["status"] == s for x in rd["checks"]["rows"])
    dep = final_dependence(d, rd, ctx)
    for k in sorted({k for k, _, _ in dep}):
        for s in F["dependence"]:
            n[f"dep.{k}.{s}"] = sum(1 for kk, _, ss in dep if kk == k and ss == s)
    for s in F["dependence"]:
        n[f"dep.{s}"] = sum(1 for _, _, ss in dep if ss == s)
    cons = final_consistency(d, rd, ctx, root)
    n["consistency"] = len(cons)
    n["consistency.ok"] = sum(ok for _, ok, _ in cons)
    sens, js, glob = final_sensitivity(d, rd, rubric, ctx, mat)
    for k, v in sens.items():
        n[f"sens.{k}.l4"] = v["l4"]
    for k, v in js.items():
        n[f"sens.{k}"] = v
    n["sens.cond"] = glob["cond"]
    n["proved"] = glob["proved"]
    return n


def final_numbers(d, rd, rubric, ctx, root):
    return {k: str(v) for k, v in final_counts(d, rd, rubric, ctx, root).items()}


def final_summary(d, rd, rubric, ctx, root):
    F = rubric["final"]
    n = final_counts(d, rd, rubric, ctx, root)
    mat, _ = final_rows(d, rd, rubric, ctx)
    ob = rd["object"]
    pct = lambda a, b: f"{a}/{b}（{100 * a / b:.1f}%）" if b else f"{a}/{b}（无定义）"
    yn = lambda b: "成立" if b else "不成立"
    D = n["D"]
    out = [f"\n\n综合评价轮次 `{ob['round']}`（协议 v{ob['protocol']}），候选 {F['candidate']}，基准 `{ob['benchmark']['version']}`"
           f"（`{ob['benchmark']['commit'][:7]}`），被评价对象 `{ob['baseline']['commit'][:7]}`；"
           f"引用 `{ob['correspondence']['round']}`、`{ob['representation']['round']}`、`{ob['sd']['round']}`、`{ob['indep']['round']}`"
           f"（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。\n",
           "**跨轮次一致性（第 6 节）**\n", "| 检查 | 结果 | 说明 |", "| --- | --- | --- |"]
    out += [f"| {a} | {'一致' if ok else '不一致'} | {c} |" for a, ok, c in final_consistency(d, rd, ctx, root)]
    out += ["", f"**能力概览（主分母 D = {D}）**\n", "| 项 | 达到 | 比例 |", "| --- | --- | --- |"]
    for k, nm in (("L1.MET", "L1 分类"), ("L2.MET", "L2 形式描述"), ("three", "组件、组合、观察三维同时成立"), ("L3.MET", "连续等级 L3"),
                  ("joint", "JointRepresentation（C ∧ O ∧ M）"), ("judged", "JudgedRepresentation（C ∧ O ∧ M ∧ V）"),
                  ("conditional", "条件推导"), ("independent", "独立解释（L4-ind）")):
        out.append(f"| {nm} | {n['main.' + k]} | {pct(n['main.' + k], D)} |")
    out += ["", "**未达到原因的归类（第 8 节，主分母，每阶段取第一个原因）**\n",
            "| 阶段 | 达到 | evidence | retrieval | scope | proved | encoded | 其他 |", "| --- | --- | --- | --- | --- | --- | --- | --- |"]
    names = {"L1-L3": "L1–L3", "sd_boundary": "SD 边界（性质）", "sd_cardinality": "SD 数目", "joint": "联合表示", "l4_ind": "L4-ind"}
    for st in F["stages"]:
        out.append(f"| {names[st]} | " + " | ".join(str(n[f'reason.{st}.{c}']) for c in ["met"] + F["reason_classes"] + ["other"]) + " |")
    out += ["", "**I 类依据的范围（第 3 节）**\n", "| 范围 | 条数 |", "| --- | --- |"]
    out += [f"| {s} | {n['ibasis.' + s]} |" for s in F["i_scopes"]]
    out += [f"| 其中 I-INSTANCE 或 I-FORMAL 且量词相称 | {n['ibasis.strong']} |", "",
            "**推导拆分与字节检查（第 4、5 节）**\n", "| 项 | 个数 |", "| --- | --- |",
            f"| 推导行 | {n['splits']} |", f"| 主张事实只满足前提、定理没有推出（premise_only） | {n['splits.premise_only']} |",
            f"| 有未覆盖的主张部分 | {n['splits.uncovered']} |"]
    out += [f"| 字节检查 {s} | {n['checks.' + s]} |" for s in F["check_status"]]
    out += ["", "**依赖的综合（第 9 节）**\n", "| 对象 | confirmed_dependent | confirmed_independent | unchecked |", "| --- | --- | --- | --- |"]
    kn = {"premise": "推导前提", "component": "round-5 组件设定", "definition": "推导定理的定义", "bytes": "推导定理的固定字节",
          "r3_component": "round-3 组件（为来源加入）"}
    for k in kn:
        if f"dep.{k}.unchecked" in n:
            out.append(f"| {kn[k]} | " + " | ".join(str(n[f'dep.{k}.{s}']) for s in F["dependence"]) + " |")
    out.append("| 合计 | " + " | ".join(str(n[f'dep.{s}']) for s in F["dependence"]) + " |")
    sens, js, glob = final_sensitivity(d, rd, rubric, ctx, mat)
    out += ["", "**敏感性分析（第 10 节，主分母）**\n", "| 口径 | 说明 | L4-ind | 现象 | C1 | C2 |", "| --- | --- | --- | --- | --- | --- |"]
    for k, v in sens.items():
        out.append(f"| {k} | {F['scenarios'][k]['note']} | {v['l4']} | {'、'.join(v['phen']) or '—'} | {yn(v['C1'])} | {yn(v['C2'])} |")
    out += ["", "| 口径 | 说明 | 现象数 | C5 |", "| --- | --- | --- | --- |"]
    out += [f"| {k} | {F['joint_scenarios'][k]} | {v} | {yn(v == 0) if k == 'J0' else '—'} |" for k, v in js.items()]
    out += ["", f"C3（没有一个缺口是已证明的限制）：{yn(glob['C3'])}；C4（SD 两维可比较数为 0）：{yn(glob['C4'])}。"
            f"两者不随上述口径改变。条件推导的现象数为 {glob['cond']}。\n",
            "**最终能力矩阵（第 7 节）**\n",
            "| 现象 | L1 | L2 | L3 | 组件 | 组合 | 观察 | SD 边界 | SD 数目 | 载体·对象·对应·判定 | Joint | Judged | 条件 | 独立 | L4-ind | L4-cont | L5-ind | 一般性 |",
            "| " + " | ".join(["---"] * 18) + " |"]
    ab = {"established": "✓", "encoded": "E", "encoding": "E", "theorem": "✓", "missing": "·"}
    for m in mat:
        out.append(f"| {'对照 ' if m['control'] else ''}{m['ph']} | {m['L1']} | {m['L2']} | {m['L3']} | {m['component']} | {m['composition']} | "
                   f"{m['observation']} | {m['sd_boundary']} | {m['sd_cardinality']} | {''.join(ab[s] for s in m['parts'])} | "
                   f"{'✓' if m['joint'] else '·'} | {'✓' if m['judged'] else '·'} | {'✓' if m['conditional'] else '·'} | "
                   f"{'✓' if m['independent'] else '·'} | {m['l4_ind'] or 'MET'} | {m['l4_cont'] or 'MET'} | {m['l5_ind'] or 'MET'} | {m['generality']} |")
    out += ["", "**评价要求的两层（第 12 节）**\n", "| 指标 | 层 | 对应的 JD-I 要求 |", "| --- | --- | --- |"]
    out += [f"| {x['item']} | {'候选无关' if x['layer'] == 'independent' else '候选适配'} | {'、'.join(x['jd']) or '—'} |" for x in F["layers"]]
    out += ["", "| 性质 | 对应的 JD-I 层次与要求 |", "| --- | --- |"]
    out += [f"| {x['name']} | {'、'.join(x['jd'])} |" for x in F["properties"]]
    out.append("\n\n")
    return "\n".join(out)


def p3_names(root):
    """P3 冻结清单中的全部名字（协议 v4 第 5.1 节）。"""
    root = evaluated(root)
    p = os.path.join(root, P3_FROZEN)
    if not os.path.isfile(p):
        return set()
    return {m.group(1) for m in re.finditer(r"^## (\S+)  \[", open(p, encoding="utf-8").read(), re.M)}


ORDER = ["strict", "conditional", "partial", "related"]


def pair_relations(co):
    """现象—定理对的关系。v3 直接登记；v4 由主张行推出（协议 v4 第 1.3 节）。"""
    if co["schema"] == "eval-correspondence/1":
        return {(x["phenomenon"], x["theorem"]): x["relation"] for x in co["rows"]}
    got = {}
    for x in co["rows"]:
        got.setdefault((x["phenomenon"], x["theorem"]), []).append(x["relation"])
    out = {}
    for k, rs in got.items():
        if all(v == "strict" for v in rs):
            out[k] = "strict"
        elif all(v in ("strict", "conditional") for v in rs):
            out[k] = "conditional"
        elif any(v != "related" for v in rs):
            out[k] = "partial"
        else:
            out[k] = "related"
    return out


def independent_verdict(x, dim):
    """独立维度的判定；representable 由三个表示维度推出（协议 v4 第 3 节）。"""
    ind = x["independent"]
    if dim != "representable":
        return ind[dim]
    vs = [ind[k] for k in REPR]
    if all(v["verdict"] == "MET" for v in vs):
        return {"verdict": "MET"}
    if any(v["verdict"] == "NOT_ASSESSED" for v in vs):
        return {"verdict": "NOT_ASSESSED"}
    bad = [v for v in vs if v["verdict"] != "MET"]
    if any(v["verdict"] == "NOT_MET" for v in bad):
        v = next(v for v in bad if v["verdict"] == "NOT_MET")
    else:
        v = bad[0]
    ev = all(b.get("strength") == "evidence" for b in bad)
    return {"verdict": v["verdict"], "strength": "evidence" if ev else v.get("strength"), "reason": v.get("reason")}


def round_summary(d, rd, rubric):
    ob, au, co, ra = (rd[n] for n in ROUND_DATA)
    v4 = co["schema"] != "eval-correspondence/1"
    group = {k: v["group"] for k, v in rubric["reasons"].items()}
    names = {m["id"]: m["name"] for m in rubric["metrics"]}
    met = round_metrics(d, ra, rubric)
    isc = ra.get("independent_scope", [])
    pct = lambda a, b: f"{a}/{b}（{100 * a / b:.1f}%）" if b else "0/0"
    L = ["", f"评价轮次 `{ra['round']}`，基准 `{ob['benchmark']['version']}`（`{ob['benchmark']['commit'][:7]}`），"
         f"被评价对象 `{ob['baseline']['commit'][:7]}`，定理清单 {len(ob['theorems'])} 条，评分范围 {'、'.join(ra['scope'])}"
         + (f"，独立维度 {'、'.join(isc)}" if v4 else "") +
         (f"，继承 `{ob['inherits']}` 的 L1、L2" if ob.get("inherits") else "") +
         "（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。", "",
         "**定理审计**", "", "| 项 | 分布 |", "| --- | --- |"]
    cnt = lambda it: "、".join(f"{k} {v}" for k, v in sorted(Counter(it).items())) or "—"
    L.append(f"| 普遍性 | {cnt(t['generality'] for t in au['theorems'])} |")
    L.append(f"| 前提种类 | {cnt(p['kind'] for t in au['theorems'] for p in t['premises'])} |")
    L.append(f"| 前提状态 | {cnt(p['status'] for t in au['theorems'] for p in t['premises'])} |")
    if v4:
        L.append(f"| 外部依据类 | {cnt(p['basis'] for t in au['theorems'] for p in t['premises'] if 'basis' in p)} |")
    L.append(f"| 可满足性 | {cnt(t['satisfiable']['status'] for t in au['theorems'])} |")
    L.append(f"| 结论泄漏（定理侧） | {cnt(t['leak']['status'] for t in au['theorems'])} |")
    L.append(f"| 陈述复核有更正 | {sum(t['corrections'] != 'none' for t in au['theorems'])} / {len(au['theorems'])} |")
    pairs = pair_relations(co)
    st = strata(d)
    if not v4:
        L += ["", "**现象—定理对应**", "", "| 项 | 分布 |", "| --- | --- |",
              f"| 对应关系（{len(co['rows'])} 对） | {cnt(x['relation'] for x in co['rows'])} |",
              f"| IC1 删除测试 | {cnt(x['ic1'] for x in co['rows'])} |",
              f"| IC2 局部性测试 | {cnt(x['ic2'] for x in co['rows'])} |"]
    else:
        L += ["", "**现象—主张—定理对应**（对的关系由主张行推出，协议 v4 第 1.3 节）", "", "| 项 | 分布 |", "| --- | --- |",
              f"| 主张级关系（{len(co['rows'])} 行） | {cnt(x['relation'] for x in co['rows'])} |",
              f"| 对的关系（{len(pairs)} 对，推出） | {cnt(pairs.values())} |",
              f"| IC1 删除测试 | {cnt(x['ic1'] for x in co['rows'])} |",
              f"| IC2 局部性测试 | {cnt(x['ic2'] for x in co['rows'])} |"]
        ss = sorted({(x["phenomenon"], x["claim"], x["theorem"]) for x in co["rows"] if x["relation"] == "strict"})
        L.append(f"| 主张级严格蕴含 | {'；'.join(f'{p} {c}（`{t}`）' for p, c, t in ss) or '—'} |")
        cb = {}
        for x in co["rows"]:
            b = cb.get(x["phenomenon"])
            cb[x["phenomenon"]] = x["relation"] if b is None or ORDER.index(x["relation"]) < ORDER.index(b) else b
        L.append(f"| 主分母现象的最强主张级对应 | {cnt(cb.get(i, 'no_theorem') for i in strata(d))} |")
    best = {}
    for (p, t), v in pairs.items():
        b = best.get(p)
        best[p] = v if b is None or ORDER.index(v) < ORDER.index(b) else b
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
    if not v4:
        L += ["", "**未达到的原因**（主分母，按首个未达到的等级）", "", "| 等级 | 证据 | 模型范围 | 理论 |", "| --- | --- | --- | --- |"]
        for lvl in ra["scope"]:
            g = Counter(group[l["reason"]] for i in st for l in rows[i]["levels"]
                        if l["level"] == lvl and l["verdict"] in ("NOT_MET", "UNKNOWN"))
            L.append(f"| {lvl} | {g['evidence']} | {g['model_scope']} | {g['theory']} |")
    else:
        L += ["", "**未达到的证据强度**（主分母；连续等级按首个未达到的等级，独立维度逐维）", "",
              "| 项 | 分布 |", "| --- | --- |"]
        for lvl in ra["scope"]:
            L.append(f"| 连续 {lvl} | {cnt(l['strength'] for i in st for l in rows[i]['levels'] if l['level'] == lvl and l['verdict'] in ('NOT_MET', 'UNKNOWN'))} |")
        for k in INDEP + ["representable"]:
            if k in isc or (k == "representable" and all(x in isc for x in REPR)):
                vs = [independent_verdict(rows[i], k) for i in st]
                L.append(f"| 独立 {k} | {cnt(v.get('strength') or '—' for v in vs if v['verdict'] in ('NOT_MET', 'UNKNOWN'))} |")
        if any(k in isc for k in REPR):
            L += ["", "**表示的强度**（主分母中达到的现象）", "", "| 维度 | 分布 | 用到为来源加入的定义 |", "| --- | --- | --- |"]
            for k in REPR:
                es = [rows[i]["independent"][k] for i in st if rows[i]["independent"][k]["verdict"] == "MET"]
                ifs = sum(1 for e in es if uses_ifs(e))
                L.append(f"| {k} | {cnt(e['strength'] for e in es)} | {ifs} |")
            P_ = {p["id"]: p for p in d["benchmark"]["phenomena"]}
            if all(x in isc for x in REPR):
                both = [i for i in sorted(st) if independent_verdict(rows[i], "representable")["verdict"] == "MET"]
                L += ["", "**三项都达到的现象**（来源特化与观察依据单列）", "",
                      "| 现象 | 组件项 | 用到为来源加入的定义 | 观察覆盖的已确定维 |", "| --- | --- | --- | --- |"]
                for i in both:
                    e = rows[i]["independent"]
                    terms = "、".join(f"`{c['term']}`" for c in e["component"].get("components", []))
                    dims = "、".join(e["observation"].get("dimensions", [])) or "四维都未确定"
                    L.append(f"| {i} | {terms} | {'是' if uses_ifs(e['component']) else '否'} | {dims} |")
                if not both:
                    L.append("| — | — | — | — |")
                om = [i for i in st if rows[i]["independent"]["observation"]["verdict"] == "MET"]
                ou = [i for i in om if all(P_[i]["external"][k]["value"] not in ("yes", "no") for k in OBS_DIMS)]
                L.append("")
                L.append(f"观察达到 {len(om)} 个，其中基准四维都未确定（只凭说明达到）的 {len(ou)} 个。")
            cq = [i for i in st if P_[i]["external"]["consequence"]["value"] in ("yes", "no")]
            rq = [i for i in cq if independent_verdict(rows[i], "representable")["verdict"] == "MET"]
            L.append("")
            L.append(f"后果维已确定的主分母现象 {len(cq)} 个，其中 representable 达到的 {len(rq)} 个：后果不在 P 的观察域中，单独报告（协议 v4 第 5.3 节）。")
            if "embeddings" in rd:
                L.append("")
                L.append(f"嵌入与组合定理登记 {len(rd['embeddings']['theorems'])} 条："
                         + "、".join(f"`{t['name']}`" for t in rd["embeddings"]["theorems"]) + "。")
    mark = {"MET": "达到", "NOT_MET": "未达到", "UNKNOWN": "未知", "NOT_REACHED": "—", "NOT_ASSESSED": "本轮不评"}
    short = {"MET": "✓", "NOT_MET": "✗", "UNKNOWN": "?", "NOT_ASSESSED": "·"}
    icols = [k for k in INDEP if k in isc] + (["representable"] if all(x in isc for x in REPR) and v4 else [])
    L += ["", "**逐现象判定**" + ("（独立维度：✓ 达到，✗ 未达到，? 未知）" if v4 else ""), "",
          "| 现象 | " + " | ".join(ra["scope"]) + " | " + "".join(f"独立 {k} | " for k in icols) + "L1 类别 | L2 定理 | 最强对应 |",
          "| --- | " + " | ".join("---" for _ in ra["scope"]) + " | " + "".join("--- | " for _ in icols) + "--- | --- | --- |"]
    for i in sorted(st):
        lv = {l["level"]: l for l in rows[i]["levels"]}
        cell = lambda l: mark[l["verdict"]] + (f"（{l['reason']}）" if l.get("reason") else "")
        ind = "".join(short[independent_verdict(rows[i], k)["verdict"]] + " | " for k in icols)
        L.append(f"| {i} | " + " | ".join(cell(lv[x]) for x in ra["scope"]) + " | " + ind +
                 f"{('`' + lv['L1']['category'] + '`') if lv['L1'].get('category') else '—'} | "
                 f"{'、'.join('`' + t + '`' for t in lv['L2'].get('theorems', [])) or '—'} | {best.get(i, '无索引定理')} |")
    D = len(st)
    if not v4:
        L += ["", "**成绩单**", "", "| 核心指标 | 本轮结果 | 分母 |", "| --- | --- | --- |"]
        for m in rubric["metrics"]:
            if m["id"] in met:
                lo, hi, n = met[m["id"]]["all"]
                L.append(f"| {m['name']} | {lo}–{hi} | {n} |")
            elif m.get("special"):
                for k in m["dimensions"]:
                    L.append(f"| {m['name']}（{DIM_NAMES[k]}维） | 待评价 | — |")
            else:
                L.append(f"| {'**' + m['name'] + '**（主指标）' if m.get('primary') else m['name']} | 待评价 | {D} |")
    else:
        L += ["", "**成绩单**（连续等级与独立维度并列，协议 v4 第 3 节）", "", "| 能力 | 连续等级 | 独立维度 | 分母 |", "| --- | --- | --- | --- |"]
        res = lambda k: (lambda v: f"{v[0]}–{v[1]}")(met[k]["all"]) if k in met else "待评价"
        pairs_ = [("历史研究分类", "taxonomic_coverage", "independent_category"),
                  ("形式描述", "descriptive_coverage", "independent_description"),
                  ("Profile 表达", "profile_expressiveness", "independent_representable")]
        for n_, a, b in pairs_:
            L.append(f"| {n_} | {res(a)} | {res(b)} | {D} |")
        for k in REPR:
            L.append(f"| Profile 表达：{ {'component': '组件', 'composition': '组合', 'observation': '观察'}[k] } | — | {res('independent_' + k)} | {D} |")
        for m in rubric["metrics"]:
            if m.get("independent") or m["id"] in ("taxonomic_coverage", "descriptive_coverage", "profile_expressiveness"):
                continue
            if m.get("special"):
                for k in m["dimensions"]:
                    L.append(f"| {m['name']}（{DIM_NAMES[k]}维） | 待评价 | 待评价 | — |")
            else:
                L.append(f"| {'**' + m['name'] + '**（主指标）' if m.get('primary') else m['name']} | {res(m['id'])} | 待评价 | {D} |")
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
    ap.add_argument("--sd-inventory", metavar="ROUND", help="重新生成 evidence/eval/ROUND/inventory.json（协议 v5 第 4 节），保留已有的 use 登记")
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
    if a.sd_inventory:
        p = c.path("evidence", "eval", a.sd_inventory, "inventory.json")
        old = json.load(open(p, encoding="utf-8")) if os.path.isfile(p) else {
            "schema": "eval-sd-inventory/1", "round": a.sd_inventory, "note": "协议 v5 第 4 节的检索清单；由 check-eval.py --sd-inventory 生成，use 由评价者登记。"}
        keep = {t["name"]: t for t in old.get("theorems", [])}
        rub = c.load("rubric", 5)["sd"]["inventory"]
        rows = []
        for n, f, h in sd_inventory(ROOT, rub):
            x = {"name": n, "file": f, "sha256": h, "use": "UNREVIEWED"}
            x.update({k: v for k, v in keep.get(n, {}).items() if k not in ("name", "file", "sha256")})
            rows.append(x)
        old.update(pattern=rub["pattern"], theorems=rows)
        open(p, "w", encoding="utf-8").write(json.dumps(old, ensure_ascii=False, indent=1) + "\n")
        print(f"{len(rows)} 条，未登记 use 的 {sum(x['use'] == 'UNREVIEWED' for x in rows)} 条")
        return 0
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
                fz["rounds"].append({"round": r, "protocol": c.round_protocol(r), "files": c.round_files(r), "commit": None})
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
            pv = c.round_protocol(r)
            if rep and os.path.isfile(c.path(rep)) and all(n in rd for n in round_names(pv)[0]):
                t = open(c.path(rep), encoding="utf-8").read()
                h, rest = t.split(BEGIN)
                if pv >= 8:
                    block = final_summary(c.d, rd, c.load("rubric", pv), final_ctx(c.root, rd["object"]), c.root)
                elif pv >= 7:
                    block = indep_summary(c.d, rd, c.load("rubric", pv), indep_ctx(c.root, rd["object"]))
                else:
                    block = (sd_summary(c.d, rd, c.load("rubric", pv)) if pv >= 5 else round_summary(c.d, rd, c.load("rubric", pv)))
                open(c.path(rep), "w", encoding="utf-8").write(h + BEGIN + block + END + rest.split(END)[1])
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
