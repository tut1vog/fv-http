#!/usr/bin/env python3
"""EVAL 基准的一致性检查（EVAL09），规则见 docs/eval-protocol.md。

  1. 每个登记文件符合 evidence/eval/schema.json；标识唯一，引用完整；
  2. 冻结的文件没有被修改（freeze.json），协议先于基准合并（freeze.json 记录的提交中
     协议、评分规则与 Schema 的散列与现在相同；该提交在当前历史中）；
  3. 事实、主张、现象中不出现 fv-http 的定义名（EF2），也不出现解释（EF3）；
  4. A 层来源逐节处置，处置引用的现象与主张存在（协议 2.3）；取不到的来源不得登记事实；
  5. 现象的五项去重键互异（协议第 3 节）；每个现象至少有一条 phenomenon 主张与证据槽；
  6. 证据充分性与分母由脚本计算，与登记一致（协议第 7、8 节）；
  7. prior-results.json 的陈述散列与源码一致，固定实例不得登记为全称（协议第 7 节）；
  8. 基线：SD v1.0 指纹与 Profile 3.0 核心、陈述的散列等于 baseline.json 的最后一条；
  9. EVAL-I 期间不存在评分文件；以后的评分文件满足等级的单调性与原因规则；
 10. docs/eval-v1.md 的汇总块与数据一致。

用法：
  check-eval.py                      检查
  check-eval.py --freeze             把尚未登记的冻结项写入 freeze.json（不改已有项）
  check-eval.py --write-summary      重新生成 docs/eval-v1.md 的汇总块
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
PROTOCOL_FILES = ["docs/eval-protocol.md", "evidence/eval/rubric.json", "evidence/eval/schema.json"]
BENCH_FILES = ["evidence/eval/sources.json", "evidence/eval/claims.json",
               "evidence/eval/evidence.json", "evidence/eval/benchmark.json"]
DATA = ["sources", "claims", "evidence", "benchmark", "prior-results"]
REPORT = "docs/eval-v1.md"
BEGIN, END = "<!-- eval-summary:begin -->", "<!-- eval-summary:end -->"
LEVELS = ["L1", "L2", "L3", "L4", "L5"]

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


def denominators(d):
    """分母与分层，全部由登记数据算出。"""
    bench, claims, src = d["benchmark"], d["claims"], {s["id"]: s for s in d["sources"]["sources"]}
    ph = [p for p in bench["phenomena"] if in_denominator(p)]
    srcs = phenomenon_sources(bench, claims)
    fam = {p["id"]: {src[s]["family"] for s in srcs[p["id"]] if s in src} for p in ph}
    used = {p["id"]: any(src[s]["prior_use"] for s in srcs[p["id"]] if s in src) for p in ph}
    slots = {s["phenomenon"]: sufficiency(s) for s in d["evidence"]["slots"]}
    n = lambda it: dict(sorted(Counter(it).items()))
    return {
        "D": len(ph),
        "controls": sum(p["control"] for p in bench["phenomena"]),
        "out_of_scope": sum(p["scope"] == "out" for p in bench["phenomena"]),
        "agreement_candidates": sum(p["external_label"]["value"] != "undetermined"
                                    for p in bench["phenomena"] if p["scope"] == "in"),
        "general_claims": sum(c["kind"] == "general" for c in claims["claims"]),
        "by_direction": n(p["key"]["direction"] for p in ph),
        "by_legs": n(p["key"]["legs"] for p in ph),
        "by_family": n("PortSwigger only" if fam[p["id"]] == {"PortSwigger"} else
                       "both" if "PortSwigger" in fam[p["id"]] else "others only" for p in ph),
        "by_exposure": n("prior_use" if used[p["id"]] else "held_out" for p in ph),
        "by_sufficiency": n(slots.get(p["id"], "MISSING") for p in ph),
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
        elif "blocked" in m:
            hit = lambda g: sum(b[1] == g and LEVELS.index(b[0]) <= 3 for b in block.values() if b[0])
            out[m["id"]] = (hit(m["blocked"]), len(D))
            if "report_with" in m:
                out[m["report_with"]] = (hit(m["report_with"]), len(D))
        else:
            comp = agree = total = 0
            for p in d["benchmark"]["phenomena"]:
                lab = p["external_label"]["value"]
                if p["scope"] != "in" or lab == "undetermined":
                    continue
                total += 1
                v = rows.get(p["id"], {}).get("sd_verdict", "none")
                if v != "none":
                    comp += 1
                    agree += v == lab
            out[m["id"]] = (agree, comp, total)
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
    L = ["", f"基准版本 `{d['benchmark']['version']}`（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。", "",
         "| 项 | 数目 |", "| --- | --- |",
         f"| A 层来源（取得正文 / 取不到） | {sum(s['retrieval'] != 'not_obtained' for s in a)} / {sum(s['retrieval'] == 'not_obtained' for s in a)} |",
         f"| B 层来源（只登记书目） | {sum(s['tier'] == 'B' for s in src)} |",
         f"| 主张 / 事实 / 案例 | {len(d['claims']['claims'])} / {len(d['evidence']['facts'])} / {len(d['benchmark']['cases'])} |",
         f"| **主分母 D（现象）** | **{n['D']}** |",
         f"| 对照 / 范围外 | {n['controls']} / {n['out_of_scope']} |",
         f"| 来源标签确定的现象与对照（一致率的候选分母） | {n['agreement_candidates']} |",
         f"| 一般主张（另计） | {n['general_claims']} |", "", "**主分母的分层**", "", "| 分层 | 分布 |", "| --- | --- |"]
    nice = lambda x: "、".join(f"{LEGS.get(k, k)} {v}" for k, v in x.items())
    for k, t in (("by_direction", "方向"), ("by_legs", "链路形态"), ("by_family", "来源家族"),
                 ("by_exposure", "先验接触"), ("by_sufficiency", "来源侧充分性")):
        L.append(f"| {t} | {nice(n[k])} |")
    L += ["", "**现象清单**", "", "| 编号 | 现象 | 方向 | 链路 | 来源数 | 来源侧充分性 | 来源标签 |", "| --- | --- | --- | --- | --- | --- | --- |"]
    for p in d["benchmark"]["phenomena"]:
        tag = "（对照）" if p["control"] else "（范围外）" if p["scope"] == "out" else ""
        L.append(f"| {p['id']}{tag} | {p['title']} | {p['key']['direction']} | {LEGS[p['key']['legs']]} | "
                 f"{len(srcs[p['id']])} | {slots.get(p['id'], '—')} | {p['external_label']['value']} |")
    L += ["", "**成绩单**", "", "| 核心指标 | 当前结果 | 分母 |", "| --- | --- | --- |"]
    for m in rubric["metrics"]:
        den = f"不超过 {n['agreement_candidates']}" if m.get("special") else str(n["D"])
        L.append(f"| {'**' + m['name'] + '**（主指标）' if m.get('primary') else m['name']} | 待评价 | {den} |")
    return "\n".join(L + [""])


# --- 检查 ---

class Checker:
    def __init__(self, root=ROOT, git=True):
        self.root, self.git, self.errors, self.notes, self.d = root, git, [], [], {}

    def err(self, m):
        self.errors.append(m)

    def path(self, *p):
        return os.path.join(self.root, *p)

    def load(self, name):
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
        return self.errors

    def check_freeze(self):
        fz = self.load("freeze") or {}
        files = fz.get("files", {})
        need = PROTOCOL_FILES + (BENCH_FILES if "benchmark" in self.d else [])
        for f in need:
            if f not in files:
                self.err(f"{f} 尚未冻结（--freeze）")
        for f, h in files.items():
            if not os.path.isfile(self.path(f)):
                self.err(f"冻结文件 {f} 不存在")
            elif sha(open(self.path(f), "rb").read()) != h:
                self.err(f"冻结文件 {f} 已被修改；改规则或基准须新建版本（协议第 9 节）")
        if "benchmark" not in self.d:
            return
        c = fz.get("protocol_commit")
        if not c:
            return self.err("freeze.json 缺少 protocol_commit：协议必须先于基准合并")
        if not self.git:
            return
        if subprocess.run(["git", "-C", self.root, "cat-file", "-e", c + "^{commit}"], capture_output=True).returncode:
            return self.notes.append(f"提交 {c[:12]} 不在本地历史中（浅克隆），跳过次序核对")
        if subprocess.run(["git", "-C", self.root, "merge-base", "--is-ancestor", c, "HEAD"], capture_output=True).returncode:
            self.err(f"protocol_commit {c[:12]} 不是当前历史的祖先")
        for f in PROTOCOL_FILES:
            r = subprocess.run(["git", "-C", self.root, "show", f"{c}:{f}"], capture_output=True)
            if r.returncode or sha(r.stdout) != files.get(f):
                self.err(f"{f} 在 protocol_commit 中的内容与冻结散列不同")
        for f in BENCH_FILES:
            if not subprocess.run(["git", "-C", self.root, "cat-file", "-e", f"{c}:{f}"], capture_output=True).returncode:
                self.err(f"{f} 在 protocol_commit 中已存在：协议没有先于基准")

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
            ref(w, p["external_label"]["facts"], F)
            if p["external_label"]["value"] != "undetermined" and not p["external_label"]["facts"]:
                err(f"{w}: 来源标签须有事实依据")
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
        for f in files:
            r = json.load(open(os.path.join(base, f), encoding="utf-8"))
            before = len(self.errors)
            validate(r, self.schema["$defs"]["ratings"], f, self.err)
            if len(self.errors) == before:
                check_rating_rows(r, self.d["benchmark"], self.rubric, self.err)

    def check_report(self):
        p = self.path(REPORT)
        if not os.path.isfile(p):
            return self.err(f"缺少 {REPORT}")
        t = open(p, encoding="utf-8").read()
        if BEGIN not in t or END not in t:
            return self.err(f"{REPORT} 没有汇总块")
        if t.split(BEGIN)[1].split(END)[0] != summary(self.d, self.rubric):
            self.err(f"{REPORT} 的汇总块过期（--write-summary）")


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
        if "L4" in met:
            for k in ("IC1", "IC2", "IC3", "IC4", "IC5", "IC6"):
                if k not in x.get("checks", {}):
                    err(f"{w}: L4 须登记检查 {k}")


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
    a = ap.parse_args()
    if a.statement:
        for n in a.statement:
            got = statement(ROOT, n)
            print(f"{n}\n  {got[0]} {sha(got[1])}\n  {got[1]}" if got else f"{n}: 找不到")
        return 0
    c = Checker()
    if a.freeze:
        p = c.path("evidence", "eval", "freeze.json")
        fz = c.load("freeze") or {"schema": "eval-freeze/1", "files": {}}
        for f in PROTOCOL_FILES + BENCH_FILES:
            if f not in fz["files"] and os.path.isfile(c.path(f)):
                fz["files"][f] = sha(open(c.path(f), "rb").read())
                print("frozen", f)
        open(p, "w", encoding="utf-8").write(json.dumps(fz, ensure_ascii=False, indent=1) + "\n")
    if a.write_summary:
        c.run()
        t = open(c.path(REPORT), encoding="utf-8").read()
        h, rest = t.split(BEGIN)
        open(c.path(REPORT), "w", encoding="utf-8").write(h + BEGIN + summary(c.d, c.rubric) + END + rest.split(END)[1])
        c = Checker()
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
