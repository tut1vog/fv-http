#!/usr/bin/env python3
"""check-eval.py 的回归测试：合成基准必须通过，每一种破坏必须被指定的规则拒绝；指标用合成评分核对。

合成数据与真实基准无关，所以评分规则在真实评分开始之前就能检验。
"""

import copy
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_eval", os.path.join(HERE, "check-eval.py"))
ce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ce)
NAME = "Ambiguity.req_unique"


def base():
    def src(i, fam, prior, refs):
        return {"id": f"SRC-{i}", "title": "t", "authors": ["a"], "publisher": "p", "kind": "academic_paper",
                "url": "https://example.org/", "published": "2020", "retrieved": "2026-12-22", "retrieval": "html_text",
                "text_sha256": "0" * 64, "tier": "A", "routes": ["R1"], "family": fam, "prior_use": prior,
                "sections": [{"heading": "Intro", "disposition": "excluded", "reason": "X-BACKGROUND"},
                             {"heading": "Attack", "disposition": "phenomena", "refs": refs}]}
    def ph(n, claims, up, control=False, label="yes"):
        dims = {k: {"value": "undetermined", "facts": []} for k in ce.DIMS}
        dims["boundary"] = {"value": label, "facts": [f"F-00{n}"]}
        if not control:
            dims["cardinality"] = {"value": "yes", "facts": [f"F-00{n}"]}
        return {"id": f"PH-0{n}", "title": f"p{n}", "description": "front and back disagree", "scope": "in",
                "key": {"direction": "request", "legs": "h1_h1", "upstream_reading": up, "downstream_reading": "te", "result": "extra request"},
                "control": control, "external": dims, "claims": claims}
    def slot(n, **kw):
        s = {"phenomenon": f"PH-0{n}", **{k: {"status": "stated", "facts": [f"F-00{n}"]} for k in ce.SLOTS}}
        for k in kw.get("absent", []):
            s[k] = {"status": "absent", "facts": []}
        return s
    d = {
        "sources": {"schema": "eval-sources/1", "note": "n", "searches": [], "rejected": [],
                    "sources": [src("A", "PortSwigger", ["PS"], ["PH-01", "PH-02"]), src("B", "Other", [], ["PH-03", "PH-04"])]},
        "claims": {"schema": "eval-claims/1", "note": "n", "claims": [
            {"id": f"CL-00{n}", "source": f"SRC-{s}", "section": "Attack", "kind": "phenomenon", "quantifier": "exists",
             "statement": "a back-end may read another length", "facts": [f"F-00{n}"], "phenomenon": f"PH-0{n}"}
            for n, s in ((1, "A"), (2, "A"), (3, "B"), (4, "B"))]},
        "evidence": {"schema": "eval-evidence/1", "note": "n", "facts": [
            {"id": f"F-00{n}", "source": f"SRC-{s}", "locator": "Attack", "quote": "q", "statement": "s", "role": "outcome"}
            for n, s in ((1, "A"), (2, "A"), (3, "B"), (4, "B"))],
            "slots": [slot(1), slot(2), slot(3, absent=["readings"]), slot(4)]},
        "benchmark": {"schema": "eval-benchmark/2", "version": "t1", "note": "n",
                      "phenomena": [ph(1, ["CL-001"], "a"), ph(2, ["CL-002"], "b"), ph(3, ["CL-003"], "c"),
                                    ph(4, ["CL-004"], "d", True, "no")],
                      "cases": [], "merge_log": [{"action": "control", "phenomena": ["PH-04"], "why": "w"}], "denominators": {}},
        "prior-results": {"schema": "eval-prior-results/1", "note": "n", "theorems": [
            {"name": NAME, "file": "theories/Ambiguity.v", "kind": "theorem", "sha256": ce.sha(ce.statement(ce.ROOT, NAME)[1]),
             "shape": "universal", "quantifiers": "q", "premises": ["p"], "conclusion": "c", "fixed_instance": False,
             "not_said": "n", "prior_docs": ["docs/p3-v3-frozen.txt"]}],
            "links": [{"phenomenon": f"PH-0{n}", "theorems": [], "claimed_by": [], "note": "n"} for n in (1, 2, 3, 4)]},
    }
    d["benchmark"]["denominators"] = ce.denominators(d)
    return d


def make(root, d, ratings=None, opened=False, protocols=None, bench_commit=None):
    """在 root 中写出一份仓库骨架（协议、基线、数据、冻结清单、报告）。"""
    os.makedirs(os.path.join(root, "evidence/eval"), exist_ok=True)
    os.makedirs(os.path.join(root, "docs"), exist_ok=True)
    if not os.path.exists(os.path.join(root, "theories")):
        os.symlink(os.path.join(OLD, "theories"), os.path.join(root, "theories"))
    for f in ce.PROTOCOL_FILES + ["evidence/eval/baseline.json"]:
        shutil.copy(os.path.join(ce.ROOT, f), os.path.join(root, f))
    for f in [ce.P3_FROZEN, "docs/smuggling-core-v1.md", ce.SD_FROZEN]:
        shutil.copy(os.path.join(OLD, f), os.path.join(root, f))
    for n in ce.DATA:
        if n in d:
            json.dump(d[n], open(os.path.join(root, "evidence/eval", n + ".json"), "w"), ensure_ascii=False)
    files = {f: ce.sha(open(os.path.join(root, f), "rb").read())
             for f in ce.PROTOCOL_FILES + ce.BENCH_FILES if os.path.isfile(os.path.join(root, f))}
    fz = {"schema": "eval-freeze/2", "files": files,
          "protocols": protocols or {str(v): "0" * 40 for v in ce.PROTOCOLS}, "benchmarks": []}
    if "benchmark" in d:
        fz["benchmarks"] = [{"version": "t1", "protocol": 2, "files": ce.BENCH_FILES, "commit": bench_commit}]
    if opened:
        fz["rating_opened"] = "test"
    json.dump(fz, open(os.path.join(root, "evidence/eval/freeze.json"), "w"))
    try:
        block = ce.summary(d, RUBRIC)
    except Exception:
        block = ""              # 数据已坏到算不出汇总；检查应在此之前报错
    open(os.path.join(root, "docs/eval-v1.md"), "w").write(ce.BEGIN + block + ce.END)
    if ratings:
        json.dump(ratings, open(os.path.join(root, "evidence/eval/ratings-1.json"), "w"))


def run(d, tamper=None, ratings=None, opened=False):
    """在临时目录中写出一份仓库骨架并检查（不读 git 历史）。"""
    with tempfile.TemporaryDirectory() as root:
        make(root, d, ratings, opened)
        if tamper:
            tamper(root)
        return ce.Checker(root, git=False).run()


def lev(n, reason=None, th=True):
    """连续达到前 n 级，之后以 reason 停止。"""
    out = []
    for i, l in enumerate(ce.LEVELS):
        if i < n:
            out.append({"level": l, "verdict": "MET", "why": "w", "theorems": [NAME]})
        elif i == n:
            v = RUBRIC["reasons"][reason]["verdict"]
            out.append({"level": l, "verdict": v, "reason": reason, "why": "w", **({"missing": "m"} if v == "UNKNOWN" else {})})
        else:
            out.append({"level": l, "verdict": "NOT_REACHED", "why": "w"})
    return out


OLD = ce.evaluated(ce.ROOT)          # 评价对象（已退役的候选 T0）的源码树
RUBRIC = json.load(open(os.path.join(ce.ROOT, ce.PROTOCOLS[2][1])))      # 基准与 EVAL-I 形式的评分按协议 v2
RUBRIC3 = json.load(open(os.path.join(ce.ROOT, ce.PROTOCOLS[3][1])))
RUBRIC4 = json.load(open(os.path.join(ce.ROOT, ce.PROTOCOLS[4][1])))
RUBRIC5 = json.load(open(os.path.join(ce.ROOT, ce.PROTOCOLS[5][1])))
RUBRIC6 = json.load(open(os.path.join(ce.ROOT, ce.PROTOCOLS[6][1])))
RUBRIC7 = json.load(open(os.path.join(ce.ROOT, ce.PROTOCOLS[7][1])))
OKC = {f"IC{i}": "pass" for i in range(1, 7)}


def rating():
    nr = {"verdict": "NOT_REACHED", "why": "w"}
    return {"schema": "eval-ratings/2", "round": "t", "baseline": "0" * 40, "benchmark": "t1", "evaluator_independence": "no",
            "ratings": [
                {"phenomenon": "PH-01", "levels": lev(4, "T-UNPROVED"), "sd_verdict": "yes", "checks": OKC,
                 "premises": [{"text": "t", "basis": "I", "ref": "r"}],
                 "conditional": {"verdict": "MET", "why": "w", "theorems": [NAME]}},
                {"phenomenon": "PH-02", "levels": lev(2, "M-SCOPE"), "sd_verdict": "no", "conditional": nr},
                {"phenomenon": "PH-03", "levels": lev(1, "E-FACT"), "sd_verdict": "none", "conditional": nr},
                {"phenomenon": "PH-04", "levels": lev(1, "T-UNPROVED"), "sd_verdict": "no", "conditional": nr}]}


def mut(f):
    def g(d):
        f(d)
        return d
    return g


def dset(name, *path, value):
    def f(d):
        x = d[name]
        for p in path[:-1]:
            x = x[p]
        x[path[-1]] = value
    return f


def edit(rel, text):
    return lambda root: open(os.path.join(root, rel), "a").write(text)


BAD = [
    ("未定义的键", dset("claims", "claims", 0, "grade", value="L4"), "未定义的键"),
    ("缺少字段", lambda d: d["claims"]["claims"][0].pop("facts"), "缺少 facts"),
    ("枚举外取值", dset("claims", "claims", 0, "kind", value="x"), "不在"),
    ("来源不存在", dset("evidence", "facts", 0, "source", value="SRC-Z"), "不存在"),
    ("主张标识重复", lambda d: d["claims"]["claims"].append(d["claims"]["claims"][0]), "重复"),
    ("事实陈述用 fv-http 的定义名", dset("evidence", "facts", 0, "statement", value="a BoundaryViolation"), "EF2"),
    ("现象描述用定理名", dset("benchmark", "phenomena", 0, "description", value="see Kettle.cl0_needs_a_deviation"), "EF2"),
    ("主张转述用 Profile 名", dset("claims", "claims", 0, "statement", value="Profile 3.0 rejects it"), "EF2"),
    ("去重键相同", dset("benchmark", "phenomena", 1, "key", "upstream_reading", value="A "), "应合并"),
    ("章节未处置就引用", dset("claims", "claims", 0, "section", value="Other"), "不在来源的处置表中"),
    ("章节处置漏列现象", dset("sources", "sources", 0, "sections", 1, "refs", value=["PH-01"]), "没有列出它"),
    ("排除没有理由", lambda d: d["sources"]["sources"][0]["sections"][0].pop("reason"), "排除须写理由"),
    ("A 层来源没有逐节处置", dset("sources", "sources", 0, "sections", value=[]), "须逐节处置"),
    ("以模型范围为由排除", dset("sources", "sources", 0, "sections", 0, "reason", value="X-NOMODEL"), "不在"),
    ("R1 来源降为 B 层", lambda d: d["sources"]["sources"][0].update(tier="B", sections=[]), "属于 A 层"),
    ("取不到的来源仍作事实", lambda d: d["sources"]["sources"][0].update(retrieval="not_obtained", sections=[], note="x"), "不能作为事实依据"),
    ("分母与计算不符", dset("benchmark", "denominators", "D", value=2), "分母与计算结果不同"),
    ("现象没有证据槽", lambda d: d["evidence"]["slots"].pop(0), "没有证据槽"),
    ("absent 却有事实", dset("evidence", "slots", 0, "trigger", "status", value="absent"), "absent 当且仅当"),
    ("事实无人引用", lambda d: d["evidence"]["facts"].append({**d["evidence"]["facts"][0], "id": "F-099"}), "没有被任何"),
    ("对照没有说明", dset("benchmark", "merge_log", value=[]), "对照须在"),
    ("范围外没有理由", dset("benchmark", "phenomena", 0, "scope", value="out"), "范围外须写明理由"),
    ("外部判断没有依据", dset("benchmark", "phenomena", 0, "external", "boundary", "facts", value=[]), "须有事实依据"),
    ("未确定的维度绑定事实", dset("benchmark", "phenomena", 0, "external", "association", "facts", value=["F-001"]), "undetermined 不绑定事实"),
    ("维度事实来自无关来源", dset("benchmark", "phenomena", 0, "external", "boundary", "facts", value=["F-003"]), "没有关于该现象的主张"),
    ("仍用 v1 的单一标签", lambda d: d["benchmark"]["phenomena"][0].update(external_label={"value": "boundary", "facts": []}), "未定义的键"),
    ("陈述散列过期", dset("prior-results", "theorems", 0, "sha256", value="1" * 64), "须重新核对"),
    ("定理不存在", dset("prior-results", "theorems", 0, "name", value="Ambiguity.nope"), "找不到"),
    ("固定实例登记为全称", dset("prior-results", "theorems", 0, "fixed_instance", value=True), "IC4"),
    ("索引漏掉现象", lambda d: d["prior-results"]["links"].pop(), "恰有一条索引"),
    ("索引引用未登记定理", dset("prior-results", "links", 0, "theorems", value=["A.b"]), "未登记"),
    ("缺少一个基准文件", lambda d: d.pop("claims"), "不齐"),
]
TAMPER = [
    ("冻结后修改协议", edit("docs/eval-protocol.md", "x"), "已被修改"),
    ("冻结后修改评分规则", edit("evidence/eval/rubric.json", " "), "已被修改"),
    ("冻结后修改基准", edit("evidence/eval/benchmark.json", " "), "已被修改"),
    ("汇总块过期", lambda r: open(os.path.join(r, "docs/eval-v1.md"), "w").write(ce.BEGIN + "x" + ce.END), "汇总块过期"),
    ("没有协议提交", lambda r: json.dump({**json.load(open(r + "/evidence/eval/freeze.json")), "protocols": {"1": "0" * 40, "2": None}},
                                        open(r + "/evidence/eval/freeze2.json", "w")) or os.replace(r + "/evidence/eval/freeze2.json", r + "/evidence/eval/freeze.json"), "先于基准"),
    ("基准没有冻结条目", lambda r: json.dump({**json.load(open(r + "/evidence/eval/freeze.json")), "benchmarks": []},
                                         open(r + "/evidence/eval/freeze2.json", "w")) or os.replace(r + "/evidence/eval/freeze2.json", r + "/evidence/eval/freeze.json"), "没有登记当前基准"),
    ("SD 指纹改变", lambda r: open(r + "/docs/smuggling-core-v1.md", "w").write("v1.0 fingerprint: `" + "0" * 64 + "`"), "被评价对象已改变"),
]
RATE = [
    ("跳过未达到的等级", lambda r: r["ratings"][1]["levels"][3].update(verdict="MET", theorems=[NAME]), "NOT_REACHED"),
    ("UNKNOWN 用理论原因", lambda r: r["ratings"][2]["levels"][1].update(reason="T-UNPROVED"), "不符合评分规则"),
    ("UNKNOWN 不写缺什么", lambda r: r["ratings"][2]["levels"][1].pop("missing"), "缺少的事实"),
    ("分母缺行", lambda r: r["ratings"].pop(2), "分母不可缺行"),
    ("L4 用同源前提", lambda r: r["ratings"][0]["premises"][0].update(basis="S"), "I 类依据"),
    ("结果反推的前提达到 L3", lambda r: r["ratings"][0]["premises"][0].update(basis="O"), "IC1"),
    ("L4 未登记检查", lambda r: r["ratings"][0].pop("checks"), "须登记检查"),
    ("循环论证仍给 L4", lambda r: r["ratings"][0].update(checks={**OKC, "IC1": "fail"}), "IC1 未通过"),
    ("L3 不引用定理", lambda r: r["ratings"][0]["levels"][2].pop("theorems"), "须引用"),
    ("L4 而条件推导未达到", lambda r: r["ratings"][0]["conditional"].update(verdict="UNKNOWN", reason="E-FACT", missing="m"), "必须为 MET"),
    ("未到 L3 却给条件推导", lambda r: r["ratings"][1]["conditional"].update(verdict="MET", theorems=[NAME]), "NOT_REACHED"),
    ("条件推导用结果反推", lambda r: r["ratings"][0]["premises"][0].update(basis="O"), "I 类或 S 类"),
    ("条件推导以 E-BASIS 搁置", lambda r: r["ratings"][0].update(levels=lev(3, "E-BASIS"), conditional={"verdict": "UNKNOWN", "reason": "E-BASIS", "why": "w"}), "不在"),
]


def git(root, *args):
    return subprocess.run(["git", "-C", root, "-c", "user.name=t", "-c", "user.email=t@example.org", *args],
                          capture_output=True, text=True, check=True).stdout.strip()


def history_cases():
    """冻结锚定到历史（协议 v2 第 6 节）：在临时 git 仓库里按次序提交协议、基准、锚定，再逐项破坏。"""
    out = []
    with tempfile.TemporaryDirectory() as root:
        git(root, "init", "-q")
        make(root, {})
        git(root, "add", "-A")
        git(root, "commit", "-qm", "protocol")
        c1 = git(root, "rev-parse", "HEAD")
        prot = {str(v): c1 for v in ce.PROTOCOLS}
        make(root, base(), protocols=prot)
        git(root, "add", "-A")
        git(root, "commit", "-qm", "benchmark")
        c2 = git(root, "rev-parse", "HEAD")
        make(root, base(), protocols=prot, bench_commit=c2)
        git(root, "commit", "-qam", "anchor")
        c3 = git(root, "rev-parse", "HEAD")
        chk = lambda **kw: ce.Checker(root, require_history=True, **kw).run()
        out.append(("锚定后的合法状态", chk(base=c3), None))
        out.append(("锚定前、与基准分支相同", (git(root, "checkout", "-q", c2), chk(base=c2))[1], None))

        def retouch(bench_commit, protocols=prot):
            """改一个现象的描述，并同步改清单散列（审查中的 EVAL-F02 实验）。"""
            d = base()
            d["benchmark"]["phenomena"][0]["description"] = "front and back disagree, edited"
            make(root, d, protocols=protocols, bench_commit=bench_commit)

        git(root, "checkout", "-q", c3)
        retouch(c2)
        out.append(("同时改数据与散列（已锚定）", chk(), "不能原地更新"))
        git(root, "checkout", "-q", "-f", c2)
        retouch(None)
        out.append(("同时改数据与散列（未锚定，比对基准分支）", chk(base=c2), "不能原地更新"))
        git(root, "checkout", "-q", "-f", c3)
        make(root, base(), protocols=prot, bench_commit="1" * 40)
        out.append(("改动已登记的合并提交", chk(base=c3), "合并提交被改动"))
        out.append(("缺少历史提交（要求完整历史）", chk(), "不在本地历史中"))
        out.append(("缺少历史提交（浅克隆，不要求）", ce.Checker(root).run(), None))
        make(root, base(), protocols={str(v): c2 for v in ce.PROTOCOLS}, bench_commit=c2)
        out.append(("协议提交里已有基准", chk(), "没有先于基准"))
        # 评价轮次（协议 v3 第 6 节）：轮次合并后锚定，再同时改审计数据与散列
        git(root, "checkout", "-q", "-f", c3)
        make_round(root, round_base(), round_data(), protocols=prot, bench_commit=c2)
        git(root, "add", "-A")
        git(root, "commit", "-qm", "round")
        c4 = git(root, "rev-parse", "HEAD")
        make_round(root, round_base(), round_data(), protocols=prot, bench_commit=c2, round_commit=c4)
        git(root, "commit", "-qam", "anchor round")
        out.append(("轮次锚定后的合法状态", chk(base=c4), None))
        rd = round_data()
        rd["audit"]["theorems"][0]["conclusion"] = "c, edited"
        make_round(root, round_base(), rd, protocols=prot, bench_commit=c2, round_commit=c4)
        out.append(("同时改轮次数据与散列（已锚定）", chk(), "不能原地更新"))
    return out


# --- 评价轮次（协议 v3） ---

CAT = "SDAudit.BoundaryViolation"


def round_data():
    last = json.load(open(os.path.join(ce.ROOT, "evidence/eval/baseline.json")))["records"][-1]
    stmt = ce.statement(ce.ROOT, NAME)
    nr = lambda l: {"level": l, "verdict": "NOT_ASSESSED", "why": "w"}
    rest = [nr("L3"), nr("L4"), nr("L5")]
    na = {"verdict": "NOT_ASSESSED", "why": "w"}
    met1 = {"level": "L1", "verdict": "MET", "why": "w", "category": CAT, "facts": ["F-001"]}
    return {
        "object": {"schema": "eval-object/1", "round": "round-2", "protocol": "3",
                   "benchmark": {"version": "t1", "commit": "a" * 40},
                   "baseline": {k: last[k] for k in ("commit", "sd_fingerprint", "p3_core_sha256", "p3_statement_sha256")},
                   "theorems": [{"name": NAME, "file": stmt[0], "sha256": ce.sha(stmt[1])}]},
        "audit": {"schema": "eval-audit/1", "round": "round-2", "note": "n", "theorems": [
            {"name": NAME, "quantifiers": "q", "conclusion": "c", "corrections": "none", "generality": "universal",
             "premises": [{"text": "p", "kind": "wellformed", "status": "case"}],
             "satisfiable": {"status": "by_construction"}, "leak": {"status": "none"}}]},
        "correspondence": {"schema": "eval-correspondence/1", "round": "round-2", "note": "n", "rows": [
            {"phenomenon": "PH-01", "theorem": NAME, "claims": ["CL-001"], "relation": "strict", "why": "w",
             "ic1": "pass", "ic2": "pass"}]},
        "ratings": {"schema": "eval-ratings/3", "round": "round-2", "scope": ["L1", "L2"], "baseline": last["commit"],
                    "benchmark": "t1", "evaluator_independence": "no", "ratings": [
            {"phenomenon": "PH-01", "levels": [met1, {"level": "L2", "verdict": "MET", "why": "w", "theorems": [NAME]}] + rest,
             "sd_verdict": "not_assessed", "conditional": na},
            {"phenomenon": "PH-02", "levels": [dict(met1, facts=["F-002"]),
                                               {"level": "L2", "verdict": "NOT_MET", "reason": "T-UNPROVED", "why": "w"}] + rest,
             "sd_verdict": "not_assessed", "conditional": na},
            {"phenomenon": "PH-03", "levels": [{"level": "L1", "verdict": "UNKNOWN", "reason": "E-FACT", "why": "w", "missing": "m"},
                                               {"level": "L2", "verdict": "NOT_REACHED", "why": "w"}] + rest,
             "sd_verdict": "not_assessed", "conditional": na}]},
    }


def round_base():
    d = base()
    d["prior-results"]["links"][0]["theorems"] = [NAME]
    return d


def make_round(root, d, rd, register=True, protocols=None, bench_commit="a" * 40, round_commit=None, rname="round-2", rubric=None,
               others=None):
    if bench_commit != "a" * 40:
        rd["object"]["benchmark"]["commit"] = bench_commit
    make(root, d, protocols=protocols, bench_commit=bench_commit)
    p = os.path.join(root, "evidence/eval/freeze.json")
    fz = json.load(open(p))
    for name, data in [(rname, rd)] + list((others or {}).items()):
        os.makedirs(os.path.join(root, "evidence/eval", name), exist_ok=True)
        for n, v in data.items():
            json.dump(v, open(os.path.join(root, "evidence/eval", name, n + ".json"), "w"), ensure_ascii=False)
        files = [f"evidence/eval/{name}/{n}.json" for n in ce.ROUND_DATA + ce.ROUND_OPTIONAL + ce.ROUND_DATA_SD[1:] + ce.ROUND_DATA_INDEP[1:]
                 if n in data]
        for f in files:
            fz["files"][f] = ce.sha(open(os.path.join(root, f), "rb").read())
        if register:
            fz.setdefault("rounds", []).append({"round": name, "protocol": int(data["object"]["protocol"]), "files": files,
                                                "commit": round_commit if name == rname else None})
        try:
            pv = data["object"]["protocol"]
            block = (ce.sd_summary(d, data, RUBRIC6 if pv == "6" else RUBRIC5) if pv in ("5", "6") else
                     ce.round_summary(d, data, rubric or (RUBRIC4 if pv == "4" else RUBRIC3)))
        except Exception:
            block = ""
        open(os.path.join(root, ce.ROUND_REPORTS[name]), "w").write(ce.BEGIN + block + ce.END)
    json.dump(fz, open(p, "w"))


def run_round(f=None, tamper=None, register=True):
    d, rd = round_base(), round_data()
    if f:
        f(rd)
    with tempfile.TemporaryDirectory() as root:
        make_round(root, d, rd, register)
        if tamper:
            tamper(root)
        return ce.Checker(root, git=False).run()


def rset(name, *path, value):
    def f(rd):
        x = rd[name]
        for k in path[:-1]:
            x = x[k]
        x[path[-1]] = value
    return f


def rlev(i, lvl, **kw):
    def f(rd):
        rd["ratings"]["ratings"][i]["levels"][lvl].clear()
        rd["ratings"]["ratings"][i]["levels"][lvl].update(kw)
    return f


ROUND = [
    ("评价对象引入新定理", rset("object", "theorems", 0, "name", value="Stream.stream_comparable"), "本轮不得新增定理"),
    ("评价对象的基准提交不符", rset("object", "benchmark", "commit", value="b" * 40), "合并提交与 freeze.json"),
    ("评价对象的基线不符", rset("object", "baseline", "sd_fingerprint", value="0" * 64), "基线 sd_fingerprint"),
    ("审计缺记录", rset("audit", "theorems", value=[]), "没有审计记录"),
    ("全称却有偏差前提", rset("audit", "theorems", 0, "premises", 0, value={"text": "p", "kind": "deviation", "status": "unfounded"}),
     "universal 只能有良构前提与输入条件"),
    ("有前提却记为 trivial", rset("audit", "theorems", 0, "satisfiable", value={"status": "trivial"}), "trivial"),
    ("消去前提的定理不存在", rset("audit", "theorems", 0, "premises", 0,
                                  value={"text": "p", "kind": "wellformed", "status": "discharged", "ref": "Nope.nope_x"}), "找不到"),
    ("情形条件记为已消去", rset("audit", "theorems", 0, "premises", 0, "status", value="discharged"), "记 case"),
    ("组件假设记为 case", rset("audit", "theorems", 0, "premises", 0, "kind", value="profile_property"), "记 case"),
    ("泄漏没有出处", rset("audit", "theorems", 0, "leak", value={"status": "verdict"}), "写明出处"),
    ("对应缺行", rset("correspondence", "rows", value=[]), "缺少 PH-01"),
    ("分类计算作严格蕴含", rset("audit", "theorems", 0, "generality", value="classification"), "分类计算不能作为严格蕴含"),
    ("有前提却记为可任意满足以外的 by_construction", rset("audit", "theorems", 0, "premises", 0,
                                                   value={"text": "p", "kind": "input", "status": "case"}), "by_construction"),
    ("无依据前提作严格蕴含", lambda rd: (rset("audit", "theorems", 0, "generality", value="parametric")(rd),
                                     rset("audit", "theorems", 0, "satisfiable", value={"status": "witnessed", "ref": NAME})(rd),
                                     rset("audit", "theorems", 0, "premises", 0,
                                          value={"text": "p", "kind": "deviation", "status": "unfounded"})(rd)), "IC5"),
    ("结果前提而 IC1 通过", lambda rd: (rset("audit", "theorems", 0, "generality", value="parametric")(rd),
                                    rset("audit", "theorems", 0, "satisfiable", value={"status": "witnessed", "ref": NAME})(rd),
                                    rset("audit", "theorems", 0, "premises", 0,
                                         value={"text": "p", "kind": "outcome", "status": "unfounded"})(rd)), "IC1 须为 fail"),
    ("主张不属于现象", rset("correspondence", "rows", 0, "claims", value=["CL-002"]), "不属于该现象"),
    ("范围外给了判定", rlev(0, 2, level="L3", verdict="MET", why="w", theorems=[NAME]), "NOT_ASSESSED"),
    ("范围内用 NOT_ASSESSED", rlev(1, 1, level="L2", verdict="NOT_ASSESSED", why="w"), "范围内不得使用"),
    ("L1 没有类别", rlev(0, 0, level="L1", verdict="MET", why="w", facts=["F-001"]), "类别定义"),
    ("L1 的类别不存在", rlev(0, 0, level="L1", verdict="MET", why="w", category="Nope.Nope", facts=["F-001"]), "类别定义"),
    ("L1 用了别的现象的事实", rlev(0, 0, level="L1", verdict="MET", why="w", category=CAT, facts=["F-002"]), "不属于该现象"),
    ("L2 引用仅相关的定理", rset("correspondence", "rows", 0, "relation", value="related"), "不能支持 L2"),
    ("L2 没有定理", rlev(0, 1, level="L2", verdict="MET", why="w"), "须引用定理"),
    ("本轮给条件推导", rset("ratings", "ratings", 0, "conditional", value={"verdict": "NOT_REACHED", "why": "w"}), "NOT_ASSESSED"),
    ("评分缺行", lambda rd: rd["ratings"]["ratings"].pop(2), "恰有一行"),
    ("范围不连续", rset("ratings", "scope", value=["L2"]), "从 L1 起连续"),
]


def run_round_metrics():
    m = ce.round_metrics(round_base(), round_data()["ratings"], RUBRIC3)
    return {k: v["all"] for k, v in m.items()}


# --- 评价轮次（协议 v4：主张级对应、严格蕴含规则、证据强度、独立维度、表示） ---

EMB = "P3Embed.of_parser_obs"
OBQ = "P3Embed.obseq_reader"


def v4_data(rname="round-3", scope=("L1", "L2", "L3"), isc=tuple(ce.INDEP)):
    rd = round_data()
    last = rd["object"]["baseline"]
    rd["object"].update({"schema": "eval-object/2", "round": rname, "protocol": "4",
                         "p3_frozen_sha256": ce.sha(open(os.path.join(OLD, ce.P3_FROZEN), "rb").read())})
    rd["audit"].update({"schema": "eval-audit/2", "round": rname})
    rd["correspondence"] = {"schema": "eval-correspondence/2", "round": rname, "note": "n", "rows": [
        {"phenomenon": "PH-01", "claim": "CL-001", "theorem": NAME, "relation": "strict", "why": "w", "ic1": "pass", "ic2": "pass",
         "parts": [{"text": "a", "by": "b"}]}]}
    st = lambda t: {"name": t, "sha256": ce.sha(ce.statement(ce.ROOT, t)[1]), "quantifiers": "q", "preserves": "p", "not_preserved": "n"}
    rd["embeddings"] = {"schema": "eval-embeddings/1", "round": rname, "note": "n", "theorems": [
        dict(st(EMB), premises=[]),
        dict(st(OBQ), premises=[{"text": "Progress M", "kind": "profile_property", "status": "unfounded"}])]}
    comp = lambda f: {"verdict": "MET", "why": "w", "strength": "existing_term",
                      "components": [{"role": "back", "term": "P3Embed.iota1", "setting": "s", "facts": [f]}]}
    term = lambda t: {"verdict": "MET", "why": "w", "strength": "existing_term", "term": t}
    obs = {"verdict": "MET", "why": "w", "strength": "existing_term", "term": "P3Core.Obs", "dimensions": ["boundary", "cardinality"]}
    norep = {"verdict": "UNKNOWN", "why": "w", "reason": "T-NO-REPRESENTATION", "strength": "no_known_representation"}
    unk = {"verdict": "UNKNOWN", "why": "w", "reason": "E-FACT", "strength": "evidence", "missing": "m"}
    noth = {"verdict": "NOT_MET", "why": "w", "reason": "T-UNPROVED", "strength": "no_indexed_theorem"}
    cat = lambda f: {"verdict": "MET", "why": "w", "category": CAT, "facts": [f]}
    na = {"verdict": "NOT_ASSESSED", "why": "w"}
    ind = [
        {"category": cat("F-001"), "description": {"verdict": "MET", "why": "w", "theorems": [NAME]},
         "component": comp("F-001"), "composition": term("P3Compose.seq"), "observation": obs},
        {"category": cat("F-002"), "description": noth, "component": comp("F-002"), "composition": norep, "observation": obs},
        {"category": unk, "description": noth, "component": unk, "composition": term("P3Compose.seq"), "observation": obs}]
    lv = lambda l, v, **k: dict({"level": l, "verdict": v, "why": "w"}, **k)
    na3 = lambda l: lv(l, "NOT_ASSESSED") if l not in scope else lv(l, "NOT_REACHED")
    levels = [
        [lv("L1", "MET", category=CAT, facts=["F-001"]), lv("L2", "MET", theorems=[NAME]), lv("L3", "MET"), na3("L4"), na3("L5")],
        [lv("L1", "MET", category=CAT, facts=["F-002"]), lv("L2", "NOT_MET", reason="T-UNPROVED", strength="no_indexed_theorem"),
         na3("L3"), na3("L4"), na3("L5")],
        [lv("L1", "UNKNOWN", reason="E-FACT", strength="evidence", missing="m"), na3("L2"), na3("L3"), na3("L4"), na3("L5")]]
    levels = [[l if l["level"] in scope else lv(l["level"], "NOT_ASSESSED") for l in row] for row in levels]
    rd["ratings"] = {"schema": "eval-ratings/4", "round": rname, "scope": list(scope), "independent_scope": list(isc),
                     "baseline": rd["ratings"]["baseline"], "benchmark": "t1", "evaluator_independence": "no", "ratings": [
        {"phenomenon": f"PH-0{i + 1}", "levels": levels[i], "sd_verdict": "not_assessed", "conditional": na,
         "independent": {k: (ind[i][k] if k in isc else na) for k in ce.INDEP}} for i in range(3)]}
    return rd


def run_v4(f=None, tamper=None, base_f=None, others=None, rname="round-3"):
    d, rd = round_base(), v4_data(rname)
    if base_f:
        base_f(d)
    if f:
        f(rd)
    with tempfile.TemporaryDirectory() as root:
        make_round(root, d, rd, rname=rname, others=others)
        if tamper:
            tamper(root)
        return ce.Checker(root, git=False).run()


def ind(i, dim, **kw):
    def f(rd):
        rd["ratings"]["ratings"][i]["independent"][dim] = kw
    return f


def crow(**kw):
    def f(rd):
        rd["correspondence"]["rows"][0].update(kw)
        for k in [k for k, v in kw.items() if v is None]:
            del rd["correspondence"]["rows"][0][k]
    return f


def audit(**kw):
    def f(rd):
        rd["audit"]["theorems"][0].update(kw)
    return f


def both(*fs):
    def f(rd):
        for g in fs:
            g(rd)
    return f


PARAM = audit(generality="parametric", satisfiable={"status": "witnessed", "ref": NAME})
V4 = [
    ("S1 分类计算作条件蕴含", both(audit(generality="classification"), crow(relation="conditional")), "（S1）"),
    ("S2 固定实例对全称主张严格蕴含", audit(generality="fixed_instance"), None),
    ("S3 严格蕴含依赖 S 类依据", both(PARAM, audit(premises=[{"text": "p", "kind": "profile_property", "status": "external_basis",
                                                          "ref": "F-001", "basis": "S"}])), "（S3）"),
    ("S3 I 类依据可以严格蕴含", both(PARAM, audit(premises=[{"text": "p", "kind": "profile_property", "status": "external_basis",
                                                         "ref": "RFC 9112", "basis": "I"}])), None),
    ("S4 严格蕴含没有分解", crow(parts=None), "（S4）"),
    ("S4 严格蕴含有未建立的合取项", crow(parts=[{"text": "a", "by": "b"}, {"text": "c"}]), "（S4）"),
    ("S4 部分对应全部建立", crow(relation="partial"), "（S4）"),
    ("S4 部分对应合法", crow(relation="partial", parts=[{"text": "a", "by": "b"}, {"text": "c"}]), None),
    ("S5 泄漏边界而 IC2 通过", audit(leak={"status": "boundary", "why": "w"}), "（S5）"),
    ("S6 条件蕴含而 IC1 失败", crow(relation="conditional", ic1="fail"), "（S6）"),
    ("S7 有前提却记 n/a", crow(ic1="n/a"), "（S7）"),
    ("S8 条件蕴含没有列出接受的前提", both(PARAM, audit(premises=[{"text": "p", "kind": "deviation", "status": "unfounded"}]),
                                     crow(relation="conditional")), "（S8）"),
    ("S8 条件蕴含合法", both(PARAM, audit(premises=[{"text": "p", "kind": "deviation", "status": "unfounded"}]),
                          crow(relation="conditional", accepted=[{"premise": "p", "facts": ["F-001"]}])), None),
    ("S8 接受的事实不属于现象", both(PARAM, audit(premises=[{"text": "p", "kind": "deviation", "status": "unfounded"}]),
                                  crow(relation="conditional", accepted=[{"premise": "p", "facts": ["F-002"]}])), "不属于该现象"),
    ("外部依据没有依据类", audit(premises=[{"text": "p", "kind": "wellformed", "status": "case", "basis": "I"}]), "依据类"),
    ("主张级缺行", lambda rd: rd["correspondence"]["rows"].clear(), "缺少 PH-01·CL-001"),
    ("v4 轮次用 v3 对应", lambda rd: rd.__setitem__("correspondence", round_data()["correspondence"] | {"round": "round-3"}), "eval-correspondence/2"),
    ("未达到没有强度", lambda rd: rd["ratings"]["ratings"][1]["levels"][1].pop("strength"), "证据强度"),
    ("强度与原因不配", lambda rd: rd["ratings"]["ratings"][1]["levels"][1].update(strength="no_category"), "只能配"),
    ("不可表达没有证明", lambda rd: rd["ratings"]["ratings"][1]["levels"][1].update(
        reason="T-INEXPRESSIBLE", strength="proven_inexpressible"), "须写明 domain"),
    ("不可表达的证明不存在", lambda rd: rd["ratings"]["ratings"][1]["levels"][1].update(
        reason="T-INEXPRESSIBLE", strength="proven_inexpressible", domain="d", observation="o", proof="Nope.nope_x"), "找不到"),
    ("范围声明不覆盖没有出处", lambda rd: rd["ratings"]["ratings"][1]["levels"][1].update(reason="M-SCOPE", strength="declared_out_of_scope"),
     "须写明 ref"),
    ("L1 与独立分类不一致", ind(0, "category", verdict="NOT_MET", why="w", reason="T-NO-CATEGORY", strength="no_category"), "判定须一致"),
    ("L3 与独立表示不一致", ind(0, "composition", verdict="UNKNOWN", why="w", reason="T-NO-REPRESENTATION",
                                  strength="no_known_representation"), "L3 与独立的 representable"),
    ("独立描述引用相关定理", lambda rd: (crow(relation="related", parts=None)(rd)), "不能支持 L2"),
    ("组件项不在冻结清单且未经嵌入", ind(0, "component", verdict="MET", why="w", strength="existing_term",
                                     components=[{"role": "b", "term": "BodyDev.be_xspec", "setting": "s", "facts": ["F-001"]}]), "须经嵌入定理"),
    ("组件经嵌入合法", ind(0, "component", verdict="MET", why="w", strength="existing_term",
                           components=[{"role": "b", "term": "BodyDev.be_xspec", "setting": "s", "facts": ["F-001"], "via": [EMB]}]), None),
    ("嵌入定理没有登记", ind(0, "component", verdict="MET", why="w", strength="existing_term",
                             components=[{"role": "b", "term": "BodyDev.be_xspec", "setting": "s", "facts": ["F-001"],
                                          "via": ["P3Embed.iota2_empty"]}]), "没有在 embeddings.json 中登记"),
    ("有未消去前提却记 existing_term", ind(0, "component", verdict="MET", why="w", strength="existing_term",
                                           components=[{"role": "b", "term": "P3Embed.iota1", "setting": "s", "facts": ["F-001"],
                                                        "via": [OBQ]}]), "强度应为 conditional"),
    ("组合项不在冻结清单", ind(0, "composition", verdict="MET", why="w", strength="existing_term", term="ConnState.route_first"),
     "不属于 P3 冻结清单"),
    ("观察没有维度", ind(0, "observation", verdict="MET", why="w", strength="existing_term", term="P3Core.Obs"), "覆盖的外部判断维度"),
    ("观察漏掉已确定的维", ind(0, "observation", verdict="MET", why="w", strength="existing_term", term="P3Core.Obs",
                                dimensions=["connection"]), "漏掉基准已确定的维"),
    ("观察包含后果维", ind(0, "observation", verdict="MET", why="w", strength="existing_term", term="P3Core.Obs",
                             dimensions=["boundary", "cardinality", "consequence"]), "后果维不在 P 的观察域中"),
    ("表示没有强度", ind(0, "observation", verdict="MET", why="w", term="P3Core.Obs", dimensions=["boundary"]), "existing_term 或 conditional"),
    ("找不到表示却记 NOT_MET", ind(1, "composition", verdict="NOT_MET", why="w", reason="T-NO-REPRESENTATION",
                                    strength="no_known_representation"), "只能配"),
    ("P3 冻结清单散列不符", lambda rd: rd["object"].update(p3_frozen_sha256="0" * 64), "P3 冻结清单的散列"),
    ("评价表示却没有嵌入登记", lambda rd: rd.pop("embeddings"), "embeddings.json"),
    ("嵌入定理散列不符", lambda rd: rd["embeddings"]["theorems"][0].update(sha256="0" * 64), "陈述散列与源码不同"),
    ("范围外维度给了判定", lambda rd: (rd["ratings"].update(independent_scope=["category", "description"])), "范围外的维度只能是 NOT_ASSESSED"),
]


def run_v4_cases():
    out = [("合法 v4 轮次", run_v4(), None)]
    for name, f, want in V4:
        if name.startswith("S2"):
            out.append((name, run_v4(f, base_f=lambda d: d["claims"]["claims"][0].update(quantifier="forall")), "（S2）"))
            out.append(("S2 固定实例对存在性主张", run_v4(f), None))
            continue
        out.append((name, run_v4(f), want))
    # 同一现象两条主张：一条严格、一条部分对应，对的关系推出为 partial
    def two(d):
        d["benchmark"]["phenomena"][0]["claims"].append("CL-009")
        d["claims"]["claims"].append({"id": "CL-009", "source": "SRC-A", "section": "Attack", "kind": "phenomenon",
                                      "quantifier": "exists", "statement": "s", "facts": ["F-001"], "phenomenon": "PH-01"})
        d["benchmark"]["denominators"] = ce.denominators(d)
    add = lambda rd: rd["correspondence"]["rows"].append(
        {"phenomenon": "PH-01", "claim": "CL-009", "theorem": NAME, "relation": "partial", "why": "w", "ic1": "pass",
         "ic2": "pass", "parts": [{"text": "a", "by": "b"}, {"text": "c"}]})
    # 基准四维都未确定时，观察的维度可以是空表
    def undet(d):
        for k in ("boundary", "cardinality"):
            d["benchmark"]["phenomena"][0]["external"][k] = {"value": "undetermined", "facts": []}
        d["benchmark"]["denominators"] = ce.denominators(d)
    empty = ind(0, "observation", verdict="MET", why="w", strength="existing_term", term="P3Core.Obs", dimensions=[])
    out.append(("四维未确定时观察维度为空", run_v4(empty, base_f=undet), None))
    out.append(("有已确定的维时观察维度不得为空", run_v4(empty), "漏掉基准已确定的维"))
    # 正文中的机器数字（EVAL-F12）
    def prose(text):
        return lambda root: open(os.path.join(root, "docs/eval-v3.md"), "a").write(text)
    out.append(("正文数字与数据一致", run_v4(tamper=prose("组件 <!-- n:independent_component.denom -->3<!-- /n -->。")), None))
    out.append(("正文数字与数据不一致", run_v4(tamper=prose("组件 <!-- n:independent_component.denom -->7<!-- /n -->。")), "数据为 3"))
    out.append(("正文引用未定义的数字", run_v4(tamper=prose("<!-- n:no.such -->1<!-- /n -->")), "未定义的数字"))
    out.append(("两条主张缺一行", run_v4(base_f=two), "缺少 PH-01·CL-009"))
    out.append(("两条主张合法", run_v4(add, base_f=two), None))
    rd = v4_data()
    add(rd)
    rel = ce.pair_relations(rd["correspondence"])
    if rel != {("PH-01", NAME): "partial"}:
        out.append(("对关系推出", [str(rel)], "partial"))
    # 继承：round-3 的 L1、L2 须与 round-2b 相同
    def inherit(edit=None):
        src = v4_data("round-2b", scope=("L1", "L2"), isc=("category", "description"))
        src.pop("embeddings")
        if edit:
            edit(src)
        return lambda rd: rd["object"].update(inherits="round-2b"), {"round-2b": src}
    f, o = inherit()
    out.append(("继承的轮次一致", run_v4(f, others=o), None))
    f, o = inherit(lambda src: src["ratings"]["ratings"][0]["levels"][0].update(why="other"))
    out.append(("继承的 L1 被改动", run_v4(f, others=o), "须与继承的轮次"))
    return out


def run_v4_metrics():
    m = ce.round_metrics(round_base(), v4_data()["ratings"], RUBRIC4)
    return {k: v["all"] for k, v in m.items()}


# --- 协议 v5：SD 一致性轮次（EVAL-IV） ---

SDPROOF = "SDConsolidate.h1_msg_boundary"


def v5_data():
    last = json.load(open(os.path.join(ce.ROOT, "evidence/eval/baseline.json")))["records"][-1]
    h = lambda f: ce.sha(open(os.path.join(OLD, f), "rb").read())
    inv = [{"name": n, "file": f, "sha256": s, "use": "definitional"} for n, f, s in ce.sd_inventory(ce.ROOT, RUBRIC5["sd"]["inventory"])]
    obj = lambda dv, **k: dict({"derivation": dv, "why": "w"}, **k)
    viol = {"value": "VIOLATION", "clause": "hopsi", "proof": [SDPROOF], "why": "w"}
    none = {"value": "NONE", "why": "w"}
    aud = lambda key, v, **k: dict({key: v, "why": "w"}, **k)
    return {
        "object": {"schema": "eval-sd-object/1", "round": "round-4", "protocol": "5",
                   "benchmark": {"version": "t1", "commit": "a" * 40},
                   "baseline": {k: last[k] for k in ("commit", "sd_fingerprint", "p3_core_sha256", "p3_statement_sha256")},
                   "p3_frozen_sha256": h(ce.P3_FROZEN), "sd_frozen_sha256": h(ce.SD_FROZEN),
                   "representation": {"round": "round-3", "commit": "b" * 40}},
        "inventory": {"schema": "eval-sd-inventory/1", "round": "round-4", "note": "n",
                      "pattern": RUBRIC5["sd"]["inventory"]["pattern"], "theorems": inv},
        "sd": {"schema": "eval-sd/1", "round": "round-4", "note": "n", "rows": [
            {"phenomenon": "PH-01", "object": obj("derived", carrier="MTSDCarrier.alphaX", instance="x", hop="h",
                                                  components=["P3Embed.iota1"]), "verdict": viol,
             "boundary": aud("manifest", "yes", facts=["F-001"]), "cardinality": aud("count_stated", "yes", direction="more")},
            {"phenomenon": "PH-02", "object": obj("encoded", carrier="SDGenericH1.h1_w", instance="SDControls.p_clte", hop="h"),
             "verdict": viol, "boundary": aud("manifest", "yes", facts=["F-002"]), "cardinality": aud("count_stated", "no")},
            {"phenomenon": "PH-03", "object": obj("none"), "verdict": none,
             "boundary": aud("manifest", "unclear"), "cardinality": aud("count_stated", "unclear")},
            {"phenomenon": "PH-04", "object": obj("none"), "verdict": none, "basis": "b"}]},
    }


def run_v5(f=None, tamper=None):
    d, rd = round_base(), v5_data()
    if f:
        f(rd)
    with tempfile.TemporaryDirectory() as root:
        make_round(root, d, rd, rname="round-4", others={"round-3": v4_data()})
        p = os.path.join(root, "evidence/eval/freeze.json")
        fz = json.load(open(p))
        for x in fz["rounds"]:
            if x["round"] == "round-3":
                x["commit"] = "b" * 40
        json.dump(fz, open(p, "w"))
        if tamper:
            tamper(root)
        return ce.Checker(root, git=False).run()


def srow(i, *path, value=None, drop=None):
    def f(rd):
        x = rd["sd"]["rows"][i]
        for k in path[:-1]:
            x = x[k]
        if drop:
            x.pop(path[-1])
        else:
            x[path[-1]] = value
    return f


def prose4(text):
    return lambda root: open(os.path.join(root, "docs/eval-v4.md"), "a").write(text)


V5 = [
    ("derived 而表示轮次的组合未达到", srow(1, "object", value={"derivation": "derived", "why": "w", "carrier": "MTSDCarrier.alphaX",
                                                         "instance": "x", "hop": "h", "components": ["P3Embed.iota1"]}),
     "component 与 composition 都为 MET"),
    ("derived 的组件不在表示中", srow(0, "object", "components", value=["P3Embed.iota2"]), "不在表示轮次"),
    ("判定引用不存在的定理", srow(0, "verdict", "proof", value=["SDConsolidate.nope"]), "找不到"),
    ("判定不经检索清单", srow(0, "verdict", "proof", value=[NAME]), "至少一条须在检索清单"),
    ("VIOLATION 没有 clause", srow(0, "verdict", "clause", drop=True), "clause 当且仅当"),
    ("NONE 带 proof", srow(2, "verdict", "proof", value=[SDPROOF]), "NONE 不登记"),
    ("没有对象却有判定", srow(2, "verdict", value={"value": "SAFE", "proof": [SDPROOF], "why": "w"}), "没有对象就没有判定值"),
    ("缺一行", lambda rd: rd["sd"]["rows"].pop(2), "须恰有一行"),
    ("未定为 yes 的边界也审计", srow(3, "boundary", value={"manifest": "no", "why": "w"}), "当且仅当外部 boundary 为 yes"),
    ("manifest 没有事实", srow(0, "boundary", "facts", drop=True), "须绑定事实"),
    ("manifest 的事实属于别的现象", srow(0, "boundary", "facts", value=["F-003"]), "不属于该现象"),
    ("已确定的数目没有审计", srow(0, "cardinality", drop=True), "cardinality 审计"),
    ("对照没有 basis", srow(3, "basis", drop=True), "basis 当且仅当"),
    ("载体不是登记的构造", srow(1, "object", "carrier", value="Foo.bar"), "carrier 须是"),
    ("对象没有写明哪一跳", srow(1, "object", "hop", drop=True), "instance 与 hop"),
    ("数目没有方向", srow(0, "cardinality", "direction", drop=True), "direction 当且仅当"),
    ("未陈述数目却有方向", srow(1, "cardinality", "direction", value="more"), "direction 当且仅当"),
    ("清单漏一条", lambda rd: rd["inventory"]["theorems"].pop(0), "没有登记"),
    ("清单散列过期", lambda rd: rd["inventory"]["theorems"][0].update(sha256="1" * 64), "散列与源码不同"),
    ("清单检索式改动", lambda rd: rd["inventory"].update(pattern="HopSI"), "检索式"),
    ("instance 条目没有 object", lambda rd: rd["inventory"]["theorems"][0].update(use="instance"), "object 当且仅当"),
    ("清单未审", lambda rd: rd["inventory"]["theorems"][0].update(use="UNREVIEWED"), "不在"),
    ("SD 冻结清单散列不同", lambda rd: rd["object"].update(sd_frozen_sha256="1" * 64), "sd_frozen_sha256"),
    ("表示轮次提交不同", lambda rd: rd["object"]["representation"].update(commit="c" * 40), "表示轮次"),
]


def run_v5_cases():
    out = [("合法 v5 轮次", run_v5(), None)]
    out += [(n, run_v5(f), w) for n, f, w in V5]
    out.append(("v5 正文数字一致", run_v5(tamper=prose4("<!-- n:boundary.comparable -->1<!-- /n --> <!-- n:cardinality.X-NO-CORRESPONDENCE -->2<!-- /n -->")), None))
    out.append(("v5 正文数字不一致", run_v5(tamper=prose4("<!-- n:boundary.agree -->2<!-- /n -->")), "数据为 1"))
    out.append(("v5 汇总块过期", run_v5(tamper=lambda root: open(os.path.join(root, "docs/eval-v4.md"), "w").write(ce.BEGIN + "x" + ce.END)), "汇总块过期"))
    n = ce.sd_numbers(round_base(), v5_data(), RUBRIC5)
    want = {"boundary.det": "3", "boundary.comparable": "1", "boundary.agree": "1", "boundary.X-ENCODED": "1",
            "boundary.X-NOT-MANIFEST": "1", "boundary.E": "1", "boundary.E_consistent": "1", "cardinality.det": "3",
            "cardinality.comparable": "1", "cardinality.agree": "1", "cardinality.X-NO-CORRESPONDENCE": "2", "direction.more": "1", "controls.boundary.det": "1",
            "controls.boundary.no": "1", "controls.boundary.X-NO-OBJECT": "1", "manifest.yes": "2", "manifest.unclear": "1",
            "count_stated.no": "1", "object.derived": "1", "verdict.VIOLATION": "2", "rows.main": "3", "rows.controls": "1"}
    bad = {k: (n.get(k), v) for k, v in want.items() if n.get(k) != v}
    if bad:
        out.append(("v5 指标", [str(bad)], "（不会出现）"))
    return out


# --- 协议 v6：对象证据状态与两类一致性（EVAL-F13–F16） ---

def v6_data():
    rd = v5_data()
    for n in rd:
        rd[n]["round"] = "round-4b"
    rd["object"].update(protocol="6", corrects="round-4")
    rd["sd"]["schema"] = "eval-sd/2"
    st = ["carrier_available", "object_instantiated", "phenomenon_matched"]
    pf = lambda v: {"value": v, "proof": [SDPROOF], "why": "w"}
    unk = {"value": "unknown", "why": "w"}
    r0, r1, r2, r3 = rd["sd"]["rows"]
    o = r0["object"]
    o.pop("components")
    o.update(states=st[:1], roles=[{"role": "back", "term": "P3Embed.iota1", "use": "used", "why": "w"}])
    o.pop("instance")
    r0["verdict"] = {"value": "NONE", "hopsi": unk, "exclusive": unk, "why": "w"}
    r1["object"].update(states=st, instance="SDControls.p_clte", match={"by": "encoding", "why": "w"})
    r1["verdict"].update(hopsi=pf("fails"), exclusive=pf("holds"))
    for r in (r2, r3):
        r["verdict"].update(hopsi=unk, exclusive=unk)
    return rd


def run_v6(f=None, tamper=None):
    d, rd = round_base(), v6_data()
    if f:
        f(rd)
    with tempfile.TemporaryDirectory() as root:
        make_round(root, d, rd, rname="round-4b", others={"round-3": v4_data(), "round-4": v5_data()})
        p = os.path.join(root, "evidence/eval/freeze.json")
        fz = json.load(open(p))
        for x in fz["rounds"]:
            if x["round"] == "round-3":
                x["commit"] = "b" * 40
        json.dump(fz, open(p, "w"))
        if tamper:
            tamper(root)
        return ce.Checker(root, git=False).run()


def instantiate(rd):
    o = rd["sd"]["rows"][0]["object"]
    o.update(states=o["states"] + ["object_instantiated"], instance="SDControls.p_cl0")


V6 = [
    ("v6 状态跳级", srow(0, "object", "states", value=["object_instantiated"]), "按次序"),
    ("v6 实例不存在", lambda rd: (instantiate(rd), rd["sd"]["rows"][0]["object"].update(instance="Foo.nope")), "object_instantiated 须以源码中存在的项"),
    ("v6 derived 由构造对应", lambda rd: (instantiate(rd), rd["sd"]["rows"][0]["object"].update(
        states=["carrier_available", "object_instantiated", "phenomenon_matched"], match={"by": "encoding", "why": "w"})),
     "derived 的对应须由定理建立"),
    ("v6 角色不齐", srow(0, "object", "roles", value=[]), "roles 须恰好覆盖"),
    ("v6 角色用了别的项", srow(0, "object", "roles", 0, "term", value="P3Embed.iota2"), "所用的项不是"),
    ("v6 encoded 缺状态", srow(1, "object", "states", value=["carrier_available"]), "由构造具备三个状态"),
    ("v6 SAFE 缺 exclusive", srow(1, "verdict", value={"value": "SAFE", "proof": [SDPROOF], "why": "w",
                                                       "hopsi": {"value": "holds", "proof": [SDPROOF], "why": "w"},
                                                       "exclusive": {"value": "unknown", "why": "w"}}), "SAFE 要求"),
    ("v6 clause 所指性质不是 fails", srow(1, "verdict", "hopsi", "value", value="holds"), "clause 所指性质"),
    ("v6 性质值没有定理", srow(1, "verdict", "exclusive", "proof", value=[]), "须有定理链"),
    ("v6 NONE 却有 fails", srow(0, "verdict", "hopsi", value={"value": "fails", "proof": [SDPROOF], "why": "w"}), "NONE 时"),
    ("v6 审计改动没有说明", srow(2, "boundary", "manifest", value="no"), "corrections"),
    ("v6 缺 corrects", lambda rd: rd["object"].pop("corrects"), "corrects"),
    ("v6 用 eval-sd/1", lambda rd: rd["sd"].update(schema="eval-sd/1"), "eval-sd/2"),
]


def run_v6_cases():
    out = [("合法 v6 轮次", run_v6(), None)]
    out += [(n, run_v6(f), w) for n, f, w in V6]
    out.append(("v6 审计改动并说明", run_v6(lambda rd: rd["sd"]["rows"][2].update(
        boundary={"manifest": "no", "why": "w"}, corrections="c")), None))
    n = ce.sd_numbers(round_base(), v6_data(), RUBRIC6)
    want = {"boundary_property.det": "3", "boundary_property.comparable": "0", "boundary_property.X-NOT-INSTANTIATED": "1",
            "boundary_property.X-ENCODED": "1", "boundary_property.E": "1", "boundary_property.E_K2": "1",
            "boundary_full.E_consistent": "1", "cardinality.X-NOT-INSTANTIATED": "1", "cardinality.X-NO-CORRESPONDENCE": "2",
            "controls.boundary_full.no": "1", "controls.boundary_full.X-NO-OBJECT": "1",
            "state.carrier_available": "2", "state.phenomenon_matched": "1", "hopsi.fails": "1", "exclusive.holds": "1"}
    bad = {k: (n.get(k), v) for k, v in want.items() if n.get(k) != v}
    if bad:
        out.append(("v6 指标", [str(bad)], "（不会出现）"))
    # E 级缺少 K2：encoded 行的 manifest 改为 no
    rd = v6_data()
    rd["sd"]["rows"][1]["boundary"] = {"manifest": "no", "why": "w"}
    n = ce.sd_numbers(round_base(), rd, RUBRIC6)
    if (n["boundary_property.E_K2"], n["boundary_property.E_noK2"]) != ("0", "1"):
        out.append(("v6 E 级分层", [str((n["boundary_property.E_K2"], n["boundary_property.E_noK2"]))], "（不会出现）"))
    return out


def v7_data():
    rd = {k: copy.deepcopy(v) for k, v in v6_data().items() if k == "object"}
    o = rd["object"]
    for k in ("corrects", "representation"):
        o.pop(k, None)
    o.update(schema="eval-indep-object/1", round="round-5", protocol="7",
             representation={"round": "round-3", "commit": "b" * 40}, sd={"round": "round-4b", "commit": "c" * 40},
             correspondence={"round": "round-3", "commit": "b" * 40})
    M = lambda kind="not_found": {"status": "missing", "kind": kind, "why": "w"}
    est = lambda *r, **k: dict({"status": "established", "refs": list(r), "why": "w"}, **k)
    rd["joint"] = {"schema": "eval-joint/1", "round": "round-5", "rows": [
        {"phenomenon": "PH-01", "carrier": est("P3Compose.seq"), "object": M(), "correspondence": M(), "verdict": M()},
        {"phenomenon": "PH-02", "carrier": est("SDGenericH1.h1_r"),
         "object": {"status": "encoded", "refs": ["SDControls.p_clte"], "why": "w"},
         "correspondence": {"status": "encoding", "refs": ["SDControls.p_clte"], "why": "w"},
         "verdict": est(SDPROOF, criterion="SD")},
        {"phenomenon": "PH-03", "carrier": est("P3Compose.seq"), "object": M(), "correspondence": M(), "verdict": M()},
        {"phenomenon": "PH-04", "carrier": M(), "object": M(), "correspondence": M(), "verdict": M()}]}
    rd["basis"] = {"schema": "eval-basis/1", "round": "round-5", "rows": [
        {"id": "PR-01", "subject": {"theorem": NAME, "premise": "1"}, "text": "p", "facts": [{"id": "F-001", "fit": "covers"}],
         "basis": "O", "why": "w"},
        {"id": "PR-02", "subject": {"phenomenon": "PH-01", "role": "back", "term": "P3Embed.iota1"}, "text": "s",
         "facts": [], "standard": "RFC 9112 §6.3", "basis": "I", "why": "w"},
        {"id": "PR-03", "subject": {"phenomenon": "PH-02", "role": "back", "term": "P3Embed.iota1"}, "text": "s",
         "facts": [{"id": "F-002", "fit": "partial", "why": "w"}], "basis": "none", "why": "w"}]}
    rd["derivations"] = {"schema": "eval-derivation/1", "round": "round-5", "rows": [
        {"phenomenon": "PH-01", "claim": "CL-001", "theorem": NAME, "premises": ["PR-01"], "conclusion": "c",
         "implication": "PR-01 ⇒ Q", "checked": NAME, "covers": [{"text": "a", "by": "b"}],
         "criterion": {"value": "SD", "refs": [SDPROOF], "why": "w"}, "quantifier": {"value": "ok", "why": "w"}}]}
    rd["theorems"] = {"schema": "eval-indep-theorem/1", "round": "round-5", "rows": [
        {"name": NAME, "generality": "universal", "leak": {"value": "none", "why": "w"},
         "specialization": {"definition": "none", "instance": "none", "why": "w"},
         "satisfiable": {"value": "formally_satisfiable", "witness": NAME, "why": "w"}}]}
    rd["general"] = {"schema": "eval-general/1", "round": "round-5", "rows": []}
    return rd


def run_v7(f=None, tamper=None):
    d, rd = round_base(), v7_data()
    if f:
        f(rd)
    with tempfile.TemporaryDirectory() as root:
        make_round(root, d, rd, rname="round-5", others={"round-3": v4_data(), "round-4": v5_data(), "round-4b": v6_data()})
        p = os.path.join(root, "evidence/eval/freeze.json")
        fz = json.load(open(p))
        for x in fz["rounds"]:
            x["commit"] = {"round-3": "b" * 40, "round-4b": "c" * 40}.get(x["round"], x["commit"])
        json.dump(fz, open(p, "w"))
        try:
            block = ce.indep_summary(d, rd, RUBRIC7, ce.indep_ctx(root, rd["object"]))
        except Exception:
            block = ""
        open(os.path.join(root, ce.ROUND_REPORTS["round-5"]), "w").write(ce.BEGIN + block + ce.END)
        if tamper:
            tamper(root)
        return [e for e in ce.Checker(root, git=False).run() if not e.startswith("round-4")]


def jrow(i, part, value):
    def f(rd):
        rd["joint"]["rows"][i][part] = value
    return f


def path7(name, i, *path, value=None, drop=False):
    def f(rd):
        x = rd[name]["rows"][i]
        for k in path[:-1]:
            x = x[k]
        if drop:
            x.pop(path[-1])
        else:
            x[path[-1]] = value
    return f


V7 = [
    ("v7 联合表示跳过缺失部分", jrow(3, "object", {"status": "established", "refs": ["Llhttp.ll_req"], "why": "w"}), "按次序"),
    ("v7 proved_limit 没有定理", jrow(0, "object", {"status": "missing", "kind": "proved_limit", "why": "w"}), "proved_limit 须引用"),
    ("v7 scope 没有 M-SCOPE", jrow(0, "object", {"status": "missing", "kind": "scope", "why": "w"}), "kind = scope"),
    ("v7 载体不是组合项", jrow(0, "carrier", {"status": "established", "refs": ["SDGenericH1.h1_r"], "why": "w"}), "载体登记该组合项"),
    ("v7 encoded 由定理对应", jrow(1, "correspondence", {"status": "theorem", "refs": ["SDControls.p_clte"], "why": "w"}),
     "只能是 encoding"),
    ("v7 引用不存在", jrow(1, "object", {"status": "encoded", "refs": ["Foo.nope"], "why": "w"}), "找不到"),
    ("v7 SD 判定越过 round-4b", lambda rd: rd["joint"]["rows"][0].update(
        object={"status": "established", "refs": ["Llhttp.ll_req"], "why": "w"},
        correspondence={"status": "theorem", "refs": [NAME], "why": "w"},
        verdict={"status": "established", "refs": [SDPROOF], "criterion": "SD", "why": "w"}), "SD 判定不能记为成立"),
    ("v7 依据类与事实不符", path7("basis", 0, "basis", value="I"), "依据登记为"),
    ("v7 前提文字不同", path7("basis", 0, "text", value="q"), "前提文字"),
    ("v7 组件没有登记依据", lambda rd: rd["basis"]["rows"].pop(2), "没有登记依据"),
    ("v7 多出推导行", lambda rd: rd["derivations"]["rows"].append(dict(rd["derivations"]["rows"][0], phenomenon="PH-02")),
     "不是 round-2b"),
    ("v7 covers 不同", path7("derivations", 0, "covers", value=[{"text": "x", "by": "b"}]), "covers 须与"),
    ("v7 蕴含式缺前提", path7("derivations", 0, "implication", value="⇒ Q"), "蕴含式没有写出"),
    ("v7 criterion 没有 refs", path7("derivations", 0, "criterion", value={"value": "SD", "why": "w"}), "须写 refs"),
    ("v7 一般性改动没有说明", path7("theorems", 0, "generality", value="parametric"), "须写 corrections"),
    ("v7 vacuous 没有定理", path7("theorems", 0, "satisfiable", value={"value": "vacuous", "why": "w"}), "vacuous 须引用"),
    ("v7 来源特化没有提交", path7("theorems", 0, "specialization", "definition", value="introduced_for_source"), "commit 当且仅当"),
    ("v7 不是一般主张", lambda rd: rd["general"]["rows"].append(
        {"claim": "CL-001", "reading": {"direction": "definition", "text": "t"}, "status": "not_found", "why": "w"}), "不是一般主张"),
]


def run_v7_cases():
    out = [("合法 v7 轮次", run_v7(), None)]
    out += [(n, run_v7(f), w) for n, f, w in V7]
    out.append(("v7 汇总块过期", run_v7(tamper=lambda root: open(os.path.join(root, "docs/eval-v5.md"), "w").write(
        ce.BEGIN + "x" + ce.END)), "汇总块过期"))
    def prose(text):
        def t(root):
            p = os.path.join(root, "docs/eval-v5.md")
            open(p, "a").write(text)
        return t
    out.append(("v7 正文数字一致", run_v7(tamper=prose("<!-- n:main.conditional -->1<!-- /n -->")), None))
    out.append(("v7 正文数字不一致", run_v7(tamper=prose("<!-- n:main.conditional -->2<!-- /n -->")), "数据为 1"))
    with tempfile.TemporaryDirectory() as root:
        make_round(root, round_base(), v7_data(), rname="round-5",
                   others={"round-3": v4_data(), "round-4": v5_data(), "round-4b": v6_data()})
        ctx = ce.indep_ctx(root, v7_data()["object"])
        d = round_base()
        n = ce.indep_counts(d, v7_data(), RUBRIC7, ctx)
        want = {"joint.encoded": 1, "joint.stop.object": 2, "joint.joint": 0, "basis.premise.O": 1, "basis.component.I": 1,
                "basis.component.none": 1, "main.conditional": 1, "main.independent": 0, "main.fail.V-OUTCOME": 1,
                "main.l4_ind.V-OUTCOME": 1, "main.l4_ind.V-NO-DERIVATION": 2, "main.l4_cont.V-L3": 2,
                "main.l5_ind.V5-NO-INSTANCE": 1, "premise_independence.fail": 1, "control.l4_ind.V-NO-DERIVATION": 1}
        bad = {k: (n.get(k), v) for k, v in want.items() if n.get(k) != v}
        # 依据改为标准文本、写出实例后：独立解释、L4 与 L5 两套统计成立
        rd = v7_data()
        rd["basis"]["rows"][0].update(facts=[], standard="RFC 9112 §6.3", basis="I")
        rd["derivations"]["rows"][0]["instance"] = NAME
        n = ce.indep_counts(d, rd, RUBRIC7, ctx)
        want2 = {"main.independent": 1, "main.l4_ind.MET": 1, "main.l4_cont.MET": 1, "main.l5_ind.MET": 1, "main.l5_cont.MET": 1}
        bad.update({k: (n.get(k), v) for k, v in want2.items() if n.get(k) != v})
        if bad:
            out.append(("v7 指标", [str(bad)], "（不会出现）"))
    return out


def run_v8(f=None, report=None):
    """协议 v8：在仓库的真实 round-6 数据上直接调用 check_round_final，f 修改数据，report 修改报告文本。"""
    c = ce.Checker(git=False)
    for n in ("benchmark", "claims", "evidence", "sources", "baseline"):
        c.d[n] = c.load(n)
    rd = {n: json.load(open(c.path("evidence", "eval", "round-6", n + ".json"), encoding="utf-8")) for n in ce.ROUND_DATA_FINAL}
    if f:
        f(rd)
    if report is not None:
        rep = c.path(ce.ROUND_REPORTS["round-6"])
        old = open(rep, encoding="utf-8").read()
        with tempfile.TemporaryDirectory() as tmp:
            shutil.copytree(c.path("evidence"), os.path.join(tmp, "evidence"))
            shutil.copytree(c.path("docs"), os.path.join(tmp, "docs"))
            shutil.copytree(c.path("theories"), os.path.join(tmp, "theories")) if os.path.isdir(c.path("theories")) else None
            c.root = tmp
            open(c.path(ce.ROUND_REPORTS["round-6"]), "w", encoding="utf-8").write(report(old))
            c.check_round_final("round-6", rd, 8)
        return c.errors
    c.check_round_final("round-6", rd, 8)
    return c.errors


def run_v8_cases():
    if not os.path.isdir(os.path.join(ce.ROOT, "evidence", "eval", "round-6")):
        return []

    def rows(name, i, **kw):
        def f(rd):
            rd[name]["rows"][i].update(kw)
        return f

    def drop(name, i):
        return lambda rd: rd[name]["rows"].pop(i)

    def dup(name, i):
        return lambda rd: rd[name]["rows"].append(copy.deepcopy(rd[name]["rows"][i]))

    def ib(pid, **kw):
        def f(rd):
            next(x for x in rd["ibasis"]["rows"] if x["id"] == pid).update(kw)
        return f

    out = [("v8 合法", run_v8(), None),
           ("v8 缺 I 类依据行", run_v8(drop("ibasis", 0)), "须恰有一行"),
           ("v8 非 I 类依据", run_v8(lambda rd: rd["ibasis"]["rows"].append({"id": "PR-01", "scope": "I-FORMAL", "quantifier": "match", "why": "x"})), "不是 I 类依据"),
           ("v8 I-NORMATIVE 没有标准", run_v8(ib("PR-17", scope="I-NORMATIVE")), "须以标准文本为依据"),
           ("v8 I-FORMAL 没有定理", run_v8(ib("PR-15", scope="I-FORMAL")), "须以已有定理"),
           ("v8 I-INSTANCE 没有覆盖事实", run_v8(ib("PR-15", scope="I-INSTANCE")), "须有覆盖的事实"),
           ("v8 推导缺行", run_v8(drop("splits", 0)), "须恰有一行"),
           ("v8 推导重复", run_v8(dup("splits", 0)), "须恰有一行"),
           ("v8 推导前提不符", run_v8(rows("splits", 0, accepted=["PR-14"])), "accepted 须是"),
           ("v8 推导不存在", run_v8(rows("splits", 0, theorem="X.y")), "不是 round-5 的推导行"),
           ("v8 检查缺事实", run_v8(rows("checks", 0, status="confirmed_source_example")), "facts 当且仅当"),
           ("v8 检查多事实", run_v8(rows("checks", 0, facts=["F-001"])), "facts 当且仅当"),
           ("v8 检查重复", run_v8(dup("checks", 0)), "须恰有一行"),
           ("v8 更正对象错", run_v8(lambda rd: rd["object"].update(corrects="round-4b")), "corrects 须是"),
           ("v8 轮次错", run_v8(lambda rd: rd["object"]["sd"].update(round="round-4")), "须是已锚定的协议 v6 轮次"),
           ("v8 汇总块过期", run_v8(report=lambda t: t.replace("| S0 |", "| S9 |", 1)), "汇总块过期"),
           ("v8 正文数字", run_v8(report=lambda t: t.replace("<!-- n:proved -->0<!-- /n -->", "<!-- n:proved -->3<!-- /n -->", 1)), "正文的 proved")]
    c = ce.Checker(git=False)
    for n in ("benchmark", "claims", "evidence", "sources", "baseline"):
        c.d[n] = c.load(n)
    rd = {n: json.load(open(c.path("evidence", "eval", "round-6", n + ".json"), encoding="utf-8")) for n in ce.ROUND_DATA_FINAL}
    rub = c.load("rubric", 8)
    ctx = ce.final_ctx(c.root, rd["object"])
    n = ce.final_counts(c.d, rd, rub, ctx, c.root)
    got = {k: n[k] for k in ("main.joint", "main.judged", "sens.S1.l4", "sens.S4.l4", "proved")}
    want = {"main.joint": 1, "main.judged": 0, "sens.S1.l4": 2, "sens.S4.l4": 0, "proved": 0}
    out.append(("v8 计数", [] if got == want else [f"计数 {got}"], None))
    return out


def main():
    fails = []

    def expect(name, errs, want):
        ok = any(want in e for e in errs) if want else not errs
        if not ok:
            fails.append(f"{name}: 期望 {want!r}，得到 {errs[:3]}")

    expect("合成基准", run(base()), None)
    expect("只有协议", run({}), None)
    for name, f, want in BAD:
        expect(name, run(mut(f)(base())), want)
    for name, f, want in TAMPER:
        expect(name, run(base(), tamper=f), want)
    expect("EVAL-I 出现评分", run(base(), ratings=rating()), "不允许评分文件")
    expect("合法评分", run(base(), ratings=rating(), opened=True), None)
    for name, f, want in RATE:
        r = copy.deepcopy(rating())
        f(r)
        expect(name, run(base(), ratings=r, opened=True), want)
    expect("合法评价轮次", run_round(), None)
    for name, f, want in ROUND:
        expect(name, run_round(f), want)
    expect("轮次没有登记冻结", run_round(register=False), "rounds 没有登记")
    expect("轮次报告过期", run_round(tamper=lambda root: open(os.path.join(root, "docs/eval-v2.md"), "w").write(ce.BEGIN + "x" + ce.END)), "汇总块过期")
    rm = run_round_metrics()
    if rm != {"taxonomic_coverage": (2, 3, 3), "descriptive_coverage": (1, 2, 3)}:
        fails.append(f"轮次指标: {rm}")
    v4c = run_v4_cases()
    for name, errs, want in v4c:
        expect(name, errs, want)
    vm = run_v4_metrics()
    want4 = {"taxonomic_coverage": (2, 3, 3), "descriptive_coverage": (1, 2, 3), "profile_expressiveness": (1, 2, 3),
             "independent_category": (2, 3, 3), "independent_description": (1, 1, 3), "independent_representable": (1, 2, 3),
             "independent_component": (2, 3, 3), "independent_composition": (2, 2, 3), "independent_observation": (3, 3, 3)}
    if vm != want4:
        fails.append(f"v4 指标: {vm}")
    v5c = run_v5_cases() + run_v6_cases() + run_v7_cases() + run_v8_cases()
    for name, errs, want in v5c:
        expect(name, errs, want)
    hist = history_cases()
    for name, errs, want in hist:
        expect(name, errs, want)

    # 指标：三个现象，等级 4、2、1；一个对照只进一致率
    got = ce.metrics(base(), rating(), RUBRIC)
    want = {"taxonomic_coverage": (3, 3, 3), "profile_expressiveness": (1, 2, 3), "independent_derivation": (1, 2, 3),
            "conditional_derivation": (1, 3), "general_theorem": (0, 1, 3), "sd_agreement.boundary": (2, 3, 4),
            "sd_agreement.cardinality": (1, 2, 3), "evidence_shortfall": (1, 3), "theory_shortfall": (0, 3), "model_scope": (1, 3)}
    if got != want:
        fails.append(f"指标: {got}")
    if got["independent_derivation"][0] + got["evidence_shortfall"][0] + got["theory_shortfall"][0] + got["model_scope"][0] != 3:
        fails.append("四部分之和不等于 D")
    for f in fails:
        print("FAIL", f)
    print(f"{2 + len(BAD) + len(TAMPER) + 2 + len(RATE) + len(hist) + 1 + len(ROUND) + 4 + len(v4c) + len(v5c) + 1 - len(fails)} 项通过，{len(fails)} 项失败")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
