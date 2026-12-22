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
        os.symlink(os.path.join(ce.ROOT, "theories"), os.path.join(root, "theories"))
    for f in ce.PROTOCOL_FILES + ["docs/p3-v3-frozen.txt", "docs/smuggling-core-v1.md", "evidence/eval/baseline.json"]:
        shutil.copy(os.path.join(ce.ROOT, f), os.path.join(root, f))
    for n in ce.DATA:
        if n in d:
            json.dump(d[n], open(os.path.join(root, "evidence/eval", n + ".json"), "w"), ensure_ascii=False)
    files = {f: ce.sha(open(os.path.join(root, f), "rb").read())
             for f in ce.PROTOCOL_FILES + ce.BENCH_FILES if os.path.isfile(os.path.join(root, f))}
    fz = {"schema": "eval-freeze/2", "files": files,
          "protocols": protocols or {str(v): "0" * 40 for v in ce.PROTOCOLS}, "benchmarks": []}
    if "benchmark" in d:
        fz["benchmarks"] = [{"version": "t1", "protocol": max(ce.PROTOCOLS), "files": ce.BENCH_FILES, "commit": bench_commit}]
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


RUBRIC = json.load(open(os.path.join(ce.ROOT, ce.PROTOCOLS[max(ce.PROTOCOLS)][1])))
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
    print(f"{2 + len(BAD) + len(TAMPER) + 2 + len(RATE) + len(hist) + 1 - len(fails)} 项通过，{len(fails)} 项失败")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
