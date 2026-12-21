#!/usr/bin/env python3
"""AR01: inventory of the existing proof-asset indexes (docs/ar-i.md §1).

Lists every index, freeze file, evidence file and audit manifest that names
Rocq results, how many results each names, what it records about them
(statement text, hash, status, level), and where the same result is
recorded more than once.  The registry (registry/assets.json) is reported
as one more index, so the overlap it adds is visible too.

Read-only; prints markdown.  usage: ar-audit.py [--root DIR]
"""
import argparse, glob, json, os, re

NAME = re.compile(r"\b([A-Z][A-Za-z0-9_]*\.[A-Za-z_][A-Za-z0-9_']*)\b")

# (path or glob, kind, what it records)
INDEXES = [
    ("docs/theorems.md", "人工索引", "名字、结论摘要、条件"),
    ("docs/results.md", "人工索引（生成区域）", "名字、陈述（coq 代码块由 check-readme-theorems.py 核对）"),
    ("docs/es-v1-freeze.txt", "冻结清单", "完整打印陈述与 sha256"),
    ("docs/inv-v1-freeze.txt", "冻结清单", "完整打印陈述与 sha256"),
    ("docs/il-v1-freeze.txt", "冻结清单", "完整打印陈述与 sha256"),
    ("docs/ps-ii-freeze.txt", "冻结清单", "完整打印陈述与 sha256"),
    ("docs/ps-iii-freeze.txt", "冻结清单", "完整打印陈述与 sha256"),
    ("docs/ip-v1-freeze.txt", "冻结清单", "文件哈希与结果名"),
    ("docs/profile-v1-freeze.txt", "冻结清单", "文件与接口哈希"),
    ("docs/profile-v2-freeze.txt", "冻结清单", "文件与接口哈希"),
    ("docs/smuggling-candidates-frozen.txt", "冻结清单", "SD 候选定义的打印文本与 sha256"),
    ("docs/e2e-statements.txt", "陈述快照", "打印陈述"),
    ("docs/legacy-statements.txt", "陈述快照", "打印陈述"),
    ("scripts/assurance-manifest.txt", "审计清单", "名字（Print Assumptions）"),
    ("scripts/e2e-manifest.txt", "审计清单", "名字（Print Assumptions）"),
    ("scripts/legacy-proof-manifest.txt", "审计清单", "名字、A–D 分类、13 列审计属性"),
    ("scripts/check-assumptions.sh", "审计脚本", "Print Assumptions 名单"),
    ("docs/impl-closure-map.tsv", "映射表", "C 函数 → VST → 桥接 → 模型、link 等级"),
    ("docs/smuggling-evidence-levels.md", "证据等级", "SD-L L0–L7"),
    ("docs/assurance.md", "证据等级", "ASSURE-L L1–L4"),
    ("docs/trusted-base.md", "前提分类", "Proved/Model/External/Unresolved"),
    ("evidence/ev/theorems.json", "EV 证据", "范围、量词、前提、结论、不说什么、覆盖前提"),
    ("evidence/ev/remediation.json", "EV 证据", "R1–R4 状态"),
    ("evidence/ev/implementation-2.json", "EV 证据", "实现层评级、R3a–R3d"),
    ("evidence/ev/statements-6.json", "EV 证据", "主张与定理逐条核对"),
    ("evidence/ev/term-deps.json", "EV 证据", "证明项依赖"),
    ("registry/assets.json", "AR 登记（本阶段）", "全部维度；陈述由校验器从源码重算"),
]


def declared(root):
    names = set()
    for f in glob.glob(os.path.join(root, "theories", "*.v")) + glob.glob(os.path.join(root, "implementations", "nginx", "bridge", "*.v")):
        m = os.path.splitext(os.path.basename(f))[0]
        with open(f, encoding="utf-8") as fh:
            for n in re.findall(r"^\s*(?:Theorem|Lemma|Corollary|Example|Definition|Fixpoint|Inductive|Record)\s+([A-Za-z_][A-Za-z0-9_']*)", fh.read(), re.M):
                names.add(f"{m}.{n}")
    return names


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")))
    a = ap.parse_args()
    decl = declared(a.root)
    found = {}
    print("| 索引 | 类型 | 记录内容 | 提到的源码声明数 |")
    print("| --- | --- | --- | ---: |")
    for path, kind, what in INDEXES:
        p = os.path.join(a.root, path)
        if not os.path.isfile(p):
            print(f"| `{path}` | {kind} | （缺失） | – |")
            continue
        with open(p, encoding="utf-8") as fh:
            t = fh.read()
        if path == "scripts/check-assumptions.sh":
            t = "\n".join(re.findall(r"^Print Assumptions (\S+)\.$", t, re.M))
        ns = {n for n in NAME.findall(t) if n in decl}
        if path == "registry/assets.json":
            ns = {".".join(e["qualified_name"].split(".")[1:]) for e in json.loads(t)["entries"]}
        found[path] = ns
        print(f"| `{path}` | {kind} | {what} | {len(ns)} |")
    allnames = set().union(*found.values()) if found else set()
    multi = {n: [p for p in found if n in found[p]] for n in allnames}
    hist = {}
    for n, ps in multi.items():
        k = len([p for p in ps if p != "registry/assets.json"])
        hist[k] = hist.get(k, 0) + 1
    print()
    print(f"源码中可引用的声明（Theorem/Lemma/Corollary/Example/Definition/Fixpoint/Inductive/Record）：{len(decl)}；被至少一个索引提到：{len(allnames)}。\n")
    print("| 被几个既有索引提到 | 声明数 |")
    print("| ---: | ---: |")
    for k in sorted(hist):
        print(f"| {k} | {hist[k]} |")
    reg = found.get("registry/assets.json", set())
    if reg:
        print("\n试点条目在既有索引中的出现次数（AR 登记以引用复用这些记录，不复制其内容）：\n")
        print("| 条目 | 既有索引 |")
        print("| --- | --- |")
        for n in sorted(reg):
            ps = [p for p in multi.get(n, []) if p != "registry/assets.json"]
            print(f"| `{n}` | {len(ps)}：{'、'.join('`' + os.path.basename(p) + '`' for p in ps) or '—'} |")
    return 0


if __name__ == "__main__":
    main()
