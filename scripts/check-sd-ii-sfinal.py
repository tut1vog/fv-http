#!/usr/bin/env python3
"""SD-II-S-FINAL report (docs/sd-ii-sfinal.md): the counts it states, recomputed from evidence/sd-ii-s/s3.json.

  python3 scripts/check-sd-ii-sfinal.py

Checked: the 20 working units split 12 strict / 8 conditional and every conditional unit of the working set
has a row with its cause (evidence, observation, definition, proof); Kettle 24 splits 9 strict / 8 conditional
/ 7 not excluded; the three-candidate table (SD 1.0, DCore v0.3 at Q, HCC v1) carries the numbers recomputed
from the 47-unit table; the overlap with SD 1.0; every qualified theorem the report names in the modules of
this stage (SFinal, SHist1-3, SHist*Ex, HCCv1, HCCv1Ex) is defined; every SF task has a status.
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
DOC = "docs/sd-ii-sfinal.md"
J = "evidence/sd-ii-s/s3.json"
MODS = ("SFinal", "SHist1", "SHist2", "SHist3", "SHist1Ex", "SHist2Ex", "SHist3Ex", "HCCv1", "HCCv1Ex")
CAUSES = ("证据缺失", "观察不足", "定义不足", "证明不足")


def defined(root, mod, n):
    txt = open(os.path.join(root, f"theories/{mod}.v"), encoding="utf-8").read()
    return re.search(rf"^\s*(?:Theorem|Lemma|Corollary|Definition|Example)\s+{re.escape(n)}\b", txt, re.M) is not None


def check(root=ROOT):
    errs = []; err = errs.append
    o = json.load(open(os.path.join(root, J), encoding="utf-8"))
    doc = open(os.path.join(root, DOC), encoding="utf-8").read()
    T = {r["id"]: r for r in o["table47"]}
    hp = o["h_proto"]
    st = [i for i in hp if T[i]["hcc"] == "strict"]; co = [i for i in hp if T[i]["hcc"] == "conditional"]
    if (len(st), len(co)) != (12, 8): err(f"working set: {len(st)} strict, {len(co)} conditional")
    if "严格 12 项，条件 8 项" not in doc: err("report: working-set counts")
    for i in co:
        m = re.search(rf"^\| {i} \| 条件 \|.*\| ([^|]+) \|$", doc, re.M)
        if not m or not any(c in m.group(1) for c in CAUSES): err(f"report: {i} without its cause")
    k = [r for r in T.values() if r["kettle"]]
    ks = sum(r["hcc"] == "strict" for r in k); kc = sum(r["hcc"] == "conditional" for r in k)
    if (ks, kc, len(k) - ks - kc) != (9, 8, 7): err("Kettle 24 split")
    if f"严格 {ks} 项，条件 {kc} 项" not in doc or f"不能排除 {len(k) - ks - kc} 项" not in doc: err("report: Kettle 24 counts")
    def cnt(f): return sum(1 for r in T.values() if f(r)), sum(1 for r in T.values() if r["kettle"] and f(r))
    q = set(o["dcore_baseline"]["Q"]["strict"])
    rows = {"SD 1.0 定义层面推出": cnt(lambda r: r["sd10"] == "ENTAILED"),
            "DCore v0.3 严格（Q 阶段，主要比较）": cnt(lambda r: r["id"] in q),
            "DCore v0.3 严格或定义层面": cnt(lambda r: r["v03"] in ("strict", "definition")),
            "HCC v1 严格": cnt(lambda r: r["hcc"] == "strict"),
            "HCC v1 严格或条件": cnt(lambda r: r["hcc"] in ("strict", "conditional"))}
    for label, (a, b) in rows.items():
        if f"| {label} | {a} | {b} |" not in doc: err(f"report: row {label} is not {a} / {b}")
    e = [r for r in T.values() if r["sd10"] == "ENTAILED"]
    es = sum(r["hcc"] == "strict" for r in e); ec = sum(r["hcc"] == "conditional" for r in e)
    new = sum(r["hcc"] == "strict" and r["sd10"] != "ENTAILED" for r in T.values())
    if f"HCC v1 严格 {es} 项、条件 {ec} 项" not in doc or f"有 {new} 项不在 SD 1.0 的推出之列" not in doc: err("report: overlap with SD 1.0")
    for mod, n in re.findall(rf"`({'|'.join(MODS)})\.(\w+)`", doc):
        if not defined(root, mod, n): err(f"{mod}.{n} not defined")
    for m in re.finditer(r"^\| (SF-\d+) \|.*\| ([^|]*) \|$", doc, re.M):
        if m.group(2).strip() == "OPEN" or "进行中" in m.group(2): err(f"{m.group(1)} still open")
    return errs


if __name__ == "__main__":
    e = check()
    for m in e: print("error:", m)
    if e: sys.exit(1)
    print("ok: SD-II-S-FINAL report consistent")
