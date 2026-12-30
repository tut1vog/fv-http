#!/usr/bin/env python3
"""SD-2.0-X-A: the register of past mechanisms (evidence/sd2-xa/units.json).

  python3 scripts/check-sd2-xa.py            check
  python3 scripts/check-sd2-xa.py --write    write the tables of docs/sd2-x-a.md and docs/sd2-x-a-report.md anew

Four things are recorded of a unit, none by another: D, whether it is a desync
by its sources; H, how well they bear it; E, how much of it an execution of
HF-X has; V, what the core says.  What they come to (TP, FP, TN, FN, OPEN,
N/A) is computed here and is not in the register.  Any D goes with any V: a
D- with V+ is an FP and is counted, not refused.

Checked: the 47 units are those of the frozen benchmark, and Kettle's 24 are both
the listed ones (evidence/sd2-xa/kettle.json) and those whose frozen claims cite his four main papers; each
fact exists and belongs to its unit (those that evidence/sd2-xa/supplement.json
adds to the frozen ones too); the basis of a D names facts of the unit
and nothing of the candidate; a D+ says which clause of the definition it meets,
and by which facts, so that no unknown origin passes for a wrong one; a V+ or V- names theorems, an E1 or E2 an
execution, each with its type fixed in theories/TRHistLock.v, whose hash is in
the register (the build checks the types), and each such theorem l_x has its
counterpart l_x_d there, on the definition of a desync, which does not know the core; an E1 says what it lost; the
tables of the report are those computed."""
import hashlib, json, re, sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOC = "docs/sd2-x-a.md"
FINAL = "docs/sd2-x-a-report.md"   # repeats some of the tables
OUT = {"PH-45", "PH-47", "PH-48"}          # not of the 47: other subjects
CONTROLS = {"PH-49", "PH-50", "PH-51", "PH-52"}
KETTLE = {"SRC-K2019", "SRC-K2021", "SRC-K2022", "SRC-K2025"}      # his four main papers
KEYS = {"id", "title", "kettle", "family", "history", "D", "H", "E", "V", "stages", "note"}
DS, HS, ES, VS = ("D+", "D-", "D?", "OUT"), ("H3", "H2", "H1", "H0"), ("E3", "E2", "E1", "E0", "E?", "N/A"), ("V+", "V-", "V?", "N/A")
RESULTS = ("TP", "FN", "FP", "TN", "OPEN", "N/A")
# The clauses of the definition of a desync (docs/sd2-desync.md) and the class each belongs to.
CLAUSES = {**dict.fromkeys(("DM_inside", "DM_across", "DM_short", "DM_long", "DM_cut"), "D_message"), "D_consumption": "D_consumption",
           **dict.fromkeys(("DA_other", "DA_none", "DA_passed", "DA_own", "DA_passed_none"), "D_attribution"), "D_state": "D_state"}
SAYS = {"DM_inside": "从报文中间开始另一条", "DM_across": "把下一条连进来", "DM_short": "提前当作结束", "DM_long": "越过结束", "DM_cut": "把放弃的当作完整",
        "D_consumption": "一个请求的响应的内容归入另一个", "DA_other": "为别的请求产生的响应用作答复"}
CANDIDATE = re.compile(r"\bCore\b|核心|候选|TR[A-Z]\w+|\bSD\b|\bV[+-]")


def load(p):
    return json.loads((ROOT / p).read_text(encoding="utf-8"))


def result(d, e, v):
    """What a judgement of the sources and one of the core come to."""
    if d == "OUT" or e in ("E0", "N/A") or v == "N/A":
        return "N/A"
    if d == "D?" or v == "V?" or e == "E?":
        return "OPEN"
    return {("D+", "V+"): "TP", ("D+", "V-"): "FN", ("D-", "V+"): "FP", ("D-", "V-"): "TN"}[d, v]


def of(u):
    return result(u["D"]["verdict"], u["E"]["level"], u["V"]["verdict"])


def joint(xs):
    return "、".join(xs)


def tables(reg):
    """Every table of the report that is counted."""
    us = reg["units"]
    fams = reg["families"]
    k = [u for u in us if u["kettle"]]
    n = lambda l, f: sum(1 for u in l if f(u))
    t = {}
    t["matrix"] = ["| 结果 | 全部 47 | Kettle 24 | 独立机制 |", "| --- | ---: | ---: | ---: |"] + [
        f"| {r} | {n(us, lambda u: of(u) == r)} | {n(k, lambda u: of(u) == r)} | {len({u['family'] for u in us if of(u) == r} - {'unknown', 'out'})} |" for r in RESULTS]
    t["strata"] = ["| 结果 | " + " | ".join(ES) + " | " + " | ".join(HS) + " |", "| --- |" + " ---: |" * (len(ES) + len(HS))] + [
        f"| {r} | " + " | ".join(str(n(us, lambda u: of(u) == r and u["E"]["level"] == e)) for e in ES) + " | " +
        " | ".join(str(n(us, lambda u: of(u) == r and u["H"]["level"] == h)) for h in HS) + " |" for r in RESULTS]
    t["judged"] = ["| 独立判断 | 全部 47 | Kettle 24 |", "| --- | ---: | ---: |"] + [f"| {d} | {n(us, lambda u: u['D']['verdict'] == d)} | {n(k, lambda u: u['D']['verdict'] == d)} |" for d in DS]
    row = lambda name, f: f"| {name} | " + " | ".join(f"{n(l, lambda u: u['D']['verdict'] == 'D+' and f(u))}/{n(l, lambda u: u['D']['verdict'] == 'D+')}" for l in (us, k)) + " |"
    t["cover"] = ["| 指标 | 全部 | Kettle |", "| --- | ---: | ---: |", row("执行语义覆盖（D+ 中达到 E2）", lambda u: u["E"]["level"] in ("E2", "E3")), row("历史因果过程形式化（D+ 中达到 E3）", lambda u: u["E"]["level"] == "E3")]
    t["families"] = ["| 独立机制 | 历史单元 | 结果 | 最高表达等级 | 定理 | 证明使用的核心条件 |", "| --- | --- | --- | --- | --- | --- |"]
    for f, x in fams.items():
        l = [u for u in us if u["family"] == f and u["D"]["verdict"] in ("D+", "D-")]
        if f in ("unknown", "out") or not l:
            continue
        th = sorted({a for u in l for a in u["V"]["theorems"]})
        t["families"].append(f"| {x['what']} | {joint(u['id'] for u in l)} | {joint(f'{r} {c}' for r, c in Counter(of(u) for u in l).items())} | {max(u['E']['level'] for u in l if u['E']['level'] != 'N/A')} | {joint(f'`{a}`' for a in th) or '无'} | {'`' + x['clause'] + '`' if x['clause'] else '全部（核心成立）'} |")
    t["units"] = ["| 单元 | Kettle | 名称 | D | H | E | V | 结果 | D 的依据 |", "| --- | :-: | --- | :-: | :-: | :-: | :-: | :-: | --- |"] + [
        f"| {u['id']} | {'K' if u['kettle'] else ''} | {u['title']} | {u['D']['verdict']} | {u['H']['level']} | {u['E']['level']} | {u['V']['verdict']} | {of(u)} | {u['D']['basis']} |" for u in us]
    t["clauses"] = ["| 单元 | 满足定义的哪一条 | 写出方的报文或响应的来源 | 读取方怎样处理 |", "| --- | --- | --- | --- |"] + [
        f"| {u['id']} | {SAYS.get(c['clause'], '')}（`{c['clause']}`） | {joint(c['writer'])} | {joint(c['reader'])} |" for u in us for c in u["D"]["clauses"]]
    t["negatives"] = ["| 单元 | 名称 | D | 结果 | 依据 |", "| --- | --- | :-: | :-: | --- |"] + [
        f"| {u['id']} | {u['title']} | {u['D']['verdict']} | {of(u)} | {u['D']['basis']} |" for d in ("D-", "D?", "OUT") for u in us if u["D"]["verdict"] == d and u["family"] in ("view", "out", "unknown") and u["H"]["level"] != "H0"]
    t["stages"] = ["| 单元 | 阶段或变体 | 事实 | D | E | V | 结果 | 说明 |", "| --- | --- | --- | :-: | :-: | :-: | :-: | --- |"] + [
        f"| {u['id']} | {s['name']} | {joint(s['facts'])} | {s['D']} | {s['E']} | {s['V']} | {result(s['D'], s['E'], s['V'])} | {s['note']} |" for u in us for s in u["stages"]]
    t["lost"] = ["| 单元 | 保留的事实 | 丢失的事实 |", "| --- | --- | --- |"] + [f"| {u['id']} | {u['E']['kept']} | {u['E']['lost']} |" for u in us if of(u) == "TP" and u["E"]["level"] == "E1"]
    t["reached"] = ["| 单元 | 执行里有的 | 还没有的 |", "| --- | --- | --- |"] + [f"| {u['id']} | {u['E']['kept']} | {u['E']['lost']} |" for u in us if u["E"]["level"] == "E2"]
    t["gaps"] = ["| 编号 | 现状 | 影响 | 依据 |", "| --- | --- | --- | --- |"] + [f"| {g} | {x['what']} | {x['blocks']} | {joint(f'`{a}`' for a in x['theorems']) or '按定义核对'} |" for g, x in reg["gaps"].items()]
    t["parts"] = ["| 执行 | 对应的机制 | 违反的分量，其余都已证明成立 | 说明哪一项不可删除 | 定理 |", "| --- | --- | --- | --- | --- |"] + [
        f"| `{x['execution']}` | {joint(fams[f]['what'] for f in x['families'])} | {joint(f'`{c}`' for c in x['broken'])} | {f"`{x['broken'][0]}`" if len(x['broken']) == 1 else '没有：删去任一项，另一项仍不成立'} | `{x['theorem']}` |" for x in reg["parts"]]
    hit = [u for u in us if of(u) == "TP"]
    yes = [u for u in us if u["D"]["verdict"] == "D+"]
    kinds = lambda l: len({u["family"] for u in l})
    alone = sorted({x["broken"][0] for x in reg["parts"] if len(x["broken"]) == 1})
    t["main"] = ["| 维度 | 结果 |", "| --- | --- |", f"| 历史单元 | 独立确认为失步的 {len(yes)} 个中识别 {len(hit)} 个 |", f"| 去重后的失步机制 | {kinds(yes)} 种中识别 {kinds(hit)} 种 |",
                 f"| 有独立历史必要性证据的核心分量 | {len(alone)} 项：{joint(f'`{c}`' for c in alone)} |"]
    t["recheck"] = ["| 待定事项 | 受影响的单元与阶段 | 内容 |", "| --- | --- | --- |"] + [f"| {x['finding']} | {joint(x['stages']) or '无'} | {x['what']} |" for x in reg["recheck"]]
    return {a: "\n".join(b) for a, b in t.items()}


BLOCK = re.compile(r"(<!-- table (\w+) -->\n)(.*?)(\n<!-- end -->)", re.S)


def check(reg, bench, evid, named, doc, has, lock, more, claims):
    bad = []
    say = bad.append
    main = [p["id"] for p in bench["phenomena"] if p["id"] not in OUT | CONTROLS]
    title = {p["id"]: p["title"] for p in bench["phenomena"]}
    kettle = set(named["units"])
    papers = {s["id"] for s in named["sources"]}
    source = {c["id"]: c["source"] for c in claims["claims"]}
    cited = {p["id"] for p in bench["phenomena"] if p["id"] in set(main) and papers & {source.get(c) for c in p["claims"]}}
    if papers != KETTLE or len(named["units"]) != 24 or kettle != cited:
        say(f"the list of Kettle's units is not the one the claims give: {sorted(kettle ^ cited)}")
    facts = {f["id"] for f in evid["facts"]}
    slot = {}
    for s in evid["slots"]:
        slot[s["phenomenon"]] = {f for v in s.values() if isinstance(v, dict) for f in v.get("facts", [])}
    for p in bench["phenomena"]:
        slot.setdefault(p["id"], set()).update(f for v in p["external"].values() for f in v["facts"])
    srcs = {s["id"] for s in more["sources"] if re.fullmatch(r"[0-9a-f]{64}", s["sha256"])}
    for f in more["facts"]:
        if f["id"] in facts or f["source"] not in srcs or not (f["locator"] and f["statement"]) or not 0 < len(f["quote"]) <= 125:
            say(f"{f['id']}: a supplied fact without its place, or with the id of a frozen one")
        facts.add(f["id"])
        slot.setdefault(f["unit"], set()).add(f["id"])
    if hashlib.sha256(lock.encode()).hexdigest() != reg["lock"]["sha256"]:
        say(f"{reg['lock']['path']} is not the frozen one")
    fixed = set(re.findall(r"^Example (l_\w+)", lock, re.M))
    ids = [u["id"] for u in reg["units"]]
    if ids != main:
        say(f"units differ from the benchmark: {sorted(set(ids) ^ set(main))}")

    def judged(i, u, d, e, v, th, reach, fs):
        if d not in DS or e not in ES or v not in VS:
            return say(f"{i}: level")
        for f in fs:
            if f not in facts:
                say(f"{i}: no fact {f}")
            elif f not in slot.get(u["id"], set()):
                say(f"{i}: fact {f} is not recorded for this unit")
        for t in th + reach:
            if t not in fixed:
                say(f"{i}: {t} has no fixed type")
        if v in ("V+", "V-") and not th:
            say(f"{i}: {v} without a theorem")
        for t in th:
            if t in fixed and f"{t}_d" not in fixed:
                say(f"{i}: {t} has no counterpart {t}_d on the definition of a desync")
        if v in ("V?", "N/A") and th:
            say(f"{i}: a theorem, and {v}")
        if e in ("E1", "E2", "E3") and not reach:
            say(f"{i}: {e} without an execution")
        if (v == "N/A") != (e in ("E0", "N/A")):
            say(f"{i}: V is N/A just where nothing can be judged")
        if e == "E?" and v != "V?":
            say(f"{i}: a verdict on what is not known")
    for u in reg["units"]:
        i = u["id"]
        if set(u) != KEYS:
            say(f"{i}: keys {sorted(set(u) ^ KEYS)}")
            continue
        d, e, v = u["D"]["verdict"], u["E"]["level"], u["V"]["verdict"]
        if u["title"] != title.get(i):
            say(f"{i}: title differs from the benchmark")
        if u["kettle"] != (i in kettle):
            say(f"{i}: kettle flag")
        if u["family"] not in reg["families"]:
            say(f"{i}: family")
        if u["H"]["level"] not in HS or not u["H"]["why"]:
            say(f"{i}: H")
        judged(i, u, d, e, v, u["V"]["theorems"], u["V"]["reach"], u["history"]["facts"])
        named = set(re.findall(r"F-\d{3}|S\d\d-\d+", u["D"]["basis"]))
        if not named & set(u["history"]["facts"]) or not named <= slot.get(i, set()) | {"F-000"}:
            say(f"{i}: the basis of D names no fact of the unit, or a foreign one")
        if bool(u["D"]["clauses"]) != (d == "D+") or {CLAUSES.get(c["clause"]) for c in u["D"]["clauses"]} != set(u["D"]["classes"]):
            say(f"{i}: a D+ meets clauses of the definition, of the classes it records, and nothing else does")
        for c in u["D"]["clauses"]:
            for side in ("writer", "reader"):
                if not c[side] or not set(c[side]) <= slot.get(i, set()):
                    say(f"{i}: {c['clause']} has a premise ({side}) without a fact of the unit")
        if CANDIDATE.search(u["D"]["basis"]):
            say(f"{i}: the basis of D speaks of the candidate")
        if (u["H"]["level"] == "H0") and d != "D?":
            say(f"{i}: {d} on no evidence")
        if d in ("D+", "D-") and u["H"]["level"] == "H1" and not u["D"]["condition"]:
            say(f"{i}: a premise of ours, and no condition")
        if (d == "OUT") != (u["family"] == "out") or (d == "OUT") != (e == "N/A"):
            say(f"{i}: out of scope or not")
        if e in ("E1", "E2") and not (u["E"]["kept"] and u["E"]["lost"]):
            say(f"{i}: {e} does not say what it kept and lost")
        for g in u["E"]["gaps"]:
            if g not in reg["gaps"]:
                say(f"{i}: no gap {g}")
        if d == "D+" and e in ("E0", "E1") and not u["E"]["gaps"]:
            say(f"{i}: {e}, and no gap")
        for s in u["stages"]:
            judged(f"{i} ({s['name']})", u, s["D"], s["E"], s["V"], s["theorems"], s["reach"], s["facts"])
    for g, x in reg["gaps"].items():
        for t in x["theorems"]:
            if not has(t):
                say(f"{g}: no theorem {t}")
    known = {f"{u['id']} {s['name'].split()[0]}" for u in reg["units"] for s in u["stages"]} | set(ids) | {"全部 V+ 与 V-"}
    for x in reg["parts"]:
        m, e = x["execution"].split(".")
        if x["theorem"] not in fixed or not set(x["families"]) <= set(reg["families"]) or not re.search(rf"^Example {x['theorem']} .*\b{re.escape(e)}(?![\w'])", lock, re.M):
            say(f"{x['execution']}: no fixed type says which clauses it breaks")
    for x in reg["recheck"]:
        if not set(x["stages"]) <= known:
            say(f"{x['finding']}: no such stage")
    want = tables(reg)
    got = {}
    for m in BLOCK.finditer(doc):
        got.setdefault(m[2], set()).add(m[3])
    for k, t in want.items():
        if got.get(k) != {t}:
            say(f"the report has not the table {k} (--write)")
    return bad


def theorems():
    memo = {}

    def has(t):
        m, n = t.split(".")
        if m not in memo:
            p = ROOT / "theories" / f"{m}.v"
            memo[m] = set(re.findall(r"^\s*(?:Theorem|Lemma|Corollary)\s+([\w']+)", p.read_text(encoding="utf-8"), re.M)) if p.exists() else set()
        return n in memo[m]
    return has


def inputs():
    reg = load("evidence/sd2-xa/units.json")
    return [reg, load("evidence/eval/benchmark.json"), load("evidence/eval/evidence.json"), load("evidence/sd2-xa/kettle.json"),
            "\n".join((ROOT / d).read_text(encoding="utf-8") for d in (DOC, FINAL)), theorems(), (ROOT / reg["lock"]["path"]).read_text(encoding="utf-8"), load("evidence/sd2-xa/supplement.json"), load("evidence/eval/claims.json")]


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        t = tables(load("evidence/sd2-xa/units.json"))
        for d in (DOC, FINAL):
            s = (ROOT / d).read_text(encoding="utf-8")
            (ROOT / d).write_text(BLOCK.sub(lambda m: m[1] + t[m[2]] + m[4], s), encoding="utf-8")
    bad = check(*inputs())
    for b in bad:
        print("check-sd2-xa:", b, file=sys.stderr)
    if bad:
        sys.exit(1)
    print("check-sd2-xa: 47 units, 24 of Kettle's; four dimensions, fixed types and tables agree")
