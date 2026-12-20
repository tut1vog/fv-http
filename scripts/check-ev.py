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
FROZEN_FILES = ["evidence/ev/facts.json", "evidence/ev/controls.json", "docs/ev-protocol.md"]

VERDICTS = ["SUPPORTED", "REFUTED", "UNKNOWN", "OUT_OF_SCOPE"]
NOVELTY = ["KNOWN", "FORMALIZED", "EXPLANATORY", "THEORETICAL", "EMPIRICAL", "UNASSESSED"]
LEVELS = ["M", "C", "I", "U"]
STATUSES = ["Established", "Assumed", "Supported", "OpenS", "NA"]
DIMS = ["logic", "adequacy", "refine", "evidence", "deploy"]
ORIGINS = ["formal", "vendor", "researcher", "inferred"]
SUBJECTS = ["framework", "sd_definition", "current_model", "historical_impl", "fix"]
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
    fdoc = load("facts.json")
    cases = fdoc.get("cases", [])
    facts = fdoc.get("facts", [])
    controls = load("controls.json").get("controls", [])
    claims = load("claims.json").get("claims", [])
    rounds = load("results.json").get("rounds", [])

    ids = {}
    unique(sources, "sources", ids)
    unique(cases, "cases", ids)
    unique(facts, "facts", ids)
    unique(controls, "controls", ids)
    unique(claims, "claims", ids)
    for rd in rounds:
        unique(rd.get("results", []), "results " + rd.get("round", "?"), ids)
    prefixes = {"sources": "SRC-", "facts": "F-", "controls": "CTL-", "claims": "CLM-"}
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
        if c.get("subject") == "historical_impl" and c.get("version_alignment") in ("n/a", None):
            err(f"{cid}: a claim about a historical implementation must state the version alignment")

    # --- results ---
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
            if not (fs or cs or fm):
                err(f"{rid}: no evidence")
            for x in fs:
                if x not in fact:
                    err(f"{rid}: unknown fact {x}")
            for x in cs:
                if x not in ctl:
                    err(f"{rid}: unknown control {x}")
            check_formal(fm, rid)
            if not r.get("justification"):
                err(f"{rid}: no justification")
            # Rule 3: versions.
            hist = c.get("subject") == "historical_impl" or c.get("version_alignment") == "different"
            if hist and c.get("version_alignment") != "bridged" and v in ("SUPPORTED", "REFUTED"):
                err(f"{rid}: {c['id']} concerns a version the model does not cover and has no bridge; verdict must be UNKNOWN or OUT_OF_SCOPE")
            # Rule 4: evidence for decided verdicts, open question for UNKNOWN.
            if v in ("SUPPORTED", "REFUTED") and not fs:
                err(f"{rid}: {v} needs at least one fact from the independent fact base")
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
        missing = [x for x in clm if x not in seen]
        if missing:
            err(f"{rname}: claims without a result: {', '.join(missing)}")

    # --- freeze (Rule 7) ---
    fpath = os.path.join(EV, "freeze.json")
    try:
        with open(fpath, encoding="utf-8") as f:
            frz = json.load(f)
    except (OSError, ValueError):
        frz = {"files": {}, "rounds": {}}
    changed = False
    for rel in FROZEN_FILES:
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

    if errors:
        for e in errors:
            print("check-ev:", e)
        print(f"check-ev: {len(errors)} error(s)")
        return 1
    n = sum(len(rd.get("results", [])) for rd in rounds)
    print(f"check-ev: ok ({len(sources)} sources, {len(facts)} facts, {len(controls)} controls, {len(claims)} claims, {n} results)")
    return 0


def make_summary(rounds, claims, controls, case, clm):
    if not rounds:
        return ""
    rd = rounds[-1]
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
