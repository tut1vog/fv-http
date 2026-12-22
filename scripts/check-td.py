#!/usr/bin/env python3
"""Checks of the design charter and the assumption audit (docs/td-v1.md, TD01-TD10).

  check-td.py   the registries evidence/td/{assumptions,constraints,design-space}.json:
                every entry fills its fields; every class and status is a
                registered value; every reference is a definition of theories/
                or a file, except the ones listed as pending with their source;
                assumptions, constraints, directions and questions refer to
                registered ones; every question says what refutes it;
                the candidate template has its eleven items; the report names
                every identifier and gives each assumption its registered class;
                no case identifier occurs in evidence/td or in the report

It does not check that the text renders the theorems faithfully.
"""
import json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR, DOC = "evidence/td", "docs/td-v1.md"
ITEMS = ["研究域", "基本对象", "抽象关系", "组合规则", "性质解释", "计算方法", "证据来源", "信息损失", "可靠性", "可证伪性", "比较接口"]
CLASS = {"RESEARCH_REQUIREMENT": "研究要求", "MATHEMATICAL_NECESSITY": "数学必要条件",
         "ARCHITECTURE_CHOICE": "架构选择", "ENGINEERING_CONVENIENCE": "工程便利"}
FIELDS = {
    "assumptions": ["id", "name", "question", "class", "sources", "dependents", "necessity", "relaxing_loses", "jd_compatible", "conclusion", "open", "directions"],
    "constraints": ["id", "line", "name", "refs", "states", "premises", "scope", "does_not_say", "consequence", "relaxed_by", "assumptions"],
    "directions": ["id", "name", "question", "basic_objects", "relaxes", "limited_by", "view_of_safe_relation", "could_gain", "cost", "existing_assets", "first_round_view", "status"],
    "questions": ["id", "priority", "directions", "hypothesis", "refuted_by", "supported_by", "value", "depends_on"],
    "interface_suggestions": ["id", "interface", "cannot_hold", "suggestion", "touches"],
}
# Identifiers of the historical cases and their facts (docs/eval-final.md), and of advisories.
CASE = re.compile(r"\b(?:PH-\d+|CVE-\d+|GHSA-\w+|F-\d{2,})\b")


def read(p):
    with open(os.path.join(REPO, p), encoding="utf-8") as f:
        return f.read()


def known(r):
    """A theorem or definition Module.name of theories/, or a file."""
    if m := re.fullmatch(r"([A-Z]\w*)\.(\w+)", r):
        p = f"theories/{m[1]}.v"
        kinds = "Theorem|Lemma|Corollary|Definition|Fixpoint|Record|Inductive"
        return os.path.isfile(os.path.join(REPO, p)) and re.search(rf"\b({kinds})\s+{m[2]}\b", read(p)) is not None
    return os.path.exists(os.path.join(REPO, r))


def check(reg, template, doc):
    """The errors and the notes; reg holds the lists of FIELDS by name."""
    errs, notes = [], []
    err = errs.append
    ids = {k: [x.get("id") for x in reg[k]] for k in FIELDS}
    flat = [i for v in ids.values() for i in v]
    for i in sorted({i for i in flat if flat.count(i) > 1}, key=str):
        err(f"{i}: used twice")
    for k, fields in FIELDS.items():
        for x in reg[k]:
            for f in fields:
                if x.get(f) in (None, "", [], {}) and not (k == "constraints" and f == "assumptions"):
                    err(f"{x.get('id')}: {f} is missing or empty")
    if errs:
        return errs, notes

    def among(who, xs, kind):
        for x in xs:
            if x not in ids[kind]:
                err(f"{who}: {x} is not registered in {kind}")

    def refs(who, rs):
        for r in rs:
            if not known(r):
                err(f"{who}: no such theorem or file: {r}")

    for a in reg["assumptions"]:
        who = a["id"]
        for c in [a["class"]] + [p["class"] for p in a["parts"]]:
            if c not in CLASS:
                err(f"{who}: unknown class {c}")
        if a["necessity"].get("status") not in {"PROVED", "NONE", "PARTIAL", "REFUTED"} or not a["necessity"].get("note"):
            err(f"{who}: necessity needs a registered status and a note")
        if a["class"] == "MATHEMATICAL_NECESSITY" and a["necessity"]["status"] != "PROVED":
            err(f"{who}: classed as necessary without a proof")
        if a["necessity"]["status"] != "NONE" and not a["necessity"]["refs"]:
            err(f"{who}: necessity {a['necessity']['status']} names no theorem")
        if a["jd_compatible"].get("status") not in {"YES", "PARTIAL", "NEEDS_JD"} or not a["jd_compatible"].get("note"):
            err(f"{who}: jd_compatible needs a registered status and a note")
        refs(who, a["sources"]["refs"] + a["dependents"] + a["necessity"]["refs"])
        among(who, a["directions"], "directions")
        row = re.search(rf"^\| {who} \|[^|]*\| ([^|]*)\|", doc, re.M)
        if not row or CLASS.get(a["class"], "?") not in row[1]:
            err(f"{who}: {DOC} does not give its class {CLASS.get(a['class'])}")
    for c in reg["constraints"]:
        refs(c["id"], c["refs"])
        among(c["id"], c["assumptions"], "assumptions")
    for x in reg["assumptions"] + reg["constraints"]:
        for p in x.get("pending", []):
            if not p.get("source"):
                err(f"{x['id']}: pending {p.get('ref')} names no source")
            if known(p["ref"]):
                notes.append(f"{x['id']}: pending {p['ref']} is now in theories/; move it to the references")
    for d in reg["directions"]:
        refs(d["id"], d["existing_assets"])
        among(d["id"], d["relaxes"], "assumptions")
        among(d["id"], d["limited_by"], "constraints")
        among(d["id"], d["questions"], "questions")
        if d["status"] != "HYPOTHESIS":
            err(f"{d['id']}: a direction is a hypothesis in this round")
    for q in reg["questions"]:
        among(q["id"], q["directions"], "directions")
        among(q["id"], q["depends_on"], "constraints")
        for d in reg["directions"]:
            if (d["id"] in q["directions"]) != (q["id"] in d["questions"]):
                err(f"{q['id']} and {d['id']} disagree on their link")
    if sorted(q["priority"] for q in reg["questions"]) != list(range(1, len(reg["questions"]) + 1)):
        err("the priorities of the questions are not 1, 2, ...")
    for s in reg["interface_suggestions"]:
        among(s["id"], s["touches"], "directions")

    if re.findall(r"^## (\d+)\. (\S+)$", template, re.M)[1:] != [(str(i), x) for i, x in enumerate(ITEMS, 1)]:
        err("the template does not have the eleven items in order")
    for i in flat + [f"TD{n:02}" for n in range(1, 11)]:
        if not re.search(rf"\b{i}\b", doc) and not (i.startswith("TC-") and i in ids["constraints"]):
            err(f"{DOC} does not name {i}")
    grouped = set(re.findall(r"TC-\d\d", doc.split("## 5.")[1].split("## 6.")[0]))
    for i in ids["constraints"]:
        if i not in grouped:
            err(f"{DOC} section 5 does not place {i}")
    for i in set(re.findall(r"\b(?:TA|TC|TQ|TI)-\d\d?\b", doc + template)) - set(flat):
        err(f"{i} is named but not registered")
    for name, text in [(DIR, json.dumps(reg, ensure_ascii=False)), ("the template", template), (DOC, doc)]:
        for i in sorted(set(CASE.findall(text))):
            err(f"{name} names the case identifier {i}")
    return errs, notes


def load():
    reg = {}
    for f in ("assumptions", "constraints", "design-space"):
        reg.update({k: v for k, v in json.loads(read(f"{DIR}/{f}.json")).items() if k in FIELDS})
    return reg, read(f"{DIR}/candidate-template.md"), read(DOC)


def main():
    reg, template, doc = load()
    errs, notes = check(reg, template, doc)
    for n in notes:
        print("check-td: note: " + n)
    if errs:
        sys.exit("\n".join("check-td: " + e for e in errs))
    print("check-td: " + ", ".join(f"{len(reg[k])} {k.replace('_', ' ')}" for k in FIELDS))


if __name__ == "__main__":
    main()
