#!/usr/bin/env python3
"""Checks of the literature review and theoretical positioning (docs/lr-v1.md,
LR01-LR10) against its registries evidence/lr/round-1/*.json.

  - every entry fills its fields, every identifier is used once, and every
    level, novelty and kind of access is a registered value;
  - every theorem pointer is a definition of theories/, or a file;
  - every reference between the registries names a registered entry;
  - every claim has a correspondence and one assessment of its novelty, and
    is in one of the four lists;
  - EXACT, COROLLARY and SEPARATED name a theorem of this repository;
    CONDITIONAL, ANALOGY and OPEN say what is missing; an EXACT record whose
    sources were all read only as metadata says so;
  - N3 and N4 state their condition, and stay candidates without a review;
  - the acceptance counts of LR-I hold;
  - the report names every claim, correspondence and reference, and gives
    each correspondence its registered level and each claim its novelty.

It does not check that a stated correspondence is mathematically right, that
a source says what is attributed to it, or that a search was sufficient.
"""
import json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR, DOC = "evidence/lr/round-1", "docs/lr-v1.md"
NAMES = ["scope", "claims", "bibliography", "search-log", "correspondence", "novelty"]
LEVELS = {"EXACT", "INSTANCE", "COROLLARY", "CONDITIONAL", "ANALOGY", "SEPARATED", "OPEN"}
NOVELTY = {"N0", "N1", "N2", "N3", "N4", "UNASSESSED"}
ACCESS = {"FULL_TEXT", "FULL_TEXT_VIA_SUMMARY", "METADATA_ONLY"}
KINDS = {"ORIGINAL", "FOLLOW_UP", "SURVEY", "TEXTBOOK", "SOFTWARE"}
MATURITY = {"FROZEN", "IN_STUDY", "CANDIDATE", "GENERIC"}
FIELDS = {
    "claims": ["id", "theorems", "statement", "quantifiers", "assumptions", "axioms", "http_structure",
               "generic_meaning", "only_set_theory", "maturity", "object"],
    "bibliography": ["id", "title", "authors", "year", "venue", "identifier", "link", "direction", "kind", "access", "locations"],
    "correspondence": ["id", "claims", "sources", "level", "relation", "direction", "domain", "missing"],
}
ASSESSMENT = ["claim", "mathematics", "mechanisation", "domain", "reason", "condition"]
NOTHING = {"无", "—", ""}


def read(p):
    with open(os.path.join(REPO, p), encoding="utf-8") as f:
        return f.read()


def load():
    return {n: json.loads(read(f"{DIR}/{n}.json")) for n in NAMES}, read(DOC)


def known(r):
    """A theorem or definition Module.name of theories/, or a file."""
    if m := re.fullmatch(r"([A-Z]\w*)\.(\w+)", r):
        p = f"theories/{m[1]}.v"
        if m[2] == "v":
            return os.path.isfile(os.path.join(REPO, p))
        kinds = "Theorem|Lemma|Corollary|Definition|Fixpoint|Record|Inductive"
        return os.path.isfile(os.path.join(REPO, p)) and re.search(rf"\b({kinds})\s+{m[2]}\b", read(p)) is not None
    return os.path.exists(os.path.join(REPO, r))


def check(reg, doc):
    errs = []
    err = errs.append
    for k, fields in FIELDS.items():
        for x in reg[k]:
            for f in fields:
                if x.get(f) in (None, "", [], {}):
                    err(f"{k} {x.get('id', '?')}: {f} is missing or empty")
    for x in reg["novelty"]["assessments"]:
        for f in ASSESSMENT:
            if not x.get(f):
                err(f"novelty {x.get('claim', '?')}: {f} is missing or empty")
    if errs:
        return errs

    ids = {k: [x["id"] for x in reg[k]] for k in FIELDS}
    ids["objects"] = [x["id"] for x in reg["scope"]["objects"]]
    ids["queries"] = [x["id"] for x in reg["search-log"]["queries"]]
    ids["next"] = [x["id"] for x in reg["novelty"]["next"]]
    flat = [i for v in ids.values() for i in v]
    for i in sorted({i for i in flat if flat.count(i) > 1}):
        err(f"{i}: used twice")

    def among(who, xs, kind):
        for x in xs:
            if x not in ids[kind]:
                err(f"{who}: {x} is not registered in {kind}")

    def refs(who, rs):
        for r in rs:
            if not known(r):
                err(f"{who}: no such theorem or file: {r}")

    scope = reg["scope"]
    if not re.fullmatch(r"[0-9a-f]{40}", scope["baseline"]["commit"]) or scope["baseline"]["commit"] not in doc:
        err(f"the baseline is not a full commit id given in {DOC}")
    if set(scope["levels"]) != LEVELS or set(scope["novelty"]) != NOVELTY:
        err("scope: the registered levels or novelty values differ from those checked here")
    for o in scope["objects"]:
        refs(o["id"], o["refs"])
        if o["status"] not in MATURITY:
            err(f"{o['id']}: unknown status {o['status']}")

    for c in reg["claims"]:
        refs(c["id"], c["theorems"])
        among(c["id"], [c["object"]], "objects")
        if c["maturity"] not in MATURITY or c["only_set_theory"] not in {"YES", "NO"}:
            err(f"{c['id']}: unknown maturity or only_set_theory")

    access = {b["id"]: b["access"] for b in reg["bibliography"]}
    for b in reg["bibliography"]:
        if b["access"] not in ACCESS or b["kind"] not in KINDS:
            err(f"{b['id']}: unknown access or kind")
        if not b["link"].startswith("https://"):
            err(f"{b['id']}: no stable link")
    for q in reg["search-log"]["queries"]:
        among(q["id"], q["kept"], "bibliography")

    for k in reg["correspondence"]:
        who, lv = k["id"], k["level"]
        among(who, k["claims"], "claims")
        among(who, [s["ref"] for s in k["sources"]], "bibliography")
        refs(who, k["mechanised"])
        if any(not s.get("at") for s in k["sources"]):
            err(f"{who}: a source has no location")
        if lv not in LEVELS:
            err(f"{who}: unknown level {lv}")
        if lv in {"EXACT", "COROLLARY", "SEPARATED"} and not k["mechanised"]:
            err(f"{who}: {lv} names no theorem")
        if lv in {"CONDITIONAL", "ANALOGY", "OPEN"} and k["missing"] in NOTHING:
            err(f"{who}: {lv} does not say what is missing")
        if lv == "EXACT" and k["missing"] in NOTHING and all(access.get(s["ref"]) == "METADATA_ONLY" for s in k["sources"]):
            err(f"{who}: EXACT rests on sources read only as metadata and does not say so")

    nov = reg["novelty"]
    assessed = [x["claim"] for x in nov["assessments"]]
    among("novelty", assessed, "claims")
    used = {c for k in reg["correspondence"] for c in k["claims"]}
    listed = {c for v in nov["lists"].values() for c in v}
    if set(nov["lists"]) != {"classical", "domain", "general_mathematics", "insufficient_evidence"}:
        err("novelty: the four lists are not those of LR10")
    among("novelty lists", sorted(listed), "claims")
    for c in ids["claims"]:
        if assessed.count(c) != 1:
            err(f"{c}: assessed {assessed.count(c)} times")
        if c not in used:
            err(f"{c}: no correspondence")
        if c not in listed:
            err(f"{c}: in none of the four lists")
    for x in nov["assessments"]:
        vals = [x["mathematics"], x["mechanisation"], x["domain"]]
        if not set(vals) <= NOVELTY:
            err(f"{x['claim']}: unknown novelty")
        if {"N3", "N4"} & set(vals):
            if x["condition"] in NOTHING or not nov["search_scope"]:
                err(f"{x['claim']}: N3 or N4 without its condition or a search scope")
            if nov["independent_review"].startswith("未进行") and "候选" not in x["condition"]:
                err(f"{x['claim']}: N3 or N4 without a review is not marked as a candidate")
        if x["mathematics"] in {"N3", "N4"} and x["claim"] not in nov["lists"]["general_mathematics"]:
            err(f"{x['claim']}: a mathematical novelty is not in the list of general mathematics")

    originals = [b for b in reg["bibliography"] if b["kind"] == "ORIGINAL"]
    exact = [k for k in reg["correspondence"] if k["level"] in {"EXACT", "INSTANCE", "COROLLARY"} and k["mechanised"]]
    bounds = [k for k in reg["correspondence"] if k["level"] in {"SEPARATED", "CONDITIONAL"}]
    for what, n, least in [("claims", len(ids["claims"]), 25), ("original papers", len(originals), 15),
                           ("checkable correspondences", len(exact), 5), ("separations or missing premises", len(bounds), 3),
                           ("next questions", len(ids["next"]), 1)]:
        if n < least:
            err(f"{what}: {n}, fewer than {least}")

    # The report: rows "| id | ... |".
    row = {m[1]: m[0] for m in re.finditer(r"^\| (L[CKB]-\d+) \|.*$", doc, re.M)}
    for i in ids["claims"] + ids["correspondence"] + ids["bibliography"]:
        if i not in row:
            err(f"{i}: {DOC} has no row for it")
    for k in reg["correspondence"]:
        if k["id"] in row and f"| {k['level']} |" not in row[k["id"]]:
            err(f"{k['id']}: {DOC} does not give its level {k['level']}")
    for x in nov["assessments"]:
        if x["claim"] in row and f"| {x['mathematics']} | {x['mechanisation']} | {x['domain']} |" not in row[x["claim"]]:
            err(f"{x['claim']}: {DOC} does not give its novelty")
    for m in re.finditer(r"\bL[CKBSNO]-\d+\b", doc):
        if m[0] not in flat:
            err(f"{DOC}: {m[0]} is not registered")
    return sorted(set(errs), key=errs.index)


def main():
    errs = check(*load())
    for e in errs:
        print("FAIL", e)
    if not errs:
        reg, _ = load()
        n = {k: len(reg[k]) for k in FIELDS}
        print(f"OK {n['claims']} claims, {n['correspondence']} correspondences, {n['bibliography']} references")
    return bool(errs)


if __name__ == "__main__":
    sys.exit(main())
