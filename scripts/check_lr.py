#!/usr/bin/env python3
"""Checks of the literature review and theoretical positioning (docs/lr-v1.md,
LR01-LR10, docs/lr-v2.md, LR11-LR20, docs/lr-v3.md, LR21-LR30,
docs/lr-v4.md, LR31-LR40, and docs/lr-v5.md, LR41-LR50) against their registries evidence/lr/round-*/*.json.

  - every entry fills its fields, every identifier is used once, and every
    level, novelty and kind of access is a registered value;
  - every theorem pointer is a definition of theories/, or a file;
  - every reference between the registries names a registered entry;
  - every claim has a correspondence and one assessment of its novelty, and
    is in one of the four lists;
  - EXACT, COROLLARY and SEPARATED name a theorem of this repository;
    CONDITIONAL, ANALOGY and OPEN say what is missing; an EXACT record whose
    sources were all read only as metadata says so;
  - every correspondence says what it rests on; only an ELEMENTARY one has no
    source, and ANALOGY and OPEN rest on nothing;
  - N3 and N4 state their condition and are CANDIDATE until a review confirms
    them, in the registry and in the report;
  - the acceptance counts of LR-I hold;
  - round 2: a PROVED, REFUTED or CHARACTERISED implication names a theorem and
    the others none; each implication is in one class and has one assessment;
    every task of LR-F01-F10 and LR11-LR20 has an answer with its evidence;
  - whether a relation holds, where its proof is, its class and its novelty
    are separate; a refuted relation, one proved outside main and an open
    one are never shown among those that hold;
  - round 3: every external theorem gives its statement, quantifiers,
    premises, conclusion, shape and how much of it was read; a REFUTED or
    PROVED implication names a theorem and an OPEN one what is missing; each
    is assessed once; at least two works besides verilith have a theorem
    here; every work with a theorem has a trusted base; the wording allowed
    and refused for LC-31 stands in the report;
  - round 4: every work says which of our problems it solves, whether it
    transfers and what stands in the way; a PROVED or REFUTED relation names
    a theorem, an OPEN one what is missing;
    the matrix gives each object a verdict on each tool; LR31-LR40 and the
    four questions are answered; advice to TD and JD names
    registered relations and the ruling on it;
  - round 5: every external theory gives its own question and conditions; a
    REFUTED relation names its witness as well, and a proved reduction
    the premise on which its conclusion rests; every structure is judged for
    every property and every tool for every object; LR41-LR50, the five
    questions and the final one are answered;
  - the report names every claim, correspondence and reference, and gives
    each correspondence its registered level and each claim its novelty.

It does not check that a stated correspondence is mathematically right, that
a source says what is attributed to it, or that a search was sufficient.
"""
import json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR, DOC = "evidence/lr/round-1", "docs/lr-v1.md"
DIR2, DOC2 = "evidence/lr/round-2", "docs/lr-v2.md"
DIR3, DOC3 = "evidence/lr/round-3", "docs/lr-v3.md"
NAMES = ["scope", "claims", "bibliography", "search-log", "correspondence", "novelty"]
LEVELS = {"EXACT", "INSTANCE", "COROLLARY", "CONDITIONAL", "ANALOGY", "SEPARATED", "OPEN"}
NOVELTY = {"N0", "N1", "N2", "N3", "N4", "UNASSESSED"}
ACCESS = {"FULL_TEXT", "FULL_TEXT_VIA_SUMMARY", "METADATA_ONLY"}
BASIS = {"SUBSTITUTION", "PROVED_HERE", "SOURCE_THEOREM", "ELEMENTARY", "NONE"}
REVIEW = {"SELF_ASSESSED", "CANDIDATE", "CONFIRMED"}
KINDS = {"ORIGINAL", "FOLLOW_UP", "SURVEY", "TEXTBOOK", "SOFTWARE"}
MATURITY = {"FROZEN", "IN_STUDY", "CANDIDATE", "GENERIC"}
FIELDS = {
    "claims": ["id", "theorems", "statement", "quantifiers", "assumptions", "axioms", "http_structure",
               "generic_meaning", "only_set_theory", "maturity", "object"],
    "bibliography": ["id", "title", "authors", "year", "venue", "identifier", "link", "direction", "kind", "access", "locations"],
    "correspondence": ["id", "claims", "level", "basis", "relation", "direction", "domain", "missing"],
}
ASSESSMENT = ["claim", "mathematics", "mechanisation", "domain", "review_status", "reason", "condition"]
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


def link_errors(k, access):
    """What one correspondence says of itself."""
    who, lv, basis = k["id"], k["level"], k["basis"]
    if lv not in LEVELS:
        yield f"{who}: unknown level {lv}"
    if basis not in BASIS:
        yield f"{who}: unknown basis {basis}"
    if (lv in {"ANALOGY", "OPEN"}) != (basis == "NONE"):
        yield f"{who}: {lv} does not go with the basis {basis}"
    if not k["sources"] and basis != "ELEMENTARY":
        yield f"{who}: no source, and not marked as elementary"
    if any(not s.get("at") for s in k["sources"]):
        yield f"{who}: a source has no location"
    if lv in {"EXACT", "COROLLARY", "SEPARATED"} and not k["mechanised"]:
        yield f"{who}: {lv} names no theorem"
    if lv in {"CONDITIONAL", "ANALOGY", "OPEN"} and k["missing"] in NOTHING:
        yield f"{who}: {lv} does not say what is missing"
    if lv == "EXACT" and k["missing"] in NOTHING and all(access.get(s["ref"]) == "METADATA_ONLY" for s in k["sources"]):
        yield f"{who}: EXACT rests on sources read only as metadata and does not say so"


def novelty_errors(who, x, review):
    """What one assessment says of itself."""
    vals = {x["mathematics"], x["mechanisation"], x["domain"]}
    if not vals <= NOVELTY or x["review_status"] not in REVIEW:
        yield f"{who}: unknown novelty or review status"
    if {"N3", "N4"} & vals:
        if x["condition"] in NOTHING:
            yield f"{who}: N3 or N4 without its condition"
        if x["review_status"] != "CANDIDATE" and review.startswith("未进行"):
            yield f"{who}: N3 or N4 without a review is not marked as a candidate"
    elif x["review_status"] == "CANDIDATE":
        yield f"{who}: a candidate without N3 or N4"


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
        who = k["id"]
        among(who, k["claims"], "claims")
        among(who, [s["ref"] for s in k["sources"]], "bibliography")
        refs(who, k["mechanised"])
        errs.extend(link_errors(k, access))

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
        errs.extend(novelty_errors(x["claim"], x, nov["independent_review"]))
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
        shown = [v + "（候选）" if v in {"N3", "N4"} and x["review_status"] == "CANDIDATE" else v
                 for v in (x["mathematics"], x["mechanisation"], x["domain"])]
        if x["claim"] in row and f"| {' | '.join(shown)} |" not in row[x["claim"]]:
            err(f"{x['claim']}: {DOC} does not give its novelty")
    later = {k["id"] for k in json.loads(read(f"{DIR2}/correspondence.json"))}
    for m in re.finditer(r"\bL[CKBSNO]-\d+\b", doc):
        if m[0] not in flat and m[0] not in later:
            err(f"{DOC}: {m[0]} is not registered")
    return sorted(set(errs), key=errs.index)


NAMES2 = ["bibliography", "search-log", "semantics", "correspondence", "implications", "novelty", "decisions"]
PROVEN = {"PROVED", "REFUTED", "CHARACTERISED"}
STATUS2 = PROVEN | {"UNMERGED", "LITERATURE", "OPEN"}
# Whether the relation holds and where its proof is, for each status; the
# order is that of the columns of the report.
AXES = {"PROVED": ("YES", "MAIN"), "REFUTED": ("NO", "MAIN"), "CHARACTERISED": ("CONDITION", "MAIN"),
        "LITERATURE": ("YES", "LITERATURE"), "UNMERGED": ("YES", "UNMERGED"), "OPEN": ("OPEN", "NONE")}
TASKS = {f"LR-F{i:02d}" for i in range(1, 11)} | {f"LR{i}" for i in range(11, 20)}
FIELDS2 = {
    "bibliography": FIELDS["bibliography"],
    "semantics": ["id", "name", "definition", "quantifiers", "end_of_input", "consumption", "close", "theorems", "status"],
    "correspondence": [f for f in FIELDS["correspondence"] if f != "direction"],
    "implications": ["id", "left", "relation", "right", "status", "holds", "proof", "premises", "witness", "classical"],
}


def load2():
    return {n: json.loads(read(f"{DIR2}/{n}.json")) for n in NAMES2}, read(DOC2)


def check2(reg, doc, first):
    """Round 2; [first] holds the registries of round 1, whose entries it cites."""
    errs = []
    err = errs.append
    part = {"bibliography": reg["bibliography"], "correspondence": reg["correspondence"],
            "semantics": reg["semantics"]["definitions"], "implications": reg["implications"]["implications"]}
    for k, xs in part.items():
        for x in xs:
            for f in FIELDS2[k]:
                if x.get(f) in (None, "", [], {}):
                    err(f"{k} {x.get('id', '?')}: {f} is missing or empty")
    if errs:
        return errs

    ids = {k: [x["id"] for x in xs] for k, xs in part.items()}
    ids["decisions"] = [x["id"] for x in reg["decisions"]["answers"]]
    ids["queries"] = [x["id"] for x in reg["search-log"]["queries"]]
    old = {k: {x["id"] for x in first[k]} for k in ("claims", "bibliography", "correspondence")}
    old["queries"] = {x["id"] for x in first["search-log"]["queries"]}
    flat = [i for v in ids.values() for i in v]
    earlier = set().union(*old.values())
    for i in sorted({i for i in flat if flat.count(i) > 1 or i in earlier}):
        err(f"{i}: used twice")
    every = set(flat) | earlier

    def refs(who, rs):
        for r in rs:
            if not known(r):
                err(f"{who}: no such theorem or file: {r}")

    def among(who, xs, kinds):
        ok = set().union(*(set(ids.get(k, ())) | old.get(k, set()) for k in kinds))
        for x in xs:
            if x not in ok:
                err(f"{who}: {x} is not registered in {' or '.join(kinds)}")

    for x in part["semantics"]:
        refs(x["id"], x["theorems"])
        if x["status"] not in reg["semantics"]["status"]:
            err(f"{x['id']}: unknown status {x['status']}")
    for x in part["implications"]:
        refs(x["id"], x["theorems"])
        if x["status"] not in STATUS2:
            err(f"{x['id']}: unknown status {x['status']}")
        elif (x["holds"], x["proof"]) != AXES[x["status"]]:
            err(f"{x['id']}: {x['holds']} and {x['proof']} do not fit {x['status']}")
        if (x["status"] in PROVEN) != bool(x["theorems"]):
            err(f"{x['id']}: {x['status']} {'names no theorem' if x['status'] in PROVEN else 'names a theorem of main'}")
    access = {b["id"]: b["access"] for b in first["bibliography"] + reg["bibliography"]}
    for b in reg["bibliography"]:
        if b["access"] not in ACCESS or b["kind"] not in KINDS:
            err(f"{b['id']}: unknown access or kind")
        if not b["link"].startswith("https://"):
            err(f"{b['id']}: no stable link")
    for q in reg["search-log"]["queries"]:
        among(q["id"], q["kept"], ["bibliography"])
    for k in part["correspondence"]:
        among(k["id"], k["claims"], ["claims", "implications"])
        among(k["id"], [s["ref"] for s in k["sources"]], ["bibliography"])
        refs(k["id"], k["mechanised"])
        errs.extend(link_errors(k, access))

    dec, nov = reg["decisions"], reg["novelty"]
    if missing := TASKS - {x["task"] for x in dec["answers"]}:
        err(f"no answer for {', '.join(sorted(missing))}")
    for x in dec["answers"]:
        if not x["evidence"] or not x["answer"]:
            err(f"{x['id']}: no answer or no evidence")
        for i in x["evidence"]:
            if i not in every:
                err(f"{x['id']}: {i} is not registered")
    for x in dec["needs_domain_proof"]:
        refs("decisions", x["theorems"])
    sorts = {"classical", "adaptation", "separation", "external", "open"}
    if set(dec["classes"]) != sorts:
        err("decisions: the classes are not those of LR20 and LR-F10")
    classed = [i for c in dec["classes"].values() for i in c["items"]]
    judged = [i for x in nov["assessments"] for i in x["items"]]
    among("decisions", classed, ["implications"])
    among("novelty", judged, ["claims", "implications"])
    for i in ids["implications"]:
        if classed.count(i) != 1:
            err(f"{i}: in {classed.count(i)} classes")
        if judged.count(i) != 1:
            err(f"{i}: assessed {judged.count(i)} times")
    status = {x["id"]: x["status"] for x in part["implications"]}
    for name, c in dec["classes"].items():
        for i in c["items"]:
            s = status.get(i)
            if (s == "UNMERGED") != (name == "external") or (s == "OPEN") != (name == "open") \
                    or (name == "separation" and s != "REFUTED") or (name == "adaptation" and s == "REFUTED"):
                err(f"{i}: {s} does not belong in the class {name}")
        cells = ["、".join(i for i in c["items"] if status.get(i) == s) or "—" for s in AXES]
        if f"| {c['name']} | {' | '.join(cells)} |" not in doc:
            err(f"{name}: {DOC2} does not list its relations by status")
    for x in nov["assessments"]:
        errs.extend(novelty_errors(x["items"][0], x, nov["independent_review"]))
        waiting = [i for i in x["items"] if status.get(i) in {"UNMERGED", "OPEN"}]
        if waiting and (len(waiting) < len(x["items"]) or x["review_status"] != "SELF_ASSESSED"):
            err(f"{'、'.join(waiting)}: not in main or open, assessed with relations that are proved")
        if x["mathematics"] in {"N3", "N4"} and not nov["general_mathematics"]:
            err(f"{x['items'][0]}: a mathematical novelty is not in the list of general mathematics")

    # The report: rows "| id | ... |".
    row = {m[1]: m[0] for m in re.finditer(r"^\| (L[A-Z]-\d+) \|.*$", doc, re.M)}
    for i in flat:
        if i not in row and i not in ids["queries"]:
            err(f"{i}: {DOC2} has no row for it")
    for x, v in [(k, k["level"]) for k in part["correspondence"]] + [(x, x["status"]) for x in part["implications"]]:
        if x["id"] in row and f"| {v} |" not in row[x["id"]]:
            err(f"{x['id']}: {DOC2} does not give {v}")
    for x in nov["assessments"]:
        cells = " | ".join([x["mathematics"], x["mechanisation"], x["domain"], x["review_status"]])
        if f"| {'、'.join(x['items'])} | {cells} |" not in doc:
            err(f"{x['items'][0]}: {DOC2} does not give its novelty and review status")
    every |= {n["id"] for n in dec["next"]} | {n["id"] for n in first["novelty"]["next"]} | {x["task"] for x in dec["answers"]}
    for m in re.finditer(r"\bL[A-Z]-\d+\b", doc):
        if m[0] not in every:
            err(f"{DOC2}: {m[0]} is not registered")
    for m in re.finditer(r"`([A-Z]\w*\.\w+)`", doc):
        if m[1].split(".")[0] in {"LRServe", "LRCorr"} and not known(m[1]):
            err(f"{DOC2}: no such theorem {m[1]}")
    return sorted(set(errs), key=errs.index)


NAMES3 = ["bibliography", "external-theorems", "semantic-mapping", "implications", "trusted-base", "novelty", "decisions"]
TASKS3 = {f"LR{i}" for i in range(21, 31)}
VERILITH = {"LB-41", "LB-44"}
OTHERS3 = re.compile(r"对方|\btheorem_|\bthm_|no_desync")
FIELDS3 = {
    "bibliography": [f for f in FIELDS["bibliography"]] + ["public_date", "revision"],
    "external-theorems": ["id", "ref", "name", "at", "statement", "quantifiers", "premises", "conclusion", "shape", "read"],
    "ours": ["id", "theorem", "statement", "quantifiers", "premises", "conclusion"],
    "mapping": ["id", "aspect", "ours", "theirs", "relation", "note"],
    "implications": ["id", "left", "relation", "right", "status", "correspondence", "translation", "premises", "witness"],
    "trusted-base": ["id", "ref", "specification", "trusted_model", "toolchain", "axioms", "outside", "checked_here"],
    "decisions": ["id", "task", "question", "answer", "evidence"],
}


def load3():
    return {n: json.loads(read(f"{DIR3}/{n}.json")) for n in NAMES3}, read(DOC3)


def check3(reg, doc, first, second):
    """Round 3; [first] and [second] hold the registries it cites."""
    errs = []
    err = errs.append
    ext, mapping, nov, dec = reg["external-theorems"], reg["semantic-mapping"], reg["novelty"], reg["decisions"]
    part = {"bibliography": reg["bibliography"]["references"], "external-theorems": ext["theorems"], "ours": mapping["ours"],
            "mapping": mapping["mapping"], "implications": reg["implications"]["implications"],
            "trusted-base": reg["trusted-base"]["entries"], "decisions": dec["answers"]}
    for k, xs in part.items():
        for x in xs:
            for f in FIELDS3[k]:
                if x.get(f) in (None, "", [], {}):
                    err(f"{k} {x.get('id', '?')}: {f} is missing or empty")
    if errs:
        return errs

    books = {b["id"] for b in first["bibliography"] + second["bibliography"] + part["bibliography"]}
    earlier = {x["id"] for k in ("claims", "bibliography", "correspondence") for x in first[k]}
    earlier |= {x["id"] for x in second["bibliography"] + second["correspondence"] + second["implications"]["implications"]
                + second["semantics"]["definitions"] + second["decisions"]["answers"]}
    flat = [x["id"] for xs in part.values() for x in xs]
    for i in sorted({i for i in flat if flat.count(i) > 1 or i in earlier}):
        err(f"{i}: used twice")
    every = set(flat) | earlier

    for b in part["bibliography"]:
        if b["access"] not in ACCESS or b["kind"] not in KINDS or not b["link"].startswith("https://"):
            err(f"{b['id']}: unknown access or kind, or no stable link")
    for q in reg["bibliography"]["queries"]:
        for i in q["kept"]:
            if i not in books:
                err(f"{q['id']}: {i} is not a registered reference")
    for x in part["external-theorems"]:
        if x["ref"] not in books:
            err(f"{x['id']}: {x['ref']} is not a registered reference")
        if x["shape"] not in ext["shapes"] or x["read"] not in ext["read"]:
            err(f"{x['id']}: unknown shape or way of reading")
    works = {x["ref"] for x in part["external-theorems"]}
    if len(works - VERILITH) < 2:
        err("external-theorems: fewer than two works besides verilith")
    for w in sorted(works - {x["ref"] for x in part["trusted-base"]}):
        err(f"{w}: a theorem is quoted and no trusted base is given")
    for x in part["ours"]:
        if not known(x["theorem"]):
            err(f"{x['id']}: no such theorem {x['theorem']}")
    for x in part["mapping"]:
        if x["relation"] not in mapping["relation"]:
            err(f"{x['id']}: unknown relation {x['relation']}")
    for x in part["implications"]:
        if x["status"] not in reg["implications"]["status"]:
            err(f"{x['id']}: unknown status {x['status']}")
        for f in ("correspondence", "translation"):
            if x[f] not in reg["implications"][f]:
                err(f"{x['id']}: unknown {f} {x[f]}")
        # What is proved is about definitions of this repository; a statement about another project's is not translated by that.
        if (x["correspondence"] == "NONE") != (x["translation"] == "NOT_APPLICABLE"):
            err(f"{x['id']}: correspondence {x['correspondence']} with translation {x['translation']}")
        if x["correspondence"] == "NONE" and OTHERS3.search(x["left"] + x["right"]):
            err(f"{x['id']}: speaks of another project and gives no correspondence")
        if (x["status"] == "OPEN") == bool(x["theorems"]):
            err(f"{x['id']}: {x['status']} {'names a theorem' if x['theorems'] else 'names no theorem'}")
        if x["status"] == "OPEN" and x["premises"] in NOTHING:
            err(f"{x['id']}: OPEN does not say what is missing")
        for r in x["theorems"]:
            if not known(r):
                err(f"{x['id']}: no such theorem {r}")
    if missing := TASKS3 - {x["task"] for x in dec["answers"]}:
        err(f"no answer for {', '.join(sorted(missing))}")
    for x in dec["answers"]:
        for i in x["evidence"]:
            if i not in every:
                err(f"{x['id']}: {i} is not registered")
    judged = [i for x in nov["assessments"] for i in x["items"]]
    for x in part["implications"]:
        if judged.count(x["id"]) != (x["status"] != "OPEN"):
            err(f"{x['id']}: {x['status']}, assessed {judged.count(x['id'])} times")
    for x in nov["assessments"]:
        errs.extend(novelty_errors(x["items"][0], x, nov["independent_review"]))
        cells = " | ".join(["、".join(x["items"]), x["mathematics"], x["mechanisation"], x["domain"], x["review_status"]])
        if f"| {cells} |" not in doc:
            err(f"{x['items'][0]}: {DOC3} does not give its novelty and review status")
    lc = nov["LC-31"]
    if not lc["allowed"] or lc["allowed"] not in doc:
        err(f"LC-31: {DOC3} does not give the allowed wording")
    for s in lc["not_allowed"]:
        if s not in doc:
            err(f"LC-31: {DOC3} does not refuse: {s}")

    row = {m[1]: m[0] for m in re.finditer(r"^\| (L[A-Z]3?-\d+) \|.*$", doc, re.M)}
    for i in flat:
        if i not in row:
            err(f"{i}: {DOC3} has no row for it")
    for x, v in [(x, " | ".join([x["status"], x["correspondence"], x["translation"]])) for x in part["implications"]] + [(x, x["shape"]) for x in part["external-theorems"]] \
            + [(x, x["relation"]) for x in part["mapping"]]:
        if x["id"] in row and f"| {v} |" not in row[x["id"]]:
            err(f"{x['id']}: {DOC3} does not give {v}")
    every |= {n["id"] for n in dec["open"]} | {n["id"] for n in second["decisions"]["next"]}
    for m in re.finditer(r"\bL[A-Z]3?-\d+\b", doc):
        if m[0] not in every:
            err(f"{DOC3}: {m[0]} is not registered")
    for m in re.finditer(r"`(LR\w+\.\w+)`", doc):
        if not known(m[1]):
            err(f"{DOC3}: no such theorem {m[1]}")
    return sorted(set(errs), key=errs.index)


DIR4, DOC4 = "evidence/lr/round-4", "docs/lr-v4.md"
NAMES4 = ["bibliography", "terminology", "abstract-domains", "completeness", "correspondence", "applicability", "decisions"]
TASKS4 = {f"LR{i}" for i in range(31, 41)} | {"Q1", "Q2", "Q3", "Q4"}
OBJECTS4 = ["MT", "JDC", "Profile v3", "TD-α"]
FIELDS4 = {
    "bibliography": FIELDS["bibliography"] + ["problem", "transfer", "obstacle"],
    "terms": ["id", "term", "classical", "here", "theorems", "caution"],
    "objects": ["id", "object", "kind", "why", "refs"],
    "operations": ["id", "operation", "enabled", "closed", "context"],
    "notions": ["id", "notion", "definition", "gives", "here", "status"],
    "implications": ["id", "left", "relation", "right", "status", "premises", "witness"],
    "matrix": ["id", "object", "verdicts", "why"],
    "answers": ["id", "task", "question", "answer", "evidence"],
    "advice": ["id", "to", "item", "proposal", "ruling", "evidence"],
}


def load4():
    return {n: json.loads(read(f"{DIR4}/{n}.json")) for n in NAMES4}, read(DOC4)


def identifiers(x):
    """Every "id" in a registry."""
    if isinstance(x, dict):
        return ({x["id"]} if isinstance(x.get("id"), str) else set()).union(*(identifiers(v) for v in x.values()))
    return set().union(*(identifiers(v) for v in x)) if isinstance(x, list) else set()


def check4(reg, doc, earlier):
    """Round 4; [earlier] holds the identifiers of the rounds before."""
    errs = []
    err = errs.append
    dom, cor, app, dec = reg["abstract-domains"], reg["correspondence"], reg["applicability"], reg["decisions"]
    part = {"bibliography": reg["bibliography"]["references"], "terms": reg["terminology"]["terms"], "objects": dom["objects"],
            "operations": dom["operations"], "notions": reg["completeness"]["notions"], "implications": cor["implications"],
            "matrix": app["matrix"], "answers": dec["answers"], "advice": dec["advice"]}
    for k, xs in part.items():
        for x in xs:
            for f in FIELDS4[k]:
                if x.get(f) in (None, "", [], {}):
                    err(f"{k} {x.get('id', '?')}: {f} is missing or empty")
    for b in reg["bibliography"]["reused"]:
        if not all(b.get(f) for f in ("ref", "problem", "transfer", "obstacle")):
            err(f"{b.get('ref', '?')}: one of the three questions is not answered")
        elif b["ref"] not in earlier:
            err(f"{b['ref']}: reused and not registered before")
    if errs:
        return errs

    flat = [x["id"] for xs in part.values() for x in xs]
    for i in sorted({i for i in flat if flat.count(i) > 1 or i in earlier}):
        err(f"{i}: used twice")
    every = set(flat) | earlier | {n["id"] for n in dec["next"]}

    def refs(who, rs):
        for r in rs:
            if not known(r):
                err(f"{who}: no such theorem or file: {r}")

    def among(who, xs):
        for i in xs:
            if i not in every:
                err(f"{who}: {i} is not registered")

    for b in part["bibliography"]:
        if b["access"] not in ACCESS or b["kind"] not in KINDS or not b["link"].startswith("https://"):
            err(f"{b['id']}: unknown access or kind, or no stable link")
    for q in reg["bibliography"]["queries"]:
        among(q["id"], q["kept"])
    for x in part["terms"]:
        refs(x["id"], x["theorems"])
    for x in part["objects"]:
        refs(x["id"], x["refs"])
        if x["kind"] not in dom["kinds"]:
            err(f"{x['id']}: unknown kind {x['kind']}")
    for x in part["notions"]:
        refs(x["id"], x["refs"])
        if x["status"] not in reg["completeness"]["status"]:
            err(f"{x['id']}: unknown status {x['status']}")
        if (x["status"] == "NOT_STUDIED") == bool(x["refs"]):
            err(f"{x['id']}: {x['status']} {'names a theorem' if x['refs'] else 'names no theorem'}")
    for x in part["implications"]:
        refs(x["id"], x["theorems"])
        among(x["id"], x["sources"])
        s = x["status"]
        if s not in cor["status"]:
            err(f"{x['id']}: unknown status {s}")
        if (s in {"PROVED", "REFUTED"}) != bool(x["theorems"]):
            err(f"{x['id']}: {s} {'names a theorem' if x['theorems'] else 'names no theorem'}")
        if s == "OPEN" and x["premises"] in NOTHING:
            err(f"{x['id']}: OPEN does not say what is missing")
    for x in part["matrix"]:
        if len(x["verdicts"]) != len(app["tools"]) or not set(x["verdicts"]) <= set(app["verdicts"]):
            err(f"{x['id']}: not one known verdict for each tool")
    for o in OBJECTS4:
        if sum(x["object"].startswith(o) for x in part["matrix"]) != 1:
            err(f"applicability: {o} is not judged once")
    for r in app["existence"]["rows"]:
        if len(r["cells"]) != len(app["existence"]["columns"]):
            err(f"existence: {r['object']} does not answer every column")
    if missing := TASKS4 - {x["task"] for x in dec["answers"]}:
        err(f"no answer for {', '.join(sorted(missing))}")
    for x in part["answers"] + part["advice"]:
        among(x["id"], x["evidence"])
    for x in part["advice"]:
        if x["to"] not in {"TD", "JD"}:
            err(f"{x['id']}: advice to {x['to']}")
        if x["ruling"] not in dec["rulings"]:
            err(f"{x['id']}: unknown ruling {x['ruling']}")
    for x in dec["tools"]:
        if x["decision"] not in {"ADOPT", "REFERENCE", "REJECT"}:
            err(f"{x['tool']}: unknown decision {x['decision']}")
    judged = [i for x in cor["assessments"] for i in x["items"]]
    for x in part["implications"]:
        if judged.count(x["id"]) != (x["status"] in {"PROVED", "REFUTED"}):
            err(f"{x['id']}: {x['status']}, assessed {judged.count(x['id'])} times")
    for x in cor["assessments"]:
        errs.extend(novelty_errors(x["items"][0], x, cor["independent_review"]))
        cells = " | ".join(["、".join(x["items"]), x["mathematics"], x["mechanisation"], x["domain"], x["review_status"]])
        if f"| {cells} |" not in doc:
            err(f"{x['items'][0]}: {DOC4} does not give its novelty and review status")

    row = {}
    for m in re.finditer(r"^\| (L[A-Z]-\d+) \|.*$", doc, re.M):
        row.setdefault(m[1], m[0])  # the assessments, later, may also begin with an identifier
    shown = [(x, x["status"]) for x in part["implications"] + part["notions"]] + [(x, x["kind"]) for x in part["objects"]] \
        + [(x, " | ".join(x["verdicts"])) for x in part["matrix"]] + [(x, f"{x['proposal']} | {x['ruling']}") for x in part["advice"]] \
        + [(x, " | ".join([x["problem"], x["transfer"], x["obstacle"]])) for x in part["bibliography"]]
    for i in flat:
        if i not in row:
            err(f"{i}: {DOC4} has no row for it")
    for x, v in shown:
        if x["id"] in row and f"| {v} |" not in row[x["id"]]:
            err(f"{x['id']}: {DOC4} does not give {v}")
    for m in re.finditer(r"\bL[A-Z]-\d+\b", doc):
        if m[0] not in every:
            err(f"{DOC4}: {m[0]} is not registered")
    for m in re.finditer(r"`((?:LR|TD|JD|JC)\w+\.\w+)`", doc):
        if not known(m[1]):
            err(f"{DOC4}: no such theorem {m[1]}")
    return sorted(set(errs), key=errs.index)


def before4():
    return set().union(*(identifiers(r[0]) for r in (load(), load2(), load3())))


DIR5, DOC5 = "evidence/lr/round-5", "docs/lr-v5.md"
NAMES5 = ["bibliography", "theory-objects", "combination", "common-abstraction", "preservation", "applicability", "decisions"]
TASKS5 = {f"LR{i}" for i in range(41, 51)} | {"Q1", "Q2", "Q3", "Q4", "Q5", "FINAL"}
FIELDS5 = {
    "bibliography": FIELDS4["bibliography"] + ["original", "conditions"],
    "objects": ["id", "object", "symbol", "formal", "meaning", "duty"],
    "labels": ["id", "source", "example", "use", "verdict_task", "explain_task"],
    "implications": FIELDS4["implications"],
    "conditions": ["id", "question", "condition", "theorems", "note"],
    "stages": ["id", "step", "adds", "keeps", "loses"],
    "properties": ["id", "property", "cells", "premise", "theorems"],
    "matrix": FIELDS4["matrix"],
    "answers": FIELDS4["answers"],
    "advice": FIELDS4["advice"],
}


def load5():
    return {n: json.loads(read(f"{DIR5}/{n}.json")) for n in NAMES5}, read(DOC5)


def check5(reg, doc, earlier):
    """Round 5: every external theory says its own question and conditions,
    every relation has a theorem or says what is missing, every structure is
    judged for every property, and the report has each row as registered."""
    errs = []
    err = errs.append
    com, app, dec, pre = reg["combination"], reg["applicability"], reg["decisions"], reg["preservation"]
    part = {"bibliography": reg["bibliography"]["references"], "objects": reg["theory-objects"]["objects"],
            "labels": reg["theory-objects"]["labels"], "implications": com["implications"],
            "conditions": reg["common-abstraction"]["conditions"], "stages": reg["common-abstraction"]["stages"],
            "properties": pre["properties"], "matrix": app["matrix"], "answers": dec["answers"], "advice": dec["advice"]}
    for k, xs in part.items():
        for x in xs:
            for f in FIELDS5[k]:
                if x.get(f) in (None, "", [], {}):
                    err(f"{k} {x.get('id', '?')}: {f} is missing or empty")
    if errs:
        return errs

    flat = [x["id"] for xs in part.values() for x in xs]
    for i in sorted({i for i in flat if flat.count(i) > 1 or i in earlier}):
        err(f"{i}: used twice")
    every = set(flat) | earlier | {n["id"] for n in dec["next"]}

    def among(who, xs):
        for i in xs:
            if i not in every:
                err(f"{who}: {i} is not registered")

    named = [(x["id"], x["theorems"]) for k in ("implications", "conditions", "properties") for x in part[k]]
    named += [("combination: method", com["method"]["theorems"])] + [(r["name"], [r["theorem"]]) for r in com["readings"]]
    for who, ts in named:
        for t in ts:
            if not known(t):
                err(f"{who}: no such theorem or file: {t}")
    for b in part["bibliography"]:
        if b["access"] not in ACCESS or b["kind"] not in KINDS or not b["link"].startswith("https://"):
            err(f"{b['id']}: unknown access or kind, or no stable link")
    for b in reg["bibliography"]["reused"]:
        among("reused", [b["ref"]])
    for x in reg["bibliography"]["queries"]:
        among(x["id"], x["kept"])
    for x in part["implications"]:
        among(x["id"], x["sources"])
        s = x["status"]
        if s not in com["status"]:
            err(f"{x['id']}: unknown status {s}")
        if (s != "OPEN") != bool(x["theorems"]):
            err(f"{x['id']}: {s} {'names a theorem' if x['theorems'] else 'names no theorem'}")
        if s in {"OPEN", "REDUCTION_PROVED"} and x["premises"] in NOTHING:
            err(f"{x['id']}: {s} does not say what is missing")
        if s in {"REFUTED", "REDUCTION_PROVED"} and x["witness"] in NOTHING:
            err(f"{x['id']}: {s} without its witness")
    for x in part["properties"]:
        if len(x["cells"]) != len(pre["structures"]):
            err(f"{x['id']}: not one answer for each structure")
    for x in part["matrix"]:
        if len(x["verdicts"]) != len(app["tools"]) or not set(x["verdicts"]) <= set(app["verdicts"]):
            err(f"{x['id']}: not one known verdict for each tool")
    if missing := TASKS5 - {x["task"] for x in dec["answers"]}:
        err(f"no answer for {', '.join(sorted(missing))}")
    for x in part["answers"] + part["advice"]:
        among(x["id"], x["evidence"])
    for x in part["advice"]:
        if x["to"] not in {"TD", "JD"}:
            err(f"{x['id']}: advice to {x['to']}")
        if x["ruling"] not in dec["rulings"]:
            err(f"{x['id']}: unknown ruling {x['ruling']}")
    judged = [i for x in dec["assessments"] for i in x["items"]]
    for x in part["implications"]:
        if judged.count(x["id"]) != (x["status"] != "OPEN"):
            err(f"{x['id']}: {x['status']}, assessed {judged.count(x['id'])} times")
    for x in dec["assessments"]:
        errs.extend(novelty_errors(x["items"][0], x, dec["independent_review"]))

    row = {}
    for m in re.finditer(r"^\| (L[A-Z]-\d+) \|.*$", doc, re.M):
        row.setdefault(m[1], m[0])
    shown = {"implications": ["left", "right", "status", "premises", "witness"], "objects": ["symbol", "duty"],
             "labels": ["use", "verdict_task", "explain_task"], "conditions": ["condition"], "stages": ["keeps", "loses"],
             "properties": ["cells", "premise"], "matrix": ["verdicts"], "answers": ["answer"], "advice": ["proposal", "ruling"],
             "bibliography": ["original", "conditions", "problem", "transfer", "obstacle"]}
    for k, xs in part.items():
        for x in xs:
            if x["id"] not in row:
                err(f"{x['id']}: {DOC5} has no row for it")
                continue
            for f in shown[k]:
                v = " | ".join(x[f]) if isinstance(x[f], list) else x[f]
                if f"| {v} |" not in row[x["id"]]:
                    err(f"{x['id']}: {DOC5} does not give {v}")
    for m in re.finditer(r"\bL[A-Z]-\d+\b", doc):
        if m[0] not in every:
            err(f"{DOC5}: {m[0]} is not registered")
    for m in re.finditer(r"`((?:LR|TD|JD|JC)\w+\.\w+)`", doc):
        if not known(m[1]):
            err(f"{DOC5}: no such theorem {m[1]}")
    return sorted(set(errs), key=errs.index)


def before5():
    return before4() | identifiers(load4()[0])


DIR6, DOC6 = "evidence/lr/round-6", "docs/lr-v6.md"
PARTS6 = ["partial-theories", "complementarity", "redundancy", "joint-explanation", "preservation", "applicability"]
NAMES6 = ["bibliography", *PARTS6, "decisions"]
TASKS6 = {f"LR{i}" for i in range(51, 61)} | {"FINAL"}
FIELDS6 = {
    "bibliography": FIELDS5["bibliography"],
    "implications": FIELDS5["implications"],
    "states": ["id", "state", "definition", "report", "obligation"],
    "ranges": ["id", "name", "formula", "use"],
    "kinds": ["id", "kind", "criterion", "example", "removable", "theorems"],
    "levels": ["id", "level", "formula", "upgrade", "theorems"],
    "steps": ["id", "step", "kept", "gained", "lost", "recover", "history", "theorems"],
    "assets": ["id", "asset", "quantifier", "object", "answers", "applies", "gain", "missing", "theorems"],
    "answers": FIELDS5["answers"],
    "advice": FIELDS5["advice"],
}


def load6():
    return {n: json.loads(read(f"{DIR6}/{n}.json")) for n in NAMES6}, read(DOC6)


LISTS6 = {"states": "partial-theories", "ranges": "partial-theories", "kinds": "redundancy", "levels": "joint-explanation",
          "steps": "preservation", "assets": "applicability"}


def check6(reg, doc, earlier):
    return check_parts(reg, doc, earlier, DOC6, PARTS6, LISTS6, FIELDS6, TASKS6, {"TD", "JD"})


def check_parts(reg, doc, earlier, name, files, lists, fields, tasks, readers):
    """Rounds 6 and later: every relation has a theorem or says what is
    missing, every row of [lists] is judged in full, and the report has each
    row as registered."""
    errs = []
    err = errs.append
    dec = reg["decisions"]
    part = {"bibliography": reg["bibliography"]["references"], "implications": [x for n in files for x in reg[n]["implications"]],
            **{k: reg[n][k] for k, n in lists.items()}, "answers": dec["answers"], "advice": dec["advice"]}
    for k, xs in part.items():
        for x in xs:
            for f in fields[k]:
                if x.get(f) in (None, "", [], {}) and not (k == "implications" and f in {"theorems", "sources"}):
                    err(f"{k} {x.get('id', '?')}: {f} is missing or empty")
    if errs:
        return errs

    flat = [x["id"] for xs in part.values() for x in xs]
    for i in sorted({i for i in flat if flat.count(i) > 1 or i in earlier}):
        err(f"{i}: used twice")
    every = set(flat) | earlier | {n["id"] for n in dec["next"]} | {x["id"] for x in reg["bibliography"]["queries"]}
    every |= {x["id"] for x in dec["closed"] if x.get("question")}  # asked and answered in this round
    cited = [(x["id"], x["sources"]) for x in part["implications"]] + [(x["id"], x["evidence"]) for x in part["answers"] + part["advice"]]
    cited += [("reused", [b["ref"]]) for b in reg["bibliography"]["reused"]] + [(x["id"], x["kept"]) for x in reg["bibliography"]["queries"]]
    cited += [("closed", [x["id"]]) for x in dec["closed"]]
    for who, xs in cited:
        for i in xs:
            if i not in every:
                err(f"{who}: {i} is not registered")
    for x in [x for k in part for x in part[k]]:
        for t in x.get("theorems", []):
            if not known(t):
                err(f"{x['id']}: no such theorem or file: {t}")
    for b in part["bibliography"]:
        if b["access"] not in ACCESS or b["kind"] not in KINDS or not b["link"].startswith("https://"):
            err(f"{b['id']}: unknown access or kind, or no stable link")
    judged = [i for x in dec["assessments"] for i in x["items"]]
    for x in part["implications"]:
        s = x["status"]
        if s not in {"PROVED", "REFUTED", "OPEN"}:
            err(f"{x['id']}: unknown status {s}")
        if (s != "OPEN") != bool(x["theorems"]):
            err(f"{x['id']}: {s} {'names a theorem' if x['theorems'] else 'names no theorem'}")
        if s == "OPEN" and x["premises"] in NOTHING:
            err(f"{x['id']}: OPEN does not say what is missing")
        if s == "REFUTED" and x["witness"] in NOTHING:
            err(f"{x['id']}: REFUTED without its witness")
        if judged.count(x["id"]) != (s != "OPEN"):
            err(f"{x['id']}: {s}, assessed {judged.count(x['id'])} times")
    if missing := tasks - {x["task"] for x in dec["answers"]}:
        err(f"no answer for {', '.join(sorted(missing))}")
    for x in part["advice"]:
        if x["to"] not in readers:
            err(f"{x['id']}: advice to {x['to']}")
        if x["ruling"] not in dec["rulings"]:
            err(f"{x['id']}: unknown ruling {x['ruling']}")
    for x in dec["assessments"]:
        errs.extend(novelty_errors(x["items"][0], x, dec["independent_review"]))

    row = {}
    for m in re.finditer(r"^\| (L[A-Z]-\d+) \|.*$", doc, re.M):
        row.setdefault(m[1], m[0])
    hidden = {"id", "title", "authors", "year", "venue", "identifier", "link", "direction", "kind", "access", "locations"}
    for k, xs in part.items():
        for x in xs:
            if x["id"] not in row:
                err(f"{x['id']}: {name} has no row for it")
                continue
            for f in fields[k]:
                if (k == "bibliography" and f in hidden) or not isinstance(x[f], str):
                    continue
                v = dec["rulings"].get(x[f], x[f]) if f == "ruling" else x[f]
                if f"| {v.replace('|', chr(92) + '|')} |" not in row[x["id"]]:
                    err(f"{x['id']}: {name} does not give {v}")
    for m in re.finditer(r"\bL[A-Z]-\d+\b", doc):
        if m[0] not in every:
            err(f"{name}: {m[0]} is not registered")
    for m in re.finditer(r"`((?:LR|TD|JD|JC)\w+\.\w+)`", doc):
        if not known(m[1]):
            err(f"{name}: no such theorem {m[1]}")
    return sorted(set(errs), key=errs.index)


def before6():
    return before5() | identifiers(load5()[0])


DIR7, DOC7 = "evidence/lr/round-7", "docs/lr-v7.md"
PARTS7 = ["explanation", "provenance", "preservation", "redundancy", "applicability"]
NAMES7 = ["bibliography", *PARTS7, "decisions"]
TASKS7 = {f"LR{i}" for i in range(61, 71)} | {"Q1", "Q2", "Q3", "Q4", "Q5", "FINAL"}
LISTS7 = {"objects": "explanation", "levels": "preservation", "checks": "preservation", "observations": "applicability"}
FIELDS7 = {
    **{k: FIELDS6[k] for k in ("bibliography", "implications", "answers", "advice")},
    "objects": ["id", "object", "formal", "meaning", "distinct"],
    "levels": ["id", "level", "question", "condition", "theorems"],
    "checks": ["id", "step", "check", "failure", "theorems"],
    "observations": ["id", "observation", "verdict", "explains", "source", "late", "note", "theorems"],
}


def load7():
    return {n: json.loads(read(f"{DIR7}/{n}.json")) for n in NAMES7}, read(DOC7)


def check7(reg, doc, earlier):
    return check_parts(reg, doc, earlier, DOC7, PARTS7, LISTS7, FIELDS7, TASKS7, {"TD", "JD", "EB"})


def before7():
    return before6() | identifiers(load6()[0])


DIR8, DOC8 = "evidence/lr/round-8", "docs/lr-v8.md"
PARTS8 = ["sigma"]
NAMES8 = ["bibliography", *PARTS8, "decisions"]
TASKS8 = {"RQ1", "RQ2", "RQ3", "FINAL"}
LISTS8 = {"members": "sigma"}
FIELDS8 = {
    **{k: FIELDS6[k] for k in ("bibliography", "implications", "answers", "advice")},
    "members": ["id", "member", "reuse", "distinction", "abstraction", "theorems"],
}


def load8():
    return {n: json.loads(read(f"{DIR8}/{n}.json")) for n in NAMES8}, read(DOC8)


def check8(reg, doc, earlier):
    """The application of round 7 to the members of TD-Sigma v0.1."""
    return check_parts(reg, doc, earlier, DOC8, PARTS8, LISTS8, FIELDS8, TASKS8, {"TD"})


def before8():
    return before7() | identifiers(load7()[0])


def main():
    errs = check(*load()) + check2(*load2(), load()[0]) + check3(*load3(), load()[0], load2()[0]) \
        + check4(*load4(), before4()) + check5(*load5(), before5()) \
        + check6(*load6(), before6()) + check7(*load7(), before7()) + check8(*load8(), before8())
    for e in errs:
        print("FAIL", e)
    if not errs:
        reg, _ = load()
        n = {k: len(reg[k]) for k in FIELDS}
        print(f"OK {n['claims']} claims, {n['correspondence']} correspondences, {n['bibliography']} references")
        reg, _ = load2()
        print(f"OK {len(reg['implications']['implications'])} implications, {len(reg['correspondence'])} correspondences, "
              f"{len(reg['bibliography'])} references in round 2")
        reg, _ = load3()
        print(f"OK {len(reg['external-theorems']['theorems'])} external theorems, {len(reg['implications']['implications'])} implications, "
              f"{len(reg['semantic-mapping']['mapping'])} mappings in round 3")
        reg, _ = load4()
        print(f"OK {len(reg['correspondence']['implications'])} implications, {len(reg['bibliography']['references'])} references, "
              f"{len(reg['decisions']['advice'])} proposals in round 4")
        reg, _ = load5()
        print(f"OK {len(reg['combination']['implications'])} implications, {len(reg['bibliography']['references'])} references, "
              f"{len(reg['decisions']['advice'])} proposals in round 5")
        reg, _ = load6()
        print(f"OK {sum(len(reg[n]['implications']) for n in PARTS6)} implications, {len(reg['bibliography']['references'])} references, "
              f"{len(reg['decisions']['advice'])} proposals in round 6")
        reg, _ = load7()
        print(f"OK {sum(len(reg[n]['implications']) for n in PARTS7)} implications, {len(reg['bibliography']['references'])} references, "
              f"{len(reg['decisions']['advice'])} proposals in round 7")
        reg, _ = load8()
        print(f"OK {len(reg['sigma']['implications'])} implications, {len(reg['sigma']['members'])} members, "
              f"{len(reg['decisions']['advice'])} proposals in round 8")
    return bool(errs)


if __name__ == "__main__":
    sys.exit(main())
