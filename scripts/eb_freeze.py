#!/usr/bin/env python3
"""EB-II-C1: the registered experiment, its rehearsal and the candidate for the freeze (EB36-EB40).

  eb_freeze.py                  checks everything of round 4: the migration, the models of
                                format 3, the experiment, the rehearsal, the manifest, the report
  eb_freeze.py --write          writes rehearsal.json and the hashes of freeze.json
  eb_freeze.py package B SALT STAGE   the blinded material of stage 1 or 2 from a bundle of format 3
  eb_freeze.py commit B NONCE   the commitment to a coding; NONCE is a file with 64 hex digits
  eb_freeze.py analyse A B [DIR]      the registered analysis of two codings (experiment.json, "analysis");
                                DIR holds the archived texts, for the quotations

The analysis is fixed before any coding starts, so this program is the plan as
much as experiment.json is.  Agreement, faithfulness and sufficiency are three
answers to three questions; nothing here combines them.
"""
import collections, copy, hashlib, json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_bundle as B

E, eb, load = B.E, B.eb, B.load
DIR, DOC, GUIDE = B.DIR, "docs/eb-ii-c1-v1.md", E.GUIDE
MARK = re.compile(r"<!-- eb4:([\w.-]+) -->(.*?)<!-- /eb4 -->")
OUT, MISSING = "OUT_OF_SCOPE", "MISSING"


# ---- the registered analysis (EB37) ----------------------------------------

def outcomes(c):
    """item -> target -> the coder's answer; a unit out of scope has none."""
    out = {}
    for i, u in c.units.items():
        value = lambda q: OUT if not u["scope"]["in"] else {True: "VIOLATED", False: "ABSENT", None: "UNDETERMINED"}[c.concluded(u, q)]
        out[c.more[i]["item"]] = {q: value(q) for q in eb.TARGETS}
    return out


def whole(a, b, items, get):
    """Agreement over every registered item: what a coder left out agrees with
    nothing, so that dropping hard items cannot raise the figure."""
    pairs = [(get(a.get(i)), get(b.get(i))) for i in items]
    r = E.compare([(x, y if y != MISSING else "MISSING in the second") for x, y in pairs])
    table = collections.Counter(f"{x} / {y}" for x, y in pairs)
    return {**r, "table": dict(sorted(table.items()))}


def analyse(P, a, b, items, texts=None):
    """a, b: codings of format 3 without errors, as B.check gives them, with their
    bundles.  items: item -> group, the registered sample."""
    (ca, ba), (cb, bb) = a, b
    if any(set(outcomes(c)) - set(items) for c in (ca, cb)):
        raise ValueError("a unit is not one of the registered items")
    read = lambda x: {(next(s["origin"] for s in x["raw"]["sources"] if s["id"] == t["source"]), t["sha256"], t["range"]) for t in x["raw"]["texts"] if t["id"] in x["coding"]["read"]}
    both = (ca, cb)
    out = {"access": {"same_texts": read(ba) == read(bb), "first": {k: ba["coding"][k] for k in ("access", "labels")}, "second": {k: bb["coding"][k] for k in ("access", "labels")}}}
    out["primary"] = {q: {g: whole(outcomes(ca), outcomes(cb), [i for i in items if g in ("ALL", items[i])], lambda x: x[q] if x else MISSING)
                          for g in ("ALL", *sorted(set(items.values())))} for q in eb.TARGETS}
    cause = lambda c: {c.more[i]["item"]: c.more[i]["scope"]["cause"] for i in c.units}
    out["cause"] = whole(cause(ca), cause(cb), list(items), lambda x: x or MISSING)
    out["agreement"] = E.agreement(P, E.view(ca), E.view(cb))
    if texts is not None:                                # by program: only whether the words are there
        out["faithfulness"] = {}
        for name, x in (("first", ba), ("second", bb)):
            fs = B.faithful(x, texts)
            out["faithfulness"][name] = {"found": sum(k for k, _, _ in fs.values()), "quotations": sum(n for _, n, _ in fs.values()), "not_found": sorted(i for _, _, m in fs.values() for i in m)}
    out["sufficiency"] = {"first": E.bounds(ca), "second": E.bounds(cb), "joint": out["agreement"]["BOUNDS"]}
    absent = lambda c: sorted(set(items) - set(outcomes(c)))
    unread = lambda c: sorted(f"{c.more[r['unit']]['item']} {r['target']}" for r in c.l["reasons"] if r["reason"] == "NOT_READ")
    out["missing"] = {k: {"first": f(ca), "second": f(cb)} for k, f in (("items", absent), ("not_read", unread))}
    return out


# ---- the rehearsal on synthetic material (EB39) ----------------------------

def renamed(b, mark):
    """The same content under other identifiers: two coders do not number alike."""
    kinds = "FCT|EU|PHN|RPT|SYS|EXE|XC|SUF|CND"
    return json.loads(re.sub(rf'"({kinds})-(\w+)"', rf'"\1-{mark}\2"', json.dumps(b, ensure_ascii=False)))


def pools(b):
    """phenomenon -> [source, place, quotation], all that a package is made of."""
    text = {t["id"]: t["source"] for t in b["raw"]["texts"]}
    report = {r["id"]: text[r["text"]] for r in b["raw"]["reports"]}
    of = {r: p["id"] for p in b["raw"]["phenomena"] for r in p["reports"]}
    out = {p["id"]: [] for p in b["raw"]["phenomena"]}
    for f in b["raw"]["facts"]:
        if f["quote"]:
            out[of[f["report"]]].append({"source": report[f["report"]], "locator": f["locator"], "quote": f["quote"]})
    return out


def package(b, salt, stage):
    src = {s["id"]: {"title": s["title"], "url": s["origin"]} for s in b["raw"]["sources"]}
    texts = {s: {"sha256": t["sha256"], "range": t["range"]} for s, t in B.cited_text(b["raw"]).items()}
    return E.package(salt, stage, pools(b), src, texts)


def synthetic():
    """The first coding of the rehearsal, and the texts it cites."""
    M = load(E.DIR + "models.json")
    base, layer = load(M["base"]), copy.deepcopy(M["layer"])
    base["raw"]["claims"] = []
    layer["material"] = E.digest(base["raw"])
    b = B.up(base, layer)
    b["raw"]["texts"] = [t for t in b["raw"]["texts"] if not t["id"].endswith("-R")]
    source, texts = {r["id"]: "SRC-" + r["text"][4:] for r in b["raw"]["reports"]}, {}
    for s in b["raw"]["sources"]:                        # named apart from the identifiers of the coding
        s["title"], s["origin"] = "合成文献 " + s["id"][4:], "synthetic:" + s["id"][4:]
        texts[s["id"]] = "\n".join([f["quote"] for f in b["raw"]["facts"] if source.get(f["report"]) == s["id"]] + [x["quote"] for x in b["raw"]["excerpts"] if x["text"].split("-")[1] == s["id"][4:]])
    for t in b["raw"]["texts"]:
        t.update(sha256=hashlib.sha256(texts[t["source"]].encode()).hexdigest(), range="FULL", extraction="synthetic")
    keep = {t["source"]: t["id"] for t in b["raw"]["texts"]}
    for x in b["raw"]["excerpts"]:
        x["text"] = keep["SRC-" + x["text"].split("-")[1]]
    b["coding"].update(access="ORIGINALS", read=sorted(keep.values()), labels="ATTESTED_NONE", labels_why="合成")
    return b, texts


def signed(b, unit, q, party, at, **bad):
    """b with a complete review of one claim; bad: item -> another finding."""
    b = copy.deepcopy(b)
    two, lay, more = B.down(b)
    c = E.Coding(two, lay, B.rules(), more)
    x = next(x for x in c.l["claims"] if (x["unit"], x["target"]) == (unit, q))
    s = next(u for u in b["raw"]["units"] if u["id"] == unit)["conclusions"][q]["sufficiency"]
    s["reviews"].append({"party": party, "at": at, "against": E.against(c, x), "facts": E.to_check(c, x),
                         "items": [{"item": k, "finding": bad.get(k, "HOLDS"), "why": "合成"} for k in B.rules()["duties"][x["claim"]]["items"]]})
    return b


def recount(b, at, event, why):
    """b with the step of its history that the present reviews call for."""
    b = copy.deepcopy(b)
    two, lay, more = B.down(b)
    b["history"].append({"at": at, "event": event, "bounds": E.bounds(E.Coding(two, lay, B.rules(), more)), "why": why})
    return b


def rehearse(spec):
    """Every step of the experiment, from the material to the figures, on
    synthetic material.  spec: the edits that make the first coding complete, and
    the second out of the first.  The figures prove nothing but that the steps fit."""
    P, salt, out = B.rules(), b"rehearsal of EB-II-C1", {}
    good = lambda b: (lambda c, errs: c if not errs else sys.exit(f"rehearsal: {errs}"))(*B.check(b))
    raw, texts = synthetic()
    first = eb.edited(raw, spec["first"])
    packs = [package(first, salt, s) for s in (1, 2)]
    secret = {f["statement"] for f in first["raw"]["facts"]} - {f["quote"] for f in first["raw"]["facts"]}
    out["1 material"] = {"items": len(packs[1]["items"]), "places": len(packs[0]["places"]), "leaks": [E.leaks(p, secret) for p in packs]}
    item = {i: f"ITEM-{n:02}" for n, i in enumerate(E.order(salt, list(pools(first))), 1)}
    for p in first["raw"]["phenomena"]:
        p["item"] = item[p["id"]]
    second = eb.edited(first, spec["second"])
    second["raw"]["units"] = [u for u in second["raw"]["units"] if u["phenomenon"] not in spec["left_out"]]
    second["raw"]["phenomena"] = [p for p in second["raw"]["phenomena"] if p["id"] not in spec["left_out"]]
    second = renamed(second, "B")
    first = recount(first, "2026-01-10", "VERSION", "提交")
    first["history"] = first["history"][-1:]
    second = recount(second, "2026-01-10", "VERSION", "提交")
    second["history"] = second["history"][-1:]
    out["2 coding"] = {k: sorted({e for e, _ in B.check(b)[1]}) for k, b in (("first", first), ("second", second))}
    nonce = ["aa" * 32, "bb" * 32]
    seals = [B.commit(b, n) for b, n in zip((first, second), nonce)]
    late = eb.edited(second, spec["late"])               # a changed mind after the exchange
    out["3 exchange"] = {"as committed": [B.commit(b, n) == s for b, n, s in zip((first, second), nonce, seals)], "changed afterwards": B.commit(late, nonce[1]) == seals[1]}
    groups = {i: "CONTROL" if p in spec["controls"] else "MAIN" for p, i in item.items()}
    out["4 analysis"] = analyse(P, (good(first), first), (good(second), second), groups, texts)
    a = recount(signed(signed(first, "EU-1", "Q-CROSS", "P-REV", "2026-01-12"), "EU-4", "Q-CROSS", "P-REV", "2026-01-12"), "2026-01-12", "REVIEW", "复核")
    b = recount(signed(second, "EU-B4", "Q-CROSS", "P-REV", "2026-01-12"), "2026-01-12", "REVIEW", "复核")
    ca, cb = good(a), good(b)
    joint = E.agreement(P, E.view(ca), E.view(cb))["BOUNDS"]
    out["5 review"] = {"first": E.bounds(ca), "second": E.bounds(cb), "joint": joint}
    n = next(n for n, t in enumerate(a["raw"]["texts"]) if t["source"] == spec["changed_source"])
    moved = eb.edited(a, [[["raw", "texts", n, "sha256"], "1" * 64], [["raw", "texts", n, "version"], "2"]])
    out["6 a source changes"] = {"without recounting": sorted({e for e, _ in B.check(moved)[1]}), "recounted": E.bounds(good(recount(moved, "2026-01-13", "VERSION", "来源换了版本")))}
    va, vb = outcomes(ca), outcomes(cb)
    split = sorted(f"{i} {q}" for i in item.values() for q in eb.TARGETS if va.get(i, {}).get(q) != vb.get(i, {}).get(q))
    out["7 adjudication"] = {"disagreements": split, "classified": spec["classes"], "originals_unchanged": [B.commit(x, k) == s for x, k, s in zip((first, second), nonce, seals)]}
    if set(spec["classes"]) != set(split) or not set(spec["classes"].values()) <= set(load(DIR + "experiment.json")["disagreements"]):
        sys.exit("rehearsal: not every disagreement has its kind: " + ", ".join(split))
    return json.loads(json.dumps(out))


# ---- the checks ------------------------------------------------------------

def order_free(l):
    return {k: sorted(v, key=str) if isinstance(v, list) and k != "history" else v for k, v in l.items()}


def check_migration(say):
    """Rounds 2 and 3 come out of format 3 as they went in, and so do their results."""
    old = {}
    for part, f in B.MIGRATED.items():
        b, l, new = load(E.PARTS[part]), load(E.DIR + f"layer-{part}.json"), load(f)
        if B.up(b, l) != new:
            say(f"{f}: not the migration of round 3")
        two, lay, _ = B.down(new)
        two = B.counted(two)[0]
        if two != b or order_free(lay) != order_free(l):
            say(f"{f}: going back does not give rounds 2 and 3")
        for code, what in B.check(new)[1]:
            say(f"{f}: {code}: {what}")
        old[part] = E.Coding(two, lay)
    was = load(E.DIR + "results.json")
    now = json.loads(json.dumps(E.report(E.PROTOCOL, old)))
    by = lambda r: {**r, "claims": sorted(r["claims"], key=str), "conditions": sorted(r["conditions"], key=str)}
    if by(now) != by(was):
        say("the results of round 3 are not recomputed from format 3")


def model_cases():
    """(model, codes found) for the defects of format 3."""
    base, _ = synthetic()
    base = eb.edited(base, load(DIR + "rehearsal.json")["spec"]["first"])
    trial = load(B.MIGRATED["main"])
    for m in load(DIR + "models.json")["models"]:
        b = eb.edited(trial if m.get("base") == "trial" else base, m["edits"])
        if m.get("seal"):
            b["lifecycle"]["commitment"] = {"manifest": B.commit(b, "cc" * 32), "nonce": "cc" * 32, "published_at": "2026-01-05"}
            b = eb.edited(b, m["seal"])
        yield m, sorted({e for e, _ in B.check(b)[1]})


def check_experiment(X, say):
    P = B.rules()
    rule = load(E.pilot.DIR + "selection.json")
    want = {i: "CONTROL" if s == "CONTROL" else "MAIN" for i, s in E.pilot.select(rule)}
    if X["sample"]["items"] != want:
        say("experiment: the sample is not the one drawn in round 2")
    T = {t["source"]: t for t in load(DIR + "texts.json")["texts"]}
    used = {s["id"] for f in B.MIGRATED.values() for s in load(f)["raw"]["sources"]}
    if set(T) != used or any((t["reading"] == "verified_text") != bool(t["sha256"] and t["raw_sha256"] and t["file"]) or (t["range"] == "NONE") != (t["file"] is None) for t in T.values()):
        say("texts: not exactly the sources of the sample, or a text without its hashes")
    roles = {r["id"] for r in load(eb.DIR + "roles.json")["roles"]}
    if set(X["grades"]) != {"DEVELOPMENT", "INDEPENDENT"} or X["grades"]["DEVELOPMENT"]["RQ-13"] or X["grades"]["DEVELOPMENT"]["generalisation"] or X["grades"]["DEVELOPMENT"]["narrows_interval"]:
        say("experiment: a development coding satisfies no requirement of independence")
    if any(not set(s["by"]) <= roles for s in X["steps"]):
        say("experiment: an unknown role")
    if set(X["analysis"]["primary"]["values"]) != {"VIOLATED", "ABSENT", "UNDETERMINED", OUT, MISSING} or set(X["analysis"]["dimensions"]) != {"agreement", "faithfulness", "sufficiency"}:
        say("experiment: the analysis is not that of the program")
    for n, lo in X["analysis"]["width"].items():
        if E.binom_ci(int(n), int(n))[0] != lo:
            say(f"experiment: full agreement on {n} items gives {E.binom_ci(int(n), int(n))[0]}")
    text = E.read_guide()
    for v in [*P["certainty"], *(r for r in P["reasons"] if r != "EXC_STATED"), *P["causes"], *P["settings"]]:
        if f"`{v}`" not in text:
            say(f"{GUIDE}: does not explain {v}")
    if bad := E.guide_leaks(text):
        say(f"{GUIDE}: names what a second coder should not see: " + ", ".join(bad))


def check_conformance(say):
    """Every requirement of JD that is in force is met somewhere, or it says who meets it (EB35)."""
    C, have = load(DIR + "conformance.json"), eb.sources_of_requirements()
    want = {i for i in have if re.fullmatch(r"RQ-\d+|OQ-(01|1[0-4])", i)}
    rows = {r["id"]: r for r in C["requirements"]}
    if set(rows) != want or len(rows) != len(C["requirements"]):
        say("conformance: not exactly the requirements of JD: " + ", ".join(sorted(set(rows) ^ want)))
    codes = {c["code"] for c in B.rules()["checks"]} | {c["code"] for c in E.PROTOCOL["checks"]} | {c["code"] for c in load(eb.DIR + "benchmark-contract.json")["checks"]}
    for i, r in rows.items():
        if i in have and r["sha"] != eb.digest(have[i]):
            say(f"conformance {i}: its text changed since it was compared ({eb.digest(have[i])})")
        if r["status"] not in C["statuses"] or not r["how"] or not set(r["checks"]) <= codes or (r["status"] == "ENFORCED") != bool(r["checks"]):
            say(f"conformance {i}: status, checks or explanation")
    for r in C["clauses"]:
        with open(eb.path(r["source"]), encoding="utf-8") as f:
            if r["quote"] not in f.read():
                say(f"conformance: {r['source']} no longer says: {r['quote']}")


def sha(f):
    with open(eb.path(f), "rb") as h:
        return hashlib.sha256(h.read()).hexdigest()


def numbers(X, R, C, F):
    A = R["result"]["4 analysis"]
    T = load(DIR + "texts.json")["texts"]
    flat = {"models": len(load(DIR + "models.json")["models"]), "checks": len(B.rules()["checks"]), "texts": len(T), "texts.read": sum(t["file"] is not None for t in T),
            "items": len(X["sample"]["items"]), "frozen": len(F["files"]), "audit": len(C["audit"]), "requirements": len(C["requirements"]), "met": sum(g["state"] == "MET" for g in F["gates"]), "gates": len(F["gates"])}
    for q in eb.TARGETS:
        p = A["primary"][q]["ALL"]
        flat[f"rehearsal.{q}"] = f"{p['agree']}/{p['n']}"
    flat.update({f"width.{n}": f"{100 * lo:.0f}%" for n, lo in X["analysis"]["width"].items()})
    return flat


def run_checks():
    errs = []
    say = errs.append
    X, R, C, F = (load(DIR + f + ".json") for f in ("experiment", "rehearsal", "conformance", "freeze"))
    check_migration(say)
    codes, hit = {c["code"] for c in B.rules()["checks"]}, set()
    with open(os.path.join(E.REPO, "scripts/eb_bundle.py"), encoding="utf-8") as f:
        used = set(re.findall(r'(?:say\(|\[\()"([A-Z_]+)"', f.read()))
    if used != codes:
        say("contract: the registered checks are not those of the program: " + ", ".join(sorted(used ^ codes)))
    for m, got in model_cases():
        hit |= set(got)
        if got != m["expect"]:
            say(f"model {m['id']}: found {got}, expected {m['expect']}")
    if codes - hit:
        say("models: no defect for " + ", ".join(sorted(codes - hit)))
    check_experiment(X, say)
    check_conformance(say)
    if rehearse(R["spec"]) != R["result"]:
        say("rehearsal.json is not what the steps give; run eb_freeze.py --write")
    if F["status"] not in ("CANDIDATE", "FROZEN") or F["status"] == "FROZEN" and any(g["state"] != "MET" for g in F["gates"] if g["for"] == "CONTRACT"):
        say("freeze: frozen with an open condition")
    for f, h in F["files"].items():
        if sha(f) != h:
            say(f"freeze: {f} changed; follow the policy of freeze.json, then run eb_freeze.py --write")
    with open(eb.path(DOC), encoding="utf-8") as f:
        text = f.read()
    flat = numbers(X, R, C, F)
    for k, v in MARK.findall(text):
        if str(flat.get(k)) != v:
            say(f"{DOC}: {k} is {flat.get(k)}, not {v}")
    names = [*codes, *(g["id"] for g in F["gates"]), *(f"EB{n}" for n in range(31, 41)), "EB-F15", *X["disagreements"], *(a["id"] for a in C["audit"])]
    for i in names:
        if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", text):
            say(f"{DOC}: does not name {i}")
    return errs


def main(argv):
    if argv[:1] == ["package"] and len(argv) == 4 and argv[3] in "12":
        with open(argv[2], "rb") as f:
            salt = f.read()
        if len(salt) < 16:
            sys.exit("the salt has fewer than 16 bytes; it could be guessed")
        print(json.dumps(package(eb.J.load(argv[1]), salt, int(argv[3])), ensure_ascii=False, indent=1))
        return 0
    if argv[:1] == ["commit"] and len(argv) == 3:
        with open(argv[2]) as f:
            print(B.commit(eb.J.load(argv[1]), f.read().strip()))
        return 0
    if argv[:1] == ["analyse"] and len(argv) in (3, 4):
        pair = []
        for f in argv[1:3]:
            b = eb.J.load(f)
            c, errs = B.check(b)
            for code, what in errs:
                print(f"{f}: {code}: {what}")
            pair.append((c, b))
        if None in [c for c, _ in pair]:
            return 1
        items = load(DIR + "experiment.json")["sample"]["items"]
        name = {p["item"]: items[p["dev_overlap"][0] if p["dev_overlap"] else p["id"]] for p in pair[0][1]["raw"]["phenomena"]}
        texts = None
        if len(argv) == 4:
            texts = {}
            for t in load(DIR + "texts.json")["texts"]:
                if t["file"]:
                    with open(os.path.join(argv[3], t["file"] + ".txt"), encoding="utf-8", newline="") as f:
                        texts[t["source"]] = f.read()
        print(json.dumps(analyse(B.rules(), *pair, name, texts), ensure_ascii=False, indent=1))
        return 0
    if argv == ["--write"]:
        R = load(DIR + "rehearsal.json")
        R["result"] = rehearse(R["spec"])
        F = load(DIR + "freeze.json")
        for name, x in (("rehearsal", R), ("freeze", F)):
            if name == "freeze":
                x["files"] = {f: sha(f) for f in x["files"]}
            with open(eb.path(DIR + name + ".json"), "w", encoding="utf-8") as f:
                f.write(json.dumps(x, ensure_ascii=False, indent=1) + "\n")
        return 0
    if argv:
        print(__doc__)
        return 2
    errs = run_checks()
    for e in errs:
        print("ERROR", e)
    if not errs:
        print("eb_freeze: format 3, the experiment, its rehearsal and the manifest agree")
    return int(bool(errs))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
