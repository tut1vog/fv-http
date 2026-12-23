#!/usr/bin/env python3
"""EB-II-C1: the registered experiment, its rehearsal and the candidate for the freeze (EB36-EB40).

  eb_freeze.py                  checks everything of round 4: the migration, the models of
                                format 3, the experiment, the rehearsal, the manifest, the report
  eb_freeze.py --write          writes rehearsal.json and the hashes of freeze.json
  eb_freeze.py register GRADE SALT DATE   the registration of a run, for the custodian to publish
                                before any coding: its grade, the sample and the sealed item numbers
  eb_freeze.py items RUN SALT   the item number of every registered phenomenon, for the custodian
  eb_freeze.py package B SALT STAGE   the blinded material of stage 1 or 2 from a bundle of format 3
  eb_freeze.py commit B NONCE   the commitment to a coding; NONCE is a file with 64 hex digits
  eb_freeze.py analyse RUN SALT A B [DIR]   the registered analysis of two codings (experiment.json,
                                "analysis"); DIR holds the archived texts, for the quotations
  eb_freeze.py scope OLD NEW    what changed in the domain between two versions of a coding

The analysis is fixed before any coding starts, so this program is the plan as
much as experiment.json is.  The items counted are those of the registration,
never those that a coding happens to have (EB-F16).  Agreement, faithfulness and sufficiency are three
answers to three questions; nothing here combines them.
"""
import collections, copy, hashlib, json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_bundle as B

E, eb, load = B.E, B.eb, B.load
DIR, DOC, DOC2, GUIDE = B.DIR, "docs/eb-ii-c1-v1.md", "docs/eb-ii-c2-v1.md", E.GUIDE
MARK = re.compile(r"<!-- eb4:([\w.-]+) -->(.*?)<!-- /eb4 -->")
OUT, MISSING = "OUT_OF_SCOPE", "MISSING"


# ---- the registration of a run (EB-F16, EB-F17) ----------------------------

RUN = {"schema", "method", "grade", "at", "sample", "key"}


def sample():
    """phenomenon -> group: the registered sample, the only source of the denominator."""
    return load(DIR + "experiment.json")["sample"]["items"]


def register(grade, salt, at):
    """The custodian's registration.  The salt gives the item numbers and stays
    sealed until both codings are committed; the numbers follow from the salt and
    the sample, so nobody can write them by hand."""
    if grade not in B.rules()["grades"] or len(salt) < 16 or not eb.is_date(at):
        raise ValueError("no such grade or date, or a salt of fewer than 16 bytes, which could be guessed")
    return {"schema": "eb-run/1", "method": load(DIR + "freeze.json")["version"], "grade": grade, "at": at,
            "sample": hashlib.sha256(eb.canonical(sample())).hexdigest(), "key": hashlib.sha256(b"eb-key/1\0" + salt).hexdigest()}


def numbered(salt):
    """item -> phenomenon, for the whole sample."""
    return {f"ITEM-{n:02}": i for n, i in enumerate(E.order(salt, list(sample())), 1)}


def materials():
    """source -> its state in materials.json, with the places that could be read."""
    return {s["source"]: s for s in load(DIR + "materials.json")["sources"]}


def readable(m, source, locator):
    s = m.get(source)
    return s is not None and (s["state"] == "FULL" or s["state"] == "SECTIONS" and locator in s["sections"])


def coverage():
    """registered phenomenon -> FULL, PART or NONE: whether every place that reports it can be read."""
    m, out = materials(), {}
    for f in B.MIGRATED.values():
        raw = load(f)["raw"]
        source = {t["id"]: t["source"] for t in raw["texts"]}
        at = {r["id"]: readable(m, source[r["text"]], r["locator"]) for r in raw["reports"]}
        for p in raw["phenomena"]:
            ok = [at[r] for r in p["reports"]]
            out[p["dev_overlap"][0]] = "FULL" if all(ok) else "NONE" if not any(ok) else "PART"
    return out


def ranges(b):
    """What a coding reads or cites that is not the registered material: [reason].
    The archived text is found by its hash, whatever the coder calls its source.  A
    rehearsal is coded on synthetic texts, which are registered nowhere: it is the
    only grade that skips this."""
    if b["coding"]["grade"] == "REHEARSAL":
        return []
    want = {"FULL": "FULL", "SECTIONS": "PART"}
    m, out = materials(), []
    reg = {t["sha256"]: t["source"] for t in load(DIR + "texts.json")["texts"] if t["sha256"]}
    text = {t["id"]: t for t in b["raw"]["texts"]}
    for t in b["raw"]["texts"]:
        s = m.get(reg.get(t["sha256"]))
        if t["sha256"] is None and m.get(t["source"], {}).get("state") == "NOT_OBTAINED":
            s = m[t["source"]]                           # nothing to hash: a place in it is cited, nothing is read
        if s is None:
            out.append(f"{t['id']}: not a version registered in texts.json and materials.json")
            continue
        if t["range"] != want.get(s["state"], "NONE"):
            out.append(f"{t['id']}: range {t['range']}, but materials.json says {s['state']}")
        if t["id"] in b["coding"]["read"] and s["state"] not in want:
            out.append(f"{t['id']}: read, but materials.json says {s['state']}")
    def outside(tid, locator):
        t = text.get(tid)
        source = None if t is None else t["source"] if t["sha256"] is None else reg.get(t["sha256"])
        return source in m and not readable(m, source, locator)
    report = {r["id"]: r for r in b["raw"]["reports"]}
    for f in b["raw"]["facts"]:
        r = report.get(f["report"])
        if r and any(outside(r["text"], x) for x in (r["locator"], f["locator"]) if x is not None):
            out.append(f"{f['id']}: cites {f['locator'] or r['locator']} of {r['text']}, which is not in the range of materials.json")
    for x in b["raw"]["excerpts"]:
        if outside(x["text"], x["locator"]):
            out.append(f"{x['id']}: cites {x['locator']} of {x['text']}, which is not in the range of materials.json")
    return out


def access(b):
    """The material a coding had: (origin, hash, range) of each text it read."""
    origin = {s["id"]: s["origin"] for s in b["raw"]["sources"]}
    return {(origin.get(t["source"]), t["sha256"], t["range"]) for t in b["raw"]["texts"] if t["id"] in b["coding"]["read"]}


def refuse(run, salt, pair):
    """Why these two bundles are not material for the registered analysis: [reason]."""
    if not isinstance(run, dict) or set(run) != RUN or run["grade"] not in B.rules()["grades"] or not eb.is_date(run["at"]):
        return ["the registration of the run is not of the form eb-run/1"]
    if len(salt) < 16 or run != register(run["grade"], salt, run["at"]):
        return ["the registration is not of this salt, this sample and this version of the method"]
    out, items = [], numbered(salt)
    for name, b in zip(("first", "second"), pair):
        if b["coding"]["access"] != "ORIGINALS":
            out.append(f"{name}: migrated or coded from excerpts; its results are recomputed by eb_freeze.py without arguments, it is not material for the experiment")
        elif b["coding"]["grade"] != run["grade"]:
            out.append(f"{name}: coded as {b['coding']['grade']}, but the run is {run['grade']}")
        out += [f"{name}: {x}" for x in ranges(b)]
        has = [p["item"] for p in b["raw"]["phenomena"]]
        if None in has:
            out.append(f"{name}: {has.count(None)} phenomena without an item number")
        for i, n in sorted(collections.Counter(x for x in has if x is not None).items()):
            if i not in items:
                out.append(f"{name}: {i} is not a registered item")
            elif n > 1:
                out.append(f"{name}: {i} is used for {n} phenomena")
        out += [f"{name}: {p['item']} is not the number of {', '.join(p['dev_overlap'])}" for p in b["raw"]["phenomena"] if p["dev_overlap"] and p["item"] in items and items[p["item"]] not in p["dev_overlap"]]
    if access(pair[0]) != access(pair[1]):
        out.append("the two codings did not read the same material, so their agreement is not a comparison")
    if pair[0]["coding"]["coder"] == pair[1]["coding"]["coder"]:
        out.append("two codings of one coder say nothing about agreement")
    return out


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


def moved(old, new):
    """What changed in the domain between two versions: [record].  old, new: name of
    the phenomenon -> scope.  A change of the denominator is published by itself,
    with the causes and grounds before and after (EB-F18).  Migrated material has no
    ground or cause; filling them in is not a change unless the denominator moves."""
    show = lambda s: {"in": s["in"], "ground": s["ground"], "limits": sorted(x["limit"] for x in s["limits"]), "cause": s["cause"]}
    return [{"item": i, "denominator": new[i]["in"] - old[i]["in"], "cause_changed": old[i]["cause"] != new[i]["cause"], "before": show(old[i]), "after": show(new[i]),
             "reason": new[i]["reason"], "cause_why": new[i]["cause_why"]}
            for i in sorted(set(old) & set(new)) if show(old[i]) != show(new[i]) and (old[i]["ground"] or old[i]["in"] != new[i]["in"])]


def scopes(b, name):
    """name of the phenomenon -> scope of its unit; name: phenomenon record -> name."""
    ph = {p["id"]: name(p) for p in b["raw"]["phenomena"]}
    return {ph[u["phenomenon"]]: u["scope"] for u in b["raw"]["units"]}


def on_record():
    """The interval in force, that of round 3: group -> target -> [lower, upper, D]."""
    parts = load(E.DIR + "results.json")["parts"]
    return {g: {q: [parts[p][q][k] for k in ("lower", "upper", "D")] for q in eb.TARGETS} for g, p in (("MAIN", "main"), ("CONTROL", "controls"))}


def dependent(run, pair, F):
    """Why the reviews of an INDEPENDENT run cannot move the formal interval: [reason].
    What the parties write about themselves is for people to verify."""
    out = [] if F["status"] == "FROZEN" else ["the method is not frozen"]
    out += [f"{g['id']} is {g['state']}" for g in F["gates"] if g["state"] != "MET"]
    known, coders = collections.defaultdict(set), {b["coding"]["coder"] for b in pair}
    for b in pair:
        for p in b["parties"]:
            known[p["id"]] |= set(p["contexts"])
    apart = lambda p, q: p != q and not known[p] & known[q]
    if len(coders) != 2 or not apart(*coders):
        out.append("the two coders are not apart")
    out += [f"{b['coding']['coder']} may have seen earlier labels" for b in pair if b["coding"]["labels"] != "ATTESTED_NONE"]
    for b in pair:
        for r in (r for u in b["raw"]["units"] for c in u["conclusions"].values() if c["sufficiency"] for r in c["sufficiency"]["reviews"] if B.counts(b, r)):
            if not all(apart(r["party"], c) for c in coders):
                out.append(f"the reviewer {r['party']} is not apart from both coders")
            if r["at"] < run["at"]:
                out.append(f"a review of {r['at']} is older than the run")
    return sorted(set(out))


def everything(b):
    """The coding as if every review counted."""
    two, lay, more = B.down(b, every=True)
    return E.Coding(two, lay, B.rules(), more)


def sufficiency(P, run, a, b, items, F):
    """The formal interval, and apart from it what the reviews at hand would give
    if all of them were valid.  Only an independent experiment moves the first."""
    (ca, ba), (cb, bb) = a, b
    part = lambda c, g: {"facts": E.view(c)["facts"], "units": [u for u in E.view(c)["units"] if items[u["item"]] == g]}
    both = lambda x, y: {g: E.agreement(P, part(x, g), part(y, g))["BOUNDS"] for g in ("MAIN", "CONTROL")}
    da, db = everything(ba), everything(bb)
    out = {"diagnostic": {"what": "as if every review at hand were valid; not a result", "first": E.bounds(da), "second": E.bounds(db), "joint": both(da, db)}}
    if run["grade"] == "REHEARSAL":
        return {"formal": {"status": "NOT_APPLICABLE", "why": ["synthetic material"], "interval": None}, **out}
    why = ["a development experiment never moves the interval"] if run["grade"] == "DEVELOPMENT" else dependent(run, (ba, bb), F)
    return {"formal": {"status": "UNCHANGED", "why": why, "interval": on_record()} if why else {"status": "COMPUTED", "why": [], "interval": both(ca, cb)}, **out}


def analyse(P, run, salt, a, b, texts=None, F=None):
    """a, b: codings of format 3 without errors, as B.check gives them, with their
    bundles.  The items are those of the registration, whatever the codings hold."""
    (ca, ba), (cb, bb) = a, b
    if bad := refuse(run, salt, (ba, bb)):
        raise ValueError("\n".join(bad))
    groups, name = sample(), numbered(salt)
    items = {i: groups[p] for i, p in name.items()}
    both = (ca, cb)
    cover = coverage() if run["grade"] != "REHEARSAL" else {p: "FULL" for p in name.values()}
    out = {"run": {"grade": run["grade"], "method": run["method"], "items": {g: sum(g in ("ALL", x) for x in items.values()) for g in ("ALL", "MAIN", "CONTROL")}},
           "coverage": {g: {k: sum(cover[name[i]] == k for i in items if g in ("ALL", items[i])) for k in ("FULL", "PART", "NONE")} for g in ("ALL", "MAIN", "CONTROL")},
           "access": {"same_texts": access(ba) == access(bb), "first": {k: ba["coding"][k] for k in ("access", "labels")}, "second": {k: bb["coding"][k] for k in ("access", "labels")}}}
    out["primary"] = {q: {g: whole(outcomes(ca), outcomes(cb), [i for i in items if g in ("ALL", items[i])], lambda x: x[q] if x else MISSING)
                          for g in ("ALL", *sorted(set(items.values())))} for q in eb.TARGETS}
    cause = lambda c: {c.more[i]["item"]: c.more[i]["scope"]["cause"] for i in c.units}
    out["cause"] = whole(cause(ca), cause(cb), list(items), lambda x: x or MISSING)
    out["agreement"] = {k: v for k, v in E.agreement(P, E.view(ca), E.view(cb)).items() if k != "BOUNDS"}
    mine = [scopes(x, lambda p: p["item"]) for x in (ba, bb)]
    out["domain"] = {k: {g: sum(s["in"] for i, s in m.items() if items[i] == g) for g in ("MAIN", "CONTROL")} for k, m in zip(("first", "second"), mine)}
    if run["grade"] != "REHEARSAL":                      # against the coding of round 2: whoever leaves the denominator is named
        was = {i: s for f in B.MIGRATED.values() for i, s in scopes(load(f), lambda p: p["dev_overlap"][0]).items()}
        out["domain"]["changes"] = {k: moved({i: was[name[i]] for i in m}, m) for k, m in zip(("first", "second"), mine)}
    if texts is not None:                                # by program: only whether the words are there
        out["faithfulness"] = {}
        for name, x in (("first", ba), ("second", bb)):
            fs = B.faithful(x, texts)
            out["faithfulness"][name] = {"found": sum(k for k, _, _ in fs.values()), "quotations": sum(n for _, n, _ in fs.values()), "not_found": sorted(i for _, _, m in fs.values() for i in m)}
    out["sufficiency"] = sufficiency(P, run, a, b, items, F or load(DIR + "freeze.json"))
    absent = lambda c: sorted(set(items) - set(outcomes(c)))
    unread = lambda c: sorted(f"{c.more[r['unit']]['item']} {r['target']}" for r in c.l["reasons"] if r["reason"] == "NOT_READ")
    out["missing"] = {k: {"first": f(ca), "second": f(cb), "both": sorted(set(f(ca)) & set(f(cb)))} for k, f in (("items", absent), ("not_read", unread))}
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
        if f["quote"] and f["report"] in of:
            out[of[f["report"]]].append({"source": report[f["report"]], "locator": f["locator"], "quote": f["quote"]})
    return out


def package(b, salt, stage, name=None):
    """name: phenomenon -> registered phenomenon, by default the one that the coding says it is."""
    name = name or {p["id"]: p["dev_overlap"][0] for p in b["raw"]["phenomena"] if p["dev_overlap"]}
    pool = {name.get(p): x for p, x in pools(b).items()}
    if set(pool) != set(sample()) or len(pool) != len(b["raw"]["phenomena"]):
        raise ValueError("the material is not exactly the registered sample")
    src = {s["id"]: {"title": s["title"], "url": s["origin"]} for s in b["raw"]["sources"]}
    texts = {s: {"sha256": t["sha256"], "range": t["range"]} for s, t in B.cited_text(b["raw"]).items()}
    return E.package(salt, stage, pool, src, texts)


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
    b["coding"].update(grade="REHEARSAL", access="ORIGINALS", read=sorted(keep.values()), labels="ATTESTED_NONE", labels_why="合成")
    return b, texts


def widened(b, texts):
    """The six phenomena of synthetic() three times over, less two, so that the
    rehearsal has as many as the registered sample; b is the first part of it."""
    one, b, texts = b, copy.deepcopy(b), dict(texts)
    for mark, drop in (("x", ()), ("y", ("PHN-y5", "PHN-y6"))):
        r = renamed(one, mark)["raw"]
        gone = {x for p in r["phenomena"] if p["id"] in drop for x in p["reports"]}
        r["phenomena"] = [p for p in r["phenomena"] if p["id"] not in drop]
        r["units"] = [u for u in r["units"] if u["phenomenon"] not in drop]
        r["reports"] = [x for x in r["reports"] if x["id"] not in gone]
        r["facts"] = [f for f in r["facts"] if f["report"] not in gone]
        r["executions"] = [x for x in r["executions"] if x["report"] not in gone]
        for p in r["phenomena"]:
            p["key"]["writer"] += "，第 " + mark + " 组"
        source = {t["id"]: t["source"] for t in b["raw"]["texts"]}
        at = {x["id"]: source[x["text"]] for x in r["reports"]}
        for f in r["facts"] + r["excerpts"]:
            if f["quote"]:
                f["quote"] += f"，第 {mark} 组"
                if "statement" in f:
                    f["statement"] = f["quote"]
                texts[at[f["report"]] if "report" in f else source[f["text"]]] += "\n" + f["quote"]
        for k in ("reports", "systems", "executions", "facts", "excerpts", "phenomena", "units"):
            b["raw"][k] += r[k]
    for t in b["raw"]["texts"]:
        t["sha256"] = hashlib.sha256(texts[t["source"]].encode()).hexdigest()
    return b, texts


def signed(b, unit, q, party, at, **bad):
    """b with a complete review of one claim; bad: item -> another finding."""
    b = copy.deepcopy(b)
    two, lay, more = B.down(b)
    c = E.Coding(two, lay, B.rules(), more)
    x = next(x for x in c.l["claims"] if (x["unit"], x["target"]) == (unit, q))
    s = next(u for u in b["raw"]["units"] if u["id"] == unit)["conclusions"][q]["sufficiency"]
    s["reviews"].append({"party": party, "at": at, "grade": b["coding"]["grade"], "against": E.against(c, x), "facts": E.to_check(c, x),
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
    first, texts = widened(eb.edited(raw, spec["first"]), texts)
    first = eb.edited(first, spec["wide"])
    ids, groups = [p["id"] for p in first["raw"]["phenomena"]], sample()
    stands = {**dict(zip([p for p in ids if p not in spec["controls"]], [i for i in groups if groups[i] == "MAIN"])), **dict(zip(spec["controls"], [i for i in groups if groups[i] == "CONTROL"]))}
    run = register("REHEARSAL", salt, "2026-01-01")
    packs = [package(first, salt, s, stands) for s in (1, 2)]
    secret = {f["statement"] for f in first["raw"]["facts"]} - {f["quote"] for f in first["raw"]["facts"]}
    out["1 material"] = {"items": len(packs[1]["items"]), "places": len(packs[0]["places"]), "leaks": [E.leaks(p, secret) for p in packs]}
    number = {i: n for n, i in numbered(salt).items()}
    item = {p: number[i] for p, i in stands.items()}
    for p in first["raw"]["phenomena"]:
        p["item"] = item[p["id"]]
    second = eb.edited(first, spec["second"])
    for b, out_of in ((first, spec["left_out"]["both"]), (second, spec["left_out"]["both"] + spec["left_out"]["second"])):
        b["raw"]["units"] = [u for u in b["raw"]["units"] if u["phenomenon"] not in out_of]
        b["raw"]["phenomena"] = [p for p in b["raw"]["phenomena"] if p["id"] not in out_of]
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
    by_hash = {hashlib.sha256(v.encode()).hexdigest(): v for v in texts.values()}   # the archive is looked up by hash (EB-F21)
    out["4 analysis"] = analyse(P, run, salt, (good(first), first), (good(second), second), by_hash)
    a = recount(signed(signed(first, "EU-1", "Q-CROSS", "P-REV", "2026-01-12"), "EU-4", "Q-CROSS", "P-REV", "2026-01-12"), "2026-01-12", "REVIEW", "复核")
    b = recount(signed(second, "EU-B4", "Q-CROSS", "P-REV", "2026-01-12"), "2026-01-12", "REVIEW", "复核")
    ca, cb = good(a), good(b)
    out["5 review"] = analyse(P, run, salt, (ca, a), (cb, b))["sufficiency"]
    n = next(n for n, t in enumerate(a["raw"]["texts"]) if t["source"] == spec["changed_source"])
    newer = eb.edited(a, [[["raw", "texts", n, "sha256"], "1" * 64], [["raw", "texts", n, "version"], "2"]])
    out["6 a source changes"] = {"without recounting": sorted({e for e, _ in B.check(newer)[1]}), "recounted": E.bounds(good(recount(newer, "2026-01-13", "VERSION", "来源换了版本")))}
    va, vb = outcomes(ca), outcomes(cb)
    split = sorted(f"{i} {q}" for i in item.values() for q in eb.TARGETS if va.get(i, {}).get(q) != vb.get(i, {}).get(q))
    out["7 adjudication"] = {"disagreements": split, "classified": spec["classes"], "originals_unchanged": [B.commit(x, k) == s for x, k, s in zip((first, second), nonce, seals)]}
    if set(spec["classes"]) != set(split) or not set(spec["classes"].values()) <= set(load(DIR + "experiment.json")["disagreements"]):
        sys.exit("rehearsal: not every disagreement has its kind: " + ", ".join(split))
    other = recount(eb.edited(first, spec["cause"]), "2026-01-14", "VERSION", "原因变更")
    good(other)
    out["8 a cause changes"] = moved(*(scopes(x, lambda p: p["item"]) for x in (first, other)))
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
    n = collections.Counter(X["sample"]["items"].values())
    if X["sample"]["counts"] != {"ALL": n.total(), **n} or X["sample"]["counts"] != {"ALL": 16, "MAIN": 12, "CONTROL": 4}:
        say("experiment: the denominators are not 16, 12 and 4")
    T = {t["source"]: t for t in load(DIR + "texts.json")["texts"]}
    used = {s["id"] for f in B.MIGRATED.values() for s in load(f)["raw"]["sources"]}
    if set(T) != used or any((t["reading"] == "verified_text") != bool(t["sha256"] and t["raw_sha256"] and t["file"]) or (t["range"] == "NONE") != (t["file"] is None) for t in T.values()):
        say("texts: not exactly the sources of the sample, or a text without its hashes")
    roles = {r["id"] for r in load(eb.DIR + "roles.json")["roles"]}
    if set(X["grades"]) != set(P["grades"]) or any(X["grades"][g][k] for g in ("REHEARSAL", "DEVELOPMENT") for k in ("RQ-13", "generalisation", "narrows_interval")):
        say("experiment: a rehearsal or a development coding satisfies no requirement of independence")
    for i, x in P["domain_limits"].items():
        with open(eb.path(x["source"]), encoding="utf-8") as f:
            if x["quote"] not in f.read():
                say(f"contract {i}: {x['source']} no longer says: {x['quote']}")
    if X["first_coding"]["first_unit"] not in {u["id"] for f in B.MIGRATED.values() for u in load(f)["raw"]["units"]}:
        say("experiment: the unit to begin with is not in the sample")
    if any(not set(s["by"]) <= roles for s in X["steps"]):
        say("experiment: an unknown role")
    if set(X["analysis"]["primary"]["values"]) != {"VIOLATED", "ABSENT", "UNDETERMINED", OUT, MISSING} or set(X["analysis"]["dimensions"]) != {"agreement", "faithfulness", "sufficiency"}:
        say("experiment: the analysis is not that of the program")
    for n, lo in X["analysis"]["width"].items():
        if E.binom_ci(int(n), int(n))[0] != lo:
            say(f"experiment: full agreement on {n} items gives {E.binom_ci(int(n), int(n))[0]}")
    text = E.read_guide()
    for v in [*P["certainty"], *(r for r in P["reasons"] if r != "EXC_STATED"), *P["causes"], *P["settings"], *P["scope_grounds"], *P["domain_limits"]]:
        if f"`{v}`" not in text:
            say(f"{GUIDE}: does not explain {v}")
    if bad := E.guide_leaks(text):
        say(f"{GUIDE}: names what a second coder should not see: " + ", ".join(bad))


def check_materials(say):
    """materials.json: every source of the sample once, in a registered state, with
    places that the sample reports; the coverage it registers is that of the places."""
    M, T = load(DIR + "materials.json"), {t["source"]: t for t in load(DIR + "texts.json")["texts"]}
    m = materials()
    places = {}
    for f in B.MIGRATED.values():
        raw = load(f)["raw"]
        source = {t["id"]: t["source"] for t in raw["texts"]}
        for r in raw["reports"]:
            places.setdefault(source[r["text"]], set()).add(r["locator"])
    if set(m) != set(T) or len(m) != len(M["sources"]):
        say("materials: not exactly the sources of texts.json")
    for s, x in m.items():
        if x["state"] not in M["states"] or (x["state"] == "SECTIONS") != bool(x["sections"]) or not set(x["sections"]) <= places.get(s, set()) or not x["why"]:
            say(f"materials {s}: state, places or reason")
        if s in T and (x["state"] == "NOT_OBTAINED") != (T[s]["file"] is None):
            say(f"materials {s}: obtained in texts.json, or not, but not here")
    if M["coverage"] != coverage():
        say("materials: the registered coverage is not that of the places that can be read")
    if M["version"] != load(DIR + "freeze.json")["version"] or not M["exposures"]:
        say("materials: another version, or no record of what the coder saw before coding")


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
            "items": len(X["sample"]["items"]), "limits": len(B.rules()["domain_limits"]), "frozen": len(load(DIR + "freeze-1.json")["files"]), "frozen.now": len(F["files"]), "audit": len(C["audit"]), "requirements": len(C["requirements"]), "met": sum(g["state"] == "MET" for g in F["gates"]), "gates": len(F["gates"])}
    for q in eb.TARGETS:
        p = A["primary"][q]["ALL"]
        flat[f"rehearsal.{q}"] = f"{p['agree']}/{p['n']}"
    flat.update({f"width.{n}": f"{100 * lo:.0f}%" for n, lo in X["analysis"]["width"].items()})
    M, cover, groups = load(DIR + "materials.json"), coverage(), sample()
    for k in M["states"]:
        flat[f"state.{k}"] = sum(s["state"] == k for s in M["sources"])
    flat["readable"] = flat["state.FULL"] + flat["state.SECTIONS"]
    for g in ("MAIN", "CONTROL"):
        for k in ("FULL", "PART", "NONE"):
            flat[f"cover.{g}.{k}"] = sum(groups[p] == g and v == k for p, v in cover.items())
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
    check_materials(say)
    if rehearse(R["spec"]) != R["result"]:
        say("rehearsal.json is not what the steps give; run eb_freeze.py --write")
    if F["status"] not in ("CANDIDATE", "FROZEN") or F["status"] == "FROZEN" and any(g["state"] != "MET" for g in F["gates"] if g["for"] == "CONTRACT"):
        say("freeze: frozen with an open condition")
    for f, h in F["files"].items():
        if sha(f) != h:
            say(f"freeze: {f} changed; follow the policy of freeze.json, then run eb_freeze.py --write")
    flat = numbers(X, R, C, F)
    for doc in (DOC2, DOC):
        with open(eb.path(doc), encoding="utf-8") as f:
            text = f.read()
        for k, v in MARK.findall(text):
            if str(flat.get(k)) != v:
                say(f"{doc}: {k} is {flat.get(k)}, not {v}")
        if doc == DOC2:
            for i in ["EB41", F["version"], *load(DIR + "materials.json")["states"], *(s["source"] for s in load(DIR + "materials.json")["sources"])]:
                if not re.search(rf"(?<![\w-]){re.escape(i)}(?![\w-])", text):
                    say(f"{DOC2}: does not name {i}")
    names = [*codes, *(g["id"] for g in F["gates"]), *(f"EB{n}" for n in range(31, 41)), "EB-F15", "EB-F16", "EB-F17", "EB-F18", *B.rules()["grades"], *B.rules()["scope_grounds"], *X["disagreements"], *(a["id"] for a in C["audit"])]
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
    if argv[:1] == ["register"] and len(argv) == 4:
        with open(argv[2], "rb") as f:
            print(json.dumps(register(argv[1], f.read(), argv[3]), indent=1))
        return 0
    if argv[:1] == ["items"] and len(argv) == 3:
        with open(argv[2], "rb") as f:
            salt = f.read()
        run = eb.J.load(argv[1])
        if run != register(run["grade"], salt, run["at"]):
            sys.exit("not the registration of this salt, sample and method")
        print(json.dumps(numbered(salt), indent=1))
        return 0
    if argv[:1] == ["scope"] and len(argv) == 3:
        name = lambda p: p["dev_overlap"][0] if p["dev_overlap"] else p["item"] or p["id"]
        print(json.dumps(moved(*(scopes(eb.J.load(f), name) for f in argv[1:])), ensure_ascii=False, indent=1))
        return 0
    if argv[:1] == ["analyse"] and len(argv) in (5, 6):
        pair = []
        for f in argv[3:5]:
            b = eb.J.load(f)
            c, errs = B.check(b)
            for code, what in errs:
                print(f"{f}: {code}: {what}")
            pair.append((c, b))
        if None in [c for c, _ in pair]:
            return 1
        run = eb.J.load(argv[1])
        with open(argv[2], "rb") as f:
            salt = f.read()
        if bad := refuse(run, salt, [b for _, b in pair]):
            print("\n".join("REFUSED " + x for x in bad))
            return 1
        texts = None
        if len(argv) == 6:
            texts = {}
            for t in load(DIR + "texts.json")["texts"]:
                if t["file"]:
                    with open(os.path.join(argv[5], t["file"] + ".txt"), encoding="utf-8", newline="") as f:
                        texts[t["sha256"]] = f.read()
        print(json.dumps(analyse(B.rules(), run, salt, *pair, texts), ensure_ascii=False, indent=1))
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
