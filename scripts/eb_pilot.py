#!/usr/bin/env python3
"""EB-II-A: the development trial encoding (EB11-EB20).

  eb_pilot.py                   checks the encoding, its results and the report
  eb_pilot.py --write           writes evidence/eb/round-2/results.json
  eb_pilot.py select            the sample drawn by the registered rule (EB12)

The rule is evidence/eb/round-2/selection.json.  It was committed before any
phenomenon was encoded.  The labels of EVAL serve here for the strata and, after the encoding, for a comparison.
"""
import collections, hashlib, importlib.util, json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR, EVAL, DOC = "evidence/eb/round-2/", "evidence/eval/", "docs/eb-ii-a-v1.md"


def load(p):
    with open(os.path.join(REPO, p), encoding="utf-8") as f:
        return json.load(f)


def material():
    """phenomenon -> its EVAL record, slots, and every fact EVAL cites for it."""
    facts = {f["id"]: f for f in load(EVAL + "evidence.json")["facts"]}
    slots = {s["phenomenon"]: {k: v for k, v in s.items() if k != "phenomenon"} for s in load(EVAL + "evidence.json")["slots"]}
    family = {s["id"]: s["family"] for s in load(EVAL + "sources.json")["sources"]}
    claims = {c["id"]: c for c in load(EVAL + "claims.json")["claims"]}
    out = {}
    for p in load(EVAL + "benchmark.json")["phenomena"]:
        ids = {f for part in (slots[p["id"]].values(), p["external"].values(), (claims[c] for c in p["claims"])) for x in part for f in x["facts"]}
        fs = [facts[i] for i in sorted(ids)]
        out[p["id"]] = {**p, "slots": slots[p["id"]], "pool": fs, "sources": sorted({f["source"] for f in fs}),
                        "families": sorted({family[f["source"]] for f in fs})}
    return out


STRATA = {                       # the predicates named in selection.json
    "S-DEP": lambda p: len(p["sources"]) > 1 and len(p["families"]) == 1,
    "S-LEVEL-HOP": lambda p: p["key"]["legs"] in ("h2_h1", "browser_server"),
    "S-LEVEL-RESPONSE": lambda p: p["key"]["direction"] == "response",
    "S-LEVEL-SINGLE": lambda p: p["key"]["legs"] == "single",
    "S-QUANT": lambda p: any(re.search(r"\b(all|any|every|always|never|none|only)\b", f["quote"], re.I) for f in p["pool"]),
    "S-UNDET": lambda p: p["external"]["boundary"]["value"] == "undetermined",
    "S-PART": lambda p: p["slots"]["outcome"]["status"] == "stated" and any(p["slots"][k]["status"] != "stated" for k in ("trigger", "topology", "readings")),
    "S-RICH": lambda p: p["external"]["boundary"]["value"] == "yes" and all(p["slots"][k]["status"] == "stated" for k in ("trigger", "topology", "readings", "outcome", "connection")),
}


def select(rule):
    """[(phenomenon, stratum)] in drawing order, then the controls."""
    M = material()
    rank = lambda i: hashlib.sha256(f"{rule['salt']}:{i}".encode()).hexdigest()
    frame = sorted((i for i, p in M.items() if p["scope"] == "in" and not p["control"]), key=rank)
    out = []
    for s in rule["strata"]:
        taken = {i for i, _ in out}
        out += [(i, s["id"]) for i in frame if i not in taken and STRATA[s["id"]](M[i])][:s["draw"]]
    return out + [(i, "CONTROL") for i in sorted(M) if M[i]["control"]]


# ---- the trial encoding ------------------------------------------------------

def checker():
    spec = importlib.util.spec_from_file_location("check_eb", os.path.join(REPO, "scripts", "check-eb.py"))
    eb = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(eb)
    return eb


def origin(fact):
    """FCT-033a comes from F-033 of EVAL."""
    m = re.match(r"FCT-(\d{3})[a-z]?$", fact)
    return m and "F-" + m[1]


def data():
    return {**{k: load(DIR + k + ".json") for k in ("selection", "mapping", "review")},
            "main": load(DIR + "trial-main.json"), "controls": load(DIR + "trial-controls.json")}


def check_material(name, b, want, M, say):
    """The bundle is the registered sample, and every fact in it is a quotation
    of EVAL at its place.  The same for the encoding and for every variant."""
    raw = b["raw"]
    if [p["dev_overlap"] for p in raw["phenomena"]] != [[i] for i in want]:
        return say(f"{name}: not the sample of the registered rule")
    if b["dataset"] != "EB-DEV" or b["generalisation"] or b["claims_asserted"] != ["IND-RAW"] or b["synthetic"]:
        say(f"{name}: a trial encoding is development material and asserts no independence")
    reports = {r["id"]: r for r in raw["reports"]}
    for f in raw["facts"]:
        if f["status"] == "UNKNOWN":
            continue
        e = next((e for i in want for e in M[i]["pool"] if e["id"] == origin(f["id"])), None)
        if e is None:
            say(f"{name} {f['id']}: not from the pool of the sample")
        elif f["quote"] is None or f["quote"] not in e["quote"] or (f["locator"], reports[f["report"]]["source"]) != (e["locator"], e["source"]):
            say(f"{name} {f['id']}: the quotation, place or source is not that of {e['id']}")
    for i, u in zip(want, raw["units"]):
        used = {origin(f) for f in u["premises"] + u["background"] + [f for c in u["conclusions"].values() for f in c["basis"]]}
        if odd := used ^ {e["id"] for e in M[i]["pool"]}:
            say(f"{name} {u['id']}: not every fact of {i} has a place: " + ", ".join(sorted(map(str, odd))))
        if u["coverage"] and u["coverage"]["status"] == "ARGUED":
            say(f"{name} {u['id']}: coverage is argued, but no reviewed list of assumptions supports it")


def changes(a, b):
    """What differs between two bundles: (kind, where).  The counts follow from the rest."""
    out = {("bundle." + k, "") for k in set(a) | set(b) if k not in ("raw", "statistics") and a.get(k) != b.get(k)}
    for name in a["raw"]:
        kind = "unit" if name == "units" else "fact" if name == "facts" else name
        x, y = ({r["id"]: r for r in z["raw"][name]} for z in (a, b))
        out |= {(kind + " added", i) for i in set(y) - set(x)} | {(kind + " removed", i) for i in set(x) - set(y)}
        out |= {(f"{kind}.{k}", i) for i in set(x) & set(y) for k in set(x[i]) | set(y[i]) if x[i].get(k) != y[i].get(k)}
    return out


def report(d):
    """Everything that is computed from the encoding (EB15-EB19)."""
    eb = checker()
    K, M = eb.contract(), material()
    stratum = dict(select(d["selection"]))
    out = {"schema": "eb-trial-results/1", "sample": [{"phenomenon": i, "stratum": s} for i, s in stratum.items()], "counts": {}, "units": []}
    causes = collections.Counter()
    where = {(c["unit"], c["target"]): c["cause"] for c in d["review"]["not_certified"]}
    for part in ("main", "controls"):
        errs, n = eb.check_any(K, d[part])
        out["counts"][part] = n
        ids = eb.raw_layer(K["schema"], d[part]["raw"], lambda *a: None)
        for u in ids["unit"].values():
            ph = ids["phenomenon"][u["phenomenon"]]["dev_overlap"][0]
            basis = {f for c in u["conclusions"].values() for f in c["basis"]}
            fam = eb.families(ids, basis)[1]
            mech = [f for f in u["premises"] + u["background"] if ids["fact"][f]["about"] in ("INPUT", "READING", "CONNECTION")]
            row = {"unit": u["id"], "phenomenon": ph, "stratum": stratum.get(ph), "in_domain": u["scope"]["in"],
                   "facts": {k: len(u[k]) for k in ("premises", "background", "unknown")}, "eval_boundary": M[ph]["external"]["boundary"]["value"], "targets": {},
                   "one_sentence": sorted({origin(f) for f in u["premises"]} & {origin(f) for f in basis}),          # a premise and a basis cut from one quotation
                   "mechanism_of_other_families": sum(not eb.families(ids, [f])[1] & fam for f in mech) if basis else None}
            for q in eb.TARGETS:
                c = u["conclusions"][q]
                g = None if not u["scope"]["in"] else c["why"] if c["value"] == "UNDETERMINED" else eb.gap(u, q)
                row["targets"][q] = {"value": c["value"] if u["scope"]["in"] else "OUT_OF_DOMAIN", "short_of": g}
                if g:
                    causes[part, q, where.get((u["id"], q))] += 1
            out["units"].append(row)
    out["causes"] = {part: {q: {c: causes[part, q, c] for c in d["review"]["causes"]} for q in eb.TARGETS} for part in ("main", "controls")}
    # E_apart is 0 whenever nothing is certified; this is what the sources themselves allow
    ids = eb.raw_layer(K["schema"], d["main"]["raw"], lambda *a: None)
    fam = lambda fs: eb.families(ids, fs)[1]
    out["premises_apart"] = {q: sum(u["scope"]["in"] and bool(c["basis"]) and not fam(eb.closure(ids["fact"], u["premises"])) & fam(c["basis"])
                                    for u in ids["unit"].values() for c in [u["conclusions"][q]]) for q in eb.TARGETS}
    out["variants"] = {}
    for v in d["review"]["variants"]:                    # the same material under another convention
        b = eb.edited(d["main"], v["edits"])
        n = eb.check_any(K, b)[1]                        # None if it cannot be counted
        b["statistics"] = n
        out["variants"][v["id"]] = {"errors": sorted({c for c, _ in eb.check_any(K, b)[0]}), **{q: n and {k: n[q][k] for k in ("N", "D", "E_certified", "E_semantic_max_conditional", "E_apart", "D_cross")} for q in eb.TARGETS}}
    src = {s["id"]: s for p in ("main", "controls") for s in d[p]["raw"]["sources"]}
    ev = {s["id"]: s["family"] for s in load(EVAL + "sources.json")["sources"]}
    out["sources"] = {"sources": len(src), "families_eval": len({ev[s] for s in src}), "families_eb": len({s["family"] for s in src.values()})}
    out["mapping"] = dict(collections.Counter(r["class"] for r in d["mapping"]["rows"]))
    return out


def fields_of_eval():
    """Every field that a record of EVAL has, down to the parts of a key."""
    out = set()
    for f, name, kind in (("sources", "sources", "source"), ("evidence", "facts", "fact"), ("evidence", "slots", "slot"), ("claims", "claims", "claim"), ("benchmark", "phenomena", "phenomenon")):
        for x in load(EVAL + f + ".json")[name]:
            for k, v in x.items():
                out |= {f"{kind}.{k}.{j}" for j in v} if kind == "phenomenon" and k in ("key", "external") else {f"{kind}.{k}"}
    return out


def check(d):
    errs, eb, M = [], checker(), material()
    say = errs.append
    if len({r["eval"] for r in d["mapping"]["rows"]}) != len(d["mapping"]["rows"]):
        say("mapping: a field of EVAL twice")
    if odd := {r["eval"] for r in d["mapping"]["rows"]} ^ fields_of_eval():
        say("mapping: not exactly the fields of EVAL: " + ", ".join(sorted(odd)))
    rec = eb.contract()["schema"]
    have = {f"{k}.{f}" for k in rec["prefixes"] for f in rec["records"][k]}
    to = {r["eb"] for r in d["mapping"]["rows"] if r["eb"]} | {r["eb"] for r in d["mapping"]["no_source"]}
    if to != have:
        say("mapping: not exactly the fields of EB: " + ", ".join(sorted(to ^ have)))
    if any((r["class"] == "NOT_CONVERTIBLE") != (r["eb"] is None) or r["class"] not in d["mapping"]["classes"] for r in d["mapping"]["rows"]):
        say("mapping: a class that does not fit its target")
    sample = {"main": [i for i, s in select(d["selection"]) if s != "CONTROL"], "controls": [i for i, s in select(d["selection"]) if s == "CONTROL"]}
    for part, want in sample.items():
        check_material(part, d[part], want, M, say)
    for v in d["review"]["variants"]:
        b = eb.edited(d["main"], v["edits"])
        check_material(v["id"], b, sample["main"], M, say)
        diff = changes(d["main"], b)
        if odd := sorted({k for k, _ in diff} - set(v["allows"])):
            say(f"variant {v['id']}: changes what it does not register: " + ", ".join(odd))
        if {i for k, i in diff if k == "fact added"} != set(v["adds"]) or {i for k, i in diff if k.startswith("unit")} != set(v["units"]):
            say(f"variant {v['id']}: the added facts or changed units are not the registered ones")
    known = {f["id"]: f for f in d["main"]["raw"]["facts"]}
    for x in d["review"]["assumptions"]["items"]:
        if x["support"] not in d["review"]["assumptions"]["levels"] or bool(x["facts"]) != (x["support"] != "NOT_STATED") or not set(x["facts"]) <= set(known):
            say(f"review {x['id']}: support and facts do not fit")
    r = report(d)
    short = {(u["unit"], q) for u in r["units"] for q, t in u["targets"].items() if t["short_of"]}
    said = [(c["unit"], c["target"]) for c in d["review"]["not_certified"]]
    if set(said) != short or len(said) != len(short) or any(c["cause"] not in d["review"]["causes"] for c in d["review"]["not_certified"]):
        say("review: not one cause for every unit and target without a certified conclusion")
    for v, x in r["variants"].items():
        if x["errors"]:
            say(f"variant {v}: " + ", ".join(x["errors"]))
    return errs, r


def numbers(r):
    """The figures that docs/eb-ii-a-v1.md quotes."""
    flat = {}

    def walk(x, p):
        for k, v in x.items():
            walk(v, p + [k]) if isinstance(v, dict) else flat.__setitem__(".".join(p + [k]), v)
    walk({k: r[k] for k in ("counts", "causes", "premises_apart", "variants", "sources", "mapping")}, [])
    return flat


def main():
    if sys.argv[1:] == ["select"]:
        for i, s in select(load(DIR + "selection.json")):
            print(i, s)
        return 0
    if sys.argv[1:] not in ([], ["--write"]):
        sys.exit(__doc__)
    errs, r = check(data())
    if sys.argv[1:]:
        with open(os.path.join(REPO, DIR, "results.json"), "w", encoding="utf-8") as f:
            f.write(json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    elif load(DIR + "results.json") != r:
        errs.append("results.json is not what the encoding gives; run eb_pilot.py --write")
    num = numbers(r)
    with open(os.path.join(REPO, DOC), encoding="utf-8") as f:
        text = f.read()
    for k, v in re.findall(r"<!-- eb2:([\w.-]+) -->(.*?)<!-- /eb2 -->", text):
        if str(num.get(k)) != v:
            errs.append(f"{DOC}: {k} is {num.get(k)}, not {v}")
    for i in [f"EB{k}" for k in range(11, 21)] + [u["unit"] for u in r["units"]] + list(r["variants"]):
        if not re.search(rf"(?<![\w-]){i}(?![\w-])", text):
            errs.append(f"{DOC}: does not name {i}")
    for e in errs:
        print("ERROR", e)
    if not errs:
        print(f"eb_pilot: {len(r['units'])} units follow the registered rule; the results and the report agree")
    return int(bool(errs))


if __name__ == "__main__":
    sys.exit(main())
