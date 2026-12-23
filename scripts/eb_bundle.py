#!/usr/bin/env python3
"""EB-II-C1: the third evidence format, one file for facts, judgements and reviews (EB31-EB35, EB38).

  eb_bundle.py check F [G ...]     each file as eb-bundle/3
  eb_bundle.py migrate B LAYER     an eb-bundle/2 with its eb-layer/2 as eb-bundle/3, on stdout
  eb_bundle.py text RAW            the text of a page or PDF as the archive keeps it, on stdout
  eb_bundle.py archive DIR         the archived texts against the registered hashes, and every
                                   quotation of the trial encoding against its text; DIR is not
                                   in the repository, since the texts are not ours to publish

The format is evidence/eb/round-4/evidence-schema.json, the rules of coding are
evidence/eb/round-4/contract.json.  What a record means is defined by down():
a bundle of format 3 holds what an eb-bundle/2 and an eb-layer/2 hold together,
each thing once.  So the checks of scripts/check-eb.py and scripts/eb_protocol.py
apply unchanged, and the results of the earlier rounds can be recomputed from
either form.  Only what is new in format 3 is checked here.
"""
import collections, copy, functools, glob, hashlib, html, json, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_protocol as E

eb, load = E.eb, E.load
DIR = "evidence/eb/round-4/"
MIGRATED = {"main": DIR + "trial-main.json", "controls": DIR + "trial-controls.json"}
TOP = {"schema", "version", "synthetic", "dataset", "contract", "raw", "parties", "assignments", "coding", "history", "lifecycle", "claims_asserted", "generalisation"}
WHY = {"SRC_CONFLICT": "CONFLICTING", "CON_QUANTIFIER": "QUANTIFIER", "CON_MIXED": "MIXED"}      # the other reasons are finer than NO_STATEMENT
SEEN = eb.SEEN


@functools.lru_cache(None)
def rules():
    return load(DIR + "contract.json")


@functools.lru_cache(None)
def schema():
    return load(DIR + "evidence-schema.json")


def commit(b, nonce):
    """The commitment to everything a coder hands in, not to the facts alone as
    eb-commit/1: also grades, claims and reasons must not change after the exchange."""
    return hashlib.sha256(b"eb-commit/2\0" + bytes.fromhex(nonce) + eb.canonical({k: v for k, v in b.items() if k != "lifecycle"})).hexdigest()


# ---- from format 2 and back ------------------------------------------------

def up(b, l):
    """An eb-bundle/2 and its eb-layer/2 as one eb-bundle/3.  Nothing is judged
    anew; fields that format 2 did not have are left open."""
    if b["raw"]["claims"]:
        raise ValueError("format 3 has no list of claims: they are the statements of facts")
    raw, new = copy.deepcopy(b["raw"]), {}
    cited = {s["id"]: "TXT-" + s["id"][4:] for s in raw["sources"]}
    again = {s: t + "-R" for s, t in cited.items() if s in l["read"] and l["read"][s]["text_sha256"] != next(x for x in raw["sources"] if x["id"] == s)["text_sha256"]}
    new["families"] = raw["families"]
    new["sources"] = [{**{k: s[k] for k in ("id", "title", "origin", "published", "family", "dependencies", "exposures")}, "hand": l["hands"][s["id"]]} for s in raw["sources"]]
    new["texts"] = [{"id": cited[s["id"]], "source": s["id"], "version": s["version"], "retrieved": s["retrieved"], "reading": s["reading"], "sha256": s["text_sha256"],
                     "extraction": None, "range": None} for s in raw["sources"]]
    new["texts"] += [{"id": again[s], "source": s, "version": "again " + x["at"], "retrieved": x["at"], "reading": "verified_text", "sha256": x["text_sha256"],
                      "extraction": None, "range": None} for s, x in l["read"].items() if s in again]
    new["reports"] = [{"id": r["id"], "text": cited[r["source"]], "locator": r["locator"], "about": r["about"]} for r in raw["reports"]]
    new["systems"], new["executions"] = raw["systems"], raw["executions"]
    new["facts"] = [{**{k: v for k, v in f.items() if k not in ("status", "origin")}, **l["facts"][f["id"]]} for f in raw["facts"]]
    new["excerpts"] = [{**{k: v for k, v in x.items() if k != "source"}, "text": again.get(x["source"], cited[x["source"]])} for x in l["excerpts"]]
    new["phenomena"] = [{**p, "item": None} for p in raw["phenomena"]]
    mine = lambda name, u, q: [{k: v for k, v in x.items() if k not in ("unit", "target")} for x in l[name] if (x["unit"], x["target"]) == (u["id"], q)]
    one = lambda name, u, q: next(iter(mine(name, u, q)), None)
    items = lambda d: [{"item": k, **v} for k, v in d.items()]

    def conclusion(u, q, c):
        was, suff = one("changes", u, q), one("claims", u, q)
        return {"value": "UNDETERMINED" if was else c["value"], "was": was and {"value": c["value"], **was}, "basis": c["basis"], "exhaustive": c["exhaustive"],
                "existence": one("existence", u, q), "reason": one("reasons", u, q), "term": one("terms", u, q),
                "sufficiency": suff and {**suff, "reviews": [{**r, "grade": None, "items": items(r["items"])} for r in suff["reviews"]]},
                "conditions": [{**x, "judged": items(x["judged"])} for x in mine("conditions", u, q)]}
    new["units"] = [{**{k: v for k, v in u.items() if k not in ("conclusions", "coverage")},
                     "scope": {**u["scope"], "ground": None, "limits": [], "cause": None, "settings": [], "evidence": [], "cause_why": None},
                     "conclusions": {q: conclusion(u, q, c) for q, c in u["conclusions"].items()},
                     "coverage": u["coverage"] and {k: u["coverage"][k] for k in ("status", "why")}} for u in raw["units"]]
    return {"schema": "eb-bundle/3", **{k: b[k] for k in ("version", "synthetic", "dataset")}, "contract": rules()["schema"], "raw": new,
            **{k: b[k] for k in ("parties", "assignments", "lifecycle", "claims_asserted", "generalisation")},
            "coding": {"coder": l["coder"], "grade": None, "access": "EXCERPTS", "read": [again.get(s, cited[s]) for s in l["read"]], "labels": "EXPOSED", "labels_why": "migrated: the coder knew the labels of EVAL"},
            "history": l["history"]}


def cited_text(raw):
    """source -> the text its places refer to: that of its reports, else its first."""
    text, out = {t["id"]: t for t in raw["texts"]}, {}
    for t in raw["texts"]:
        out.setdefault(t["source"], t)
    for r in raw["reports"]:
        out[text[r["text"]]["source"]] = text[r["text"]]
    return out


def counts(b, r):
    """Whether a review moves the interval of its coding (EB-F17): it was made in the
    grade of the coding, and that grade is not a development experiment.  On synthetic
    material the interval is synthetic too."""
    return b["coding"]["grade"] in ("REHEARSAL", "INDEPENDENT") and r["grade"] == b["coding"]["grade"]


def down(b, every=False):
    """(eb-bundle/2, eb-layer/2, more): the two forms that the checks of the
    earlier rounds read, and what format 3 adds to units and sources.  every: as if
    each review counted, whatever its grade; for a diagnosis only."""
    raw, C = copy.deepcopy(b["raw"]), b["coding"]
    text, cited = {t["id"]: t for t in raw["texts"]}, cited_text(raw)
    old = {k: raw[k] for k in ("families", "systems", "executions")}
    old["sources"] = [{**{k: v for k, v in s.items() if k != "hand"}, "version": t["version"], "retrieved": t["retrieved"], "reading": t["reading"], "text_sha256": t["sha256"]}
                      for s in raw["sources"] for t in [cited[s["id"]]]]
    old["reports"] = [{"id": r["id"], "source": text[r["text"]]["source"], "locator": r["locator"], "about": r["about"]} for r in raw["reports"]]
    old["claims"] = []
    grade = ("certainty", "ground", "note")
    old["facts"] = [{**{k: v for k, v in f.items() if k not in grade}, "status": "UNKNOWN" if f["certainty"] == "UNKNOWN" else "STATED",
                     "origin": "INFERENCE" if f["certainty"] == "INFERENCE" else "SOURCE"} for f in raw["facts"]]
    old["phenomena"] = [{k: v for k, v in p.items() if k != "item"} for p in raw["phenomena"]]
    src = {f["id"]: next((r["source"] for r in old["reports"] if r["id"] == f["report"]), None) for f in raw["facts"]}
    family = {s["id"]: s["family"] for s in raw["sources"]}
    layer = collections.defaultdict(list)
    named = lambda xs: {x["item"]: {k: v for k, v in x.items() if k != "item"} for x in xs}

    def conclusion(u, q, c):
        at = {"unit": u["id"], "target": q}
        for name, key in (("existence", "existence"), ("reasons", "reason"), ("terms", "term")):
            if c[key]:
                layer[name].append({**at, **c[key]})
        if c["was"]:
            layer["changes"].append({**at, "rule": c["was"]["rule"], "why": c["was"]["why"]})
        if x := c["sufficiency"]:
            layer["claims"].append({**at, **x, "reviews": [{**{k: v for k, v in r.items() if k != "grade"}, "items": named(r["items"])} for r in x["reviews"]]})
        layer["conditions"] += [{**at, **x, "judged": named(x["judged"])} for x in c["conditions"]]
        value, basis = c["was"]["value"] if c["was"] else c["value"], {src[f] for f in c["basis"]} - {None}
        why = None if value != "UNDETERMINED" else WHY.get((c["reason"] or {}).get("reason"), "NO_STATEMENT")
        return {"value": value, "why": why, "basis": c["basis"], "exhaustive": c["exhaustive"], "support": {"sources": len(basis), "families": len({family[s] for s in basis})}}
    old["units"] = [{**u, "scope": {k: u["scope"][k] for k in ("in", "reason", "fixed_at")}, "conclusions": {q: conclusion(u, q, c) for q, c in u["conclusions"].items()},
                     "coverage": u["coverage"] and {**u["coverage"], "reviews": []}} for u in raw["units"]]
    life = copy.deepcopy(b["lifecycle"])
    two = {"schema": "eb-bundle/2", **{k: b[k] for k in ("version", "synthetic", "dataset", "parties", "assignments", "claims_asserted", "generalisation")}, "raw": old, "lifecycle": life}
    k = life.get("commitment") if isinstance(life, dict) else None
    if isinstance(k, dict) and re.fullmatch("[0-9a-f]{64}", str(k.get("nonce"))) and k.get("manifest") == commit(b, k["nonce"]):
        k["manifest"] = eb.commit(b["version"], old, k["nonce"])            # the same seal, in the terms of format 2
    two["statistics"] = None                             # not registered in format 3; see counted()
    lay = {"schema": "eb-layer/2", "bundle": b["version"], "material": E.digest(old), "coder": C["coder"],
           "read": {text[t]["source"]: {"at": text[t]["retrieved"], "text_sha256": text[t]["sha256"]} for t in C["read"]}, "hands": {s["id"]: s["hand"] for s in raw["sources"]},
           "facts": {f["id"]: {k: f[k] for k in grade} for f in raw["facts"]}, "excerpts": [{**{k: v for k, v in x.items() if k != "text"}, "source": text[x["text"]]["source"]} for x in raw["excerpts"]],
           **{k: layer[k] for k in ("terms", "existence", "changes", "reasons", "claims", "conditions")}, "history": b["history"]}
    item = {p["id"]: p["item"] for p in raw["phenomena"]}
    more = {u["id"]: {"scope": u["scope"], "item": item[u["phenomenon"]]} for u in raw["units"]}
    more["uncounted"] = {(u["id"], q, r["party"]) for u in raw["units"] for q, c in u["conclusions"].items() if c["sufficiency"] for r in c["sufficiency"]["reviews"] if not (every or counts(b, r))}
    more.update({s["id"]: {"texts": [t for t in raw["texts"] if t["source"] == s["id"]]} for s in raw["sources"]})
    return two, lay, more


def counted(two):
    """An eb-bundle/2 with the counts of its material, and the errors in it."""
    errs, n = eb.check_bundle(eb.contract(), two)
    return {**two, "statistics": n}, [e for e in errs if e[0] != "STATISTICS"]


# ---- the checks of format 3 ------------------------------------------------

def check_scope(P, u, facts, origin, say):
    """The place in the domain and the cause are two questions (EB-F18).  Not to know
    the cause is no ground for leaving a unit out; a limit of the domain fixed in
    advance is, and so is a defect of the program that a source states.  Whether the
    cause or the limit is rightly judged is for people."""
    s, who = u["scope"], u["id"]
    known = {f for f in facts if facts[f]["certainty"] not in ("CONJECTURE", "UNKNOWN")}
    if s["ground"] is None:
        if origin or s["limits"]:
            say("SCOPE", f"{who}: whether it is in the domain, or on what ground not, is not registered")
    elif s["in"] != (s["ground"] == "IN_SCOPE"):
        say("SCOPE", f"{who}: {s['ground']} does not go with in = {s['in']}")
    if (s["ground"] == "OUTSIDE_D1") != bool(s["limits"]):
        say("SCOPE", f"{who}: outside D1 by a registered limit of the domain, and only then with one")
    for x in s["limits"]:
        if x["limit"] not in P["domain_limits"] or not known & set(x["evidence"]):
            say("SCOPE", f"{who}: {x['limit']} is not a registered limit of the domain, or no statement shows that it applies")
    if s["cause"] is None and origin or s["cause"] and not s["cause_why"] or not set(s["settings"]) <= set(P["settings"]):
        say("SCOPE", f"{who}: no kind of cause with its reason, or an unknown setting")
    if s["cause"] not in (None, "UNDETERMINED") and not known & set(s["evidence"]):
        say("SCOPE", f"{who}: {s['cause']} without evidence; it is undetermined")
    if s["cause"] == "PROGRAM_DEFECT" and (s["in"] or not any(facts[f]["certainty"] == "DIRECT" for f in s["evidence"])):
        say("SCOPE", f"{who}: a defect of the program alone: needs a direct statement, and is out of scope")
    if s["ground"] == "PROGRAM_DEFECT_ONLY" and s["cause"] != "PROGRAM_DEFECT":
        say("SCOPE", f"{who}: left out for a defect of the program, but the cause is {s['cause']}")


def check_grade(b, origin, say):
    """The grade of the experiment is part of what a coder commits to (EB-F17)."""
    g, synthetic = b["coding"]["grade"], b["synthetic"] is True
    if (g is None) == origin:
        say("GRADE", "a coding from the originals has a grade; a migrated one has none")
    if g and synthetic != (g == "REHEARSAL"):
        say("GRADE", "synthetic material is for a rehearsal, and a rehearsal is on synthetic material")
    if g != "INDEPENDENT" and not synthetic and b["generalisation"]:
        say("GRADE", "only an independent experiment can claim generalisation")
    if g == "DEVELOPMENT" and {"IND-ENCODE", "IND-REVIEW"} & set(b["claims_asserted"]):
        say("GRADE", "a development coding asserts no independent coding or review")


def check_new(b, say):
    """What format 3 adds: the text a place refers to, what the coder could read,
    the grade, the ground of the scope, the kind of cause, a revised conclusion, and the seal."""
    raw, C, P = b["raw"], b["coding"], rules()
    text, cited = {t["id"]: t for t in raw["texts"]}, cited_text(raw)
    read, origin = set(C["read"]), C["access"] == "ORIGINALS"
    for t in raw["texts"]:
        if t["reading"] == "verified_text" and not t["sha256"] or t["id"] in read and (t["reading"] not in ("verified_text", "synthetic") or not t["sha256"]):
            say("TEXT", f"{t['id']}: read or verified, but without its hash")
        if origin and (t["range"] is None or t["reading"] == "verified_text" and not t["extraction"]):
            say("TEXT", f"{t['id']}: what of it could be read, and how the text was made, is not said")
    for s in raw["sources"]:
        if s["id"] not in cited:
            say("TEXT", f"{s['id']}: no text of it")
    for r in raw["reports"]:
        if r["text"] != cited[text[r["text"]]["source"]]["id"]:
            say("TEXT", f"{r['id']}: the places of one source refer to two texts")
    if n := [s for s, k in collections.Counter(text[t]["source"] for t in read).items() if k > 1]:
        say("TEXT", "two texts of one source read: " + ", ".join(sorted(n)))
    for x in raw["excerpts"]:
        if x["text"] not in read:
            say("TEXT", f"{x['id']}: from a text that the coder did not read")
    if C["labels"] not in SEEN or C["coder"] not in {p["id"] for p in b["parties"]}:
        say("ACCESS", "who coded, or whether they knew earlier labels, is not said")
    if origin:
        if off := sorted({r["id"] for r in raw["reports"] if r["text"] not in read and any(f["report"] == r["id"] and f["certainty"] != "UNKNOWN" for f in raw["facts"])}):
            say("ACCESS", "coded from the originals, but with facts from a text not read: " + ", ".join(off))
    check_grade(b, origin, say)
    facts = {f["id"]: f for f in raw["facts"]}
    for u in raw["units"]:
        check_scope(P, u, facts, origin, say)
        if (any(type(x.get("why", "")) is not str for x in u["encoding"] if isinstance(x, dict)) if isinstance(u["encoding"], list) else u["encoding"] is not None):
            say("FIELD", f"{u['id']}: encoding: not a list of systems with their reasons in words")
        for q, c in u["conclusions"].items():
            if c["was"] and (c["value"] != "UNDETERMINED" or c["was"]["value"] not in E.WANT):
                say("REVISION", f"{u['id']} {q}: only a decided conclusion can become undetermined")
            if origin and c["reason"] and "EXC_STATED" in [c["reason"]["reason"], *c["reason"]["also"]]:
                say("ACCESS", f"{u['id']} {q}: whoever reads the original records the statement as a fact")
    k = b["lifecycle"].get("commitment") if isinstance(b["lifecycle"], dict) else None
    if isinstance(k, dict) and (not re.fullmatch("[0-9a-f]{64}", str(k.get("nonce"))) or k.get("manifest") != commit(b, k["nonce"])):
        say("SEAL", "the commitment is not to this content")


def check(b):
    """(the coding or None, [(code, what)])."""
    errs = []
    say = lambda code, what: errs.append((code, what))
    if not isinstance(b, dict) or set(b) != TOP or b["schema"] != "eb-bundle/3" or b["contract"] != rules()["schema"] or not isinstance(b["version"], str):
        return None, [("FIELD", "not exactly the fields of eb-bundle/3 under this contract")]
    ids = eb.raw_layer(schema(), b["raw"], say)
    eb.fields(schema(), "coding", b["coding"], "coding", ids, say)
    if errs:
        return None, errs
    if not isinstance(b["parties"], list) or not all(isinstance(p, dict) and isinstance(p.get("id"), str) for p in b["parties"]):
        return None, [("PARTY", "parties: malformed")]
    if not eb.texts(b["claims_asserted"]):
        return None, [("FIELD", "claims_asserted: not a list of names")]
    check_new(b, say)
    if errs:
        return None, errs
    two, lay, more = down(b)
    two, errs = counted(two)
    if errs:
        return None, errs
    c, errs = E.checked(rules(), two, lay, more)
    return (None if errs else c), errs


# ---- the texts (EB38) ------------------------------------------------------

def plain(raw):
    """The text of a page or PDF.  Any change here is another extraction, with another name."""
    if raw[:5] == b"%PDF-":
        return subprocess.run(["pdftotext", "-", "-"], input=raw, capture_output=True, check=True).stdout.decode()
    s = re.sub(r"\r\n?", "\n", raw.decode("utf-8", "replace"))
    if s.lstrip()[:1] == "{":
        return s
    s = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", "", s)
    s = re.sub(r"(?i)<br[^>]*>|</p>|</h\d>|</li>|</div>|</pre>", "\n", s)
    s = re.sub(r"[ \t\xa0]+", " ", html.unescape(re.sub(r"<[^>]+>", "", s)))
    return re.sub(r"\n\s*\n+", "\n", s)


def found(quote, text):
    """Whether the quotation is in the text, word for word; "…" stands for what was left out."""
    norm = lambda s: re.sub(r"\W+", " ", re.sub(r"-\n", "", s).lower()).strip()
    whole, at = norm(text), 0
    for part in filter(None, map(norm, re.split(r"…|\.\.\.", quote))):
        at = whole.find(part, at)
        if at < 0:
            return False
        at += len(part)
    return True


def faithful(b, texts, migrated=None):
    """source -> [quotations found, quotations, those not found]; texts: sha-256 -> text.
    A quotation is looked up in the text of the version its coding cites, by the hash
    that the coding registers, so that the names a coder gives its sources do not
    matter (EB-F21); the source in the result is the coding's own name.  Migrated
    material cites the versions of the excerpts, which were never archived; for it
    alone, migrated: registered source -> text, the text archived later."""
    text = {t["id"]: t for t in b["raw"]["texts"]}
    report = {r["id"]: text[r["text"]] for r in b["raw"]["reports"]}
    get = lambda t: texts.get(t["sha256"]) if t["sha256"] in texts or migrated is None else migrated.get(t["source"])
    out = {}
    for x in b["raw"]["facts"] + b["raw"]["excerpts"]:
        t = text[x["text"]] if "text" in x else report.get(x["report"])
        if t and x["quote"] and get(t) is not None:
            r = out.setdefault(t["source"], [0, 0, []])
            ok = found(x["quote"], get(t))
            r[0], r[1] = r[0] + ok, r[1] + 1
            r[2] += [] if ok else [x["id"]]
    return out


def archive(d):
    """The lines of the report on the archive in directory d, and whether all is well."""
    out, bad, texts, named = [], False, {}, {}
    for t in load(DIR + "texts.json")["texts"]:
        if not t["file"]:
            out.append(f"{t['source']}: {t['reading']}, {t['why']}")
            continue
        got = {}
        for k, f in (("raw_sha256", t["file"] + ".raw"), ("sha256", t["file"] + ".txt")):
            with open(os.path.join(d, f), "rb") as h:
                got[k] = h.read()
        same = all(hashlib.sha256(v).hexdigest() == t[k] for k, v in got.items()) and plain(got["raw_sha256"]).encode() == got["sha256"]
        bad |= not same
        texts[t["sha256"]] = named[t["source"]] = got["sha256"].decode()
        out.append(f"{t['source']}: {'as registered' if same else 'NOT the registered text'}")
    for part, f in MIGRATED.items():
        for s, (k, n, lost) in sorted(faithful(load(f), texts, named).items()):
            bad |= bool(lost)
            out.append(f"{part} {s}: {k} of {n} quotations found" + (": not " + ", ".join(lost) if lost else ""))
    return out, not bad


def main(argv):
    if argv[:1] == ["check"] and len(argv) > 1:
        bad = False
        for f in argv[1:]:
            c, errs = check(eb.J.load(f))
            bad |= bool(errs)
            for code, what in errs:
                print(f"{f}: {code}: {what}")
            if not errs:
                print(f"{f}: follows the format; sufficient [lower, upper, D]: {json.dumps(E.bounds(c))}")
        return int(bad)
    if argv[:1] == ["migrate"] and len(argv) == 3:
        print(json.dumps(up(*(eb.J.load(f) for f in argv[1:])), ensure_ascii=False, indent=1))
        return 0
    if argv[:1] == ["text"] and len(argv) == 2:
        with open(argv[1], "rb") as f:
            sys.stdout.write(plain(f.read()))
        return 0
    if argv[:1] == ["archive"] and len(argv) == 2:
        out, ok = archive(argv[1])
        print("\n".join(out))
        return int(not ok)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
