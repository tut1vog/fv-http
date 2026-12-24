#!/usr/bin/env python3
"""The first independent evaluation of TD-Σ-L2-C1 (docs/jd-c1-eval-v1.md, TDL2-54 to TDL2-58).

  jd_c1.py                      check evidence/jd/c1-eval/: the preregistration, and the
                                draw, the units and the assessments once they exist
  jd_c1.py frame DIR OUT        build the sampling frame from the pinned OSV archives in DIR;
                                writes OUT/records.json and OUT/frame.json (kept sealed),
                                prints counts and hashes only
  jd_c1.py draw FRAME SALT      the units drawn from FRAME with the salt
  jd_c1.py stats                the registered statistics, as JSON
  jd_c1.py commit FILE NONCE    the commitment to an instantiation file (step 3)

The rules are data in preregistration.json; this file only executes them.  The
statistics are written before any unit is drawn: no unit in scope leaves the
denominator N, whatever its outcome.
"""
import argparse, collections, glob, hashlib, json, math, os, re, sys, zipfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR = os.path.join(REPO, "evidence/jd/c1-eval")
MANIFEST = os.path.join(REPO, "evidence/td-sigma/c1/manifest.json")
ELEMENTS = ["IR-1", "IR-2", "IR-3", "IR-4", "IR-5", "IR-6"]
DECIDED = {"FACT", "HYPOTHESIS", "DERIVED", "DEFAULT", "RESEARCHER", "CONSTRAINT", "NA", "OPEN"}   # l2-ii-c decided_by, and OPEN
LEVELS = ["M0", "M1", "M2", "M3"]
OUTCOMES = ("INSTANTIATED", "UNDERDETERMINED")
CORRESPONDENCE = ("EXACT", "PARTIAL", "UNEXPRESSIBLE")
PROVENANCE = ("SOURCE", "CONSTRAINED", "RESEARCHER")
REQUIREMENTS = ("LOCALITY", "PROPERTY_INDEPENDENCE", "NON_CIRCULAR", "JOINT_SAT", "SCOPE")
# l2-r1: the dependence kinds a proved form gives, and those that can make M3
GIVES = {"B=>Q": {"SUFFICIENT"}, "Q=>B": {"NECESSARY"}, "notB=>notQ": {"NECESSARY"}, "B<=>Q": {"IFF", "CONTRAST"},
         "B=>notQ": {"IMPOSSIBLE"}, "B<=>B2": {"EQUIVALENCE"}}
M3_KINDS = {"IFF", "CONTRAST", "NECESSARY", "IMPOSSIBLE"}
# The parameters of each frozen candidate (l2-ii-d catalog); check_params_table compares it with the registry
PARAMS = {"CM-W1": ["PA-W1a", "PA-W1b", "PA-W1c"], "CM-W2": ["PA-W2a", "PA-W2b", "PA-W2c", "PA-W2d"],
          "CM-R1": ["PA-R1"], "CM-R2": ["PA-R1", "PA-R2"], "CM-R3": ["PA-R3a", "PA-R3b"], "CM-N1": [],
          "CM-O1": ["PA-O1", "PA-O2"], "CM-E1": ["PA-E1"], "CM-P1": []}
UNSET = ("OPEN", "NA")          # a parameter not determined, or not applicable


def load(name, d=None):
    p = os.path.join(d or DIR, name)
    if not os.path.exists(p):
        return None
    with open(p, encoding="utf-8") as f:
        return json.load(f)


def canonical(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def sha(b):
    return hashlib.sha256(b).hexdigest()


# --- the frame ---------------------------------------------------------------

def matching(record, rule):
    """The record passes the inclusion rule: not withdrawn, tagged with the weakness."""
    return (not record.get("withdrawn")
            and rule["cwe"] in ((record.get("database_specific") or {}).get("cwe_ids") or []))


def groups(records):
    """Records of the same vulnerability, joined through shared identifiers."""
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for r in records:
        for a in r.get("aliases") or []:
            parent[find(a)] = find(r["id"])
    out = collections.defaultdict(list)
    for r in records:
        out[find(r["id"])].append(r)
    return list(out.values())


def identifiers(group):
    return sorted({i for r in group for i in [r["id"], *(r.get("aliases") or [])]})


def make_frame(records, excluded):
    """One entry for each vulnerability; excluded ones are counted, not kept."""
    frame, dropped = [], 0
    for g in groups(records):
        ids = identifiers(g)
        if set(ids) & set(excluded):
            dropped += 1
            continue
        frame.append({"key": ids[0], "ids": ids, "records": sorted(r["id"] for r in g)})
    return sorted(frame, key=lambda e: e["key"]), dropped


def build(zips, out, pre):
    records = {}
    for name, digest in pre["frame"]["archives"].items():
        p = os.path.join(zips, name + ".zip")
        with open(p, "rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                sys.exit(f"{p}: not the registered archive")
        with zipfile.ZipFile(p) as z:
            for n in z.namelist():
                b = z.read(n)
                if pre["frame"]["cwe"].encode() in b:
                    r = json.loads(b)
                    if matching(r, pre["frame"]):
                        records[r["id"]] = r
    recs = [records[k] for k in sorted(records)]
    frame, dropped = make_frame(recs, pre["frame"]["excluded_ids"])
    os.makedirs(out, exist_ok=True)
    for n, x in (("records.json", recs), ("frame.json", frame)):
        with open(os.path.join(out, n), "wb") as f:
            f.write(canonical(x))
    print(json.dumps({"records": len(recs), "excluded": dropped, "size": len(frame),
                      "records_sha256": sha(canonical(recs)), "frame_sha256": sha(canonical(frame))}, indent=1))


def draw(frame, salt, n):
    return [e["key"] for e in sorted(frame, key=lambda e: sha(f"{salt}:{e['key']}".encode()))[:n]]


# --- the statistics ----------------------------------------------------------

def binom_cdf(k, n, p):
    return sum(math.comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(k + 1))


def bisect(f):
    """The largest p in [0, 1] with f(p), f monotone from true to false."""
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) else (lo, mid)
    return round(lo, 3)


def interval(k, n):
    """Clopper-Pearson, 95%: binomial, i.e. as if drawn with replacement from an infinite population."""
    if n == 0:
        return None
    return [0.0 if k == 0 else bisect(lambda p: 1 - binom_cdf(k - 1, n, p) < 0.025),
            1.0 if k == n else bisect(lambda p: binom_cdf(k, n, p) > 0.025)]


def hyper_cdf(k, n, K, pop):
    return sum(math.comb(K, i) * math.comb(pop - K, n - i) for i in range(k + 1)) / math.comb(pop, n)


def finite_interval(k, n, pop):
    """Exact 95% interval for the share K/pop of a finite population of pop units, n drawn without
    replacement, k of them counted: the K not rejected by either one-sided 2.5% test."""
    if n == 0:
        return None
    ok = [K for K in range(k, pop - (n - k) + 1)
          if hyper_cdf(k, n, K, pop) > 0.025 and 1 - (hyper_cdf(k - 1, n, K, pop) if k else 0) > 0.025]
    return [round(ok[0] / pop, 3), round(ok[-1] / pop, 3)]


def ratio(k, n):
    return {"k": k, "n": n, "value": round(k / n, 3) if n else None, "ci95": interval(k, n)}


def three(rows):
    """I/N, M/I and M/N over these units, all of them in scope.  A disputed unit is not instantiated."""
    n = len(rows)
    inst = [a for a in rows if a["outcome"] == "INSTANTIATED"]
    m = [a for a in inst if a["M"] in ("M2", "M3")]
    return {"N": n, "I": len(inst), "M": len(m), "UNDERDETERMINED": n - len(inst),
            "I/N": ratio(len(inst), n), "M/I": ratio(len(m), len(inst)), "M/N": ratio(len(m), n)}


def kappa(pairs):
    """Raw agreement and Cohen's kappa on pairs (a, b), with the table; kappa is None when chance agreement is 1."""
    n = len(pairs)
    if not n:
        return {"n": 0, "agree": None, "kappa": None, "table": {}}
    cats = sorted({x for p in pairs for x in p})
    table = {a: {b: sum(p == (a, b) for p in pairs) for b in cats} for a in cats}
    po = sum(table[c][c] for c in cats) / n
    pe = sum(sum(table[c].values()) * sum(table[a][c] for a in cats) for c in cats) / n / n
    return {"n": n, "agree": sum(table[c][c] for c in cats), "kappa": None if pe == 1 else round((po - pe) / (1 - pe), 3),
            "table": table}


def fields(r):
    """Every value of an instantiation that is committed and ruled on: the outcome, the basis of each
    element (IR-1 to IR-6), and the content (writer, the set of components, each parameter's value)."""
    f = {"outcome": r["outcome"], "writer": r["writer"], "components": "+".join(sorted(r.get("components") or []))}
    f.update({k: r["elements"][k] for k in ELEMENTS})
    f.update({f"param:{k}": json.dumps(v, sort_keys=True, ensure_ascii=False) for k, v in (r.get("parameters") or {}).items()})
    return f


def field_of(r, name):
    return fields(r).get(name, "ABSENT")


LAYERS = {"outcome": lambda n: n == "outcome", "basis": lambda n: n in ELEMENTS,
          "content": lambda n: n in ("writer", "components") or n.startswith("param:")}


def agreement(first, second):
    """Step 4: the two instantiations as committed, before any ruling, in three layers: the outcome, the
    basis of each decision, and what was instantiated (components and the actual parameter values)."""
    a, b = ({r["unit"]: r for r in x} for x in (first, second))
    units = sorted(a)
    out = {"outcome": kappa([(a[u]["outcome"], b[u]["outcome"]) for u in units])}
    for k in ELEMENTS:
        out[k] = kappa([(a[u]["elements"][k], b[u]["elements"][k]) for u in units])
    out["writer"] = kappa([(a[u]["writer"], b[u]["writer"]) for u in units])
    out["components"] = kappa([(field_of(a[u], "components"), field_of(b[u], "components")) for u in units])
    for layer, keep in LAYERS.items():
        n = agree = 0
        for u in units:
            names = {x for x in (*fields(a[u]), *fields(b[u])) if keep(x)}
            n += len(names)
            agree += sum(field_of(a[u], x) == field_of(b[u], x) for x in names)
        out[f"layer:{layer}"] = {"fields": n, "agree": agree}
    out["units_identical"] = sum(fields(a[u]) == fields(b[u]) for u in units)
    return out


def disagreements(first, second):
    a, b = ({r["unit"]: r for r in x} for x in (first, second))
    out = []
    for u in sorted(a):
        names = sorted({*fields(a[u]), *fields(b[u])})
        out += [(u, n) for n in names if field_of(a[u], n) != field_of(b[u], n)]
    return out


def stats(units, assessments, pop=None, raw=None):
    a = {x["unit"]: x for x in assessments}
    inside = [u for u in units if u["scope"] == "IN"]
    rows = [a[u["unit"]] for u in inside]
    first, seen = [], set()
    for u in inside:                       # units are in the order drawn
        if u["component"] not in seen:
            seen.add(u["component"])
            first.append(a[u["unit"]])
    under = [r for r in rows if r["outcome"] == "UNDERDETERMINED"]
    count = lambda xs: dict(sorted(collections.Counter(xs).items()))
    strata = collections.defaultdict(list)
    for u in inside:
        for k, v in u["strata"].items():
            strata[f"{k}={v}"].append(a[u["unit"]])
    main = three(rows)
    disputed = [r for r in rows if r.get("disputed")]
    n_i = main["I"] + len(disputed)
    corr = {u["unit"]: u["correspondence"] for u in inside}
    supplemented = {u["unit"] for u in inside if any(p["provenance"] == "RESEARCHER" for p in u["payload"])}
    out = {
        "drawn": len(units), "out_of_scope": count(u["scope_reason"] for u in units if u["scope"] == "OUT"),
        "primary": main,
        "M_levels": count(r["M"] for r in rows if r["outcome"] == "INSTANTIATED"),
        "E_levels": count(r["E"] for r in rows if r["outcome"] == "INSTANTIATED"),
        "correspondence": count(corr.values()),
        "M_formal_not_exact": count(r.get("M_formal") for r in rows
                                    if r["outcome"] == "INSTANTIATED" and corr[r["unit"]] != "EXACT"),
        "underdetermined": {"missing": count(k for r in under for k in r["missing"]),
                            "primary_cause": count(r["primary_cause"] for r in under)},
        "uncovered": count(r["uncovered"] for r in rows if r.get("uncovered")),
        "researcher_supplemented": {"N": len(supplemented),
                                    "I": sum(r["outcome"] == "INSTANTIATED" and r["unit"] in supplemented for r in rows),
                                    "M": sum(r["outcome"] == "INSTANTIATED" and r["M"] in ("M2", "M3")
                                             and r["unit"] in supplemented for r in rows)},
        "one_per_component": three(first),
        "disputed": {"count": len(disputed), "I/N if instantiated": ratio(n_i, len(rows)),
                     "M/N lower": ratio(main["M"], len(rows)), "M/N upper": ratio(main["M"] + len(disputed), len(rows)),
                     "M/I lower": ratio(main["M"], n_i), "M/I upper": ratio(main["M"] + len(disputed), n_i)},
        "all_drawn_as_denominator": {"I": ratio(main["I"], len(units)), "M": ratio(main["M"], len(units))},
        "strata": {k: three(v) for k, v in sorted(strata.items())},
    }
    if pop:
        out["finite_population"] = {"population": pop, "I": finite_interval(main["I"], len(units), pop),
                                    "M": finite_interval(main["M"], len(units), pop),
                                    "IN": finite_interval(len(rows), len(units), pop)}
    if raw:
        out["agreement"] = agreement(*raw)
    return out


# --- the checks --------------------------------------------------------------

def git(*a):
    import subprocess
    r = subprocess.run(["git", "-C", REPO, *a], capture_output=True, text=True)
    return r.returncode, r.stdout


def defined(ref):
    """The Rocq name Module.name is a definition or a proof in theories/Module.v."""
    if not re.fullmatch(r"[A-Z]\w*\.\w+", ref or ""):
        return False
    mod, name = ref.split(".", 1)
    p = os.path.join(REPO, "theories", mod + ".v")
    if not os.path.exists(p):
        return False
    with open(p, encoding="utf-8") as f:
        return re.search(rf"^\s*(?:Theorem|Lemma|Example|Corollary|Proposition|Fact|Definition|Fixpoint|Inductive)\s+{re.escape(name)}\b",
                         f.read(), re.M) is not None


def check_pre(pre):
    e = []
    for k in ("candidate", "frame", "draw", "lock", "unit", "scope", "material", "readings", "procedure",
              "causes", "metrics", "agreement", "sensitivity", "exposure", "stopping", "not_claimed"):
        if k not in pre:
            e.append(f"preregistration: {k} is missing")
    if e:
        return e
    f = pre["frame"]
    for k in ("frame_sha256", "records_sha256"):
        if not re.fullmatch(r"[0-9a-f]{64}", f.get(k) or ""):
            e.append(f"preregistration: frame.{k} is not a SHA-256")
    if not 0 < pre["draw"]["n"] <= f["size"]:
        e.append("preregistration: the draw is larger than the frame")
    if [m["id"] for m in pre["metrics"]] != ["I/N", "M/I", "M/N"]:
        e.append("preregistration: the three metrics are I/N, M/I, M/N")
    if sorted(pre["unit"]["correspondence"]) != sorted(CORRESPONDENCE):
        e.append("preregistration: the correspondence values")
    return e


def check_draw(pre, drawn, manifest, frame):
    e = []
    base = ((manifest or {}).get("baseline") or {}).get("commit")
    if not re.fullmatch(r"[0-9a-f]{40}", drawn["salt"]):
        e.append("draw: the salt is not a full commit hash")
    if manifest is None or manifest.get("status") != "FROZEN" or base != drawn["salt"]:
        e.append("draw: the salt is not the baseline commit of the FROZEN manifest")
    if len(drawn["keys"]) != pre["draw"]["n"] or len(set(drawn["keys"])) != len(drawn["keys"]):
        e.append("draw: not the registered number of distinct units")
    if frame is None:
        e.append("draw: the frame is not published, so the draw cannot be verified")
    elif sha(canonical(frame)) != pre["frame"]["frame_sha256"]:
        e.append("draw: the frame is not the registered one")
    elif draw(frame, drawn["salt"], pre["draw"]["n"]) != drawn["keys"]:
        e.append("draw: not what the rule gives")
    t = drawn.get("times") or {}
    if not (t.get("preregistration_locked") or "~") < (t.get("c1_frozen") or "~") <= (t.get("drawn") or ""):
        e.append("draw: the order is lock, freeze, draw")
    return e


def check_lock(drawn, current, have_git=True):
    """The preregistration at the locked commit is the one in force now."""
    c = drawn.get("preregistration_commit") or ""
    if not re.fullmatch(r"[0-9a-f]{40}", c):
        return ["lock: no full commit for the preregistration"]
    if not have_git:
        return []
    rc, text = git("show", f"{c}:evidence/jd/c1-eval/preregistration.json")
    if rc:
        return [f"lock: {c} is not in the history"]
    if json.loads(text) != current:
        return ["lock: the preregistration changed after it was locked"]
    return []


def check_units(pre, drawn, units):
    e = []
    if [u["key"] for u in units] != drawn["keys"]:
        e.append("units: not the units drawn, in the order drawn")
    if len({u["unit"] for u in units}) != len(units):
        e.append("units: a code is used twice")
    for u in units:
        w = u["unit"]
        if u["scope"] == "OUT":
            if u.get("scope_reason") not in pre["scope"]["out"]:
                e.append(f"{w}: out of scope without a registered reason")
        elif u["scope"] == "IN":
            if u.get("scope_reason") or not u.get("facts") or not u.get("Q_source"):
                e.append(f"{w}: in scope needs facts and Q_source, and no reason")
            if u.get("correspondence") not in CORRESPONDENCE:
                e.append(f"{w}: correspondence {u.get('correspondence')}")
            elif (u["correspondence"] == "UNEXPRESSIBLE") != (u.get("Q_formal") is None):
                e.append(f"{w}: Q_formal is empty exactly when the target is unexpressible")
            elif u["correspondence"] != "EXACT" and not u.get("correspondence_why"):
                e.append(f"{w}: a correspondence that is not EXACT needs its reason")
            for p in u.get("payload") or []:
                if p.get("provenance") not in PROVENANCE or (p["provenance"] != "SOURCE" and not p.get("why")):
                    e.append(f"{w}: payload part {p.get('part')}: provenance and, unless SOURCE, the reason")
        else:
            e.append(f"{w}: scope {u['scope']}")
    return e


def check_row(pre, comps, u, r):
    """One instantiation: values from the registered sets, the components from the frozen catalogue."""
    e, w = [], r["unit"]
    if sorted(r["elements"]) != ELEMENTS:
        e.append(f"{w}: the elements are IR-1 to IR-6")
    for k, v in r["elements"].items():
        if v not in DECIDED:
            e.append(f"{w}: {k} = {v} is not a registered value")
    writers = {c for c in comps if c.startswith("CM-W")}
    if r.get("writer") not in writers | {"NOT_APPLICABLE", "OPEN"}:
        e.append(f"{w}: writer {r.get('writer')} is not a frozen candidate")
    if (r.get("writer") == "OPEN") != (r["elements"].get("IR-1") == "OPEN"):
        e.append(f"{w}: the writer is OPEN exactly when IR-1 is")
    for c in r.get("components") or []:
        if c not in comps:
            e.append(f"{w}: component {c} is not in the frozen catalogue")
    if r.get("writer") not in ("NOT_APPLICABLE", "OPEN") and r.get("writer") not in (r.get("components") or []):
        e.append(f"{w}: the writer is one of the components")
    params = r.get("parameters")
    need = sorted({x for c in r.get("components") or [] for x in PARAMS.get(c, [])})
    if not isinstance(params, dict) or sorted(params) != need:
        e.append(f"{w}: the parameters are exactly those of the components used: {need}")
    elif r["outcome"] == "INSTANTIATED" and any(v == "OPEN" for v in params.values()):
        e.append(f"{w}: instantiated with an OPEN parameter")
    if r["outcome"] == "INSTANTIATED" and not r.get("components"):
        e.append(f"{w}: instantiated without components")
    if r["outcome"] == "INSTANTIATED":
        ir4 = r["elements"].get("IR-4")
        if not u.get("payload") and not (ir4 == "NA" and u.get("payload_na_why")):
            e.append(f"{w}: instantiated without a payload: IR-4 is OPEN, or NA with the reason in the unit")
        if u.get("payload") and ir4 == "NA":
            e.append(f"{w}: IR-4 is NA but the unit has a payload")
    if r["outcome"] not in OUTCOMES:
        e.append(f"{w}: outcome {r['outcome']}")
    opened = [k for k in ELEMENTS if r["elements"].get(k) == "OPEN"]
    if r["outcome"] == "INSTANTIATED" and opened:
        e.append(f"{w}: instantiated with something open")
    if r["outcome"] == "UNDERDETERMINED" and not opened and not r.get("disputed"):
        e.append(f"{w}: underdetermined without an open element")
    if set(r.get("missing") or []) - set(pre["causes"]["c1_missing"]):
        e.append(f"{w}: a missing kind that C1 does not have")
    return e


def check_level(u, r):
    """The admission evidence of l2-r1 for the level claimed, on the whole target (M) and, for a target
    that is not EXACT, on Q_formal (M_formal); whether the mathematics is right stays a review."""
    e = admission(r["unit"], r["M"], r.get("derivation") or {}, r.get("uncovered"))
    if r["M"] in ("M2", "M3") and u["correspondence"] != "EXACT":
        e.append(f"{r['unit']}: {r['M']} on a target that is not EXACT: register it as M_formal")
    mf = r.get("M_formal")
    if mf is not None:
        if u["correspondence"] == "EXACT" or u.get("Q_formal") is None or mf not in LEVELS:
            e.append(f"{r['unit']}: M_formal is only for a PARTIAL target with a Q_formal")
        else:
            e += admission(r["unit"] + " (M_formal)", mf, r.get("derivation_formal") or {}, r.get("uncovered_formal"))
    return e


def admission(w, m, d, uncovered):
    e = []
    thms = [*d.get("witness", []), *d.get("derivation", []), *(x.get("theorem") for x in d.get("dependence", []))]
    for t in thms:
        if not defined(t):
            e.append(f"{w}: {t} is not in theories/")
    if m in ("M1", "M2", "M3") and not d.get("witness"):
        e.append(f"{w}: {m} without a witness")
    if m in ("M2", "M3"):
        if not d.get("derivation"):
            e.append(f"{w}: {m} without a derivation")
        req = d.get("requirements") or {}
        if sorted(req) != sorted(REQUIREMENTS) or any(x.get("status") != "PASS" or not x.get("why") for x in req.values()):
            e.append(f"{w}: {m} needs the five requirements, each PASS with a reason")
    for x in d.get("dependence", []):
        if x.get("kind") not in GIVES.get(x.get("proved"), set()):
            e.append(f"{w}: dependence {x.get('kind')} does not follow from {x.get('proved')}")
    if m == "M3" and not any(x.get("about") == "TARGET" and x.get("kind") in M3_KINDS for x in d.get("dependence", [])):
        e.append(f"{w}: M3 without a distinguishing dependence on the target")
    if m == "M0" and not uncovered:
        e.append(f"{w}: M0 without the reason")
    return e


def check_assess(pre, units, rows, comps):
    e = []
    by = {u["unit"]: u for u in units}
    inside = [u["unit"] for u in units if u["scope"] == "IN"]
    if [r["unit"] for r in rows] != inside:
        e.append("assessments: not exactly the units in scope, in order")
        return e
    for r in rows:
        w = r["unit"]
        e += check_row(pre, comps, by[w], r)
        if r.get("disputed"):
            if r["outcome"] != "UNDERDETERMINED" or r["primary_cause"] != "DISPUTED" or r["M"] is not None:
                e.append(f"{w}: a disputed unit counts as underdetermined, cause DISPUTED, no level")
            continue
        if r["outcome"] == "INSTANTIATED":
            if r["missing"] or r["primary_cause"]:
                e.append(f"{w}: instantiated with a missing kind or a cause")
            if r["M"] not in LEVELS or r["E"] not in ("INDEPENDENT", "PARTIAL", "INSUFFICIENT"):
                e.append(f"{w}: an instantiated unit has an M and an E level")
            else:
                e += check_level(by[w], r)
        else:
            if not r["missing"] or r["primary_cause"] not in pre["causes"]["kinds"] or r["primary_cause"] == "DISPUTED":
                e.append(f"{w}: underdetermined needs a missing kind and a registered cause")
            if r["M"] is not None or r["E"] is not None:
                e.append(f"{w}: underdetermined has no M or E level")
    return e


def commitment(content, nonce):
    return sha(b"jd-c1-commit/1\0" + bytes.fromhex(nonce) + canonical(content))


def check_round(pre, units, comps, commits, inst, rulings, rows, corrections=()):
    """Step 3 and 4: both commitments open to their files, were published before either was opened,
    every disagreement has a ruling, and the final assessments follow the rulings."""
    e = []
    parties = pre["procedure_parties"]
    if sorted(commits) != sorted(parties) or sorted(inst) != sorted(parties):
        return [f"round: commitments and instantiations of {parties}"]
    for p in parties:
        c = commits[p]
        if c.get("nonce") is None or commitment(inst[p], c["nonce"]) != c.get("sha256"):
            e.append(f"round: {p}'s instantiation does not open its commitment")
    if max(commits[p]["published"] for p in parties) >= min(commits[p]["opened"] for p in parties):
        e.append("round: a party opened before both commitments were published")
    inside = [u["unit"] for u in units if u["scope"] == "IN"]
    by = {u["unit"]: u for u in units}
    for p in parties:
        if [r["unit"] for r in inst[p]] != inside:
            e.append(f"round: {p} did not instantiate exactly the units in scope")
            return e
        for r in inst[p]:
            e += check_row(pre, comps, by[r["unit"]], r)
    a, b = (inst[p] for p in parties)
    need = disagreements(a, b)
    have = {(x["unit"], x["field"]): x for x in rulings}
    if sorted(have) != sorted(need):
        e.append("round: the rulings are not exactly the disagreements")
        return e
    final = {r["unit"]: r for r in rows}
    va = {r["unit"]: r for r in a}
    vb = {r["unit"]: r for r in b}
    fixed = {}
    for c in corrections:
        k = (c.get("unit"), c.get("field"))
        if k in have or not c.get("why") or k[0] not in va or c.get("original") != field_of(va[k[0]], k[1]):
            e.append(f"round: correction {k}: only of an agreed value, with the original value and the reason")
        else:
            fixed[k] = c.get("corrected")
    for (u, f), x in have.items():
        if x.get("ruling") not in (*parties, "DISPUTED") or (x["ruling"] != "DISPUTED" and not x.get("rule")):
            e.append(f"round: {u} {f}: a ruling names a party and the rule text, or is DISPUTED")
            continue
        if x["ruling"] == "DISPUTED":
            if not final[u].get("disputed"):
                e.append(f"round: {u} is disputed but not registered so")
            continue
        src = (va if x["ruling"] == parties[0] else vb)[u]
        if field_of(final[u], f) != field_of(src, f):
            e.append(f"round: {u} {f} does not follow the ruling")
    for u in inside:
        disputed_unit = any(k[0] == u and v["ruling"] == "DISPUTED" for k, v in have.items())
        if final[u].get("disputed") and not disputed_unit:
            e.append(f"round: {u} is registered disputed without a disputed ruling")
        for f in sorted(set(fields(va[u])) | set(fields(final[u]))):
            if (u, f) in have or field_of(va[u], f) != field_of(vb[u], f):
                continue
            if disputed_unit and f == "outcome":
                continue                       # a disputed unit is underdetermined (DISPUTED) in the final record
            want = fixed.get((u, f), field_of(va[u], f))
            if field_of(final[u], f) != want:
                e.append(f"round: {u} {f}: an agreed value was changed without a registered correction")
    return e


def check_params_table():
    reg = load(os.path.join(REPO, "evidence/td-sigma/l2-ii-d.json"))
    if reg is None:                    # not on main until #611 is merged
        return []
    got = {c["id"]: c.get("params") or [] for c in reg["catalog"] if c.get("status") == "CANDIDATE"}
    return [] if got == PARAMS else ["PARAMS is not the parameter table of the frozen catalogue"]


def check():
    pre = load("preregistration.json")
    e = check_pre(pre) + check_params_table()
    drawn, units, rows = load("draw.json"), load("units.json"), load("assessments.json")
    if e:
        return e
    if not drawn:
        if units or rows:
            e.append("units or assessments before the draw")
        return e
    manifest = load(MANIFEST)
    e += check_lock(drawn, pre) + check_draw(pre, drawn, manifest, load("frame.json"))
    if not units:
        if rows:
            e.append("assessments before units")
        return e
    units = units["units"]
    e += check_units(pre, drawn, units)
    if not rows or e:
        return e
    comps = set((manifest or {}).get("components") or {})
    rows = rows["assessments"]
    e += check_assess(pre, units, rows, comps)
    commits, rulings = load("commitments.json"), load("rulings.json")
    inst = {p: (load(f"instantiation-{p}.json") or {}).get("assessments") for p in pre["procedure_parties"]}
    if commits is None or rulings is None or None in inst.values():
        e.append("round: the commitments, both instantiations and the rulings come with the assessments")
        return e
    e += check_round(pre, units, comps, commits["commitments"], inst, rulings["rulings"], rows, rulings.get("corrections", []))
    if not e:
        want = stats(units, rows, pre["frame"]["size"], [inst[p] for p in pre["procedure_parties"]])
        if load("results.json") != json.loads(json.dumps(want)):
            e.append("results: not what the registered statistics give")
    return e


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", nargs="?", default="check", choices=["check", "frame", "draw", "stats", "commit"])
    ap.add_argument("args", nargs="*")
    o = ap.parse_args()
    pre = load("preregistration.json")
    if o.cmd == "frame":
        build(o.args[0], o.args[1], pre)
    elif o.cmd == "draw":
        frame = load(os.path.abspath(o.args[0]))
        if sha(canonical(frame)) != pre["frame"]["frame_sha256"]:
            sys.exit("not the registered frame")
        print("\n".join(draw(frame, o.args[1], pre["draw"]["n"])))
    elif o.cmd == "commit":
        print(commitment(load(os.path.abspath(o.args[0]))["assessments"], o.args[1]))
    elif o.cmd == "stats":
        inst = [load(f"instantiation-{p}.json")["assessments"] for p in pre["procedure_parties"]]
        print(json.dumps(stats(load("units.json")["units"], load("assessments.json")["assessments"], pre["frame"]["size"], inst),
                         ensure_ascii=False, indent=1))
    else:
        e = check()
        for x in e:
            print("jd_c1:", x, file=sys.stderr)
        print(f"jd_c1: {len(e)} errors")
        sys.exit(bool(e))


if __name__ == "__main__":
    main()
