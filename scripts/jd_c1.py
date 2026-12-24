#!/usr/bin/env python3
"""The first independent evaluation of TD-Σ-L2-C1 (docs/jd-c1-eval-v1.md, TDL2-54 to TDL2-58).

  jd_c1.py                      check evidence/jd/c1-eval/: the preregistration, and the
                                draw, the units and the assessments once they exist
  jd_c1.py frame DIR OUT        build the sampling frame from the pinned OSV archives in DIR;
                                writes OUT/records.json and OUT/frame.json (kept sealed),
                                prints counts and hashes only
  jd_c1.py draw FRAME SALT      the units drawn from FRAME with the salt
  jd_c1.py stats                the registered statistics, as JSON

The rules are data in preregistration.json; this file only executes them.  The
statistics are written before any unit is drawn: no unit in scope leaves the
denominator N, whatever its outcome.
"""
import argparse, collections, glob, hashlib, json, math, os, re, sys, zipfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR = os.path.join(REPO, "evidence/jd/c1-eval")
MANIFEST = os.path.join(REPO, "evidence/td-sigma/c1/manifest.json")
ELEMENTS = ["IR-1", "IR-2", "IR-3", "IR-4", "IR-5", "IR-6"]
LEVELS = ["M0", "M1", "M2", "M3"]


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


def interval(k, n):
    """Clopper-Pearson, 95%."""
    if n == 0:
        return None

    def solve(f):
        lo, hi = 0.0, 1.0
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if f(mid) else (lo, mid)
        return round(lo, 3)

    return [0.0 if k == 0 else solve(lambda p: 1 - binom_cdf(k - 1, n, p) < 0.025),
            1.0 if k == n else solve(lambda p: binom_cdf(k, n, p) > 0.025)]


def ratio(k, n):
    return {"k": k, "n": n, "value": round(k / n, 3) if n else None, "ci95": interval(k, n)}


def three(rows):
    """I/N, M/I and M/N over these units, all of them in scope."""
    n = len(rows)
    inst = [a for a in rows if a["outcome"] == "INSTANTIATED"]
    m = [a for a in inst if a["M"] in ("M2", "M3")]
    return {"N": n, "I": len(inst), "M": len(m), "UNDERDETERMINED": n - len(inst),
            "I/N": ratio(len(inst), n), "M/I": ratio(len(m), len(inst)), "M/N": ratio(len(m), n)}


def stats(units, assessments):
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
    return {
        "drawn": len(units), "out_of_scope": count(u["scope_reason"] for u in units if u["scope"] == "OUT"),
        "primary": three(rows),
        "M_levels": count(r["M"] for r in rows if r["outcome"] == "INSTANTIATED"),
        "E_levels": count(r["E"] for r in rows if r["outcome"] == "INSTANTIATED"),
        "underdetermined": {"missing": count(k for r in under for k in r["missing"]),
                            "primary_cause": count(r["primary_cause"] for r in under)},
        "uncovered": count(r["uncovered"] for r in rows if r.get("uncovered")),
        "one_per_component": three(first),
        "disputed_as_instantiated": three([dict(r, outcome="INSTANTIATED", M=r.get("M") or "M0") if r.get("disputed") else r
                                           for r in rows]),
        "all_drawn_as_denominator": {"I": ratio(sum(r["outcome"] == "INSTANTIATED" for r in rows), len(units)),
                                     "M": ratio(three(rows)["M"], len(units))},
        "strata": {k: three(v) for k, v in sorted(strata.items())},
    }


# --- the checks --------------------------------------------------------------

def check_pre(pre):
    e = []
    for k in ("candidate", "frame", "draw", "unit", "scope", "material", "readings", "procedure",
              "causes", "metrics", "sensitivity", "exposure", "stopping", "not_claimed"):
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
    return e


def check_draw(pre, drawn, manifest, frame=None):
    e = []
    base = ((manifest or {}).get("baseline") or {}).get("commit")
    if not re.fullmatch(r"[0-9a-f]{40}", drawn["salt"]):
        e.append("draw: the salt is not a full commit hash")
    if manifest is None or manifest.get("status") != "FROZEN" or base != drawn["salt"]:
        e.append("draw: the salt is not the baseline commit of the FROZEN manifest")
    if len(drawn["keys"]) != pre["draw"]["n"] or len(set(drawn["keys"])) != len(drawn["keys"]):
        e.append("draw: not the registered number of distinct units")
    if frame is not None:
        if sha(canonical(frame)) != pre["frame"]["frame_sha256"]:
            e.append("draw: the frame is not the registered one")
        elif draw(frame, drawn["salt"], pre["draw"]["n"]) != drawn["keys"]:
            e.append("draw: not what the rule gives")
    return e


def check_units(pre, drawn, units):
    e = []
    if [u["key"] for u in units] != drawn["keys"]:
        e.append("units: not the units drawn, in the order drawn")
    if len({u["unit"] for u in units}) != len(units):
        e.append("units: a code is used twice")
    for u in units:
        if u["scope"] == "OUT" and u.get("scope_reason") not in pre["scope"]["out"]:
            e.append(f"{u['unit']}: out of scope without a registered reason")
        if u["scope"] == "IN" and (u.get("scope_reason") or not u.get("target") or not u.get("facts")):
            e.append(f"{u['unit']}: in scope needs facts and a target, and no reason")
        if u["scope"] not in ("IN", "OUT"):
            e.append(f"{u['unit']}: scope {u['scope']}")
    return e


def check_assess(pre, units, rows):
    e = []
    inside = [u["unit"] for u in units if u["scope"] == "IN"]
    if [r["unit"] for r in rows] != inside:
        e.append("assessments: not exactly the units in scope, in order")
    for r in rows:
        w = r["unit"]
        opened = [k for k in ELEMENTS if r["elements"].get(k) == "OPEN"]
        if sorted(r["elements"]) != ELEMENTS:
            e.append(f"{w}: the elements are IR-1 to IR-6")
        if r["outcome"] == "INSTANTIATED":
            if opened or r["missing"] or r["primary_cause"]:
                e.append(f"{w}: instantiated with something open")
            if r["M"] not in LEVELS or r["E"] not in ("INDEPENDENT", "PARTIAL", "INSUFFICIENT"):
                e.append(f"{w}: an instantiated unit has an M and an E level")
            if r["M"] in LEVELS[1:] and not r.get("theorems"):
                e.append(f"{w}: {r['M']} without a theorem")
            if r["M"] == "M0" and not r.get("uncovered"):
                e.append(f"{w}: M0 without the reason")
        elif r["outcome"] == "UNDERDETERMINED":
            if not opened or not r["missing"] or r["primary_cause"] not in pre["causes"]["kinds"]:
                e.append(f"{w}: underdetermined needs an open element, a missing kind and a registered cause")
            if r["M"] is not None or r["E"] is not None:
                e.append(f"{w}: underdetermined has no M or E level")
        else:
            e.append(f"{w}: outcome {r['outcome']}")
        if set(r["missing"]) - set(pre["causes"]["c1_missing"]):
            e.append(f"{w}: a missing kind that C1 does not have")
    return e


def check():
    pre = load("preregistration.json")
    e = check_pre(pre)
    drawn, units, rows = load("draw.json"), load("units.json"), load("assessments.json")
    if not e and drawn:
        e += check_draw(pre, drawn, load(MANIFEST), load("frame.json"))
        if units:
            e += check_units(pre, drawn, units["units"])
            if rows and not e:
                e += check_assess(pre, units["units"], rows["assessments"])
                if not e and load("results.json") != json.loads(json.dumps(stats(units["units"], rows["assessments"]))):
                    e.append("results: not what the registered statistics give")
        elif rows:
            e.append("assessments before units")
    elif units or rows:
        e.append("units or assessments before the draw")
    return e


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", nargs="?", default="check", choices=["check", "frame", "draw", "stats"])
    ap.add_argument("args", nargs="*")
    o = ap.parse_args()
    if o.cmd == "frame":
        build(o.args[0], o.args[1], load("preregistration.json"))
    elif o.cmd == "draw":
        frame = load(os.path.abspath(o.args[0]))
        pre = load("preregistration.json")
        if sha(canonical(frame)) != pre["frame"]["frame_sha256"]:
            sys.exit("not the registered frame")
        print("\n".join(draw(frame, o.args[1], pre["draw"]["n"])))
    elif o.cmd == "stats":
        print(json.dumps(stats(load("units.json")["units"], load("assessments.json")["assessments"]), ensure_ascii=False, indent=1))
    else:
        e = check()
        for x in e:
            print("jd_c1:", x, file=sys.stderr)
        print(f"jd_c1: {len(e)} errors")
        sys.exit(bool(e))


if __name__ == "__main__":
    main()
