#!/usr/bin/env python3
"""EB-II-A: the development trial encoding (EB11-EB20).

  eb_pilot.py select            the sample drawn by the registered rule (EB12)

The rule is evidence/eb/round-2/selection.json.  It was committed before any
phenomenon was encoded.  The labels of EVAL serve here for the strata only.
"""
import hashlib, json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR, EVAL = "evidence/eb/round-2/", "evidence/eval/"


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


def main():
    if sys.argv[1:] == ["select"]:
        for i, s in select(load(DIR + "selection.json")):
            print(i, s)
        return 0
    sys.exit(__doc__)


if __name__ == "__main__":
    sys.exit(main())
