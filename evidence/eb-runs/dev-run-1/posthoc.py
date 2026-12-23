"""EB50: the post-hoc analyses that y1lin asked for at the acceptance of EB45.

POST HOC.  None of this was registered before unblinding; the registered result is
analysis.json, whose denominator stays 16.  Run from the root of the repository:

    python3 evidence/eb-runs/dev-run-1/posthoc.py [TEXTS_DIR] > evidence/eb-runs/dev-run-1/posthoc.json
"""
import collections, hashlib, json, os, sys

sys.path.insert(0, "scripts")
import eb_bundle as B, eb_freeze as F, eb_protocol as E

D = os.path.dirname(os.path.abspath(__file__))
TARGETS = ("Q-CROSS", "Q-END")


def load(f):
    with open(os.path.join(D, f), encoding="utf-8") as h:
        return json.load(h)


def main(argv):
    with open(os.path.join(D, "salt"), "rb") as h:
        salt = h.read()
    pair = []
    for f in ("first.json", "second.json"):
        b = load(f)
        c, errs = B.check(b)
        assert not errs, errs
        pair.append((c, b))
    (ca, ba), (cb, bb) = pair
    name, cover = F.numbered(salt), F.coverage()
    groups = F.sample()
    items = sorted(name)
    tier = {i: cover[name[i]] for i in items}
    group = {i: groups[name[i]] for i in items}
    out = {"status": "POST_HOC", "what": "asked for at the acceptance of EB45; not registered before unblinding; the main denominator stays 16",
           "tiers": {k: [i for i in items if tier[i] == k] for k in ("FULL", "PART", "NONE")}}

    # 1. targets that both coders left NOT_READ
    def unread(c):
        return {(c.more[r["unit"]]["item"], r["target"]) for r in c.l["reasons"] if r["reason"] == "NOT_READ"}
    na, nb = unread(ca), unread(cb)
    both = na & nb
    by = lambda s: {k: sum(tier[i] == k for i, _ in s) for k in ("FULL", "PART", "NONE")}
    out["shared_not_read"] = {"targets": 2 * len(items), "first": len(na), "second": len(nb), "both": len(both), "either": len(na | nb),
                              "only_first": sorted(" ".join(x) for x in na - nb), "only_second": sorted(" ".join(x) for x in nb - na),
                              "both_by_tier": by(both), "items_with_both_targets_shared": sorted(i for i in items if all((i, q) in both for q in TARGETS))}

    # 2. agreement without the targets that both left NOT_READ
    oa, ob = F.outcomes(ca), F.outcomes(cb)
    ag = {}
    for q in TARGETS:
        keep = [i for i in items if (i, q) not in both]
        ag[q] = {"n": len(keep), **{k: v for k, v in E.compare([(oa[i][q], ob[i][q]) for i in keep]).items()},
                 "table": dict(sorted(collections.Counter(f"{oa[i][q]} / {ob[i][q]}" for i in keep).items()))}
    keep = [(i, q) for i in items for q in TARGETS if (i, q) not in both]
    ag["BOTH_TARGETS"] = {"n": len(keep), **E.compare([(oa[i][q], ob[i][q]) for i, q in keep])}
    out["agreement_without_shared_not_read"] = ag

    # 3. where the disagreements fall: FULL, PART, NONE
    cause = lambda c: {c.more[u]["item"]: c.more[u]["scope"]["cause"] for u in c.units}
    xa, xb = cause(ca), cause(cb)
    reason = lambda c: {(c.more[r["unit"]]["item"], r["target"]): r["reason"] for r in c.l["reasons"]}
    ra, rb = reason(ca), reason(cb)
    rows = []
    for i in items:
        for q in TARGETS:
            if oa[i][q] != ob[i][q]:
                rows.append({"item": i, "tier": tier[i], "group": group[i], "what": f"conclusion {q}", "first": oa[i][q], "second": ob[i][q]})
        if xa[i] != xb[i]:
            rows.append({"item": i, "tier": tier[i], "group": group[i], "what": "cause", "first": xa[i], "second": xb[i]})
        for q in TARGETS:
            if ra.get((i, q)) != rb.get((i, q)):
                rows.append({"item": i, "tier": tier[i], "group": group[i], "what": f"reason {q}", "first": ra.get((i, q)), "second": rb.get((i, q))})
    count = collections.defaultdict(lambda: {"FULL": 0, "PART": 0, "NONE": 0})
    for r in rows:
        count[r["what"].split()[0]][r["tier"]] += 1
    out["disagreement_by_tier"] = {"items": {k: len(v) for k, v in out["tiers"].items()}, "count": dict(count), "rows": rows}

    # a diagnostic, not part of the three: the registered faithfulness count keys the
    # texts by source id, and the second coder named its sources itself, so it found
    # none of them; matched here by the sha-256 of the text instead.
    if argv:
        reg = {t["sha256"]: t for t in F.load(F.DIR + "texts.json")["texts"] if t["file"]}
        texts = {}
        for s, t in reg.items():
            with open(os.path.join(argv[0], t["file"] + ".txt"), encoding="utf-8", newline="") as h:
                texts[s] = h.read()
        fa = {}
        for who, b in (("first", ba), ("second", bb)):
            sha = {t["id"]: t["sha256"] for t in b["raw"]["texts"]}
            rep = {r["id"]: sha[r["text"]] for r in b["raw"]["reports"]}
            n = ok = 0
            miss = []
            for x in b["raw"]["facts"] + b["raw"]["excerpts"]:
                s = sha[x["text"]] if "text" in x else rep.get(x["report"])
                if s in texts and x["quote"]:
                    n += 1
                    if B.found(x["quote"], texts[s]):
                        ok += 1
                    else:
                        miss.append(x["id"])
            fa[who] = {"found": ok, "quotations": n, "not_found": miss}
        out["faithfulness_by_sha"] = fa
    print(json.dumps(out, ensure_ascii=False, indent=1))


if __name__ == "__main__":
    main(sys.argv[1:])
