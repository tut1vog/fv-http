"""Figures of the first coding alone, for the EB45 report; compared with EB-II-B (round 3)."""
import collections, json, os, sys
REPO = "/home/user/fv-http"
sys.path.insert(0, os.path.join(REPO, "scripts")); os.chdir(REPO)
import eb_bundle as B, eb_freeze as F
E, eb = B.E, B.eb
HERE = os.path.dirname(os.path.abspath(__file__))
b = json.load(open(os.path.join(HERE, "first.json")))
c, errs = B.check(b)
assert not errs, errs
P = B.rules()
group, cover = F.sample(), F.coverage()
ph = {p["id"]: p["dev_overlap"][0] for p in b["raw"]["phenomena"]}
old = {}
for part, f in E.PARTS.items():
    oc = E.Coding(E.load(f), E.load(E.DIR + f"layer-{part}.json"))
    for i, u in oc.units.items():
        old[oc.ids["phenomenon"][u["phenomenon"]]["dev_overlap"][0]] = (u, oc)
out = {}
for g in ("MAIN", "CONTROL"):
    us = [u for u in c.units.values() if group[ph[u["phenomenon"]]] == g]
    ins = [u for u in us if u["scope"]["in"]]
    r = {"items": len(us), "N": len(ins), "N_by_cover": dict(collections.Counter(cover[ph[u["phenomenon"]]] for u in ins))}
    for q in eb.TARGETS:
        D = [u for u in ins if c.concluded(u, q) is not None]
        why = collections.Counter(x["reason"] for x in c.l["reasons"] if x["target"] == q and group[ph[c.units[x["unit"]]["phenomenon"]]] == g)
        st = collections.Counter((x["claim"], E.state(c, x)) for x in c.l["claims"] if x["target"] == q and group[ph[c.units[x["unit"]]["phenomenon"]]] == g)
        r[q] = {"D": len(D), "D_units": sorted(u["id"] for u in D), "by_cover": dict(collections.Counter(cover[ph[u["phenomenon"]]] for u in D)),
                "reasons": dict(sorted(why.items())), "claims": {f"{k}.{s}": n for (k, s), n in sorted(st.items())},
                "negative": sum(c.concluded(u, q) is False for u in ins)}
    out[g] = r
# the round-3 record, unit by unit
rows = []
for u in c.units.values():
    p = ph[u["phenomenon"]]
    ou, oc = old[p]
    row = {"unit": u["id"], "ph": p, "group": group[p], "cover": cover[p], "in": [ou["scope"]["in"], u["scope"]["in"]]}
    for q in eb.TARGETS:
        row[q] = [oc.concluded(ou, q), c.concluded(u, q)]
    rows.append(row)
out["units"] = rows
out["claims"] = [{"id": x["id"], "unit": x["unit"], "target": x["target"], "claim": x["claim"], "state": E.state(c, x)} for x in c.l["claims"]]
print(json.dumps(out, ensure_ascii=False, indent=1))
