#!/usr/bin/env python3
"""Tests of AR-FINAL (docs/ar-final.md).

Part 1 (AR-F10): properties of the status reasoning, checked on random
edits of the real evidence registry with a fixed seed:
  order independence, duplicate evidence never strengthens, invalidated
  evidence never strengthens, conditions are kept (and adding one never
  strengthens), the composition table, discharges need a SUPPORTED claim.
Part 2: negative cases of the joint audit (AR-F08), the conclusion records,
  the frozen interface (AR-F12) and the generated report.
Part 3 (AR-F09): the replays, when the commits they name are in the clone.
"""
import copy, importlib.util, json, os, random, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)


def _load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    sys.modules[name] = m
    return m


T = _load("test_ar_check", "test_ar_check.py")
F = _load("ar_final", "ar-final.py")
Q = _load("ar_query", "ar-query.py")
E = F.E
SEED = 20261221
TRIALS = 40
GRADE = {"SUPPORTED": 3, "SINGLE_SOURCE": 2, "NOT_INDEPENDENT": 1}
HOLD = {"SUPPORTED", "SINGLE_SOURCE", "NOT_INDEPENDENT", "CONDITIONAL"}

# -- part 1: properties ---------------------------------------------------------------------
R0 = E.Registry(ROOT)


def registry(x):
    """A registry over the edited external.json x (everything else as in the tree)."""
    R = E.Registry.__new__(E.Registry)
    R.__dict__.update(R0.__dict__)
    R.errors, R.warnings = [], []
    R._json = dict(R0._json)
    R._json[E.EXTERNAL] = x
    R.x = x
    g = lambda k: {o.get("id"): o for o in x.get(k, []) if isinstance(o, dict)}
    R.origins, R.interps, R.models = g("origins"), g("interpretations"), g("models")
    R.claims, R.evidence, R.conflicts = g("claims"), g("evidence"), g("conflicts")
    return R.check()


X0 = copy.deepcopy(R0.x)
BASE = registry(copy.deepcopy(X0)).statuses()


def view(st):
    return {c: (s["status"], s.get("grade"), tuple(sorted(s.get("conditions", [])))) for c, s in st.items()}


def strength(s):
    return (s["status"] in HOLD, GRADE.get(s.get("grade") or s["status"], 0))


def stronger(a, b):
    """b is stronger than a: it holds where a did not, or has a better grade."""
    return (b["status"] in HOLD and a["status"] not in HOLD) or GRADE.get(b.get("grade") or "", 0) > GRADE.get(a.get("grade") or "", 0)


def p_order(rng):
    x = copy.deepcopy(X0)
    for k in ("claims", "evidence", "conflicts", "origins"):
        rng.shuffle(x[k])
    for e in x["evidence"]:
        rng.shuffle(e["relations"])
    for c in x["claims"]:
        for d in c.get("derived_from", []):
            rng.shuffle(d["conditions"])
    got = view(registry(x).statuses())
    return None if got == view(BASE) else f"statuses depend on order: {[c for c in got if got[c] != view(BASE)[c]]}"


def supporting(x):
    return [e for e in x["evidence"] if e["lifecycle"]["status"] == "VALID" and
            any(r.get("relation") == "SUPPORTS" for r in e["relations"])]


def p_duplicate(rng):
    x = copy.deepcopy(X0)
    e = copy.deepcopy(rng.choice(supporting(x)))
    e["id"] = e["id"] + "-DUP"
    if rng.random() < 0.5:                                 # a copy that also re-derives from the original
        e["derived_from"] = [e["id"][:-4]]
    x["evidence"].append(e)
    st = registry(x).statuses()
    bad = [c for c in st if stronger(BASE[c], st[c])]
    return None if not bad else f"duplicating {e['id'][:-4]} strengthened {bad}"


def p_invalidate(rng):
    x = copy.deepcopy(X0)
    pool = [e for e in supporting(x) if not any(r.get("relation") == "REFUTES" for r in e["relations"])]
    k = rng.randint(1, 3)
    hit = rng.sample(pool, k)
    for e in hit:
        to = rng.choice(["EXPIRED", "WITHDRAWN", "SUPERSEDED"])
        e["lifecycle"] = {"status": to, "history": e["lifecycle"]["history"] + [{"date": "2026-12-21", "to": to, "reason": "property test"}]}
        if to == "SUPERSEDED":
            e["lifecycle"]["superseded_by"] = rng.choice([y["id"] for y in x["evidence"] if y["id"] != e["id"]])
    st = registry(x).statuses()
    bad = [c for c in st if stronger(BASE[c], st[c])]
    return None if not bad else f"invalidating {[e['id'] for e in hit]} strengthened {bad}"


def descendants(x, cid):
    out, todo = set(), [cid]
    while todo:
        y = todo.pop()
        for c in x["claims"]:
            if any(d["from"] == y for d in c.get("derived_from", [])) and c["id"] not in out:
                out.add(c["id"])
                todo.append(c["id"])
    return out


def p_conditions(rng):
    x = copy.deepcopy(X0)
    st = registry(x).statuses()
    # kept: a holding derived claim carries its own conditions and its premises'
    for c in x["claims"]:
        s = st[c["id"]]
        if c.get("derived_from") and s["status"] in HOLD:
            need = {y for d in c["derived_from"] for y in d["conditions"]} | {y for d in c["derived_from"] for y in st[d["from"]].get("conditions", [])}
            if not need <= set(s["conditions"]):
                return f"{c['id']} lost conditions {sorted(need - set(s['conditions']))}"
    # adding one: reaches every holding descendant, never strengthens
    derived = [c for c in x["claims"] if c.get("derived_from")]
    c = rng.choice(derived)
    new = f"性质测试条件 {rng.randint(0, 10**6)}"
    c["derived_from"][0]["conditions"].append(new)
    st2 = registry(x).statuses()
    for y in {c["id"]} | descendants(x, c["id"]):
        if st2[y]["status"] in HOLD and new not in st2[y]["conditions"]:
            return f"condition added on {c['id']} does not reach {y}"
        if st2[y]["status"] in HOLD and st2[y]["status"] != "CONDITIONAL":
            return f"{y} holds unconditionally with a new condition"
    bad = [y for y in st2 if stronger(st[y], st2[y])]
    return None if not bad else f"adding a condition strengthened {bad}"


def p_compose(rng):
    pool = ["SUPPORTED", "SINGLE_SOURCE", "NOT_INDEPENDENT", "CONDITIONAL", "UNKNOWN", "UNSUPPORTED", "SCOPE_LIMITED", "REFUTED", "CONTESTED"]
    ps = []
    for i in range(rng.randint(1, 4)):
        s = rng.choice(pool)
        g = s if s in GRADE else (rng.choice(list(GRADE)) if s == "CONDITIONAL" else None)
        ps.append({"status": s, "grade": g, "conditions": [f"c{i}"] if s == "CONDITIONAL" else []})
    own = [f"own{j}" for j in range(rng.randint(0, 2))]
    r = E.compose(ps, [f"P{i}" for i in range(len(ps))], own)
    st = [p["status"] for p in ps]
    if "REFUTED" in st:
        ok = r["state"] == "BROKEN" and r["status"] == "UNSUPPORTED"
    elif any(s in ("UNKNOWN", "CONTESTED") for s in st):
        ok = r["status"] == "UNKNOWN"
    elif any(s in ("UNSUPPORTED", "SCOPE_LIMITED") for s in st):
        ok = r["status"] == "UNSUPPORTED"
    else:
        weakest = min((GRADE[p["grade"]] for p in ps))
        conds = {c for p in ps for c in p["conditions"]} | set(own)
        ok = GRADE[r["grade"]] == weakest and set(r["conditions"]) == conds and (r["status"] == "CONDITIONAL") == bool(conds)
    return None if ok else f"compose({st}, {own}) = {r['status']}/{r.get('grade')}"


def p_discharge(rng):
    x = copy.deepcopy(X0)
    st = registry(copy.deepcopy(X0)).statuses()
    c = next(c for c in x["claims"] if c["id"] == "ARCL-NGX-C-REFINES-SPEC")
    d = c["derived_from"][0]
    cond = rng.choice(d["conditions"])
    by = rng.choice([y["id"] for y in x["claims"]])
    d["conditions"] = [y for y in d["conditions"] if y != cond]
    d["discharged"] = [{"condition": cond, "by": by, "basis": "性质测试"}]
    R = registry(x)
    ok_basis = st[by]["status"] == "SUPPORTED" and next(y for y in x["claims"] if y["id"] == by).get("assumption") == cond
    errs = [m for m in R.errors if "discharged by" in m]
    return None if bool(errs) != ok_basis else f"discharge of {cond} by {by} ({st[by]['status']}): errors {errs}"


PROPERTIES = [("order independence (claims, evidence, conflicts, relations, conditions shuffled)", p_order),
              ("duplicate evidence never strengthens", p_duplicate),
              ("expired, withdrawn or superseded evidence never strengthens", p_invalidate),
              ("conditions are kept; a new condition reaches the descendants and never strengthens", p_conditions),
              ("composition table (AR-F06)", p_compose),
              ("a discharge needs the condition's own claim SUPPORTED (AR-F07)", p_discharge)]


# -- part 2: negative cases ---------------------------------------------------------------
def edit_json(d, rel, fn):
    p = os.path.join(d, rel)
    x = json.load(open(p, encoding="utf-8"))
    fn(x)
    if os.path.islink(p):
        os.remove(p)
    json.dump(x, open(p, "w", encoding="utf-8"), ensure_ascii=False, indent=1)


def concl(fn):
    return lambda d: edit_json(d, F.CONCL, fn)


def ext(fn):
    return lambda d: edit_json(d, E.EXTERNAL, fn)


def sem(fn):
    return lambda d: edit_json(d, "registry/graph/semantic.json", fn)


def assets(fn):
    return lambda d: edit_json(d, "registry/assets.json", fn)


def migr(ms):
    return lambda d: edit_json(d, F.MIGR, lambda x: x["migrations"].extend(ms))


def entry(x, aid):
    return next(e for e in x["entries"] if e["id"] == aid)


def claim_of(x, cid):
    return next(c for c in x["claims"] if c["id"] == cid)


def iface(fn):
    return lambda d: edit_json(d, F.IFACE, fn)


def get(x, cid):
    return next(c for c in x["conclusions"] if c["id"] == cid)


def has(F_, sev, rule, text=""):
    return any(f["severity"] == sev and f["rule"] == rule and (text in f["object"] or text in f["message"]) for f in F_)


def audit_findings(d):
    S = F.State(d)
    return F.audit(S)[1] + F.iface_selftest(S), S


CASES = [
    ("unmodified tree", None, lambda f, S: not any(x["severity"] == "FAIL" for x in f), "a FAIL on the unmodified tree"),
    ("a level declared in a conclusion record", concl(lambda x: get(x, "ARCN-SD-03").__setitem__("level", "IMPLEMENTATION")),
     lambda f, S: has(f, "FAIL", "K01", "ARCN-SD-03"), "a declared level is accepted"),
    ("conformance with no basis", concl(lambda x: get(x, "ARCN-CONF-02").__setitem__("basis", [])),
     lambda f, S: has(f, "FAIL", "K03", "ARCN-CONF-02"), "an empty basis passes"),
    ("conformance on a refinement edge that does not exist", concl(lambda x: get(x, "ARCN-CONF-01")["basis"].append({"refines": "A -> B"})),
     lambda f, S: has(f, "FAIL", "K03", "no REFINES edge"), "a missing edge passes"),
    ("security property applied through a non-conformance record", concl(lambda x: get(x, "ARCN-SD-03").__setitem__("applies_via", ["ARCN-SD-01"])),
     lambda f, S: has(f, "FAIL", "K05", "ARCN-SD-03"), "applies_via to a security record passes"),
    ("applicability without an observation boundary", concl(lambda x: get(x, "ARCN-ES-01").__setitem__("observation", [])),
     lambda f, S: has(f, "FAIL", "K04", "ARCN-ES-01"), "an empty observation boundary passes"),
    ("a reference to a trust item that does not exist", concl(lambda x: get(x, "ARCN-ES-01").__setitem__("contract", ["AR-ES-0001#t9"])),
     lambda f, S: has(f, "FAIL", "K02", "AR-ES-0001#t9"), "a dangling trust reference passes"),
    ("no conclusion of one kind", concl(lambda x: x.__setitem__("conclusions", [c for c in x["conclusions"] if c["kind"] != "ES_APPLICABILITY"])),
     lambda f, S: has(f, "FAIL", "J07", "ES_APPLICABILITY"), "a kind with no record passes"),
    ("a model result is not upgraded: implementation level follows the weakest basis",
     concl(lambda x: get(x, "ARCN-CONF-01").__setitem__("basis", [{"refines": "FvHttp.NgxReqLine.ngx_reqline -> FvHttp.NgxReqLine.NgxRL"},
                                                                     {"assumption": "A:NGX-SHIM-LAYOUT"}])),
     lambda f, S: F.conclusion_view(S, S.cons["ARCN-CONF-01"])["level"] == "ASSUMED"
     and F.conclusion_view(S, S.cons["ARCN-SD-03"])["level"] == "MODEL"
     and F.conclusion_view(S, S.cons["ARCN-SD-03"])["implementation_level"] == "ASSUMED", "a proved edge plus an assumption is not ASSUMED"),
    ("a refuted claim breaks the conformance basis",
     concl(lambda x: get(x, "ARCN-CONF-02").__setitem__("basis", [{"claim": "ARCL-SYS-NGINX-COMPOSED"}])),
     lambda f, S: F.conclusion_view(S, S.cons["ARCN-CONF-02"])["level"] == "BROKEN" and has(f, "REVIEW", "K03", "ARCN-CONF-02"),
     "a refuted basis is not BROKEN"),
    ("CI evidence behind a compile status expired", ext(lambda x: [e["lifecycle"].update(status="EXPIRED") for e in x["evidence"]
                                                                    if e["id"].startswith("AREV-CI-") and e["lifecycle"]["status"] == "VALID"]),
     lambda f, S: has(f, "FAIL", "J02", "AR-IMPL-0004") and has(f, "FAIL", "J06"), "the joint audit misses the expired CI record"),
    ("an assumption's claim removed", ext(lambda x: x.__setitem__("claims", [c for c in x["claims"] if c["id"] != "ARCL-NGX-SHIM-LAYOUT"])),
     lambda f, S: has(f, "FAIL", "J01", "AR-IMPL-0004") or has(f, "FAIL", "J06"), "an assumption with no claim passes"),
    ("an id outside its declared pattern", iface(lambda x: x["ids"].__setitem__("conclusion", "ARCN-X-\\d{3}")),
     lambda f, S: has(f, "FAIL", "I03", "ARCN-"), "ids are not checked against the interface"),
    ("a file schema differs from the interface", iface(lambda x: x["files"].__setitem__("registry/conclusions.json", "ar-conclusions/2")),
     lambda f, S: has(f, "FAIL", "I04", "registry/conclusions.json"), "file schemas are not checked"),
    ("a command answers without a declared key", iface(lambda x: x["commands"]["status"]["keys"].append("nonexistent")),
     lambda f, S: has(f, "FAIL", "I02", "status"), "a missing key passes"),
]


def compat_cases():
    out = []
    def run(fn):
        b, h = T.setup(), T.setup()
        try:
            fn(h)
            return F.compat(b, h)
        finally:
            shutil.rmtree(b)
            shutil.rmtree(h)
    r = run(lambda h: None)
    out.append(("interface unchanged", None if not r else f"findings {r}"))
    r = run(iface(lambda x: x["commands"]["claim"]["keys"].remove("grade")))
    out.append(("an output key removed in the same major version", None if has(r, "FAIL", "I05", "claim") else "not FAIL"))
    r = run(both(iface(lambda x: x["commands"]["claim"]["keys"].remove("grade")), iface(lambda x: x.__setitem__("version", "2.0.0"))))
    out.append(("the same removal with a new major version", None if has(r, "REVIEW", "I05", "claim") and not has(r, "FAIL", "I05") else f"{r}"))
    r = run(iface(lambda x: x["commands"].__setitem__("new", {"keys": ["a"]})))
    out.append(("a command added", None if not any(f["severity"] == "FAIL" for f in r) else "adding is FAIL"))
    r = run(ext(lambda x: x.__setitem__("evidence", [e for e in x["evidence"] if e["id"] != "AREV-VAL-WITNESS-RECHECK"])))
    out.append(("an evidence id removed", None if has(r, "FAIL", "I06", "AREV-VAL-WITNESS-RECHECK") else "not FAIL"))
    r = run(iface(lambda x: x["ids"].__setitem__("claim", "ARCL-.*")))
    out.append(("an id pattern changed", None if has(r, "FAIL", "I05", "claim") else "not FAIL"))
    # AR-F16: every kind of frozen id
    r = run(ext(lambda x: x.__setitem__("conflicts", [k for k in x["conflicts"] if k["id"] != "CONF-02"])))
    out.append(("a conflict id removed", None if has(r, "FAIL", "I06", "CONF-02") else f"{r}"))
    r = run(sem(lambda x: x.__setitem__("nodes", [n for n in x["nodes"] if n["id"] != "A:PINGORA-SCOPE"])))
    out.append(("an assumption id removed", None if has(r, "FAIL", "I06", "A:PINGORA-SCOPE") else f"{r}"))
    r = run(assets(lambda x: entry(x, "AR-IMPL-0004")["trust"].pop(1)))
    out.append(("a trust item removed: the last id disappears and the next one is rebound",
                None if has(r, "FAIL", "I06", "AR-IMPL-0004#t2") and has(r, "FAIL", "I07", "AR-IMPL-0004#t1") else f"{r}"))
    r = run(both(assets(lambda x: entry(x, "AR-IMPL-0004")["trust"].pop(1)),
                 migr([{"id": "AR-IMPL-0004#t2", "kind": "trust", "action": "RETIRED", "date": "2026-12-21", "reason": "测试：删去第二项后位置前移"},
                       {"id": "AR-IMPL-0004#t1", "kind": "trust", "action": "REBOUND", "date": "2026-12-21", "reason": "测试：原 #t2 前移到 #t1"}])))
    out.append(("the same removal recorded in the migration log", None if not any(f["severity"] == "FAIL" for f in r)
                and has(r, "REVIEW", "I06", "AR-IMPL-0004#t2") and has(r, "REVIEW", "I07", "AR-IMPL-0004#t1") else f"{r}"))
    def swap(x):
        a, b2 = get(x, "ARCN-CONF-01"), get(x, "ARCN-CONF-02")
        a["id"], b2["id"] = "ARCN-CONF-02", "ARCN-CONF-01"
    r = run(concl(swap))
    out.append(("two conclusions of the same kind swap ids (AR v1.0.1)",
                None if has(r, "FAIL", "I07", "ARCN-CONF-01") and has(r, "FAIL", "I07", "ARCN-CONF-02") else f"{r}"))
    r = run(ext(lambda x: claim_of(x, "ARCL-O9").__setitem__("text", "另一条主张")))
    out.append(("a claim id rebound to a different statement", None if has(r, "FAIL", "I07", "ARCL-O9") else f"{r}"))
    r = run(ext(lambda x: next(k for k in x["conflicts"] if k["id"] == "CONF-01").__setitem__("claim", "ARCL-O9")))
    out.append(("a conflict id rebound to another claim", None if has(r, "FAIL", "I07", "CONF-01") else f"{r}"))
    r = run(both(ext(lambda x: [e.__setitem__("id", "AREV-VAL-WITNESS-RECHECK-V2") for e in x["evidence"] if e["id"] == "AREV-VAL-WITNESS-RECHECK"]),
                 migr([{"id": "AREV-VAL-WITNESS-RECHECK", "kind": "evidence", "action": "RENAMED", "to": "AREV-VAL-WITNESS-RECHECK-V2",
                        "date": "2026-12-21", "reason": "测试"}])))
    out.append(("an evidence id renamed through the migration log", None if not any(f["severity"] == "FAIL" for f in r)
                and has(r, "REVIEW", "I06", "AREV-VAL-WITNESS-RECHECK") else f"{r}"))
    b, h = T.setup(), T.setup()
    try:
        migr([{"id": "ARCL-O9", "kind": "claim", "action": "RETIRED", "date": "2026-12-20", "reason": "测试"}])(b)
        r = F.compat(b, h)
        out.append(("a migration record removed from the log", None if has(r, "FAIL", "I09", "ARCL-O9") else f"{r}"))
        out.append(("a retired id registered again (reuse)", None if has(r, "FAIL", "I08", "ARCL-O9") else f"{r}"))
        migr([{"id": "ARCL-O9", "kind": "claim", "action": "RETIRED", "date": "2026-12-20", "reason": "测试"}])(h)
        out.append(("reuse is also caught on one tree", None if has(F.check_migrations(h), "FAIL", "I08", "ARCL-O9") else "not FAIL"))
        # AR v1.0.1: a record's reason is part of the record
        edit_json(h, F.MIGR, lambda x: x["migrations"][-1].__setitem__("reason", "改写过的原因"))
        out.append(("the reason of a migration record rewritten", None if has(F.compat(b, h), "FAIL", "I09", "ARCL-O9") else "not FAIL"))
    finally:
        shutil.rmtree(b)
        shutil.rmtree(h)
    return out


def both(*fs):
    def apply(d):
        for f in fs:
            f(d)
    return apply


def report_case():
    d = T.setup()
    try:
        F.write(d, with_replay=False)
        ok = not has(F.check(d), "FAIL", "W01")
        p = os.path.join(d, F.REPORT)
        t = open(p, encoding="utf-8").read().replace("| AR-HTTP-0001 |", "| AR-HTTP-0001 (edited) |", 1)
        open(p, "w", encoding="utf-8").write(t)
        stale = has(F.check(d), "FAIL", "W01", F.REPORT)
        return [("generated report regions up to date after write", None if ok else "W01 after write"),
                ("a hand-edited generated region", None if stale else "not FAIL")]
    finally:
        shutil.rmtree(d)


def main():
    bad = 0
    rng = random.Random(SEED)
    for name, p in PROPERTIES:
        fails = [w for w in (p(rng) for _ in range(TRIALS)) if w]
        print(("ok   " if not fails else "FAIL ") + f"{name} ({TRIALS} trials)" + ("" if not fails else f": {fails[0]}"))
        bad += bool(fails)
    for name, mut, ok, why in CASES:
        d = T.setup()
        try:
            for x in ("registry/conclusions.json", "registry/interface.json"):
                if not os.path.exists(os.path.join(d, x)):
                    shutil.copy(os.path.join(ROOT, x), os.path.join(d, x))
            if mut:
                mut(d)
            f, S = audit_findings(d)
            good = ok(f, S)
        finally:
            shutil.rmtree(d)
        print(("ok   " if good else "FAIL ") + name + ("" if good else f": {why}\n  " + "\n  ".join(
            f"{x['severity']} {x['rule']} {x['object']}: {x['message'][:120]}" for x in f if x["severity"] != "INFO")[:1500]))
        bad += not good
    for name, why in compat_cases() + report_case():
        print(("ok   " if not why else "FAIL ") + name + ("" if not why else f": {why}"))
        bad += bool(why)
    have = all(subprocess.run(["git", "-C", ROOT, "cat-file", "-e", f"{r}^{{commit}}"], capture_output=True).returncode == 0
               for rp in F.REPLAYS for r in (rp["base"], rp["head"]))
    n = len(PROPERTIES) + len(CASES) + 20
    if have and os.environ.get("AR_REPLAY", "1") != "0":
        for r in F.replay():
            print(("ok   " if r["ok"] else "FAIL ") + f"replay {r['id']} {r['label']}" + ("" if r["ok"] else
                  ": missing " + "; ".join(x["expect"] for x in r["results"] if not x["found"])))
            bad += not r["ok"]
            n += 1
    else:
        print("skip replays: the commits they name are not in this clone (fetch the history, or AR_REPLAY=0 was set)")
    print(f"{n} cases, {bad} failed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
