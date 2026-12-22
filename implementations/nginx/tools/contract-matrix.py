#!/usr/bin/env python3
"""CL2-10: the contract matrix.

One row per callee contract (ideal) a ported VST unit assumes
(callee-contracts.tsv), with what discharges it:

  - edge, link: the call edge of contract-links.tsv whose caller unit
    assumes this ideal, and its level (L2: the callee's body meets the
    caller's contract in ShimEnv; A: a contract assumption);
  - proof: where a proof of that exact ideal exists (in_port: a ported unit
    proves it; fv-nginx: only fv-nginx, not ported; -: none);
  - path: `main` when the unit is one of the seven of e2e/units.txt that
    e2e/Link.v loads (`From NginxFV.<Tag>`; the unit Hnd is there for
    e2e/KeepLink.v, docs/iv-v2.md), whose semax_body theorems the end-to-end theorem `Link.nginx_c_no_smuggle`
    (VL) cites next to `impl_no_smuggle`; this script also requires that
    set to be exactly the units whose bridge lemma is in
    scripts/impl-deps.py's USED (the lemmas the proof terms of the main
    implementation theorems reach).  `reading` otherwise: the caller units
    and their callees back the caller-composition readings (CC, CPJ, CH:
    `callers_run_c_req`, `unified_c_req`), which impl-deps.py lists as
    UNUSED;
  - status: linked (an L2 edge, or a row of main-links.tsv: MC, a body
    proof of that same Gprog entry in the unit's own environment, named by
    an audited semax_body statement of the unit) or assumption.  Each
    main-links row also names `matches` theorems (MC-F01): their audited
    statements must say the contract is in the Gprog read off the caller's
    own semax_body theorem (the one e2e/Link.v's CodeContracts cites), that
    the body is the callee program's definition of the contract's
    identifier, and that the body proof holds in the caller's environment;
    and e2e/MainLinks.v must cite exactly the theorem and matches names of
    main-links.tsv (MC-F02).

A unit's VST theorem says the C body computes its function model
*assuming* the unit's callee contracts (its Gprog), so the C-level reading
of the main theorems, `Link.nginx_c_no_smuggle` included, rests on the
assumptions in the `main` rows.

usage: tools/contract-matrix.py [--check]
  without --check, writes contract-matrix.tsv and prints the summary;
  with --check, fails if contract-matrix.tsv differs from what this script
  computes (run from compare-shims.py --check in CI)."""
import csv, json, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
REPO = os.path.join(ROOT, "..", "..")

# Bridge lemma (implementations/nginx/bridge, docs/nginx-bridge.md) -> the
# VST unit whose function model it relates to the fv-http model.
BRIDGE_UNIT = {
    "reqline_bridge": "ngx_http_parse_request_line-proof-1.31.10",
    "headers_bridge": "ngx_http_parse_header_line-proof-1.31.9",
    "chunked_bridge": "ngx_http_parse_chunked-proof",
    "validate_host_bridge": "ngx_http_validate_host-proof",
    "prh_bridge": "ngx_http_process_request_header-proof",
    "create_request_bridge": "ngx_http_proxy_create_request-proof",
    "conn_bridge": "ngx_http_process_connection-proof",
    "status_bridge": "ngx_http_parse_status_line-proof-1.31.10",
}


def strip_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith("(*", i):
            depth += 1; i += 2
        elif s.startswith("*)", i) and depth:
            depth -= 1; i += 2
        else:
            if not depth:
                out.append(s[i])
            i += 1
    return "".join(out)


def lemma_sets():
    src = open(os.path.join(REPO, "scripts", "impl-deps.py"), encoding="utf-8").read()
    def keys(name):
        m = re.search(name + r" = \{(.*?)\n\}", src, re.S)
        return set(re.findall(r'^\s*"([^"]+)":', m.group(1), re.M))
    return keys("USED"), keys("UNUSED")


def compute():
    used, unused = lemma_sets()
    bridged = set()
    for lem, unit in BRIDGE_UNIT.items():
        if lem in used:
            bridged.add(unit)
        elif lem not in unused:
            sys.exit(f"contract-matrix: {lem} is in neither USED nor UNUSED of scripts/impl-deps.py")
    link_v = strip_comments(open(os.path.join(ROOT, "e2e", "Link.v"), encoding="utf-8").read())
    tags = {l.split("\t")[0].strip(): l.split("\t")[1].strip()
            for l in open(os.path.join(ROOT, "e2e", "units.txt"), encoding="utf-8")
            if l.strip() and not l.startswith("#")}
    main = {tags[t] for t in re.findall(r"From NginxFV\.(\w+) Require", link_v)}
    if main != bridged:
        sys.exit(f"contract-matrix: the units of e2e/Link.v {sorted(main)} differ from the units bridged into the main theorems {sorted(bridged)}")
    links = {}
    for r in csv.DictReader(open(os.path.join(ROOT, "contract-links.tsv"), encoding="utf-8"), delimiter="\t"):
        links[(r["caller"], r["ideal"])] = (r["edge"], r["level"])
    cc = re.search(r"Definition CodeContracts.*?exact", link_v, re.S).group(0)
    caller_body = {tags[t]: n for t, n in re.findall(r"type of @?NginxFV\.(\w+)\.\w+\.(\w+)", cc)}
    cited = {(tags[t], m + "." + n) for t, m, n in
             re.findall(r"NginxFV\.(\w+)\.(Link\w*)\.(\w+)",
                        strip_comments(open(os.path.join(ROOT, "e2e", "MainLinks.v"), encoding="utf-8").read()))}
    listed = set()
    ml = [l for l in open(os.path.join(ROOT, "main-links.tsv"), encoding="utf-8") if not l.startswith("#")]
    for r in csv.DictReader(ml, delimiter="\t"):
        j = json.load(open(os.path.join(ROOT, "proofs", r["unit"], "result.json"), encoding="utf-8"))
        stmts = {x["name"]: x.get("text", "") for x in j.get("statements", [])}
        t = stmts.get(r["theorem"], "")
        if "semax_body" not in t:
            sys.exit(f"contract-matrix: main-links {r['id']}: {r['theorem']} is not an audited semax_body statement of {r['unit']}")
        # MC-F01: the matches theorems tie the closure to the caller's own semax_body theorem.
        fn = re.match(r"nginx/(.+?)-ideal", r["ideal"]).group(1)
        ms = [m for m in r["matches"].split(";") if m]
        if not ms:
            sys.exit(f"contract-matrix: main-links {r['id']}: no matches theorem (MC-F01)")
        for k, m in enumerate(ms):
            mt = stmts.get(m, "")
            need = ["In ", "prog_defs", "semax_body", "read off the type of"]
            if k == 0:
                need += ["f_" + fn, fn + "_spec", caller_body[r["unit"]]]
            for w in need:
                if w not in mt:
                    sys.exit(f"contract-matrix: main-links {r['id']}: matches {m} (audited statement of {r['unit']}) does not mention {w!r} (MC-F01)")
        listed |= {(r["unit"], r["theorem"])} | {(r["unit"], m) for m in ms}
        if (r["unit"], r["ideal"]) in links:
            sys.exit(f"contract-matrix: main-links {r['id']}: {r['ideal']} of {r['unit']} is already a call edge")
        links[(r["unit"], r["ideal"])] = (r["id"], "MC")
    # MC-F02: e2e/MainLinks.v cites exactly the theorems main-links.tsv lists.
    if cited != listed:
        sys.exit("contract-matrix: e2e/MainLinks.v and main-links.tsv differ (MC-F02): only in MainLinks.v "
                 f"{sorted(cited - listed)}, only in main-links.tsv {sorted(listed - cited)}")
    rows = []
    lines = [l for l in open(os.path.join(ROOT, "callee-contracts.tsv"), encoding="utf-8") if not l.startswith("#")]
    for r in csv.DictReader(lines, delimiter="\t"):
        edge, level = links.get((r["unit"], r["ideal"]), ("-", "-"))
        proof = "-" if r["proved_by"] == "-" else r["where"]
        status = "linked" if level in ("L2", "L3", "MC") else "assumption"
        path = "main" if r["unit"] in main else "reading"
        rows.append([r["unit"], r["ideal"], proof, edge, level, path, status])
    rows.sort(key=lambda x: (x[5] != "main", x[0], x[1]))
    head = ["unit", "ideal", "proof", "edge", "link", "path", "status"]
    return head, rows, main


def render(head, rows):
    out = ["# CL2-10 contract matrix: generated by tools/contract-matrix.py from callee-contracts.tsv,",
           "# contract-links.tsv, main-links.tsv, e2e/units.txt and scripts/impl-deps.py; do not edit by hand.",
           "\t".join(head)]
    out += ["\t".join(r) for r in rows]
    return "\n".join(out) + "\n"


def summary(rows, main):
    def count(sel):
        return sum(1 for r in rows if sel(r))
    m = [r for r in rows if r[5] == "main"]
    print(f"main-path units: {', '.join(sorted(main))}")
    print(f"main path: {len(m)} callee contracts, {count(lambda r: r[5]=='main' and r[6]=='linked')} linked; "
          f"proofs: in_port {count(lambda r: r[5]=='main' and r[2]=='in_port')}, "
          f"fv-nginx {count(lambda r: r[5]=='main' and r[2]=='fv-nginx')}, none {count(lambda r: r[5]=='main' and r[2]=='-')}")
    print(f"readings: {count(lambda r: r[5]=='reading')} callee contracts, {count(lambda r: r[5]=='reading' and r[6]=='linked')} linked (L2), "
          f"{count(lambda r: r[5]=='reading' and r[4]=='A')} at level A")


if __name__ == "__main__":
    head, rows, main = compute()
    text = render(head, rows)
    path = os.path.join(ROOT, "contract-matrix.tsv")
    if "--check" in sys.argv:
        cur = open(path, encoding="utf-8").read() if os.path.exists(path) else ""
        if cur != text:
            sys.exit("contract-matrix.tsv is out of date: run implementations/nginx/tools/contract-matrix.py")
        summary(rows, main)
    else:
        open(path, "w", encoding="utf-8").write(text)
        summary(rows, main)
