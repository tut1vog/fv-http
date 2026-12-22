#!/usr/bin/env python3
"""AD2-04: which refinement lemmas the implementation-level theorems use.

Source-level scan of implementations/nginx/bridge/*.v: every declaration (Lemma,
Theorem, Corollary, Definition, Fixpoint, Inductive, Record, Ltac) is a
node; its text (statement and proof, up to the next declaration) links it
to every other declared name it mentions (a qualified name M.x counts as
x).  From each main theorem the script follows those links and reports,
for each refinement lemma in USED and UNUSED, whether it is reached.

The scan over-approximates (a name in a comment inside a proof, or two
declarations with the same short name, add links), so "reached" is an
upper bound; it never misses a lemma a proof names.  It exits 1 if a
lemma in USED is not reached or one in UNUSED is, so a change in how the
layers compose shows up in review.

Usage: scripts/impl-deps.py [--table]
"""
import re, sys, pathlib

root = pathlib.Path(__file__).resolve().parent.parent / "implementations" / "nginx" / "bridge"
ROOTS = ["impl_chain_secure_scoped", "impl_raw_secure", "pool_isolation", "rr_e2e", "rr_e2e_indexed", "int_secure", "int_safe", "raw_impl_secure", "bi_impl_secure", "bi_impl_secure_exact", "guarded_xsafe", "relaxed_xsafe", "min_xsafe"]

# Refinement lemmas the main theorems must rest on: C models (fv-nginx's
# VST-proven Spec* functions) related to the fv-http models.
USED = {
    "reqline_bridge": "BridgeReqLine: request line, VST model = fv-http model",
    "headers_bridge": "BridgeHeaders: header lines",
    "chunked_bridge": "BridgeChunked: chunked body",
    "prh_bridge": "BridgePrh: ngx_http_process_request_header",
    "validate_host_bridge": "BridgeHost: ngx_http_validate_host",
    "host_ok_corr": "ImplDecide: Host validation",
    "create_request_bridge": "BridgeProxyRequest: ngx_http_proxy_create_request",
    "c_req_enc": "ImplDecide: c_req composed from the C models",
    "reqline_uri": "ReqLineUri: uri_start .. uri_end, empty_path_in_uri (T4)",
    "c_uri_bridge": "ImplTarget: forwarded target (T4)",
    "parse_lowkey": "HeaderLowcase: lowcase_key per line (T6)",
    "hcaller_lk_eq": "HeaderLowcase: keys over the header block (T6)",
    "c_keys_bridge": "HeaderLowcase: keys of a committed request (T6, AD2-04)",
    "cwrite_k_bridge": "ImplConn: the write uses the computed keys (AD2-04)",
    "cwrite_bridge": "ImplConn: C write = qw_bytes_sp of fwd_of (IR06)",
    "recv_any_split": "ImplConn: any recv() fragmentation (IR04)",
    "ngx_req_suffix": "ImplTiles: the parser consumes a prefix (AD2-01)",
    "tiles_accept": "ImplTiles: commits tile the client's bytes (AD2-02)",
    "conn_bridge": "BridgeConn: Connection handler's type = C model (IC04)",
    "c_handle_all_eq": "BridgeConn: handler chain with the C connection type (IC04)",
    "ngx_headers_nonul": "BridgeConn: no NUL in request header values (IC04)",
}
# Proven, but not on the path of the main theorems (and why).
UNUSED = {
    "c_req_stable": "the model re-decides on the whole buffer; stability is a property of c_req, not needed by the simulation",
    "hcaller_lowcase": "superseded on the main path by c_keys_bridge",
    "parse_two_calls": "justifies modelling c_req as one call (T7); no C caller loop to compose with",
    "parse_calls": "same, any number of calls (AD2-05)",
    "chunked_two_calls": "same, chunked (T7)",
    "chunked_calls": "same, chunked, any number of calls (AD2-05)",
    "hreads_eq": "IC05: the header loop across reads equals the one-buffer loop; the model still decides on the whole buffer",
    "status_bridge": "IC08: the upstream status line; the model reads responses with the parameter xr (d_reader), not with NgxResp",
    "line_caller": "CC05: the request-line caller loop (reads, NGX_AGAIN, moved buffers) returns c_req's one call; the main theorems decide on c_req",
    "header_caller": "CC06: the header caller loop with moved buffers returns hcaller's result; same",
    "body_caller_bc": "CC07: the chunked body caller loop returns BridgeChunked.caller's result; same",
    "length_caller": "CPJ08: the fixed-length body caller loop returns firstn/skipn of Content-Length; same",
    "body_c_req": "CPJ08: the one body relation (no body, fixed length, chunked) gives c_read_body's result; same",
    "closek_contract": "IV17: the keep-alive decision of ngx_http_handler; it discharges a premise of PCNgxDecide.LocalContracts, which the main theorems do not have",
    "unique_refines": "IV24: the handler of the headers that may not repeat (M11) is NgxReq.handle on them; it discharges part of the contract lc_hand of PCNgxDecide.LocalContracts, which the main theorems do not have",
    "other_same": "IV27, IV57: the handlers of the headers that the reference reader does not follow (M22 User-Agent, M23 Proxy-Connection) leave its state; part of the contract lc_hand of PCNgxDecide.LocalContracts, which the main theorems do not have",
    "handler_refines": "IV46: the handler of the Host header (M21) accepts exactly the lines NgxReq.handle does, when the environment does not end it; it discharges part of the contract lc_hand of PCNgxDecide.LocalContracts, which the main theorems do not have",
    "callers_c_req": "CC08: the three caller loops return c_req's three calls on one stream; same",
    "callers_run_c_req": "CPJ09: the three caller runs (projected from the VST contracts) give c_req's acceptance; a reading of the main theorems, not a step of them",
    "callers_run_model": "CPJ09: same, on the nginx model through c_req_enc",
    "unified_c_req": "CH09: the callers handed over (line -> headers at b->pos, sw_start; headers -> body past the LF) on the stream they read give c_req's acceptance; a reading of the main theorems, not a step of them",
    "unified_model": "CH09: same, on the nginx model through c_req_enc",
    "body_at_c_req": "CH06: the body caller started at an offset of the header caller's buffer gives c_read_body on the stream from that offset; same",
    "hcaller_skipn": "CH06: hcaller from an offset is hcaller on the stream from that offset; same",
    "callers_model": "CC09: the request the nginx model accepts has the callers' header lines and body (through c_req_enc); a reading of the main theorems, not a step of them",
    "ExchangeRefines": "RC: the universal reader contract; the main theorems assume only ExchangeRefinesOn ResponseDomain (refines_on gives it from the universal one)",
}

DECL = re.compile(r"^\s*(?:#\[[^\]]*\]\s*)?(?:Local\s+|Global\s+)?(Lemma|Theorem|Corollary|Definition|Fixpoint|Inductive|Record|Ltac|Abbreviation)\s+([A-Za-z_][A-Za-z0-9_']*)", re.M)
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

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

bodies = {}
for f in sorted(root.glob("*.v")):
    src = strip_comments(f.read_text())
    ms = list(DECL.finditer(src))
    for k, m in enumerate(ms):
        end = ms[k + 1].start() if k + 1 < len(ms) else len(src)
        bodies.setdefault(m.group(2), []).append(src[m.end():end])

names = set(bodies)
edges = {n: {t for b in bs for t in IDENT.findall(b) if t in names and t != n} for n, bs in bodies.items()}

def reach(rs):
    seen, todo = set(rs), list(rs)
    while todo:
        n = todo.pop()
        for d in edges.get(n, ()):
            if d not in seen:
                seen.add(d); todo.append(d)
    return seen

bad = 0
for r in ROOTS:
    if r not in names:
        print(f"error: root {r} not found", file=sys.stderr); sys.exit(1)
seen = {r: reach([r]) for r in ROOTS}
table = "--table" in sys.argv
if table:
    print("| 引理 | " + " | ".join(f"`{r}`" for r in ROOTS) + " | 说明 |")
    print("| --- | " + " | ".join("---" for _ in ROOTS) + " | --- |")
for group, want in (("USED", True), ("UNUSED", False)):
    for lem, why in (USED if want else UNUSED).items():
        if lem not in names:
            print(f"error: {lem} not declared in implementations/nginx/bridge", file=sys.stderr); bad = 1; continue
        hits = [lem in seen[r] for r in ROOTS]
        if table:
            print(f"| `{lem}` | " + " | ".join("✓" if h else "—" for h in hits) + f" | {why} |")
        if want and not all(hits):
            print(f"error: {lem} is not reached from every main theorem", file=sys.stderr); bad = 1
        if not want and any(hits):
            print(f"error: {lem} is now reached; move it to USED", file=sys.stderr); bad = 1
if not table:
    print(f"impl-deps: {len(USED)} refinement lemmas on the path of {', '.join(ROOTS)}; {len(UNUSED)} off it, as listed")
sys.exit(bad)
