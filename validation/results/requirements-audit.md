# Audit of "formalized" claims in docs/rfc-requirements.md

Scope: every RFC 9112 row whose status is 已形式化, 已形式化（生成侧）, 生成侧（由严格文法体现） or 生成侧（S4 发送方模型）. That is 98 rows. Also the RFC 9110 rows with those statuses in §2.2–2.5, 4.x, 5.x, 6.x, 7.2, 7.6.x, 7.8, 8.6, 9.3.6, 9.3.7 and 15.2.x. That is 91 rows. RFC 9111 is skipped.

Evidence comes from reading `theories/*.v`, mainly Spec, Grammar, Exec, Response, H1Ser, RSer, Client, Server, Proxy, LastHop, Stream, RStream and Conditional. Some claims were also checked with `_build/default/validation/gen/oracle.exe`.

## Summary

| RFC | audited | CAPTURED | PARTIAL | NOT CAPTURED | MISCLASSIFIED |
| --- | --- | --- | --- | --- | --- |
| RFC 9112 | 98 | 78 | 10 | 10 | 0 |
| RFC 9110 (selected §§) | 91 | 68 | 13 | 8 | 2 |
| Total | 189 | 146 | 23 | 18 | 2 |

Main patterns:
- **Connection-management rules (9112 §9.3/§9.6) for the sender or responder are mostly not modelled.** `Server.server_ok` and `Client.pipeline_ok` never require a "close" option. Nothing ties a "close" that the server itself sends to stopping the request stream. Nothing ties a received "close" to what the client sends next. Rows 97, 98, 116, 119, 121, 122, and part of 99, 117, 123.
- **Choosing a request-target form by context is not modelled** (origin vs proxy vs server-wide OPTIONS). Rows 24, 26 and 33 claim "strict grammar", but the grammar allows every form.
- **Generic sender hygiene rules from 9110 §5.6 are not in `ser_ok`.** `field_ok` only checks `field_line_rest`. Rows 42, 45, 52, 53.
- **Bugs found while auditing:**
  - `H1Ser.fwd_fields` and `RSer.rfwd_fields` hard-code the Via received-protocol to `1.1`, even when the received message was HTTP/1.0 (9110 #93/#94).
  - `RSer.rfwd_fields` forwards the upstream Content-Length of HEAD/304 responses verbatim and never checks it. The oracle accepts `HEAD` → `Content-Length: abc` and `304` → `Content-Length: 5, 6` (9110 #142).
  - `Client.client_ok` compares whole TE list elements, so `TE: chunked;q=0.5` passes (9112 #89).
  - `TE: chunked;a=b` is accepted by the **strict** request and response parsers, because `coding_name` drops parameters (9112 #79).
  - `client_ok` has no Upgrade→Connection check (9110 #119).
- **Caveat that applies to all "MUST respond 400" rows (counted as CAPTURED):** the RFC-level relation `Spec.Allowed` allows any 400–599 for a reject. Only the executable `Exec.exec_fuel` fixes 400 (proved by `Main.exec_fuel_status`: the status is 400, 501 or 505).

## Non-captured, partial and misclassified rows

| # | RFC § | Keyword | Short quote | Class | Evidence / what is missing |
| --- | --- | --- | --- | --- | --- |
| 9112-22 | 3.2 | MUST | "authority … missing … client MUST send a Host header field with an empty field value" | NOT CAPTURED | `Client.client_ok` constrains Host only when `target_authority t = Some a`. In the `None` case, Host can be any valid `host_value`. The target URI (as opposed to the request-target) is not modelled at all. |
| 9112-24 | 3.2.1 | MUST | "directly to an origin server … send only the absolute path and query" | PARTIAL | `Spec.target_ok strict` (used by `H1Ser.ser_ok`) allows both origin-form and absolute-form for any method, and there is no notion of "direct to origin" vs "via proxy". Only the proxy→origin conversion exists (`LastHop.origin_target`). The claim "由严格文法体现" is wrong: the grammar cannot express this. |
| 9112-26 | 3.2.2 | MUST | "request to a proxy … MUST send the target URI in absolute-form" | NOT CAPTURED | Nothing distinguishes a request sent to a proxy. `ser_ok` accepts origin-form. |
| 9112-33 | 3.2.4 | MUST | "OPTIONS for the server as a whole … MUST send only "*"" | PARTIAL | `Spec.target_ok` allows `*` only with OPTIONS, but nothing models the client's intent (server-wide vs resource), so `OPTIONS /` is never excluded. Only the last-proxy case is modelled (`LastHop.options_star`, row 34). |
| 9112-41 | 5.1 | MUST | "A proxy MUST remove any such whitespace from a response message before forwarding" | PARTIAL | `Response.RHead` uses `Spec.F_field`, so `X : a` is rejected even by `rlenient` (oracle: RESPL → REJECT). `RAllowed` therefore permits rejecting, while the RFC wants removal. A forwarded response can never contain the whitespace (`RSer.rser_ok`/`field_ok`), but the "remove and forward" behaviour is not modelled. |
| 9112-44 | 5.2 | MUST | "proxy … obs-fold in a response … discard … replace it with a 502 … or replace each obs-fold with … SP" | PARTIAL | The unfold option is `unfold_obs_fold_fields` in `Response.RProfile`, and discarding is `RReject`. No 502 sent downstream is modelled (the response side has no status). |
| 9112-45 | 5.2 | MUST | "A user agent … MUST replace each received obs-fold with one or more SP" | PARTIAL | The UA has no reject option, but `Response.RAllowed`/`rstrict` reject obs-fold. The comment in Response.v openly merges the UA and proxy cases ("both values … are RFC choices"). Nothing forces a UA to unfold. |
| 9112-66 | 6.3 | MUST | "proxy MUST close the connection to the server, discard the received response, and send a 502" | PARTIAL | Close and discard are captured (`RAllowed` → `RReject`, `RStream.RSReject`). Sending 502 downstream is not modelled. |
| 9112-79 | 7.1 | SHOULD | "[chunked parameters] Their presence SHOULD be treated as an error." | NOT CAPTURED | `Spec.coding_name` keeps only the leading token, so `chunked;a=b` counts as chunked. Oracle: `REQ` (strict) with `Transfer-Encoding: chunked;a=b` → ACCEPT, and `RESP` (strict) → ACCEPT. No profile point rejects it. (The neighbouring row 84 is honestly marked 有意近似; this row should be too.) |
| 9112-89 | 7.4 | MUST NOT | "A client MUST NOT send the chunked transfer coding name in TE" | PARTIAL | `Client.client_ok` checks `mem s_chunked (elems_lower s_te_n fs)`, which compares whole lowercased list elements. `TE: chunked;q=0.5` and `TE: chunked ;q=1` pass. |
| 9112-90 | 7.4 | MAY | "client MAY rank the codings by preference using a … "q" parameter" | NOT CAPTURED | Nothing in theories/ parses TE elements or q-values. The permission is only vacuously not forbidden. (It could arguably be reclassified as out of scope, since it has no effect on framing.) |
| 9112-97 | 9.3 | MUST | "A client that does not support persistent connections MUST send the "close" connection option in every request" | NOT CAPTURED | `Client.pipeline_ok`/`client_ok` never require "close". There is no notion of a non-persistent client. |
| 9112-98 | 9.3 | MUST | "A server that does not support persistent connections MUST send the "close" connection option in every response … not 1xx" | NOT CAPTURED | `Server.server_ok`/`one_ok` never require "close". |
| 9112-99 | 9.3 | MAY | "client MAY send additional requests … until it sends or receives a "close" … or receives an HTTP/1.0 response without "keep-alive"" | PARTIAL | The send side is captured: `Client.pipeline_ok` requires `persistent 1` on every request but the last. The receive side is not linked: a received close or HTTP/1.0 response (`Response.conn_ok` → `CClose`, `RStream.RSClose`) does not constrain what the client sends. |
| 9112-116 | 9.6 | SHOULD | "A sender SHOULD send … "close" … when it intends to close a connection" | NOT CAPTURED | `Spec.R_intro` allows `close = true` without any close option. `Server.server_ok` and `Client.pipeline_ok` require nothing. Only `LastHop.rfwd_client` adds "close", and only for HTTP/1.0 clients (row 102). |
| 9112-117 | 9.6 | MUST NOT / MUST | "client that sends "close" MUST NOT send further requests … and MUST close the connection after reading the final response" | PARTIAL | The first MUST NOT is captured by `Client.pipeline_ok`: only the last request may be non-persistent. The second MUST (the client closes after the final response) is not modelled. |
| 9112-119 | 9.6 | SHOULD | "The server SHOULD send a "close" connection option in its final response" | NOT CAPTURED | `Server.server_ok q rs` does not look at the request's Connection field. |
| 9112-121 | 9.6 | MUST | "A server that sends a "close" … MUST initiate closure … after it sends the response" | NOT CAPTURED | The server's close decision (`Spec.Req`/`Stream.stream_fuel`) depends only on the request. Nothing links a "close" in the server's own response (`Server`/`RSer`) to the request stream. |
| 9112-122 | 9.6 | MUST NOT | "The server MUST NOT process any further requests" (after sending close) | NOT CAPTURED | Same as 121: `Stream.stream_fuel` continues whenever the request was persistent, whatever the response said. |
| 9112-123 | 9.6 | MUST | "A client that receives a "close" … MUST cease sending requests … and close" | PARTIAL | Reading stops: `Response.conn_ok` gives `CClose` and `RStream.rstream` stops with `RSClose`. Ceasing to send is not modelled, because `Client.pipeline_ok` is independent of responses. |
| 9110-6 | 2.4 | MUST | "A recipient MUST interpret a received protocol element according to the semantics defined for it" | MISCLASSIFIED | This is a general conformance statement, not a checkable rule. No single definition captures it. It belongs with the editorial or out-of-scope rows (compare 9110 #1–#3). |
| 9110-42 | 5.6.1.1 | MUST NOT | "a sender MUST NOT generate empty list elements" | NOT CAPTURED | `H1Ser.field_ok` only checks `field_line_rest` plus trimming, so `ser_ok` accepts `Connection: , close` or `TE: ,trailers`. No sender-side list check exists. |
| 9110-45 | 5.6.3 | SHOULD / SHOULD NOT | "sender SHOULD generate the optional whitespace as a single SP; otherwise … SHOULD NOT generate optional whitespace" | PARTIAL | OWS around the value is controlled: `H1Ser.ser` writes `name:value` and `field_ok` requires a trimmed value. OWS inside list or parameter values that a sender passes through is unconstrained. |
| 9110-47 | 5.6.3 | MAY | "OWS or RWS MAY be replaced with a single SP before interpreting it or forwarding" | PARTIAL | No definition replaces OWS or RWS. The only related piece is `SpRun.sq`/`req_sim`, which compares up to SP runs (SP only, not HTAB). It is used for the obs-fold k-SP freedom. |
| 9110-51 | 5.6.4 | MUST | "Recipients that process the value of a quoted-string MUST handle a quoted-pair as if it were replaced by the octet following the backslash" | PARTIAL | `Bytes.split_list` respects `\"` when splitting lists. No definition produces the unescaped value: chunk-ext and transfer-parameter values are matched and then discarded, and etags have no quoted-pair. |
| 9110-52 | 5.6.4 | SHOULD NOT | "sender SHOULD NOT generate a quoted-pair in a quoted-string except where necessary" | NOT CAPTURED | `ser_ok`/`rser_ok` do not inspect quoted-strings in field values. |
| 9110-53 | 5.6.4 | SHOULD NOT | same, for comments | NOT CAPTURED | Comments are not modelled anywhere. |
| 9110-61 | 6.2 | MAY | "A client MAY send a lower request version if … the server incorrectly implements" | MISCLASSIFIED | This is a deployment-driven downgrade, analogous to 9112 #12/#13, which are marked 范围外. In addition, `H1Ser.ser_ok` requires `(1,1)`, so the model forbids what the RFC permits. |
| 9110-79 | 7.2 | SHOULD | "A user agent that sends Host SHOULD send it as the first field" | PARTIAL | Only `Proxy.host_rewrite` puts Host first. `H1Ser.ser_ok` and `Client.client_ok` do not constrain field order. |
| 9110-93 | 7.6.3 | MUST | "A proxy MUST send an appropriate Via header field … in each message that it forwards" | PARTIAL | Via is always added (`H1Ser.fwd_fields`, `RSer.rfwd_fields`), but the received-protocol is hard-coded `1.1` (`[x31;x2e;x31;SP] ++ ps`), whatever `req_version`/`rsp_version` was received. A forwarded HTTP/1.0 message gets a wrong Via. |
| 9110-94 | 7.6.3 | MUST | "An HTTP-to-HTTP gateway MUST send an appropriate Via … in each inbound request" | PARTIAL | Same as 93 (`H1Ser.fwd_fields`), and there is no gateway/proxy distinction. |
| 9110-97 | 7.6.3 | MAY | "A sender MAY generate comments to identify the software" (in Via) | NOT CAPTURED | No Via grammar or comment syntax is modelled. `ps` is an unconstrained byte string. |
| 9110-98 | 7.6.3 | MAY | "a recipient MAY remove [Via comments] prior to forwarding" | NOT CAPTURED | `H1Ser.fwd_fields` keeps received Via lines verbatim and has no comment handling. |
| 9110-101 | 7.6.3 | MAY | "An intermediary MAY combine an ordered subsequence of Via … members" | NOT CAPTURED | Not modelled: `fwd` always appends one new Via line. |
| 9110-113 | 7.8 | MUST | "101 … MUST send an Upgrade header field …; … MUST list the protocols in layer-ascending order" | PARTIAL | `Server.one_ok` requires a non-empty Upgrade on 101 (`st =? 101` branch). The layer-ascending order is not modelled. |
| 9110-119 | 7.8 | MUST | "A sender of Upgrade MUST also send an "Upgrade" connection option" | PARTIAL | Enforced for server responses (`Server.one_ok`: `is_nil_list ups || mem s_upgrade (conn_options …)`) and for forwarded 101s (`LastHop.rfwd_up`). Not enforced for client requests: `Client.client_ok` has no Upgrade check. |
| 9110-133 | 8.6 | SHOULD | "UA SHOULD send Content-Length … when the method defines a meaning for enclosed content and … not sending Transfer-Encoding" | PARTIAL | `H1Ser.cl_ok` requires Content-Length only when the body is non-empty. A POST with empty content and no Content-Length passes `ser_ok`. Method semantics are not consulted. |
| 9110-134 | 8.6 | SHOULD NOT | "UA SHOULD NOT send a Content-Length … when the request … does not contain content and the method semantics do not anticipate such data" | NOT CAPTURED | `cl_ok` accepts `Content-Length: 0` on GET. Nothing looks at the method. |
| 9110-135 | 8.6 | MAY / MUST NOT | "MAY send Content-Length in a response to HEAD; … MUST NOT … unless its field value equals [the GET length]" | PARTIAL | The MAY is captured: `RSer.rframe_ok` leaves CL in a bodiless response alone, and `Response.no_body` ignores it. The MUST NOT is unconstrained: no CL value check, not even the grammar (oracle: `RESP HEAD` with `Content-Length: abc` → ACCEPT). |
| 9110-136 | 8.6 | MAY / MUST NOT | same for 304 | PARTIAL | Same as 135 (oracle: 304 with `Content-Length: 5, 6` → ACCEPT, and `rfwd` keeps it). |
| 9110-142 | 8.6 | MUST NOT / MAY | "sender MUST NOT forward a message with a Content-Length … that does not match the ABNF …" | PARTIAL | Request forwarding and non-bodiless responses regenerate CL (`H1Ser.fwd_cl_ok`, `RSer.rfwd_frame_ok`), and the MAY for duplicates is `cl_duplicates`. But `RSer.rfwd_fields` copies upstream CL lines verbatim for HEAD/304 responses. `rser_ok` only checks `field_ok`, so an invalid CL (`abc`, `5, 6`) is forwarded. |
| 9110-188 | 9.3.6 | MUST | "A server MUST reject a CONNECT request that targets an empty or invalid port number" | PARTIAL | `Grammar.connect_authority` (`1*DIGIT`) rejects an empty or non-numeric port (oracle: `a:`, `a`, `a:x` → 400). An out-of-range port is accepted (oracle: `CONNECT a:99999999` → ACCEPT). |
| 9110-326 | 15.2 | MUST | "A proxy MUST forward 1xx responses unless the proxy itself requested the generation" | NOT CAPTURED | `RSer.rfwd` can forward any response, but nothing requires a proxy to forward interim responses. There is no proxy exchange relation. |

## Captured rows (traceability)

Notes: "vacuous" means the sender model never produces the construct at all. For example, `ser_ok`/`rser_ok` forbid Transfer-Encoding and trailers outright.

### RFC 9112

- #1 → Bytes.bytes / Spec.Req (input is `list byte`)
- #2 → Spec.next_line (`bare_lf_start/fields/trailer`)
- #3 → H1Ser.ser_ok, RSer.rser_ok (strict grammars and `field_ok` exclude CR)
- #4 → Spec.line (`bare_cr_*`); a bare CR is otherwise LBad/flush failure → Exec 400
- #5 → H1Ser.ser, Client.pipeline_ok / pipeline_roundtrip (no extra CRLF)
- #6 → H1Ser.cl_ok (CL = length of content)
- #7 → Spec.H_skip_empty (`skip_leading_empty`)
- #8 → H1Ser.ser_ok (`field_ok`: name is a token)
- #9 → Spec.F_ws_line (`consume_ws_lines`)
- #10 → Spec.Allowed (OReject then close), Exec.exec_fuel (400)
- #11 → H1Ser.fwd, RSer.rfwd (version (1,1))
- #14 → Spec.RL_lenient, Grammar.lenient_ws
- #18 → Spec.BadRequestLine / Spec.Allowed (301 branch), Exec 400
- #19 → Spec.ReqLine (target must match `request_target`; no correction)
- #20 → H1Ser.ser_ok (`host_ok 1`: exactly one Host)
- #21 → Client.client_ok / Client.client_host_is_authority
- #23 → Spec.host_ok in Spec.R_intro; Exec.exec_fuel 400
- #25 → Grammar.origin_form (non-empty absolute-path), LastHop.origin_target_slash
- #27 → H1Ser.ser_ok (`host_ok 1` for every target form)
- #28 → Proxy.host_rewrite / Proxy.proxy_host_agrees
- #29 → Proxy.host_rewrite
- #30 → Spec.effective_authority
- #31 → Spec.target_ok (absolute_form accepted for every method)
- #32 → Spec.target_ok + Grammar.connect_authority (via H1Ser.ser_ok)
- #34 → LastHop.origin_target / LastHop.options_star
- #36 → Response.reason_phrase (star), Response.SL_strict
- #37 → Response.SL_lenient (`lenient_status_line`)
- #38 → Response.RBody / Response.conn_ok (framing and persistence never read `rsp_reason`)
- #39 → RSer.rser (always writes SP before the reason)
- #40 → Spec.F_field (`matches field_name n`), Exec 400
- #42 → H1Ser.field_ok (`field_line_rest`, single line)
- #43 → Spec.F_obs_fold (`unfold_obs_fold_fields`)
- #46 → Spec.Chunked / Spec.B_chunked
- #47 → H1Ser.ser_ok (no TE; vacuous)
- #48 → H1Ser.ser_ok (vacuous); Spec.B_chunked (last coding = chunked)
- #49 → RSer.rser_ok (vacuous); Response.TeClose / RB_te_close
- #50 → H1Ser.fwd (decodes, drops TE, re-frames by CL)
- #51 → Response.no_body / RB_nobody (TE ignored for HEAD/304)
- #52 → RSer.rser_ok (no TE)
- #53 → RSer.rser_ok (no TE)
- #54 → Exec.body_exec (Err 501 when `other_codings` = false)
- #55 → H1Ser.ser_ok (no TE; vacuous)
- #56 → RSer.rser_ok (no TE; vacuous)
- #57 → Spec.B_chunked (`te_with_cl`)
- #58 → Spec.B_chunked (forced close when CL present)
- #59 → Spec.B_chunked (`te_in_http10`, forced close when minor = 0); Response.RB_framed
- #60 → H1Ser.ser_ok (no TE)
- #61 → Response.no_body / Response.tunnel
- #62 → H1Ser.hop / H1Ser.fwd_fields (CL dropped, regenerated); RSer.rfwd_fields
- #63 → Spec.B_chunked (last = chunked); Exec.body_exec 400
- #64 → Spec.B_length / Spec.cl_elems (`cl_duplicates`)
- #67 → Response.RAllowed (RReject), RStream.RSReject
- #68 → Response.RAllowed / RB_framed (eof with a short CL body → reject); Spec.Allowed ONeedMore
- #69 → RSer.rframe_ok (CL required unless bodiless)
- #70 → Spec.LengthRequired
- #71 → H1Ser.cl_ok
- #72 → H1Ser.cl_ok
- #73 → H1Ser.ser_ok (no TE; vacuous)
- #74 → RStream.rstream (RSExtra)
- #75 → RStream.rstream_bounded
- #76 → Spec.C_last (trailer `Fields … PTrailer`)
- #77 → Spec.Chunked
- #78 → Bytes.hex_value (unbounded nat)
- #80 → Spec.Chunked (`chunk_ext` matched and discarded)
- #81 → Spec.request.req_trailers; H1Ser.fwd drops trailers
- #82 → Spec.request.req_trailers (stored separately)
- #83 → Spec.request (separate `req_trailers`; no definition merges)
- #91 → Client.client_ok (TE ⇒ "te" in Connection)
- #93 → Response.RAllowed (incomplete at eof → RReject), RStream.RSReject
- #94 → RStream.rstream
- #95 → RStream.rstream_bounded / RSExtra
- #100 → Spec.Req + Stream.stream_fuel (next request starts after the whole body)
- #101 → RStream.rstream (whole Response.Exchange read before the next)
- #102 → LastHop.rfwd_client / LastHop.no_persistence_with_http10
- #103 → Client.pipeline_ok / Client.pipeline_roundtrip
- #112 → Spec.R_intro (`close = true` always allowed), Response.conn_ok
- #118 → Spec.persistent in Spec.R_intro
- #120 → Stream.stream_fuel (stops at SClose)

### RFC 9110

- #7 → Spec.Profile / Spec.lenient (enumerated recovery points)
- #11 → Spec.target_ok / Grammar.http_rest (`host_ne`), via H1Ser.ser_ok (request-target only)
- #12 → Spec.target_ok (Grammar.host_ne); oracle `http:///x` → 400
- #13 → same as #11 (https)
- #14 → same as #12 (https); oracle `https:///x` → 400
- #18 → H1Ser.ser_ok (`target_ok strict`, `userinfo_ok` = false); Grammar.host_value has no userinfo
- #19 → Spec.Profile.userinfo_ok / Grammar.http_rest
- #29 → H1Ser.fwd_fields (kept) / Client.fwd_end_to_end
- #30 → Spec.Req (only Host, TE, CL and Connection are consulted)
- #31 → Spec.field_values / Spec.list_elems (several lines read as one list)
- #32 → Client.fwd_end_to_end
- #34 → Spec.Head / Spec.Fields (accept only after the empty line)
- #37 → Spec.flush (`trim`)
- #39 → Grammar.field_vchar (obs_text kept verbatim)
- #40 → Spec.fvalue / Spec.line (`nul_sp_*`, `bare_cr_*`)
- #41 → Spec.frule / Grammar.field_line_rest_ctl (`ctl_fields`)
- #43 → Spec.list_elems (empty elements dropped)
- #44 → Spec.list_elems / Bytes.split_list
- #46 → H1Ser.fwd_fields (Via "1.1" SP received-by)
- #48 → H1Ser.ser_ok / RSer.rser_ok (no TE, so no chunk-ext or transfer-parameter; vacuous)
- #49 → Grammar.chunk_ext / Grammar.transfer_parameter (BWS accepted, value discarded)
- #50 → same as #49
- #54 → Conditional.http_date (imf_fixdate, rfc850_date, asctime_date)
- #57 → Conditional.rfc850_year / rfc850_year_window
- #58 → Response.Resp (parameter `m`), RStream.rstream (methods `ms`)
- #59 → H1Ser.ser / ser_ok (HTTP/1.1)
- #60 → H1Ser.ser_ok
- #62 → RSer.rser_ok (1.1)
- #63 → RSer.rser_ok
- #64 → Spec.R_intro / Spec.persistent (any minor accepted; minor ≥ 1 behaves as 1.1)
- #65 → H1Ser.ser_ok / RSer.rser_ok (no trailers)
- #66 → Spec.request (separate trailers; never merged)
- #67 → RSer.rser_ok (no trailers)
- #69 → Spec.request.req_trailers / Response.response.rsp_trailers
- #76 → H1Ser.ser_ok / RSer.rser_ok (no trailers; vacuous)
- #78 → H1Ser.ser_ok (`host_ok 1`)
- #83 → H1Ser.hop / H1Ser.fwd_fields
- #86 → H1Ser.fwd_fields (`conn_options`, Connection removed; trailers dropped)
- #87 → H1Ser.hop (keep-alive, proxy-connection, te, transfer-encoding, upgrade)
- #89 → Proxy.mf_step
- #90 → Proxy.mf_zero_answers
- #91 → Proxy.mf_decrements
- #92 → Proxy.mf_applies
- #95 → H1Ser.fwd_fields (received-by `ps` is arbitrary)
- #102 → H1Ser.fwd_fields (never combines Via members)
- #103 → H1Ser.fwd_fields (never combines Via members)
- #110 → Server.one_ok (offered = request Upgrade)
- #111 → Server.server_ok (no obligation to switch)
- #112 → Server.elems_lower (lowercased comparison)
- #114 → Server.switch_only_offered
- #115 → Server.one_ok (membership only; order free)
- #116 → Server.one_ok (426 ⇒ Upgrade)
- #117 → Server.one_ok (Upgrade allowed on any response)
- #120 → Server.one_ok / Server.no_1xx_to_http10 (no 101 to HTTP/1.0)
- #121 → Server.server_ok (100 required) + Server.shape_ok (101 is final, so the 100 precedes it)
- #137 → RSer.no_cl / RSer.rframe_ok
- #138 → RSer.no_cl (tunnel)
- #139 → RSer.rframe_ok
- #140 → Bytes.decimal_value (unbounded nat)
- #141 → H1Ser.fwd_cl_ok / RSer.rfwd_frame_ok
- #187 → Grammar.connect_authority via H1Ser.ser_ok
- #192 → RSer.rser_ok (no TE) + RSer.no_cl (tunnel)
- #193 → Response.tunnel / RB_tunnel
- #196 → Proxy.mf_not_generated
- #323 → Server.no_1xx_to_http10
- #324 → Response.Exchange / exchange_exec_complete
- #325 → Response.Exchange (X_interim)
- #327 → Server.one_ok (101 ⇒ non-empty Upgrade)
