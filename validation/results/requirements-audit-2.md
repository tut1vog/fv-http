# Audit 2: RFC 9111, the RFC 9110 sections not covered before, and a re-check of the earlier non-captured rows

Repo: `/home/user/fv-http` (main at b9fd2fc, #56). I read `theories/*.v` and ran `_build/default/validation/gen/oracle.exe` and `_build/default/validation/fields/fields.exe`.

Scope:
- (1) every RFC 9111 row marked 已形式化. That is 82 rows.
- (2) every RFC 9110 row marked 已形式化 or 生成侧 outside §2.x, 4.x, 5.x, 6.x, 7.2, 7.6.x, 7.8, 8.6, 9.3.6, 9.3.7 and 15.2.x. That is 117 rows, in §3.8, 7.1, 7.7, 8.8.x, 9.3.1/9.3.2/9.3.8, 10.1.x, 12.5.5, 13.x, 14.x and 15.x.
- (3) the 43 rows the first audit called NOT CAPTURED, PARTIAL or MISCLASSIFIED.

Classes:
- **CAPTURED**: a definition or theorem constrains the behaviour. Decision functions, such as the cache functions or `SenderRules.serve`, count when they *are* the model of that actor.
- **CAPTURED-G**: captured only by a standalone generator, for a rule that can be checked on the message. The message-level sender predicate (`H1Ser.ser_ok`, `Client.client_ok`, `RSer.rser_ok`) still accepts violating messages. It counts as captured in the totals but is listed separately.
- **PARTIAL**: some part of the sentence is missing or wrong.
- **NOT CAPTURED**: no definition carries the sentence. This includes a MAY whose permitted behaviour the functional model excludes.
- **MISCLASSIFIED**: the row should be out of scope or an implementation limit.

Caveat: no Rocq toolchain is installed here, so nothing was recompiled. `_build/default/theories/` has no `SenderRules.vo`, so the local build predates #54. `scripts/check-assumptions.sh` imports SenderRules, so CI presumably compiles it. The oracle and fields binaries were built after #56 (03:57, sources 03:55).

## Summary

| Set | audited | CAPTURED | (of which CAPTURED-G) | PARTIAL | NOT CAPTURED | MISCLASSIFIED |
| --- | --- | --- | --- | --- | --- | --- |
| RFC 9111 (all formalized) | 82 | 66 | 7 | 12 | 3 | 1 |
| RFC 9110 (new sections) | 117 | 99 | 4 | 9 | 6 | 3 |
| (1)+(2) total | 199 | 165 | 11 | 21 | 9 | 4 |
| (3) re-check (43 old rows) | 43 | 27 | – | 9 | 4 | 1 (+2 resolved: now 范围外) |

Main findings:
- **RFC 9111 is mostly sound.** `Cache.may_store`, `reuse`/`needs_validation`, `lifetime`/`current_age`, `serve_fields` and `CacheMore` capture most rows. The real gaps:
  - **A 304 is storable and reusable** (#4). `may_store c GET 304 q [max-age=60] = true`.
  - **The §3.2 exceptions are missing from `update_fields`** (#11, #53). Content-Length from a 304 overwrites the stored one.
  - **Range units are not checked before storing a 206** (#16).
  - **No answer path forces `covers` for incomplete responses** (#18).
  - **The target URI is not part of the cache key** (#23).
  - **An unsafe method with only-if-cached gets a 504 without being forwarded** (#25).
  - **An incomplete 200 cannot be told apart from a complete one** (#48).
  - Not modelled: the "full response instead of 304" rule (#50), the corrected_age_value choice (#38) and the origin must-understand⇒no-store SHOULD (#75).
- **RFC 9110 §13 (Conditional.eval_pre) and §14/§15.3.7 (Range, Origin, Client206) are captured well.** The gaps:
  - **Permissions the functional model excludes:** coalescing (#339), single-part multipart (#341), proxy dropping Range (#303), ETag or Accept-Ranges in trailers (#154, #313; `rser_ok` forbids every trailer).
  - **No 416 response builder** (#319, #388).
  - **`parse_content_range` is wrong both ways.** It rejects the valid `bytes 1-2/*` (#330, #344) and accepts invalid `bytes 3-1/5`. Only `Origin.recombine_ok` filters the invalid case.
- **Re-check (3): #49–#56 fixed most of the old findings.** 27 of 43 rows are now captured, and 2 were honestly reclassified to 范围外. Still open:
  - the 502 that a proxy sends downstream (9112 #44, #66);
  - a client closing after the final response (9112 #117);
  - empty list elements, which `ser_ok` still accepts (9110 #42);
  - OWS (9110 #45, #47);
  - Via comments and combining (9110 #97, #98, #101);
  - the Upgrade layer order (9110 #113);
  - the HEAD/304 Content-Length value (9110 #135, #136);
  - forwarding of 1xx by a proxy (9110 #326).
  
  9112 #90 should be reclassified out of scope.
- **Systemic: new rules live in standalone generators that no sender predicate uses.** These are `SenderRules`, `Origin.client_if_range` and `CacheMore.render_dir`. `client_ok`, `ser_ok` and `rser_ok` were not strengthened, so a client implementation checked against `client_ok` can still send, for example, If-Range without Range, a weak If-Range, or `max-age="5"`. I marked these CAPTURED-G (11 rows in (1)+(2)).

## Non-captured, partial and misclassified rows ((1) and (2))

| Row | § | Keyword | Short quote | Class | Evidence |
| --- | --- | --- | --- | --- | --- |
| 9110-9 | 3.8 | MAY | "Any client or server MAY employ a cache, though a cache cannot be used while acting as a tunnel." | PARTIAL | Same as RFC 9111 #0: the cache model is not tied to tunnel mode. |
| 9110-104 | 7.7 | MAY | "If a proxy receives a target URI with a host name that is not a fully qualified domain name, it MAY add its …" | NOT CAPTURED | Not modelled: H1Ser.fwd keeps req_target and Proxy.host_rewrite copies the target's authority. No definition lets a proxy add its domain. |
| 9110-108 | 7.7 | MAY | "A proxy MAY transform the content of a message that does not contain a no-transform cache directive." | MISCLASSIFIED | The model never transforms content, so this permission cannot be expressed. RFC 9111 #82 (no-transform) is classified out of scope ('内容变换'), and this row belongs there too. |
| 9110-148 | 8.8.2.1 | SHOULD | "An origin server SHOULD send Last-Modified for any selected representation for which a last modification date …" | PARTIAL | Origin.lm_gen computes the value (option nat), but no definition puts Last-Modified into a generated response, so 'SHOULD send' is not constrained. |
| 9110-154 | 8.8.3 | MAY | "A sender MAY send the ETag field in a trailer section (see )." | NOT CAPTURED | RSer.rser_ok requires is_nil_list rsp_trailers, so a response can never carry ETag in a trailer. The permitted behaviour is excluded. |
| 9110-155 | 8.8.3.1 | SHOULD | "An origin server SHOULD send an ETag for any selected representation for which detection of changes can be …" | PARTIAL | Origin.etag_gen / etag_render produce a tag, but nothing puts ETag into a generated response. |
| 9110-262 | 13.1.1 | MAY | "Alternatively, if the request is a state-changing operation that appears to have already been applied to the …" | MISCLASSIFIED | The model has no 2xx alternative: eval_pre gives PFailed. Whether a state-changing request 'appears to have already been applied' is application semantics (the same reason as other '方法的应用语义' rows). |
| 9110-282 | 13.1.4 | MAY | "Alternatively, if the request is a state-changing operation that appears to have already been applied to the …" | MISCLASSIFIED | Same as #262: the 2xx 'already applied' alternative is application semantics and has no counterpart. |
| 9110-289 | 13.1.5 | MUST NOT | "A client MUST NOT generate an If-Range header field containing an HTTP-date unless the client has no entity …" | PARTIAL | Origin.client_if_range uses the date only without an ETag (if_range_date_only_without_etag), but never checks that the date is a strong validator. Generator only, as for #285. |
| 9110-303 | 14.2 | MAY | "A proxy MAY discard a Range header field that contains a range unit it does not understand." | NOT CAPTURED | H1Ser.fwd forwards Range unchanged and no proxy definition may drop it. The permission is not modelled. |
| 9110-304 | 14.2 | MAY | "A server that supports range requests MAY ignore or reject a Range header field that contains an invalid …" | PARTIAL | Range.range_decision always ignores an invalid specifier (RInvalid → RFull) and always serves overlapping or many small ranges. The permitted 'reject', and ignoring overlapping ranges, cannot be expressed. |
| 9110-313 | 14.3 | MAY | "The Accept-Ranges field MAY be sent in a trailer section, but is preferred to be sent as a header field …" | NOT CAPTURED | RSer.rser_ok forbids every trailer, so Accept-Ranges in a trailer is excluded. |
| 9110-319 | 14.4 | SHOULD | "A server generating a 416 (Range Not Satisfiable) response to a byte-range request SHOULD send a …" | PARTIAL | Range.content_range CRUnsat exists, but no definition builds a 416 response, so nothing ties RUnsatisfiable to a Content-Range 'bytes */len'. |
| 9110-330 | 15.3.7 | MUST | "A client MUST inspect a 206 response's Content-Type and Content-Range field(s) to determine what parts are …" | PARTIAL | Client206.client_part reads Content-Range. Content-Type (multipart detection) is never inspected, and Range.parse_content_range rejects the valid 'bytes 1-2/*' (CRANGE → NONE), so a client cannot read such a part. |
| 9110-339 | 15.3.7.2 | MAY | "When multiple ranges are requested, a server MAY coalesce any of the ranges that overlap, or that are …" | NOT CAPTURED | Range.range_decision returns the satisfiable ranges as requested (partial_order) and never coalesces. The permitted coalescing is excluded by the functional model. |
| 9110-341 | 15.3.7.2 | MAY | "However, a server MAY generate a "multipart/byteranges" response with only a single body part if multiple …" | NOT CAPTURED | Origin.resp_206 [r] always gives a single-part (non-multipart) 206, so the permitted single-part multipart cannot be expressed. |
| 9110-344 | 15.3.7.2 | MUST | "A client that receives a multipart response MUST inspect the Content-Range header field present in each body …" | PARTIAL | Client206.client_part reads one part's fields (client_part_roundtrip), but there is no multipart parser, and parse_content_range rejects the valid '/*' complete-length. |
| 9110-388 | 15.5.17 | SHOULD | "A server that generates a 416 response to a byte-range request SHOULD generate a Content-Range header field …" | PARTIAL | Range.content_range CRUnsat exists, but no definition builds a 416 response, so nothing ties RUnsatisfiable to a Content-Range 'bytes */len'. |
| 9111-0 | 1 | MAY | "Any client or server MAY use a cache, though not when acting as a tunnel ()." | PARTIAL | Cache.v models a cache but nothing ties it to tunnels: no definition says a tunnel (Response.tunnel / Sender.tunnel_on_close) has no cache. |
| 9111-4 | 3 | MUST NOT | "A cache MUST NOT store a response to a request unless:" | PARTIAL | Cache.may_store has the method, non-1xx, 206/Range, no-store, private, Authorization and explicit-or-heuristic conditions. It does not require that the cache 'understands' a 304: may_store c GET 304 q [Cache-Control: max-age=60] = true, so a 304 can be stored and later served by Cache.reuse as if it were a full response. |
| 9111-11 | 3.2 | MUST | "When doing so, the cache MUST add each header field in the provided response to the stored response, …" | PARTIAL | Cache.update_fields replaces every field named in the new response. It ignores the exceptions §3.2 lists: Content-Length is replaced, and so are fields excepted from storage in §3.1. Rows 12/13 (implementation choices) are out of scope, but the Content-Length exception is part of this MUST. |
| 9111-16 | 3.3 | MUST NOT | "However, a cache MUST NOT store incomplete or partial-content responses if it does not support the Range and …" | PARTIAL | Cache.partial_needs_range and CacheMore.incomplete_needs_range require k_range. Nothing checks the range unit: may_store with status 206 never reads Content-Range, so a 206 with an unknown unit (e.g. 'items') is storable. |
| 9111-18 | 3.3 | MUST NOT | "A cache MUST NOT use an incomplete response to answer requests unless the response has been made complete, or …" | PARTIAL | CacheMore.covers and from_piece_exact show a covered range is exact. But no answering relation requires covers: piece_answer/from_piece accept any (a,z), and Cache.reuse has no notion of an incomplete stored response, so using an incomplete response for a full request is not excluded. |
| 9111-23 | 4 | MUST NOT | "When presented with a request, a cache MUST NOT reuse a stored response unless:" | PARTIAL | Cache.reuse covers method, Vary, no-cache (request and response), freshness and stale permission. The first condition (target URI of request and stored response match) is not modelled: Cache.stored has no URI and CacheMore.select takes any list. |
| 9111-25 | 4 | MUST | "A cache MUST write through requests with methods that are unsafe () to the origin server; i.e., a cache is …" | PARTIAL | Cache.unsafe_write_through: reuse never returns CServe for a non-GET/HEAD method. But reuse c now POST [Cache-Control: only-if-cached] st = CGateway: the cache answers 504 to an unsafe request without forwarding it, which this MUST forbids. |
| 9111-30 | 4.1 | SHOULD | "When a cache has multiple stored responses for a target URI and one or more omits the Vary header field, the …" | PARTIAL | CacheMore.select picks the newest candidate. A response without Vary is a candidate (forallb over []), and select does not prefer responses with a valid Vary field value, so the SHOULD is not reflected. |
| 9111-32 | 4.2 | MUST | "If a cache recipient's internal implementation of time has less resolution than the value of an HTTP-date, …" | MISCLASSIFIED | The model keeps HTTP-dates at full one-second resolution (Conditional.http_date gives nat seconds), so the rule is vacuous. Like RFC 9110 #70 ('时钟精度', out of scope), it is an implementation-resolution rule. |
| 9111-38 | 4.2.3 | MAY | "The corrected_age_value MAY be used as the corrected_initial_age." | NOT CAPTURED | Cache.corrected_initial_age is always max(apparent_age, corrected_age_value). The permitted choice of using corrected_age_value alone cannot be expressed: the functional model excludes it. |
| 9111-41 | 4.3.1 | MUST | "MUST send the relevant entity tags (using If-Match, If-None-Match, or If-Range) if the entity tags were …" | PARTIAL | CacheMore.validation_fields sends the stored ETag (If-None-Match, or If-Range for a subrange). It covers one stored response and only its first ETag. Validating several stored responses is not modelled (inm_union only covers forwarding a client's If-None-Match, row 47). |
| 9111-48 | 4.3.2 | MUST NOT | "If a stored response contains only partial content, the cache MUST NOT include its entity tag in the union …" | PARTIAL | CacheMore.inm_union leaves out stored responses with status 206. An incomplete 200 stored under §3.3 is indistinguishable in Cache.stored (no completeness flag), so its entity tag is added to the union. |
| 9111-50 | 4.3.3 | MUST | "Instead, the cache MUST use the full response to satisfy the request." | NOT CAPTURED | Nothing models a full (non-304) response to a cache's validation request; no definition says the cache must use it to answer. |
| 9111-53 | 4.3.4 | MUST | "For each stored response identified, the cache MUST update its header fields with the header fields provided …" | PARTIAL | CacheMore.update_targets + Cache.update_fields: the update follows §3.2 without its exceptions. Content-Length from a 304 replaces the stored one (same gap as row 11). |
| 9111-75 | 5.2.2.3 | SHOULD | "A response that contains the must-understand directive SHOULD also contain the no-store directive." | NOT CAPTURED | A sender (origin) rule: a response with must-understand SHOULD also carry no-store. No sender or origin definition looks at must-understand. Cache.v only models the cache side (rows 76 etc.). |
| 9111-96 | 5.3 | MUST NOT | "An origin server without a clock () MUST NOT generate an Expires header field unless its value represents a …" | PARTIAL | CacheMore.origin_expires_ok has_clock expires_past fs. expires_past is a caller-supplied flag that is never checked against the value. The exception 'value associated with the resource by a system with a clock' is missing, so the predicate forbids a permitted Expires. No server predicate uses it. |

### CAPTURED-G rows (captured by a generator only; the message predicate still accepts violations)

| Row | § | Keyword | Short quote | Evidence |
| --- | --- | --- | --- | --- |
| 9110-285 | 13.1.5 | MUST NOT | "A client MUST NOT generate an If-Range header field in a request that does not …" | Origin.client_if_range / if_range_needs_range. Generator only: Client.client_ok / H1Ser.ser_ok accept a request with If-Range and no Range, though the rule is checkable on the message. |
| 9110-288 | 13.1.5 | MUST NOT | "A client MUST NOT generate an If-Range header field containing an entity tag …" | Origin.if_range_never_weak. Generator only: client_ok/ser_ok accept 'If-Range: W/"x"'. |
| 9110-305 | 14.2 | SHOULD NOT | "A client SHOULD NOT request multiple ranges that are inherently less efficient …" | Sender.client_ranges / client_ranges_gapped (overlapping and adjacent ranges merged). Small-gap inefficiency is not addressed. |
| 9110-307 | 14.2 | SHOULD | "A client that is requesting multiple ranges SHOULD list those ranges in …" | Sender.client_ranges_gapped (ascending). |
| 9111-64 | 5.2.1.1 | MUST NOT | "A sender MUST NOT generate the quoted-string form." | CacheMore.render_dir / render_delta_token write digit arguments in token form. Generator only: H1Ser.ser_ok / RSer.rser_ok still accept 'Cache-Control: max-age="5"', and render_dir is not referenced by any sender predicate. |
| 9111-65 | 5.2.1.2 | MUST NOT | "A sender MUST NOT generate the quoted-string form." | CacheMore.render_dir / render_delta_token write digit arguments in token form. Generator only: H1Ser.ser_ok / RSer.rser_ok still accept 'Cache-Control: max-age="5"', and render_dir is not referenced by any sender predicate. |
| 9111-66 | 5.2.1.3 | MUST NOT | "A sender MUST NOT generate the quoted-string form." | CacheMore.render_dir / render_delta_token write digit arguments in token form. Generator only: H1Ser.ser_ok / RSer.rser_ok still accept 'Cache-Control: max-age="5"', and render_dir is not referenced by any sender predicate. |
| 9111-71 | 5.2.2.1 | MUST NOT | "A sender MUST NOT generate the quoted-string form." | CacheMore.render_dir / render_delta_token write digit arguments in token form. Generator only: H1Ser.ser_ok / RSer.rser_ok still accept 'Cache-Control: max-age="5"', and render_dir is not referenced by any sender predicate. |
| 9111-79 | 5.2.2.4 | SHOULD NOT | "A sender SHOULD NOT generate the token form (even if quoting appears not to be …" | CacheMore.render_dir / render_list_quoted quote non-digit arguments. Generator only; ser_ok/rser_ok accept the token form. An all-digit field name would be left unquoted. |
| 9111-86 | 5.2.2.7 | SHOULD NOT | "A sender SHOULD NOT generate the token form (even if quoting appears not to be …" | CacheMore.render_dir / render_list_quoted quote non-digit arguments. Generator only; ser_ok/rser_ok accept the token form. An all-digit field name would be left unquoted. |
| 9111-90 | 5.2.2.10 | MUST NOT | "A sender MUST NOT generate the quoted-string form." | CacheMore.render_dir / render_delta_token write digit arguments in token form. Generator only: H1Ser.ser_ok / RSer.rser_ok still accept 'Cache-Control: max-age="5"', and render_dir is not referenced by any sender predicate. |

## (3) Re-check of the earlier NOT CAPTURED / PARTIAL / MISCLASSIFIED rows

| Row | § | Keyword | Short quote | Old class | New class | Evidence |
| --- | --- | --- | --- | --- | --- | --- |
| 9112-22 | 3.2 | MUST | "If the authority component is missing or undefined for the target URI, then a …" | NOT CAPTURED | CAPTURED | Client206.host_field / host_empty_without_authority. Standalone: client_ok has no target-URI input, so it cannot check this. |
| 9112-24 | 3.2.1 | MUST | "When making a request directly to an origin server, other than a CONNECT or …" | PARTIAL | CAPTURED | SenderRules.request_target ToOrigin / origin_target_form (path+query, '/' for an empty path; CONNECT and server-wide OPTIONS excepted). Standalone, not used by Client.client_ok. |
| 9112-26 | 3.2.2 | MUST | "When making a request to a proxy, other than a CONNECT or server-wide OPTIONS …" | NOT CAPTURED | CAPTURED | SenderRules.request_target ToProxy / proxy_target_form. Standalone. |
| 9112-33 | 3.2.4 | MUST | "When a client wishes to request OPTIONS for the server as a whole, as opposed …" | PARTIAL | CAPTURED | SenderRules.server_wide_options_target ('*' to an origin; scheme://authority to a proxy). |
| 9112-41 | 5.1 | MUST | "A proxy MUST remove any such whitespace from a response message before …" | PARTIAL | CAPTURED | Response.RAllowed RoleProxy: rfloor RoleProxy = strict_px with ws_colon, so a reject is outside RAllowed (RRole.proxy_must_strip). rlenient reads 'X : a' as X (oracle RESPL → ACCEPT, name 'X'), and RSer.rfwd/rser_ok write token names. |
| 9112-44 | 5.2 | MUST | "A proxy or gateway that receives an obs-fold in a response message that is not …" | PARTIAL | PARTIAL | Discard is RAllowed RoleProxy → RReject, and unfolding is allowed by rlenient. The 502 sent downstream is still not modelled anywhere (no definition answers 502). |
| 9112-45 | 5.2 | MUST | "A user agent that receives an obs-fold in a response message that is not within …" | PARTIAL | CAPTURED | Response.RAllowed RoleUA: rfloor RoleUA = strict_ua with obs-fold unfolding, so a reject is outside RAllowed (RRole.ua_must_unfold). |
| 9112-66 | 6.3 | MUST | "If it is in a response message received by a proxy, the proxy MUST close the …" | PARTIAL | PARTIAL | Close and discard: RAllowed → RReject / RStream.RSReject. The 502 is still not modelled. |
| 9112-79 | 7.1 | SHOULD | "Their presence SHOULD be treated as an error." | NOT CAPTURED | CAPTURED | Spec.Profile.chunked_params in Spec.B_chunked/Framing; Exec 400. Oracle: REQ (strict) 'Transfer-Encoding: chunked;a=b' → REJECT 400, RESP (strict) → REJECT; REQL accepts (profile point). |
| 9112-89 | 7.4 | MUST NOT | "A client MUST NOT send the chunked transfer coding name in TE; chunked is …" | PARTIAL | CAPTURED | Client.client_ok now compares by Spec.coding_name, so 'chunked;q=0.5' and 'chunked ;q=1' count. |
| 9112-90 | 7.4 | MAY | "When multiple transfer codings are acceptable, the client MAY rank the codings …" | NOT CAPTURED | MISCLASSIFIED | Still nothing parses TE q-values. The permission is only vacuously not forbidden, and the model's servers never apply a transfer coding (rser_ok forbids Transfer-Encoding), so ranking has no effect. It should be out of scope, not 已形式化. |
| 9112-97 | 9.3 | MUST | "A client that does not support persistent connections MUST send the "close" …" | NOT CAPTURED | CAPTURED | SenderRules.client_prep false / client_nonpersistent_close. Standalone. |
| 9112-98 | 9.3 | MUST | "A server that does not support persistent connections MUST send the "close" …" | NOT CAPTURED | CAPTURED | SenderRules.serve false / serve_nonpersistent_close (final responses carry close). |
| 9112-99 | 9.3 | MAY | "A client MAY send additional requests on a persistent connection until it sends …" | PARTIAL | CAPTURED | SenderRules.client_may_send; client_stops_after_sent_close, client_stops_after_received_close, client_stops_after_http10 (an HTTP/1.0 response without keep-alive). |
| 9112-116 | 9.6 | SHOULD | "A sender SHOULD send a Connection header field () containing the "close" …" | NOT CAPTURED | CAPTURED | SenderRules.serve with stop / serve_stop_close (server side); client_prep false on the last request (client side). |
| 9112-117 | 9.6 | MUST NOT | "A client that sends a "close" connection option MUST NOT send further requests …" | PARTIAL | PARTIAL | The MUST NOT is captured (client_may_send false after a sent close). 'MUST close the connection after reading the final response' is still not modelled: there is no client close action tied to the final response. |
| 9112-119 | 9.6 | SHOULD | "The server SHOULD send a "close" connection option in its final response on …" | NOT CAPTURED | CAPTURED | SenderRules.ends_here (a request that is not persistent) → serve adds final_close to the final response. |
| 9112-121 | 9.6 | MUST | "A server that sends a "close" connection option MUST initiate closure of the …" | NOT CAPTURED | CAPTURED | SenderRules.serve_nothing_after_close. |
| 9112-122 | 9.6 | MUST NOT | "The server MUST NOT process any further requests received on that connection." | NOT CAPTURED | CAPTURED | SenderRules.serve_nothing_after_close / serve_prefix. |
| 9112-123 | 9.6 | MUST | "A client that receives a "close" connection option MUST cease sending requests …" | PARTIAL | CAPTURED | SenderRules.client_stops_after_received_close + Response.conn_ok CClose / RStream.RSClose. |
| 9110-6 | 2.4 | MUST | "A recipient MUST interpret a received protocol element according to the …" | MISCLASSIFIED | RESOLVED | Now 范围外 (一般性的一致性声明); no longer claimed. |
| 9110-42 | 5.6.1.1 | MUST NOT | "In any production that uses the list construct, a sender MUST NOT generate …" | NOT CAPTURED | PARTIAL | SenderRules.join_list / join_list_elems is a witness only for 'plain' elements (no SP/HTAB, DQUOTE or comma), so not for quoted-string or parameter elements. H1Ser.field_ok / ser_ok / rser_ok still accept 'Connection: , close': a MUST NOT that is checkable on the message is still admitted by the sender predicates. |
| 9110-45 | 5.6.3 | SHOULD | "For protocol elements where optional whitespace is preferred to improve …" | PARTIAL | PARTIAL | Unchanged: field_ok fixes OWS around the value and join_list uses ', '. OWS inside lists and parameters is still unconstrained. |
| 9110-47 | 5.6.3 | MAY | "Any content known to be defined as OWS or RWS MAY be replaced with a single SP …" | PARTIAL | PARTIAL | Unchanged: no definition replaces OWS/RWS by SP (only SpRun.sq for SP runs). |
| 9110-51 | 5.6.4 | MUST | "Recipients that process the value of a quoted-string MUST handle a quoted-pair …" | PARTIAL | CAPTURED | Cache.unquote / unesc turn quoted-pairs into the octet for Cache-Control arguments (incl. qualified no-cache/private names), and Bytes.split_list respects escapes. The other quoted-strings the model reads are discarded (chunk-ext, transfer-parameter) or cannot contain quoted-pairs (entity-tag). |
| 9110-52 | 5.6.4 | SHOULD NOT | "A sender SHOULD NOT generate a quoted-pair in a quoted-string except where …" | NOT CAPTURED | CAPTURED | SenderRules.quote_string / escape_minimal (qp_needed). SHOULD-level generator; ser_ok stays permissive. |
| 9110-53 | 5.6.4 | SHOULD NOT | "A sender SHOULD NOT generate a quoted-pair in a comment except where necessary …" | NOT CAPTURED | CAPTURED | SenderRules.quote_comment / quote_comment_minimal. |
| 9110-61 | 6.2 | MAY | "A client MAY send a lower request version if it is known that the server …" | MISCLASSIFIED | RESOLVED | Now 范围外 (协议降级); no longer claimed. |
| 9110-79 | 7.2 | SHOULD | "A user agent that sends Host SHOULD send it as the first field in the header …" | PARTIAL | CAPTURED | SenderRules.host_first / host_first_first, host_first_values. SHOULD-level; client_ok does not require it. |
| 9110-93 | 7.6.3 | MUST | "A proxy MUST send an appropriate Via header field, as described below, in each …" | PARTIAL | CAPTURED | H1Ser.via_value (req_version) in fwd_fields; RSer.rfwd_fields (rsp_version). The received protocol is no longer hard-coded 1.1. |
| 9110-94 | 7.6.3 | MUST | "An HTTP-to-HTTP gateway MUST send an appropriate Via header field in each …" | PARTIAL | CAPTURED | Same (H1Ser.fwd_fields); gateways and proxies share fwd. |
| 9110-97 | 7.6.3 | MAY | "A sender MAY generate comments to identify the software of each recipient, …" | NOT CAPTURED | NOT CAPTURED | Unchanged: Via received-by/comment syntax is not modelled (ps arbitrary bytes). |
| 9110-98 | 7.6.3 | MAY | "However, comments in Via are optional, and a recipient MAY remove them prior to …" | NOT CAPTURED | NOT CAPTURED | Unchanged: fwd_fields keeps received Via lines verbatim; no comment removal. |
| 9110-101 | 7.6.3 | MAY | "An intermediary MAY combine an ordered subsequence of Via header field list …" | NOT CAPTURED | NOT CAPTURED | Unchanged: no Via combining. |
| 9110-113 | 7.8 | MUST | "A server that sends a 101 (Switching Protocols) response MUST send an Upgrade …" | PARTIAL | PARTIAL | Unchanged: Server.one_ok requires an Upgrade on 101; the layer-ascending order is not modelled. |
| 9110-119 | 7.8 | MUST | "A sender of Upgrade MUST also send an "Upgrade" connection option in the …" | PARTIAL | CAPTURED | Client.client_ok now requires 'upgrade' in Connection when Upgrade is sent; servers (Server.one_ok) and LastHop.rfwd_up as before. |
| 9110-133 | 8.6 | SHOULD | "A user agent SHOULD send Content-Length in a request when the method defines a …" | PARTIAL | CAPTURED | SenderRules.ua_cl / ua_cl_matches (POST/PUT always get a Content-Length, even an empty one). |
| 9110-134 | 8.6 | SHOULD NOT | "A user agent SHOULD NOT send a Content-Length header field when the request …" | NOT CAPTURED | CAPTURED | SenderRules.ua_no_cl_without_content. SHOULD NOT, generator; H1Ser.cl_ok still accepts 'Content-Length: 0' on GET. |
| 9110-135 | 8.6 | MAY | "A server MAY send a Content-Length header field in a response to a HEAD request …" | PARTIAL | PARTIAL | RSer.rframe_ok now requires cl_fwd_ok (valid syntax, at most one) on bodiless responses. The MUST NOT (value = the GET length) is still unconstrained. |
| 9110-136 | 8.6 | MAY | "A server MAY send a Content-Length header field in a 304 (Not Modified) …" | PARTIAL | PARTIAL | Same as 135 for 304 (value = the 200 length) is unconstrained. |
| 9110-142 | 8.6 | MUST NOT | "Likewise, a sender MUST NOT forward a message with a Content-Length header …" | PARTIAL | CAPTURED | RSer.rframe_ok → cl_fwd_ok in rser_ok; rfwd_frame_ok/rser_ok of rfwd need cl_fwd_ok, so an invalid Content-Length on HEAD/304 is not forwarded. |
| 9110-188 | 9.3.6 | MUST | "A server MUST reject a CONNECT request that targets an empty or invalid port …" | PARTIAL | CAPTURED | Spec.port_ok (1..65535) in Spec.target_ok. Oracle: CONNECT a:99999999 → 400, a:65536 → 400, a:65535 → ACCEPT. |
| 9110-326 | 15.2 | MUST | "A proxy MUST forward 1xx responses unless the proxy itself requested the …" | NOT CAPTURED | NOT CAPTURED | Unchanged: no proxy exchange relation obliges forwarding of 1xx. |

## Captured rows (traceability)

### RFC 9111

- #2 → Cache.delta, Cache.delta_le
- #5 → Cache.stored_fields
- #14 → CacheMore.may_store_incomplete, CacheMore.true_piece
- #15 → CacheMore.may_store_incomplete
- #17 → Client206.combine
- #19 → CacheMore.piece_answer, CacheMore.piece_answer_206
- #20 → Client206.combinable, Client206.combine_true
- #21 → Client206.combined_fields, Client206.combined_fields_newer
- #22 → Cache.may_store, Cache.shared_authorization
- #24 → Cache.serve_fields, Cache.serve_one_age
- #26 → CacheMore.select
- #27 → Cache.needs_validation, Cache.no_clock_validates
- #28 → Cache.vary_match, Cache.vary_star_never
- #31 → Cache.cache_date, Cache.date_case_insensitive
- #33 → Conditional.http_date
- #34 → Conditional.imf_fixdate, Cache.invalid_expires_expired
- #35 → Cache.lifetime
- #36 → Cache.explicit, Cache.explicit_no_heuristic
- #37 → Cache.corrected_initial_age
- #39 → Cache.needs_validation
- #40 → Cache.stale_ok, Cache.stale_served_only_if_allowed
- #42 → CacheMore.validation_fields, CacheMore.validation_sends_lm
- #43 → CacheMore.validation_fields
- #44 → CacheMore.cache_eval
- #45 → CacheMore.cache_conds, CacheMore.cache_only_inm_ims
- #46 → CacheMore.stored_rep, CacheMore.cache_date_for_missing_lm
- #47 → CacheMore.inm_union
- #49 → CacheMore.after_304, CacheMore.after_304_not_listed, Cache.update_fields
- #51 → Cache.may_store
- #52 → CacheMore.update_targets, CacheMore.update_targets_strong
- #54 → CacheMore.head_update
- #55 → CacheMore.head_update, CacheMore.head_update_matches
- #56 → CacheMore.head_update, Cache.update_fields
- #57 → Cache.invalidates, Cache.unsafe_success_invalidates
- #58 → Cache.invalidates_other
- #59 → Cache.no_cross_origin_invalidation
- #60 → Cache.age_value
- #61 → Cache.age_value
- #62 → CacheMore.fwd_keeps_cache_control, CacheMore.rfwd_keeps_cache_control
- #64 → CacheMore.render_dir, CacheMore.render_delta_token [G]
- #65 → CacheMore.render_dir, CacheMore.render_delta_token [G]
- #66 → CacheMore.render_dir, CacheMore.render_delta_token [G]
- #67 → Cache.may_store, Cache.no_store_not_stored
- #69 → Cache.reuse
- #70 → Cache.cc_view
- #71 → CacheMore.render_dir, CacheMore.render_delta_token [G]
- #72 → Cache.must_revalidate_no_stale
- #73 → Cache.disconnected_must_revalidate_504
- #74 → Cache.reuse
- #76 → Cache.resp_no_store, Cache.mu_ignores_no_store
- #77 → Cache.needs_validation, Cache.no_cache_validates
- #78 → Cache.qualified, Cache.serve_fields, Cache.no_cache_qualified_no_validation
- #79 → CacheMore.render_dir, CacheMore.render_list_quoted [G]
- #80 → Cache.may_store, Cache.no_store_not_stored
- #83 → Cache.private_blocks, Cache.private_not_shared
- #84 → Cache.may_store
- #85 → Cache.stored_fields, Cache.private_fields_not_stored
- #86 → CacheMore.render_dir, CacheMore.render_list_quoted [G]
- #87 → Cache.must_revalidate_no_stale
- #88 → Cache.may_store
- #89 → Cache.must_revalidate_no_stale
- #90 → CacheMore.render_dir, CacheMore.render_delta_token [G]
- #91 → Cache.unknown_directive_ignored
- #93 → Cache.invalid_expires_expired
- #94 → Cache.max_age_overrides_expires
- #95 → Cache.s_maxage_overrides

### RFC 9110 (new sections)

- #77 → Spec.target_ok
- #105 → H1Ser.fwd, Proxy.host_rewrite_target
- #106 → H1Ser.fwd, LastHop.origin_target
- #107 → H1Ser.fwd, RSer.rfwd
- #109 → H1Ser.fwd_fields, Client.fwd_end_to_end
- #150 → Origin.lm_gen, Origin.lm_not_after_date
- #151 → Origin.lm_gen
- #152 → Origin.lm_gen, Origin.lm_no_clock
- #153 → Origin.etag_gen, Origin.etag_gen_weak
- #167 → Cache.method_ok
- #168 → RSer.rframe_ok, Response.no_body
- #173 → Cache.method_ok
- #201 → Client.client_ok
- #202 → Server.server_ok
- #203 → Client.client_ok
- #208 → Server.one_ok, Server.no_1xx_to_http10
- #210 → Server.shape_ok
- #212 → Sender.on_expect, Sender.on_expect_immediate
- #214 → H1Ser.fwd_fields
- #225 → Client.client_ok, Sender.conn_gen
- #255 → RSer.rfwd_fields
- #256 → Cache.vary_match, Cache.vary_star_never
- #258 → Conditional.eval_pre, Conditional.im_false_fails, Conditional.precondition
- #259 → Conditional.eval_pre, Conditional.im_false_fails, Conditional.precondition
- #260 → Conditional.eval_pre, Conditional.im_false_fails, Conditional.precondition
- #261 → Conditional.eval_pre, Conditional.im_false_fails, Conditional.precondition
- #263 → Conditional.eval_pre
- #264 → Conditional.precondition, CacheMore.cache_only_inm_ims
- #265 → Conditional.step34
- #266 → CacheMore.validation_fields, CacheMore.inm_union
- #267 → Conditional.eval_pre, Conditional.not_modified_only_get
- #268 → Conditional.eval_pre, Conditional.not_modified_only_get
- #269 → Conditional.ims_ignored_with_inm
- #270 → Conditional.date_field, Conditional.ims_ignored_unless_get
- #271 → Conditional.dates_ignored_without_lm
- #272 → Conditional.http_date
- #273 → Conditional.ims_step, Origin.gen_304
- #274 → Conditional.ims_step, Origin.gen_304
- #275 → Conditional.ius_ignored_with_im
- #276 → Conditional.date_field
- #277 → Conditional.dates_ignored_without_lm
- #278 → Conditional.http_date
- #279 → Conditional.ius_step
- #280 → Conditional.ius_step
- #281 → Conditional.ius_step
- #283 → Conditional.eval_pre
- #284 → Conditional.precondition, CacheMore.cache_only_inm_ims
- #285 → Origin.client_if_range, Origin.if_range_needs_range [G]
- #286 → Conditional.ir_ignored_without_range
- #287 → Range.range_decision
- #288 → Origin.if_range_never_weak [G]
- #290 → Conditional.step5, Conditional.if_range_true, Range.range_decision
- #291 → Conditional.step5, Conditional.if_range_true, Range.range_decision
- #292 → Conditional.step5, Conditional.if_range_true, Range.range_decision
- #293 → Conditional.precondition, H1Ser.fwd
- #294 → Conditional.precondition, H1Ser.fwd
- #295 → Conditional.precondition, H1Ser.fwd
- #296 → Conditional.preconditions_not_for_connect
- #297 → Conditional.eval_pre
- #298 → Range.range_decision
- #299 → Range.read_pos, Bytes.decimal_value
- #300 → Range.range_decision
- #301 → Range.range_ignored_unless_get
- #302 → Range.range_unknown_unit_ignored
- #305 → Sender.client_ranges, Sender.client_ranges_gapped [G]
- #306 → Range.range_decision
- #307 → Sender.client_ranges_gapped [G]
- #308 → Range.range_decision, Range.partial_ranges_in_bounds
- #309 → Range.range_decision, Range.partial_ranges_in_bounds
- #310 → Sender.client_ranges
- #312 → Origin.accept_ranges
- #314 → Origin.recombine_ok
- #315 → RSer.rfwd
- #316 → Origin.request_content_range, Origin.content_range_ignored_unless_put
- #317 → Range.content_range
- #318 → Origin.recombine_ok, Origin.recombine_valid, Range.parse_content_range, Client206.client_part
- #320 → Origin.request_content_range
- #321 → Response.interim, Response.no_body
- #322 → Response.interim, Response.no_body
- #329 → Server.one_ok
- #331 → Origin.base_206, Origin.resp_206
- #332 → Origin.base_206, Origin.resp_206
- #333 → Origin.base_206, Origin.resp_206
- #334 → Origin.single_part_206
- #335 → Origin.resp_206, Origin.multipart_body
- #336 → Origin.multipart_no_header_cr
- #337 → Origin.part_has_content_range
- #338 → Origin.part_fields, Origin.part_has_content_type
- #340 → Range.range_decision, Origin.resp_206
- #342 → Sender.client_single_range
- #343 → Range.partial_order
- #345 → Client206.combinable, Client206.combine_true
- #346 → Client206.combined_fields, Client206.combined_fields_newer
- #347 → Client206.combined_kind, Client206.complete_length
- #348 → Client206.combined_kind
- #362 → Origin.gen_304, Origin.gen_304_keeps
- #363 → Origin.gen_304, Origin.gen_304_drops
- #364 → CacheMore.after_304, RSer.rfwd
- #391 → Server.one_ok

### (3) rows now captured

- 9112 #22 → Client206.host_field, Client206.host_empty_without_authority
- 9112 #24 → SenderRules.request_target, SenderRules.origin_target_form, Client.client_ok
- 9112 #26 → SenderRules.request_target, SenderRules.proxy_target_form
- 9112 #33 → SenderRules.server_wide_options_target
- 9112 #41 → Response.RAllowed, RRole.proxy_must_strip, RSer.rfwd, RSer.rser_ok
- 9112 #45 → Response.RAllowed, RRole.ua_must_unfold
- 9112 #79 → Spec.Profile, Spec.B_chunked
- 9112 #89 → Client.client_ok, Spec.coding_name
- 9112 #97 → SenderRules.client_prep, SenderRules.client_nonpersistent_close
- 9112 #98 → SenderRules.serve, SenderRules.serve_nonpersistent_close
- 9112 #99 → SenderRules.client_may_send
- 9112 #116 → SenderRules.serve, SenderRules.serve_stop_close
- 9112 #119 → SenderRules.ends_here
- 9112 #121 → SenderRules.serve_nothing_after_close
- 9112 #122 → SenderRules.serve_nothing_after_close, SenderRules.serve_prefix
- 9112 #123 → SenderRules.client_stops_after_received_close, Response.conn_ok, RStream.RSClose
- 9110 #51 → Cache.unquote, Bytes.split_list
- 9110 #52 → SenderRules.quote_string, SenderRules.escape_minimal
- 9110 #53 → SenderRules.quote_comment, SenderRules.quote_comment_minimal
- 9110 #79 → SenderRules.host_first, SenderRules.host_first_first
- 9110 #93 → H1Ser.via_value, RSer.rfwd_fields
- 9110 #94 → H1Ser.fwd_fields
- 9110 #119 → Client.client_ok, Server.one_ok, LastHop.rfwd_up
- 9110 #133 → SenderRules.ua_cl, SenderRules.ua_cl_matches
- 9110 #134 → SenderRules.ua_no_cl_without_content, H1Ser.cl_ok
- 9110 #142 → RSer.rframe_ok, RSer.rser_ok
- 9110 #188 → Spec.port_ok, Spec.target_ok
