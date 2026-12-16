# Audit 3: re-check of every row audit 2 left open

Scope: every row that `requirements-audit-2.md` classed PARTIAL, NOT CAPTURED, MISCLASSIFIED or CAPTURED-G, re-checked against `main` after #142. The rows come from (1) and (2) of audit 2, its CAPTURED-G table, and the still-open rows of its re-check (3). For each row I read the current definitions and theorems named in the Evidence column.

Each row ends in exactly one of four states, and `scripts/rfc-reqs/classify.py` now records that state, so `docs/rfc-requirements.md` matches this file:

- **CAPTURED**: a theorem or a message-level predicate now enforces the row (已形式化).
- **CHOICE**: the row is a MAY or a permission, and the model takes one fixed, permitted option. The model is narrower than the RFC here, never wider (有意近似).
- **OUT OF SCOPE**: the row was misclassified (范围外, with the reason).
- **OPEN**: still not captured. It is tracked as 待做 with what is missing.

## Summary

| Source in audit 2 | Rows | CAPTURED | CHOICE | OUT OF SCOPE | OPEN |
| --- | --- | --- | --- | --- | --- |
| (1)+(2) RFC 9110 | 18 | 3 | 7 | 3 | 5 |
| (1)+(2) RFC 9111 | 16 | 8 | 1 | 1 | 6 |
| CAPTURED-G | 11 | 7 (+4 that stay generator-side) | 0 | 0 | 0 |
| (3) still open | 14 | 1 | 4 | 1 | 8 |

None of the OPEN rows touches message framing or smuggling. They are sender SHOULDs, cache bookkeeping, and proxy and client behaviour after a response.

## (1)+(2): RFC 9110

| Row | Audit 2 | Audit 3 | Evidence |
| --- | --- | --- | --- |
| 9110-9 | PARTIAL | CAPTURED | `AuditFixes.tunnel_not_stored`: a response to CONNECT and a 101 are never stored, so a cache holds nothing from a tunnel. |
| 9110-104 | NOT CAPTURED | CHOICE | The proxy never adds a domain (`H1Ser.fwd` keeps the target). This is permitted. |
| 9110-108 | MISCLASSIFIED | OUT OF SCOPE | Content transformation, the same as RFC 9111 #82. |
| 9110-148 | PARTIAL | OPEN | `Origin.lm_gen` computes the value, but no response predicate asks for Last-Modified. |
| 9110-154 | NOT CAPTURED | CHOICE | `RSer.rser_ok` writes no trailers. ETag in a trailer is a MAY. |
| 9110-155 | PARTIAL | OPEN | Same as 148, for ETag. |
| 9110-262, 282 | MISCLASSIFIED | OUT OF SCOPE | "Appears to have already been applied" is application semantics. |
| 9110-289 | PARTIAL | OPEN | `Client.if_range_ok` checks Range and weak tags. A date's strength needs the stored response's Date, which `client_ok` does not see. |
| 9110-303 | NOT CAPTURED | CHOICE | The proxy forwards Range unchanged. Dropping it is a MAY. |
| 9110-304 | PARTIAL | CHOICE | `Range.range_decision` always ignores an invalid Range. "Ignore or reject" is a MAY. |
| 9110-313 | NOT CAPTURED | CHOICE | Same as 154, for Accept-Ranges. |
| 9110-319, 388 | PARTIAL | CAPTURED | `AuditFixes.range_answer` combines the decision with the generators. `range_416_content_range`: every 416 carries `Content-Range: bytes */len`, and it reads back. `range_416_only_unsat`: a 416 comes only from an unsatisfiable range. |
| 9110-330, 344 | PARTIAL | OPEN | `Range.parse_content_range` now accepts `bytes 1-2/*` (`CRSatU`) and rejects `bytes 3-1/5`. That half is fixed. Still missing: no client reads multipart, and Content-Type is never inspected. |
| 9110-339 | NOT CAPTURED | CHOICE | The server never coalesces ranges. Coalescing is a MAY. |
| 9110-341 | NOT CAPTURED | CHOICE | One range is answered without multipart. Single-part multipart is a MAY. |

## (1)+(2): RFC 9111

| Row | Audit 2 | Audit 3 | Evidence |
| --- | --- | --- | --- |
| 9111-0 | PARTIAL | CAPTURED | `AuditFixes.tunnel_not_stored`. |
| 9111-4 | PARTIAL | CAPTURED | `Cache.not_modified_not_stored`. |
| 9111-11, 53 | PARTIAL | CAPTURED | `Cache.update_skips_excepted`, `update_keeps_length`. |
| 9111-16 | PARTIAL | CAPTURED | `Cache.partial_unknown_unit`: a 206 whose Content-Range is not understood is not stored. |
| 9111-18 | PARTIAL | CAPTURED | `CacheMore.piece_answer` answers only ranges the piece `covers` (`piece_answer_exact`). `partial_not_selected`: a stored 206 is never used as a whole response. |
| 9111-23 | PARTIAL | CAPTURED | `Cache.other_uri_not_served`. |
| 9111-25 | PARTIAL | CAPTURED | `Cache.unsafe_forwarded`: an unsafe method is always forwarded, even with only-if-cached. |
| 9111-30 | PARTIAL | OPEN | `CacheMore.select` does not prefer a response with a valid Vary (SHOULD). |
| 9111-32 | MISCLASSIFIED | OUT OF SCOPE | Clock resolution, the same as RFC 9110 #70. |
| 9111-38 | NOT CAPTURED | CHOICE | `corrected_initial_age` is always the larger of the two values. Using `corrected_age_value` alone is a MAY. |
| 9111-41 | PARTIAL | OPEN | `validation_fields` validates one stored response only. |
| 9111-48 | PARTIAL | OPEN | `stored` has no completeness flag, so an incomplete 200 cannot be left out of the If-None-Match union. |
| 9111-50 | NOT CAPTURED | OPEN | No relation says that a full response to a validation request is used for the answer. |
| 9111-75 | NOT CAPTURED | OPEN | No origin predicate requires no-store with must-understand (SHOULD). |
| 9111-96 | PARTIAL | OPEN | `origin_expires_ok` takes `expires_past` as an unchecked flag. |

## CAPTURED-G rows

| Row | Audit 3 | Evidence |
| --- | --- | --- |
| 9110-285, 288 | CAPTURED | `Client.client_ok` now includes `if_range_ok`: no If-Range without Range, and never a weak tag. The rule is checked on the message, not only in the generator. |
| 9110-305, 307 | CAPTURED (generator) | SHOULDs about how a client picks ranges (`Sender.client_ranges_gapped`). They describe a choice the client makes, so a generator is the right form. |
| 9111-64, 65, 66, 71, 90 | CAPTURED | `H1Ser.cc_delta_ok`, part of `sender_lists_ok`, is required by `client_ok` and by `Server.one_ok` (`one_ok_sender_lists`). Delta-seconds arguments must be bare digits. |
| 9111-79, 86 | CAPTURED (generator) | SHOULD NOT token form for field-name lists. Only `CacheMore.render_list_quoted` enforces it; message predicates still accept the token form. |

## (3): rows still open in audit 2

| Row | Audit 3 | Evidence |
| --- | --- | --- |
| 9112-44, 66 | OPEN | Discarding and closing are captured. The 502 a proxy sends downstream is not. |
| 9112-90 | OUT OF SCOPE | The servers in the model never apply a transfer coding, so ranking codings has no effect. |
| 9112-117 | OPEN | The MUST NOT on further requests is captured. "Close after reading the final response" is not. |
| 9110-42 | CAPTURED | `H1Ser.no_empty_elems` in `sender_lists_ok`, checked by `client_ok` and `one_ok`. |
| 9110-45 | OPEN | OWS inside lists and parameters is unconstrained (SHOULD). |
| 9110-47 | CHOICE | Recipients treat only SP runs as equivalent (`SpRun.sq`). Replacing other OWS is a MAY. |
| 9110-97, 98, 101 | CHOICE | Via is kept verbatim. Comments and combining are MAYs. |
| 9110-113 | OPEN | Upgrade layer order on 101. |
| 9110-135, 136 | OPEN | `RSer.cl_fwd_ok` checks syntax. The value (the length a GET, or a 200, would have) is unconstrained. |
| 9110-326 | OPEN | No proxy exchange relation forces 1xx forwarding. |

## Baseline after this audit

`docs/rfc-requirements.md`, regenerated by `scripts/rfc-reqs/build.sh` (the extraction is unchanged and reproduces byte for byte before the reclassification):

| RFC | Formalized | Formalized (generator) | Choice | Open | Implementation limit | Out of scope | Total |
| --- | --- | --- | --- | --- | --- | --- | --- |
| RFC 9112 | 90 | 6 | 0 | 3 | 3 | 31 | 133 |
| RFC 9110 | 190 | 4 | 11 | 10 | 7 | 190 | 412 |
| RFC 9111 | 74 | 0 | 1 | 6 | 0 | 16 | 97 |

The fall in "formalized" is the point of this audit. The earlier baseline counted as formalized 36 rows that audit 2 showed were only partly captured, permissions the model excludes, or misclassified. Every one of them now has an honest state.
