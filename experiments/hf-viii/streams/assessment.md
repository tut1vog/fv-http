# Independent stream assessment

Run `python3 -B -m unittest -v test_independent` from this directory. Inputs come from INTERFACE.md, the roles and their notes, and the local RFC text and errata. The tests call only the public transport interface. No external peer, network, shared codec or implementation test vectors are used.

## First H1 run before feedback

Ten methods ran. Five passed. Two assertions failed, and four unexpected exceptions occurred across three methods (both proxy directions raised). The following observations concern the initial snapshots only.

* Client sent TE without the TE connection option (RFC 9112 §7.4). An API can decline to advertise trailer handling. This client documents discarding trailers.
* A leading empty list element before chunked caused the client and both gateway receivers to reject a complete message. RFC 9112 §6.1 uses a list. RFC 9110 §5.6.1.2 requires receivers to ignore a reasonable number of empty members even though senders must avoid them.
* The gateway forwarded absolute OPTIONS with empty path and no query using / instead of * (RFC 9112 §3.2.4). It correctly decremented a positive Max-Forwards value.
* At Max-Forwards zero the gateway raised 400 for a valid request. RFC 9110 §7.6.2 requires a final recipient response. The check allows any final status and verifies that no request reaches the origin.

The H1 server passed bytewise chunk extensions, a trailer followed by another request, 100 before content, close, absolute target, HEAD framing and missing Host. Client clean versus abnormal close passed. Verified RFC 9112 erratum 8284 reinforces absolute-form precedence. Higher minor versions, optional transfer codecs and recovery beyond these samples remain outside this pass. These fixtures do not establish general conformance.

## Recheck and binary protocols

All ten initial H1 methods passed unchanged on recheck. The first binary run exposed one server error. After acknowledging SETTINGS_HEADER_TABLE_SIZE zero, the first HEADERS payload began with 00. RFC 9113 §4.3.1 initializes the encoder at 4096 and requires a size update here, even for a literal-only sender. The repaired sender begins that block with 20. The same check passed for the client and both gateway directions.

The following checks use handcrafted frames and independent expected bytes or application results.

* RFC 9113 §§4–6 and 8, RFC 7541 §§4–6 and Appendix C.6.1–2. Check fragmented setup, SETTINGS and PING acknowledgments, unknown frame handling, contiguous CONTINUATION, zero initial stream window and resumption, padded DATA credit, dynamic indexing, Huffman, table reduction and invalid index. The example response pair uses a 256-byte size update and reversed stream completion. The client preserves request identity and the gateway releases H1 results in request order.
* RFC 9114 §§4–7 and RFC 9204 §§3–4 and Appendix A. Check SETTINGS placement, prohibited parameters, duplicate SETTINGS frames, critical stream closure, unknown types, requests before control arrival, static references, a Huffman literal, trailers, encoder capacity and impossible insert counts. All roles select zero QPACK capacity. No positive dynamic QPACK capability is inferred. Relevant verified corrections reviewed include RFC 9114 errata 7014 and 7780 on path and GOAWAY and RFC 9113 erratum 7013 on empty DATA.
* Each of the nine gateway pairs exchanges concurrent GET, HEAD and POST with bytewise slicing and again with 69,120 binary octets in chunks of at most 4093. This crosses the initial HTTP/2 connection window in both directions where applicable. Separate fixtures combine 103, final 200 and an earlier reset on the two multiplexed origin protocols for all three client protocols. 502 is the gateway's selected local failure policy. A control test lets outstanding client work finish after GOAWAY. A separate client test rejects declared content that never arrived.

The expanded run exposed another boundary issue. When a complete H1 message with Connection: close arrives separately from a following empty FIN, the server and both gateway directions initially raised a closed-connection exception. Combined delivery succeeded. The interface expressly allows this segmentation. The regression compares delivered bytes for both schedules.

## Limits of this evidence

These are finite in-memory examples. The tests exercise data returned through the interface, with selected error names checked via ValueError. They do not establish complete error precedence, all stream and connection scopes, retry safety, late-frame handling, arbitrary interleaving, transport correctness, production resource use or full compliance. The matrix uses the same three participants and could conceal a shared mistake. Fixed wire fixtures reduce that risk for the named behaviors only. No cache or wall clock is available. Optional push, tunnels, upgrades and independent external implementations were not exercised.

Interim recheck of 27 methods after the server FIN change passed all except the two gateway subcases of test_separate_fin_after_close, pending gateway recheck.

## Final recheck after gateway FIN repair

All 27 test methods passed with no errors, failures or skips. A unittest result listener counted 75 successful subtests within those methods. That count includes 18 full exchanges across nine protocol pairs and two slicing schedules, six informational response and reset combinations, and three close-boundary checks. The server and both gateway directions delivered the same H1 bytes with combined and separate FIN. The test fixtures and assertions were unchanged for this recheck. No discrepancy remained in the exercised cases.

## SETTINGS follow-up

All three implementations originally rejected identifier 0. RFC 9114 §11.2.2 reserves it, but RFC 9113 §6.5.2 does not define an HTTP/2 setting at 0. EID 8999 is Reported in the source snapshot. The follow-up tests use the DefinedInH2 reading of §7.2.4.1. The formal specification also retains RegistryRow. These tests do not adjudicate the disputed reading.

The three roles separately received the stripped supplements pinned in reproduce.sh and used only their own code and the formal input. The independent test adds 20 subcases across the client, server and both proxy directions. A split SETTINGS containing a single 0 has no output and consumes the first SETTINGS slot. Each identifier from 2 through 5 triggers H3_SETTINGS_ERROR. All 28 methods passed, including the original 27.

## Flow control follow-up

The independent evaluator used RFC 9113 §§5.2 and 6.9 and the public transport interface. Five tests cover 22 subcases. They measure the selected implementations, including their decision to spend available credit immediately when unblocked. All four senders stop at three bytes, stay blocked through negative and zero balances despite a connection grant, acknowledge PING and resume when the low 31 bits of the stream grant supply the last byte. The exact maximum grant succeeds at zero. Overflow on stream zero is a connection fault. Overflow on stream 1 produces RST_STREAM with code 3 and leaves PING operational. Six concurrent round trips exercise independent hop accounting.

An initial overflow fixture let two senders finish the stream before the second grant. Discarding that late grant is permitted. The revised fixture exhausts connection credit at 65535 bytes, verifies the request-side grants before completing a large upload, then overflows the still-live stream with one update. The incomplete-response test now requires the client's actual stream reset with code 1 and no reply in place of the earlier exception. All three role-specific suites also pass.

A receive call represents one input batch. Copying into unbounded application storage counts as consumption. Neither backpressure nor actual peer visibility of updates can be reconstructed from this interface. The three roles check connection overdraw first. The tests do not infer a unique priority for simultaneous faults. None of the participants advertises a reduced local window in these runs. The separate in-flight allowances of §6.9.3 still apply to such a receiver.

## Authority follow-up

The client, origin and gateway independently revised target handling. The gateway identified an unresolved transition from an accepted HTTP/2 request with only Host to the stricter outgoing projection. The supplemental ingress relation resolves the target without changing the received field list. Its companion gateway relations model an independent configured origin and an equivalent spelling. The implementer rechecked these separately. This experiment does not assert that all gateways must rewrite the spelling.

Eight black-box tests cover empty and query-only paths across nine protocol pairs, mismatched and invalid Host on absolute targets, nominated Host, authority from a single field, default ports and unequal field values. The HTTP/2 negative check inspects a PROTOCOL_ERROR stream reset and the absence of forwarded bytes. An initial assertion expecting an exception missed that the stream failure was already handled on the wire. HTTP/3 uses the event API's exception path. The tests cover the selected normalization and routing decisions only.

A separate review found that neither the server nor the gateway rejected an unsupported CONNECT while the request stream remained open. Earlier tests had supplied the end signal. Both now return a single 501 after the complete request field section. The evaluator checks split headers, the continued absence of upstream traffic and no duplicate response at the eventual end across both server versions and six gateway pairs. The successful tunnel path belongs to the handoff experiment. Long-lived open receive halves and timeouts still require deployment policy.

Review also found that comparing parsed authorities alone can mask userinfo in Host. The supplementary forward relation was strengthened after distribution with checked_forward. The independent implementations already rejected the invalid form. The new negative fixture checks both versions and both recipients. No implementer is credited with having used that later lemma.

## Pipeline audit

The [three-request queue test](test_queue_review.py) covers both multiplexed upstream protocols, every completion permutation, and either no reset or one reset at each position. Each of the 48 schedules carries three informational responses. All successful final responses have the same status and length. The evaluator compares distinct content and ordered duplicate field values after each completion, including when no additional output should be visible yet. These tests exercise the gateway's local 502 policy. The formal ledger covers final releases and leaves interim ordering to the informational response rules.

## Clocked cache transactions

Three separate implementers received the [application contract](CACHE.md), the event interface, their own previous role files and the stripped 356-module tree from d0946f41. The proxy also had its own earlier cache. The store step in [reproduce.sh](reproduce.sh) checks the input manifest. See the [client](client-store-notes.md), [origin](server-store-notes.md) and [proxy](proxy-store-notes.md) decisions.

The [evaluator](test_store_review.py) runs three histories on three direct paths and nine gateway pairs, with original events and byte splits. All 72 histories passed. The observer records origin status codes without changing the replies. The roles exchange bytes and transport events only.

* Reads exercise private validation, shared hits, expiry at ten seconds, validation and subsequent reuse with Age 2.
* Writes exercise weak versus strong If-Match, a failed write, replacement, target invalidation, HEAD and weak or wildcard If-None-Match.
* With an unrelated client tag at expiry the direct origin returns 200. The gateway adds its own validator, receives 304 and supplies 200 with the stored bytes and updated Date. A conditional HEAD then obtains 304 with Age 1. The history ends with a failed wildcard exclusion and a successful wildcard requirement.

The evaluation follows RFC 9110 §§13 and 15.4.5 and RFC 9111 §§4–4.4. Cache selection, union, retention and local Via naming are choices of these roles. The assertions exercise those choices. One outstanding transaction, a fixed authority and one complete variant with no link delay leave concurrency, multiple representations and in-flight failures untested here.

### Wildcard follow-up

The former parser appended a separator to each field and then skipped all separators after a wildcard. This accepted both a trailing comma and an additional empty line. RFC 9110 §§13.1.1–2 give the wildcard its own grammar alternative. Ignoring empty list members applies to lists of entity-tags. The new parser accepts just the synthetic final separator after optional whitespace. The server participant received the two replacement conditional modules under store/supplement. The proxy participant used the four replacement modules for the [age review](../cache/assessment.md#age-after-validation).

All three direct origins, with byte splits, returned 412 for the two malformed If-Match cases, continued a GET with malformed If-None-Match, and accepted an actual matching tag surrounded by empty members. This tests consistency with the selected invalid-input behavior. It does not establish a mandatory recovery choice for every recipient.

## Civil clock follow-up

A separate implementer used only stripped definitions and the following application contract. An admitted GET, HEAD or PUT concerns an existing untagged representation with strong Last-Modified, bytes `abc`, and a 200 base response. A successful PUT returns `ok`, a 412 has empty content, and there is no duplicate write. The only range supplied is bytes=0-0. The decision interface receives full civil UTC time, modification metadata, method and ordered fields. It returns the selected validator, status and content. No HTTP or calendar libraries were used.

The [implementation](server_utc.py) and [notes](server-utc-notes.md) identified a missing link between the generated Last-Modified and conditional comparisons. HFOriginInstant.exchange now supplies that link for this policy. The implementer rechecked the new definition without code changes. [Six evaluator tests](test_utc_review.py) exercise both sides of the 2016 leap second, all three date forms, precedence, the fifty-year boundary and future metadata. They passed. This checks an application decision interface, separate from stream transport.

The [reproduction script](reproduce.sh) checks the 358-module initial review in civil/earlier/spec, the 360-module origin and cache review in civil/spec and the 362-module final cache package in civil/extended. The first working copy also had a stale proof in HFRegress. The implementer verified the corrected 358-module input. The only change to that proof was the witness for the modification time, with no change to the executable definitions.

## Trailer fields

Three independent implementers used the 362-module package plus their earlier role code and the [service contract](TRAILERS.md). Their decisions are recorded for the [client](client-trail-notes.md), [origin](server-trail-notes.md) and [proxy](proxy-trail-notes.md). The [seven evaluator tests](test_trail_review.py) follow RFC 9110 §§5.6.1, 6.5, 7.6.1 and 10.1.4, RFC 9112 §7.1, RFC 9113 §§6.2, 6.10 and 8.1 and RFC 9114 §4.1.

The path matrix has three direct and nine proxied paths. Each runs both whole events and byte splits. Each connection carries an empty POST, a binary POST with repeated tokens, a POST without trailers and a following GET. Independent fixtures defer the terminating empty line, final CONTINUATION or stream FIN. They check section order, field separation, H1 chunking, connection nominations and retention of an unrelated field by the client. The evaluator initially required lowercase HTTP/1 field names. That assertion now compares names case-insensitively and preserves the value bytes.

Two problems emerged in the proxy. It rejected a list with one empty member and offered TE trailers upstream while discarding unknown extensions. The first conflicted with the list reader. The second also exposed an ambiguity in the experiment's original discard instruction. A follow-up separated the endpoint's application view from the received section and made the proxy's forwarding scope explicit. The client now retains the whole received section, and the proxy declines the upstream offer while still announcing its own outgoing trailers.

The proxy independently reviewed the 363-module package with HFTrailerRelay. Its list normalization now has a separate specification from the original literal-copy rule. The new relation binds a response to the willingness indicated on the corresponding request. The test does not require arbitrary relays to support this extension, preserve every token without a promise, or use the chosen casing and spacing. It does not test a general field registry or concurrent application callbacks.

## Persistent service

The same three role contexts then combined their own earlier implementations under [one service contract](SESSION.md). The final input was civil/relay from reproduce.sh. This is a follow-up using prior role code. The [client](client-session-notes.md), [origin](server-session-notes.md) and [proxy](proxy-session-notes.md) use one transport per leg throughout each run. The proxy uses the shared cache only for /item.

The [independent evaluator](test_session_review.py) exercises 618 completed transactions in 30 sessions. Every path passed.

* Three direct versions and nine ordered gateway pairs each run a 17-request history twice, whole and byte-split. The observer checks content and status, request index, Date, validators, Content-Range, trailer visibility, private copy and upstream contact. The sequence interleaves a shared cache hit, a validation at expiry, a failed conditional PUT after a successful one, repeated tokens, an empty POST and a later GET. The leap second and following midnight yield different If-Range results. This gives 408 transactions.
* Six paths with HTTP/2 each run 35 transactions. The 17 echoed payloads carry 69,615 content bytes per direction on each traversed HTTP/2 connection, exceeding its initial connection credit. Between transfers the client validates /item. Each trace must finish with the correct trailers, and a hit must not consume a new upstream request. This gives 210 transactions.

These are deterministic serial event histories. Only one range shape, one authority and the supplied application are covered. This does not test concurrent mutation, real transport integration, general range selection or every cache and trailer combination. The application-specific adapters do not establish full role conformance.

## Orderly drain

The [clock-free interface](SHUTDOWN.md) extends the three base stream roles. All three participants used civil/relay from reproduce.sh and their own earlier source. See the [client](client-drain-notes.md), [origin](server-drain-notes.md) and [gateway](proxy-drain-notes.md) decisions. HFDrainQueue was added after distribution. It was not part of their input.

The [evaluator](test_drain_review.py) uses RFC 9113 §§6.8 and 8.7 and RFC 9114 §5.2. A completed request, an admitted POST missing its final byte and a request still in transit have different outcomes. The partial POST must remain eligible for a final response. The later stream receives no application processing. Further histories cover no admitted streams, equal and decreasing limits, and arrival of a reset before or after the final QUIC notice.

Across all six gateway pairs, four limits applied to three upstream streams give 24 cases. The evaluator feeds remaining successes in reverse order and checks one response per slot including an additional request after shutdown. Nine further histories connect all three roles and delay bytes sent before the first notice until after the origin sets its final bound. An early test driver delivered the SETTINGS acknowledgment before the client preface. It now delivers the client preface first on that direction.

The gateway's 502 policy and the origin's choice to reserve the largest legal HTTP/3 request identifier belong to these implementations. The evaluator does not infer processing below the limit, or assume the downstream must close. A generic reset alone gives no HTTP/3 rejection code in this event interface. Explicit transport error codes, time to final close and reconnection remain outside the experiment.

## Binary ranges

The [application](RANGES.md) uses the civil/ranges input reproduced by reproduce.sh. The [client](client-ranges-notes.md), [server](server-ranges-notes.md) and [proxy](proxy-ranges-notes.md) were developed in separate sessions. Only the proxy received civil/conflict. HFRelayPartial was written after distribution. The lack of a date-only validator for this tagged resource is an application assumption. The earlier /clock resource still exercises date-only If-Range.

The [independent evaluator](test_ranges_review.py) uses RFC 9110 §§6.6.1, 7.6.1, 13, 14, 15.3.7 and 15.5.17. Each of three direct and nine gateway paths runs 22 transactions with whole and byte-wise delivery, for 528 transactions. The evaluator compares both the client view and the raw content with independent slices and parses the MIME envelope using Python's email parser. Short separated ranges deliberately exercise multipart support. The application chooses not to coalesce. These are test inputs for the selected service, not a general efficiency recommendation. The server clips large positions, ignores unsatisfiable members among satisfiable ones, changes validators after a binary PUT and preserves the representation on failed writes.

The inherited SessionProxy failed 18 checks on /file. Fifteen conflicting H1 nominations allowed an upstream request after losing a present precondition. Three responses without Date reached a client without the required receipt date. HFRelayConflict joins the two obligations for a non-cache relay and shows the consequence when the intermediary cannot generate a nominated condition. The independent proxy now chooses local 400 and adds a missing Date at header receipt. Three controls retain a supplied Date. Six additional histories initially exposed an unusable 206 after hop removal. The revised proxy drains the message and returns a local 502, then accepts a subsequent intact 206. HFRelayPartial proves the loss of placement information under its stated assumptions. Neither status choice is imposed on all relays.

These checks cover the /file adapter. They do not establish missing-Date handling or conflicting nomination handling on unrelated routes. Only one authority and a constrained MIME service are exercised. The client does not reassemble cached intervals. Limits and integer policies are recorded by each role.

## QUIC cancellation

Three independent participants used [CANCEL.md](CANCEL.md) and their previous role code. Reproduce the successive anonymous inputs under civil/cancel, civil/signals and civil/stop. See the [client](client-cancel-notes.md), [server](server-cancel-notes.md) and [proxy](proxy-cancel-notes.md) logs. The evaluator read RFC 9114 §§4.1.1 and 8.1 and the [external QUIC state machine](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.5).

1. The first round distinguished reset, stop, codes and application progress. Implementers independently reported uncertainty about receiving one signal, both signals in either order, duplicates and racing FIN. The first review also found that comparing symbolic constructors alone did not exclude Other 267 after processing.
2. HFH3CancelWire checks the numeric code actually supplied by the transport. It records evidence on one request, proves duplicate and ordering properties, and requires a truthful peer history to infer lack of processing. The second server implementation took the post-event write flag as sufficient to omit RESET on STOP. HTTP-level cancellation alone could hide this error because both endpoints discard the exchange.
3. HFH3StopDelivery separates the externally reported send state and reset producer from the resulting HTTP view. The experiment has no automatic producer. A server with an open sender must therefore output RESET itself. On a lossless connection a sender already through FIN can defer it. All three participants received the revised package. The origin corrected its output, and the client and proxy checked their choices against it.

The [evaluator](test_cancel_review.py) runs 16 server abort histories with and without a gateway, delivered whole or fragmented, either ordering and both progress states. Other checks cover client cancellation, incomplete responses, an explicit count of transport resets, out-of-order requests with different stream numbers on each leg, and repeated individual codes. A forwarded request cannot be labeled unprocessed just because the next hop is no longer interested. The gateway chooses a local 502 on upstream cancellation. The client never automatically retries.

These tests assume a reliable delivery schedule with no loss callback, established connections and static QPACK. They do not simulate timer expiry, real QUIC retransmission, blocked dynamic references, or arbitration with simultaneous connection shutdown.

## Integrated service

Each participant used [SERVICE.md](SERVICE.md), their earlier sources and the civil/stop package. The client and gateway later received civil/status. The [client](client-service-notes.md), [origin](server-service-notes.md) and [gateway](proxy-service-notes.md) retain separate implementations. The evaluator uses [test_service_review.py](test_service_review.py) and the earlier session and binary assertions without restarting the channels.

The same entry points handle application state, framing, validation, trailers, ranges, multiplexed shutdown and QUIC cancellation. Three direct paths and nine ordered gateway pairs each execute 39 consecutive transactions under whole and byte-wise delivery. These 936 transactions repeat the earlier application sequences on the integrated roles. They are not 936 distinct requirements. Other histories check local cache availability after upstream shutdown, final response association, canceled validation, missing Date and conflicting conditions across all five routes.

### Canceled writes

RFC 9111 §4.4 triggers invalidation when the cache receives the status of an unsafe operation. An initial H3 to H1 run populated /item, sent POST and held the successful response. The client canceled, the gateway drained the H1 response, and the next read got a local 304 for the old tag. The client's copy remained alpha even though the origin had committed changed. A subsequent completed response on the canceled slot had been excluded from the cache callback.

HFCacheStatusDelivery separates the status received by a cache from delivery to the user and body completion. Its projection uses the original upstream exchange key. In the absence of insertion or revalidation, a later cancellation cannot make a surviving invalidated variant usable without validation. Before receipt, a gateway may independently evict an uncertain entry. Such eviction is a local policy. The private cache likewise distinguishes received status from a result observed only at the gateway.

Ten write histories exercise the direct path and the gateway before receipt, part way through the upstream response, and part way through client receipt where applicable. The successful status must invalidate a prior private copy when the client observed that status. The application must never see an incomplete reply as complete. All ten subsequent reads obtained the changed representation. Four separate validation histories retain the previous copy across safe cancellation.

Scope remains one verified authority and one mutable transaction at a time. Expectations about local 400, 502, eager eviction and dropping partial results describe the selected implementations. The harness supplies reliable established channels. Production TLS and QUIC, arbitrary interleavings of writes, and the full registered field and extension space have not been independently tested here.

## Independent service review

The three implementers received [the application clarification](ACCEPT.md) and the reproduced civil/status input. Separate evaluators consulted the pinned standards and inspected the service roles. They wrote [HTTP/1.1](accept-h1.md), [HTTP/2 and HPACK](accept-h2.md) and [HTTP/3 and QPACK](accept-h3.md) evaluations. The authors received failure descriptions, not the review tests or RFCs. The corrected code remains in the three service modules. The evaluation uses the event boundary, with external establishment and authentication of the channels.

The [common checks](test_accept_common.py) use RFC 9110 §§6.6.1, 10.1.1 and 13. The first run had 43 failing subcases. Eighteen proxy paths waited for a body while the client waited for 100. Twenty-four paths ignored a wildcard on an existing untagged representation. One 400 omitted Date. The gateway now forwards the request head without waiting for the body and the origin handles ordinary untagged resources and dates its errors. These fixes follow existing rules, including the distinct roles of a recipient and an intermediary. The application explicitly declares which operations select representations.

All 27 test methods in the three protocol suites and the common suite passed after repair. The additional [service runner](check_service.py) repeats 47 earlier regression methods against the integrated roles in a separate interpreter, including original wire fixtures, flow control, routing and response order. The authority checks accept either an explicitly scoped error in the historical service or a real 400 plus FIN with no upstream bytes. The integrated H1 checks separately require wire actions. Repeat all checks with scripts/check-hf-viii.sh.

The reviewers checked particular obligations and interactions. These counts are test methods, not percentages of all obligations.

### Cache and translation re-evaluation

The [cache evaluator](accept-cache.md) found a response selection error when an augmented If-None-Match list was combined with Range. RFC 9111 §4.3.2 requires generating 200 for the cache-only tag match. The corrected cache passed all six independent methods. In a separate [translation test](test_accept_translation.py), the gateway initially forwarded an upstream 204 or 304 after removing the forbidden trailer section. The 12 failing histories now report the upstream stream error and return an ordered local 502. Eighteen controls cover valid 200 trailers, empty 204 and 304 with representation length metadata across the same six paths. The 502 policy is local. The transport must reconcile HTTP/3 STOP requests with the actual receive state when FIN and trailers arrive together.

The final input civil/reviewed contains 372 modules. All three implementers reviewed the additions on top of civil/status. See the independent [condition and cache review](../../../docs/hf-independent-relay-status.md) and [cancellation and shutdown review](../../../docs/hf-independent-cancel.md). The reviewed package separates generic field combination from the exact-line policy, distinguishes server cancellation recommendations by direction, and attaches notice limits to actual history. The implementers retained their specific choices and rechecked the affected behavior.

### Closing informationals

A separate final reviewer found that a 103 carrying Connection close did not end the client connection and a coalesced 200 could still be delivered. The blind client and gateway repairs used the existing distinct close rules. The extra test in test_accept_h1.py retains the control where only the request carried close. The final reviewer reran all six acceptance suites (35 methods), the 47 integrated regression methods and a separate matrix of 344 deliveries covering informational codes 100, 102, 103 and 199. No later 200 reached the application in the closing cases. The gateway resolves both pending requests in order using its local error policy.
