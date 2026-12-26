# Independent CONNECT assessment

I used the handoff interface and the supplied RFC 9110, 9112, 9113 and 9114 XML and errata. I interacted with the three roles only through their public methods. No live I/O, implementation inspection, formal bundle or other test material entered this review.

Run `python3 -B test_assess.py` from the handoff directory. The expanded retest passed **246/246** and the optional run returned **0/255 flagged**. Before adding 80 length probes, the corresponding counts were 166 and 175 with zero flagged. The earlier run returned 1 with **160 of 166 probes passing**. Each combination of inputs counts separately. Six failures reproduced one problem. The runner reports exceptions by type and arguments only. Use `--observe` to include exploratory traces and nine additional early-data probes. A nonzero exit flags cases for review. Counts measure these examples only.

## Length retest after the handoff update

The 80 added probes vary the receiving version (2 or 3), request or successful response, direct endpoint or proxy with each possible peer version, and DATA totals of 0, 1, 3, 4 and 4097 octets. Each input has one syntactically valid content-length of 3. The stream stays open at the end of the headers. Empty DATA and split payloads are included. All cases delivered the original bytes and FIN in order. The server opened on the request and emitted no length. The client opened on 200. The proxy omitted the length in both directions, including on translation to HTTP/1.1. No sample treated 3 as a tunnel byte limit or checked equality at FIN.

* Request generation and acceptance differ. Under RFC 9110 §§8.6 and 9.3.6, CONNECT has no request content and a user agent SHOULD NOT send Content-Length in this situation. RFC 9113 §8.1.1 expressly exempts no-content messages from the DATA sum check. RFC 9114 §4.1.2 applies that check to messages defined as having content when the field is present. Neither makes a length mismatch alone a mandatory stream error for this CONNECT request. Accepting and removing the field is a tested policy, not a requirement to accept every request. RFC 9110 §8.6 prohibits forwarding a known incorrect length. Removal also avoids introducing HTTP/1.1 request framing under RFC 9112 §6.3.
* For 2xx CONNECT the sender MUST NOT send the length and the client MUST ignore it (RFC 9110 §§6.4.1, 8.6 and 9.3.6). General no-content exceptions in the version specifications do not grant permission to generate this field on successful CONNECT. Tunnel DATA represents TCP bytes under RFC 9113 §8.5 and RFC 9114 §4.4. Its total is independent of this field. The finite examples exercise both sides of the declared value and do not prove all lengths.
* This reading does not extend to ordinary content-bearing refusals, invalid field syntax or HTTP/1.1 request framing.

## Forwarding failure on the earlier run, resolved on retest

After an ordinary request to Proxy(d, 1), supply this upstream wire event as one packet or byte by byte.

```
b'HTTP/1.1 403 Test\r\ntransfer-encoding: chunked\r\n\r\n4\r\ndeny\r\n0\r\n\r\n'
```

For each downstream version the proxy returned 502 with zero length and FIN, and sent upstream reset. A 403 with Content-Length 4 and the same bytes passed for all nine pairs. Under RFC 9110 §9.3.6 a refusal stays in HTTP message mode. RFC 9112 §§6.1, 6.3 and 7.1 require support for decoding chunked framing. The probe expects the forwarding service to preserve the 403 and payload, allowing different downstream framing. The earlier behavior failed that expectation. On retest all six variants preserved 403 and deny. The trace cannot distinguish a decoder limitation from a subsequent policy decision.

## Other observations and boundaries

* With HTTP/1.1 request Content-Length 1 and the byte Z immediately after the blank line, Server(1) initially returned 200 and delivered open then data Z. Proxy(1,2) rejected the same input with 400 and FIN. RFC 9112 §6.3 gives that byte a request framing role. The successful CONNECT length exception applies to the response. RFC 9110 §9.3.6 gives CONNECT requests no content. Treating the declared request byte as tunnel data raises a boundary concern. On retest Server(1) returned 400 and FIN with no application delivery. Rejecting positive lengths before opening is one possible policy. These sections do not mandate a specific rejection status here.
* Before an upstream answer, downstream HTTP/1.1 octets were held until 200. Initially, for all upstream versions, downstream HTTP/2 or HTTP/3 DATA at the same point caused a stream PROTOCOL_ERROR or H3_MESSAGE_ERROR respectively. RFC 9113 §8.5 and RFC 9114 §4.4 describe mapping DATA to TCP. Neither explicitly classifies early DATA alone as malformed. On retest all nine pairs held the bytes until 200 and then forwarded them once. This trace goes beyond the harness application's wait-for-open rule.
* Proxy(1,1) relayed a downstream FIN upstream and continued relaying reverse data. RFC 9110 §9.3.6 requires attempting outstanding delivery and closing both connections on detection of closure. The interface exposes directional FIN, so a single FIN does not establish detection of full closure. RFC 9114 §4.4 explicitly permits half closure. Client(2) surfaced a peer FIN to the application without immediately emitting FIN. RFC 9113 §8.5 expects a client END_STREAM in reply but does not require an immediate automatic reply. The application can still participate.
* The reset probes check observable cancellation. The generic reset event cannot demonstrate the serialized HTTP/2 or HTTP/3 error code. Exceptions permit checking scope and code when raised. This interface also cannot atomically observe both an exception and returned cleanup events.

## Passing samples

All nine version pairs established a tunnel, relayed binary bytes resembling a second HTTP response in both directions, and propagated refusals. Request, 103 and successful response probes checked Via history and received version, unknown field preservation and removal of Connection-nominated fields (RFC 9110 §§5.1, 7.6.1, 7.6.3, 15.2). FIN and reset crossed each pair in both directions.

The client accepted 100 then 103 then 299, ignored successful response Content-Length, and treated HTTP/1.1 bytes following a successful Transfer-Encoding response as opaque. The proxy preserved bytes coalesced with a successful HTTP/1.1 header section. The server rejected invalid ports, refused an alternate target, and returned 400 for the sampled HTTP/1.1 Host and colon errors (RFC 9112 §§3.2, 5.1).

The multiplexed fixtures checked selected malformed pseudo-fields, invalid regular fields, connection-specific fields and forbidden post-success HEADERS. HTTP/3 also ignored unknown frames and reported connection H3_FRAME_UNEXPECTED on prohibited promises and DATA before request headers (RFC 9113 §§8.1–8.5 and RFC 9114 §§4.1–4.4, 7.2.5, 9). Successful response length handling does not waive independent HTTP/2 and HTTP/3 connection-specific field prohibitions.
