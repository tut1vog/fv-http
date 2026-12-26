# HTTP/2 Service acceptance review

Run `python3 -B -m unittest test_accept_h2` from this directory. The six tests use byte fixtures through the public Service API. The evaluator consulted the supplied RFC 9113 XML and RFC 7541 text independently of the role authors. No HTTP library, role codec or external connection supplies the expected outcomes.

## Initial findings before repair

* ServiceServer(2) sent RST_STREAM with code 6 for a zero-length PRIORITY on idle stream 1. RFC 9113 §§6.3–6.4 require a stream FRAME_SIZE_ERROR and forbid sending RST_STREAM on an idle stream. The test uses the scoped exception permitted by INTERFACE.md. HFH2Envelope.priority_size, HFH2State.advance and HFH2State.reset_idle already describe both constraints. This is an implementation error in translating the diagnostic to a wire action.
* ServiceProxy(2,1) raised a connection PROTOCOL_ERROR for a positive WINDOW_UPDATE on stream 1 after the client opened stream 3 first. RFC 9113 §§5.1.1 and 6.9 close skipped identifiers and permit a late update on a closed stream. HFH2State.skipped and HFH2StateErrors.late_update cover this distinction. The gateway tracked explicit closures only. The test also checks that a higher idle identifier still fails.

Both cases failed on the initial run. The tests retain the required outcomes for re-evaluation. Neither finding establishes a missing formal rule.

## Other evidence and limits

The initial run passed the remaining four methods. A PING cannot interrupt a field block (§§4.3, 6.10). On the client, a late fragmented block following a local reset updates the dynamic table for another stream (§5.1), and a following NO_ERROR reset preserves its completed response (§8.1). Index zero, a misplaced size update and excessive Huffman padding produce connection compression errors (RFC 7541 §§5.2, 6.1, 6.3 and RFC 9113 §4.3). The gateway joins two Cookie fields with semicolon and space when translating to HTTP/1.1 (§8.2.3).

This is a targeted review of the secure single-origin application. It supplements the existing flow, drain, authority and integrated service suites. It does not establish all mandatory behavior across every stream state, simultaneous fault, field grammar, HPACK sequence or gateway mapping. Transport negotiation, push service, tunnels, resource exhaustion and production scheduling were outside these probes. Passing these cases alone cannot establish HF-L3.

## Re-evaluation

Seven methods passed after repair, including a new observer for the origin, client and cache Cookie boundary. The idle-stream test allows connection escalation under §5.4.1 as well as a scoped stream diagnostic. It checks scope as a standalone token to avoid mistaking the stream identifier in a connection diagnostic for stream scope. Neither path sends a forbidden idle reset. The gateway now accepts late positive credit on a skipped stream and still rejects it on a higher idle stream.
