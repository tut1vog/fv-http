# Client A

I used only the handoff interface and the supplied formal declarations. This is a handwritten implementation for one in-memory exchange. Call start once. No connection setup or transport state machine is included.

## Decisions and sources

* H1Ser.ser, Grammar.tchar, field_line_rest, Response.SL_strict, strict_ua, interim_up, RB_tunnel and HFDirectTunnel informed the HTTP/1 path. I accept HTTP/1.x with a single minor digit, require CRLF and both status separators, and treat folded lines as continuations. No upgrade was offered, so 101 is interim. The first 2xx opens even for 204. Length and transfer fields do not frame tunnel data. The entire suffix follows open immediately.
* HFH2Fields.valid, classic, te_ok, HFH2Message.informational, closing, match_content, reaction and HFH2Tunnel.established, connected, duplex guide HTTP/2. HFH3Fields.layout and response_control, HFH3Message.final_message, HFH3Frames.step, HFH3Lifecycle.detected and HFH3TunnelEx guide HTTP/3. I reject malformed fields, require one leading status, and distinguish HTTP/3 sequence errors from message errors. Unknown HTTP/3 frames are ignored. Promises are allowed before switching and on refusals. Both versions forbid 101.
* HFStatus.recv_class treats an out-of-range status as a server error. For three decimal digits outside 100–599 I report the raw refusal on versions 1 and 2. HTTP/3 explicitly bounds the received status. I chose rejection of invalid refusal lengths on version 2 even where HFGiven.Announces provides no numeric constraint. Equal numeric repetitions are accepted following Spec.cl_elems and HFH3Message.declared.
* I forward clean finishes independently in either direction, preserving reverse data, and propagate reset once. HFSwitch.TStep describes relay shutdown, while this endpoint has no external TCP socket. Empty data has no application effect. I assume application sends and clean finishes occur after open.

## Limits and gaps

The interface does not fix exact string mappings for formal error constructors or HTTP/1 errors. I used PROTOCOL_ERROR for HTTP/1 connection and HTTP/2 stream failures, H3_MESSAGE_ERROR for HTTP/3 stream failures and H3_FRAME_UNEXPECTED for HTTP/3 sequence failures. A reset carries no reason. The interface cannot express simultaneous output and a raised exception. A final refusal ends the request direction with fin. For HTTP/1 I abandon the response body immediately, without validating its framing or trailers, since there is no reuse or body consumer. For versions 2 and 3 I discard refusal content while checking lengths and trailer placement. A later error cannot retract the refusal. I apply generic field syntax and tunnel-specific checks, without general field semantics. HTTP/1 waits for the complete head or fin before diagnosing malformed input. No local size or time limit was specified.

## In-memory checks

Exercised 352 fragment sizes for successive 101, 103 and 204 responses with misleading length and transfer fields and all 256 byte values. Checked every single split of a folded head with binary suffix, and malformed field lines. For both framed versions checked interim and successful replies, reverse data after a finish, repeated refusal lengths, trailers, missing content, invalid status, duplicate pseudo-fields, forbidden TE, premature data and post-switch headers. Also exercised HTTP/3 promise before success and unknown frame after success. These are local examples only.

## Supplement review and retest

HFTranslateTunnel.sent_request, tunnel_request and nonzero_not_body, HFH2Message.connect_head and HFH3Message.request_size support the existing bodyless request without Content-Length or early fin. HFTranslateTunnel.sent_response constrains the sender. HFH3Message.final_message and HFH2Tunnel.established allow switching on a successful response without treating a received length as a tunnel boundary. HFTranslateTunnel.carries and HFH3Lifecycle.teardown preserve separate directions. I treat application fin as an explicit end of local input, with no further local bytes expected. No code changes were needed.

All 600 in-memory combinations passed across versions 1–3, every 200–299 status and both first-fin directions. Each case checked the exact initial request, opening on a response containing Content-Length 1, and six binary bytes followed by clean finish on the still-open direction.
