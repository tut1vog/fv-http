# HTTP/3 service acceptance sample

Run `python3 -B experiments/hf-viii/streams/test_accept_h3.py -v` from the repository root.
The evaluator consulted the local RFC 9114 and RFC 9204 XML texts and used
hand-encoded frames and QPACK static indexes independently of the role codecs.
The fixtures feed ServiceClient, ServiceServer and both legs of ServiceProxy.
Two call observers inspect the fields actually passed into the origin application
and shared cache. Other checks use returned events, replies and scoped API errors.

## Initial evaluation before repairs

Five test methods exposed eight failing subcases in two methods. These are
implementation defects with guidance already present in the formal package.

* RFC 9114 §4.2.1 and HFH3Fields.cookie_export for OtherContext require one
  value when exporting multiple Cookie lines. The server application, client
  reply and gateway cache each received two values. The HTTP/1.1 forwarding
  check already produced the correct single value `a=1; b=2`. The client
  fixture deliberately uses the generic field-section rule on a response.
* RFC 9204 §§4.1.1 and 7.4, HFQpackWire.oversize and HFQpackAudit.numeric_overflow
  distinguish over-limit integers by their location. All four receiving
  paths decoded a positive Delta Base of 2^61 but classified a value above
  their nine continuation-octet limit as a connection failure on request
  stream 0. It requires stream-scoped QPACK_DECOMPRESSION_FAILED. The client
  additionally reported a decoder-stream error on an encoder instruction.
  Malformed static references and negative Base correctly failed the connection
  in the separate controls. The upper limit is an implementation choice.

The other initial checks passed. These include first and repeated SETTINGS,
reserved identifiers, malformed SETTINGS payloads, increasing GOAWAY,
fragmented stream headers, unknown and critical stream handling, frame
ordering, clean truncation, uppercase field names and a Content-Length mismatch
(RFC 9114 §§4.1–4.3, 5.2, 6–7, 9 and RFC 9204 §§3.1, 4.2, 4.5).
The tests assert the required outcomes directly so subsequent runs can verify repairs.

## Limits

This sample covers established QUIC channels for one HTTPS authority, no
push credit, zero dynamic capacity and the service's buffered transactions.
It does not assess TLS or QUIC establishment and flow control, resumption,
dynamic QPACK, successful tunnels, negotiated extensions or all possible
stream interleavings. The cancellation, drain and service suites exercise
additional scenarios separately. No missing formal rule was needed to
explain the eight observed failures. Passing this sample alone cannot
establish HF-L3 or full RFC conformance.

## Re-evaluation

All five methods passed after repair, including the eight subcases above. The application boundary now receives one Cookie value and the error on an oversized instruction is attributed to its actual instruction stream. RFC 9114 §8 permits escalation under certain circumstances. The test of integer overflow checks these roles' chosen stream-level handling of request errors. It does not remove the escalation option from HF.
