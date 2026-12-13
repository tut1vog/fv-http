# HTTP Garden measurements vs current spec

80 payloads + 27 minimised fuzz findings, 5 real servers; spec from this tree, servers as recorded in data/versions.json.

| | strict | profile | closes | stricter | wider | other |
|---|---|---|---|---|---|---|
| payload | 332 | 28 | 4 | 13 | 23 | 0 |
| fuzz | 82 | 16 | 0 | 16 | 21 | 0 |
| nginx | 83 | 12 | 1 | 3 | 8 | 0 |
| go_stdlib | 85 | 11 | 0 | 3 | 8 | 0 |
| node_stdlib | 86 | 6 | 1 | 13 | 1 | 0 |
| hyper | 73 | 12 | 1 | 4 | 17 | 0 |
| gunicorn | 87 | 3 | 1 | 6 | 10 | 0 |

## Spec streams that changed since the archived run (fv-http@96adbd78)

- payload:te-param: was `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''`, now `(none)`
- fuzz:0: was `T 1 1.1 body=b''`, now `(none)`
- fuzz:1: was `T 1 1.1 body=b''`, now `(none)`
- fuzz:3: was `T / 1.1 body=b'abc' ; T 2 1.1 body=b''`, now `T / 1.1 body=b'abc'`
- fuzz:4: was `T / 1.1 body=b'abc' ; T 2 1.1 body=b''`, now `T / 1.1 body=b'abc'`
- fuzz:5: was `POST 1 1.1 body=b'abc'`, now `(none)`
- fuzz:6: was `POST 1 1.1 body=b'abc'`, now `(none)`
- fuzz:23: was `POST 1 1.1 body=b''`, now `(none)`
- fuzz:24: was `GET / 1.2 body=b'' ; GET / 1.1 body=b''`, now `GET / 1.2 body=b''`
- fuzz:26: was `GET / 1.1 body=b''`, now `(none)`

## Disagreements

Triage: allowed 2, impl 71 (impl = the server departs from the RFC; allowed = the server makes a choice the RFC permits but the spec does not model; spec = the spec departs from the RFC).


- **payload:http10-close** node_stdlib **stricter**: server `(none)` → 400; strict `GET /1 1.0 body=b''` (closed); lenient `GET /1 1.0 body=b''` (closed); bytes `474554202f3120485454502f312e300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: refuses the whole connection because bytes follow a closing request (llhttp "data after Connection: close"); RFC 9112 §9.6 only says the server stops reading after the response
- **payload:connection-close** node_stdlib **stricter**: server `(none)` → 400; strict `GET /1 1.1 body=b''` (closed); lenient `GET /1 1.1 body=b''` (closed); bytes `474554202f3120485454502f312e310d0a486f73743a20610d0a436f6e6e656374696f6e3a20636c6f73650d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: same as http10-close
- **payload:version-1.2** node_stdlib **stricter**: server `(none)` → 400; strict `GET /1 1.2 body=b'' ; GET /2 1.1 body=b''` (waiting); lenient `GET /1 1.2 body=b'' ; GET /2 1.1 body=b''` (waiting); bytes `474554202f3120485454502f312e320d0a486f73743a20610d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9110 §2.5 SHOULD process HTTP/1.2 as 1.1
- **payload:version-1.2** hyper **stricter**: server `(none)` → 400; strict `GET /1 1.2 body=b'' ; GET /2 1.1 body=b''` (waiting); lenient `GET /1 1.2 body=b'' ; GET /2 1.1 body=b''` (waiting); bytes `474554202f3120485454502f312e320d0a486f73743a20610d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9110 §2.5 SHOULD process HTTP/1.2 as 1.1
- **payload:method-weird** nginx **stricter**: server `(none)` → 400; strict `G!T /1 1.1 body=b'' ; GET /2 1.1 body=b''` (waiting); lenient `G!T /1 1.1 body=b'' ; GET /2 1.1 body=b''` (waiting); bytes `472154202f3120485454502f312e310d0a486f73743a20610d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: G!T is a token (RFC 9110 §9.1); 501 would be the RFC answer for an unknown method, not 400
- **payload:method-weird** node_stdlib **stricter**: server `(none)` → 400; strict `G!T /1 1.1 body=b'' ; GET /2 1.1 body=b''` (waiting); lenient `G!T /1 1.1 body=b'' ; GET /2 1.1 body=b''` (waiting); bytes `472154202f3120485454502f312e310d0a486f73743a20610d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: G!T is a token (RFC 9110 §9.1); 501 would be the RFC answer for an unknown method, not 400
- **payload:target-obs-text** nginx **wider**: server `GET /Ã¿ 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202fff20485454502f312e310d0a486f73743a20610d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: 0xFF is not allowed in request-target (RFC 9112 §3.2); 400 is a SHOULD (RFC 9112 §3), so accepting is a tolerated deviation the spec does not model
- **payload:target-obs-text** go_stdlib **wider**: server `GET /%FF 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202fff20485454502f312e310d0a486f73743a20610d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: 0xFF is not allowed in request-target (RFC 9112 §3.2); 400 is a SHOULD (RFC 9112 §3), so accepting is a tolerated deviation the spec does not model
- **payload:target-obs-text** gunicorn **wider**: server `GET /ÃÂ¿ 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202fff20485454502f312e310d0a486f73743a20610d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: 0xFF is not allowed in request-target (RFC 9112 §3.2); 400 is a SHOULD (RFC 9112 §3), so accepting is a tolerated deviation the spec does not model
- **payload:no-host-11** hyper **wider**: server `GET /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202f3120485454502f312e310d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9112 §3.2 MUST answer 400 to an HTTP/1.1 request without Host
- **payload:no-host-11** gunicorn **wider**: server `GET /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202f3120485454502f312e310d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9112 §3.2 MUST answer 400 to an HTTP/1.1 request without Host
- **payload:two-hosts** node_stdlib **wider**: server `GET /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202f3120485454502f312e310d0a486f73743a20610d0a486f73743a20620d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9112 §3.2 MUST answer 400 to more than one Host
- **payload:two-hosts** hyper **wider**: server `GET /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202f3120485454502f312e310d0a486f73743a20610d0a486f73743a20620d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9112 §3.2 MUST answer 400 to more than one Host
- **payload:two-hosts** gunicorn **wider**: server `GET /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202f3120485454502f312e310d0a486f73743a20610d0a486f73743a20620d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9112 §3.2 MUST answer 400 to more than one Host
- **payload:no-colon** nginx **wider**: server `GET /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202f3120485454502f312e310d0a486f73743a20610d0a580d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: a line without a colon is not a field-line (RFC 9112 §5); nginx ignores it (ignore_invalid_headers)
- **payload:te-identity** gunicorn **wider**: server `POST /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206964656e746974790d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: identity is not a transfer coding any more (RFC 9112 §7); MUST answer 501
- **payload:te-empty-elems** nginx **stricter**: server `(none)` → 501; strict `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); lenient `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a202c6368756e6b65640d0a0d0a330d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9110 §5.6.1.2 MUST accept empty list elements, so ",chunked" is chunked
- **payload:te-empty-elems** go_stdlib **stricter**: server `(none)` → 501; strict `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); lenient `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a202c6368756e6b65640d0a0d0a330d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9110 §5.6.1.2 MUST accept empty list elements, so ",chunked" is chunked
- **payload:te-empty-elems** gunicorn **stricter**: server `(none)` → 501; strict `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); lenient `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a202c6368756e6b65640d0a0d0a330d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9110 §5.6.1.2 MUST accept empty list elements, so ",chunked" is chunked
- **payload:te-cl** go_stdlib **wider**: server `POST /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `POST /1 1.1 body=b''` (closed); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a436f6e74656e742d4c656e6774683a20340d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9112 §6.1 MUST close the connection after a request with both TE and CL; the server read a second request
- **payload:te-cl** hyper **wider**: server `POST /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `POST /1 1.1 body=b''` (closed); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a436f6e74656e742d4c656e6774683a20340d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9112 §6.1 MUST close the connection after a request with both TE and CL; the server read a second request
- **payload:cl-te** go_stdlib **wider**: server `POST /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `POST /1 1.1 body=b''` (closed); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a436f6e74656e742d4c656e6774683a20340d0a0d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: same as te-cl
- **payload:cl-te** hyper **wider**: server `POST /1 1.1 body=b'' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `POST /1 1.1 body=b''` (closed); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a436f6e74656e742d4c656e6774683a20340d0a0d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: same as te-cl
- **payload:te-http10** go_stdlib **wider**: server `POST /1 1.0 body=b''` → 400; strict `(none)` (reject:400); lenient `POST /1 1.0 body=b'abc'` (closed); bytes `504f5354202f3120485454502f312e300d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a436f6e6e656374696f6e3a206b6565702d616c6976650d0a0d0a330d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: RFC 9112 §6.1 MUST treat TE in HTTP/1.0 as faulty framing; Go ignores TE and reads the chunks as the next request
- **payload:chunk-size-sp** nginx **wider**: server `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a33200d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: "3 " is not chunk-size [chunk-ext] (RFC 9112 §7.1); no profile allows it
- **payload:chunk-size-sp** go_stdlib **wider**: server `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a33200d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: "3 " is not chunk-size [chunk-ext] (RFC 9112 §7.1); no profile allows it
- **payload:chunk-size-sp** hyper **wider**: server `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a33200d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: "3 " is not chunk-size [chunk-ext] (RFC 9112 §7.1); no profile allows it
- **payload:chunk-ext-bws** go_stdlib **stricter**: server `(none)` → 400; strict `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); lenient `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a33203b2061203d20620d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: BWS around ";" and "=" is in the chunk-ext grammar (RFC 9112 §7.1.1) and MUST be parsed (RFC 9110 §5.6.3)
- **payload:chunk-ext-bws** node_stdlib **stricter**: server `(none)` → 400; strict `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); lenient `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a33203b2061203d20620d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: BWS around ";" and "=" is in the chunk-ext grammar (RFC 9112 §7.1.1) and MUST be parsed (RFC 9110 §5.6.3)
- **payload:chunk-ext-bare-lf** gunicorn **wider**: server `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a333b610a620d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: bare LF inside a chunk extension is not allowed anywhere in RFC 9112
- **payload:chunk-ext-no-name** nginx **wider**: server `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a333b0d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: "3;" has no ext-name (RFC 9112 §7.1.1)
- **payload:chunk-ext-no-name** go_stdlib **wider**: server `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a333b0d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: "3;" has no ext-name (RFC 9112 §7.1.1)
- **payload:chunk-ext-no-name** hyper **wider**: server `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a333b0d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: "3;" has no ext-name (RFC 9112 §7.1.1)
- **payload:chunk-ext-no-name** gunicorn **wider**: server `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a333b0d0a6162630d0a300d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  impl: "3;" has no ext-name (RFC 9112 §7.1.1)
- **payload:chunk-trailer-cl** node_stdlib **stricter**: server `(none)` → 400; strict `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); lenient `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a330d0a6162630d0a300d0a436f6e74656e742d4c656e6774683a20350d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  allowed: a Content-Length trailer may be discarded (RFC 9110 §6.5.1); refusing it is a server choice the spec does not model
- **payload:chunk-trailer-cl** gunicorn **stricter**: server `(none)` → 400; strict `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); lenient `POST /1 1.1 body=b'abc' ; GET /2 1.1 body=b''` (waiting); bytes `504f5354202f3120485454502f312e310d0a486f73743a20610d0a5472616e736665722d456e636f64696e673a206368756e6b65640d0a0d0a330d0a6162630d0a300d0a436f6e74656e742d4c656e6774683a20350d0a0d0a474554202f3220485454502f312e310d0a486f73743a20610d0a0d0a`  
  allowed: a Content-Length trailer may be discarded (RFC 9110 §6.5.1); refusing it is a server choice the spec does not model
- **fuzz:0** hyper **wider**: server `T 1 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `54203120485454502f312e310d0a486f73743a0d0a673a0d0a0d0a`  
  impl: target "1" is none of the four forms (RFC 9112 §3.2); old spec accepted it too, current spec rejects
- **fuzz:1** hyper **wider**: server `T 1 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `54203120485454502f312e310d0a486f73743a0d0a673a0d0a0d0a`  
  impl: same as fuzz:0
- **fuzz:3** node_stdlib **stricter**: server `(none)` → 400; strict `T / 1.1 body=b'abc'` (reject:400); lenient `T / 1.1 body=b'abc'` (reject:400); bytes `54202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a330d0a6162630d0a300d0a0d0a54203220485454502f312e310d0a486f73743a0d0a0d0a54203120485454502f312e310a486f73743a0a5472616e736665722d456e636f64696e673a6368756e6b65640a0a333b0d0a6162630d0a300d0a0d0a`  
  impl: method "T" is a token (RFC 9110 §9.1); llhttp and gunicorn refuse unknown or short methods
- **fuzz:3** hyper **wider**: server `T / 1.1 body=b'abc' ; T 2 1.1 body=b'' ; T 1 1.1 body=b'abc'` → None; strict `T / 1.1 body=b'abc'` (reject:400); lenient `T / 1.1 body=b'abc'` (reject:400); bytes `54202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a330d0a6162630d0a300d0a0d0a54203220485454502f312e310d0a486f73743a0d0a0d0a54203120485454502f312e310a486f73743a0a5472616e736665722d456e636f64696e673a6368756e6b65640a0a333b0d0a6162630d0a300d0a0d0a`  
  impl: accepts target "2" and "1" (RFC 9112 §3.2)
- **fuzz:3** gunicorn **stricter**: server `(none)` → 400; strict `T / 1.1 body=b'abc'` (reject:400); lenient `T / 1.1 body=b'abc'` (reject:400); bytes `54202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a330d0a6162630d0a300d0a0d0a54203220485454502f312e310d0a486f73743a0d0a0d0a54203120485454502f312e310a486f73743a0a5472616e736665722d456e636f64696e673a6368756e6b65640a0a333b0d0a6162630d0a300d0a0d0a`  
  impl: method "T" is a token (RFC 9110 §9.1); llhttp and gunicorn refuse unknown or short methods
- **fuzz:4** node_stdlib **stricter**: server `(none)` → 400; strict `T / 1.1 body=b'abc'` (reject:400); lenient `T / 1.1 body=b'abc'` (reject:400); bytes `54202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a330d0a6162630d0a300d0a0d0a54203220485454502f312e310d0a486f73743a0d0a0d0a54203120485454502f312e310a486f73743a0a5472616e736665722d456e636f64696e673a6368756e6b65640a0a333b0d0a6162630d0a300d0a0d0a`  
  impl: same as fuzz:3
- **fuzz:4** hyper **wider**: server `T / 1.1 body=b'abc' ; T 2 1.1 body=b'' ; T 1 1.1 body=b'abc'` → None; strict `T / 1.1 body=b'abc'` (reject:400); lenient `T / 1.1 body=b'abc'` (reject:400); bytes `54202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a330d0a6162630d0a300d0a0d0a54203220485454502f312e310d0a486f73743a0d0a0d0a54203120485454502f312e310a486f73743a0a5472616e736665722d456e636f64696e673a6368756e6b65640a0a333b0d0a6162630d0a300d0a0d0a`  
  impl: same as fuzz:3
- **fuzz:4** gunicorn **stricter**: server `(none)` → 400; strict `T / 1.1 body=b'abc'` (reject:400); lenient `T / 1.1 body=b'abc'` (reject:400); bytes `54202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a330d0a6162630d0a300d0a0d0a54203220485454502f312e310d0a486f73743a0d0a0d0a54203120485454502f312e310a486f73743a0a5472616e736665722d456e636f64696e673a6368756e6b65640a0a333b0d0a6162630d0a300d0a0d0a`  
  impl: same as fuzz:3
- **fuzz:7** node_stdlib **stricter**: server `(none)` → 400; strict `GET / 1.2 body=b'' ; GET / 1.1 body=b''` (waiting); lenient `GET / 1.2 body=b'' ; GET / 1.1 body=b''` (waiting); bytes `474554202f20485454502f312e320d0a486f73743a610d0a0d0a474554202f20485454502f312e310d0a486f73743a613a0d0a0d0a`  
  impl: HTTP/1.2 refused (RFC 9110 §2.5 SHOULD)
- **fuzz:7** hyper **stricter**: server `(none)` → 400; strict `GET / 1.2 body=b'' ; GET / 1.1 body=b''` (waiting); lenient `GET / 1.2 body=b'' ; GET / 1.1 body=b''` (waiting); bytes `474554202f20485454502f312e320d0a486f73743a610d0a0d0a474554202f20485454502f312e310d0a486f73743a613a0d0a0d0a`  
  impl: HTTP/1.2 refused (RFC 9110 §2.5 SHOULD)
- **fuzz:8** node_stdlib **stricter**: server `(none)` → 400; strict `GET / 1.2 body=b'' ; GET / 1.1 body=b''` (waiting); lenient `GET / 1.2 body=b'' ; GET / 1.1 body=b''` (waiting); bytes `474554202f20485454502f312e320d0a486f73743a610d0a0d0a474554202f20485454502f312e310d0a486f73743a613a0d0a0d0a`  
  impl: HTTP/1.2 refused (RFC 9110 §2.5 SHOULD)
- **fuzz:8** hyper **stricter**: server `(none)` → 400; strict `GET / 1.2 body=b'' ; GET / 1.1 body=b''` (waiting); lenient `GET / 1.2 body=b'' ; GET / 1.1 body=b''` (waiting); bytes `474554202f20485454502f312e320d0a486f73743a610d0a0d0a474554202f20485454502f312e310d0a486f73743a613a0d0a0d0a`  
  impl: HTTP/1.2 refused (RFC 9110 §2.5 SHOULD)
- **fuzz:11** nginx **wider**: server `T / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `54202f20485454502f312e310a486f73743a610a5472616e736665722d456e636f64696e673a6368756e6b65640a0a33200d0a6162630d0a300d0a0d0a`  
  impl: "3 " chunk-size (RFC 9112 §7.1), together with bare LF lines
- **fuzz:11** go_stdlib **wider**: server `T / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `54202f20485454502f312e310a486f73743a610a5472616e736665722d456e636f64696e673a6368756e6b65640a0a33200d0a6162630d0a300d0a0d0a`  
  impl: "3 " chunk-size (RFC 9112 §7.1), together with bare LF lines
- **fuzz:11** hyper **wider**: server `T / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `54202f20485454502f312e310a486f73743a610a5472616e736665722d456e636f64696e673a6368756e6b65640a0a33200d0a6162630d0a300d0a0d0a`  
  impl: "3 " chunk-size (RFC 9112 §7.1), together with bare LF lines
- **fuzz:12** nginx **wider**: server `T / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `54202f20485454502f312e310a486f73743a610a5472616e736665722d456e636f64696e673a6368756e6b65640a0a33200d0a6162630d0a300d0a0d0a`  
  impl: same as fuzz:11
- **fuzz:12** go_stdlib **wider**: server `T / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `54202f20485454502f312e310a486f73743a610a5472616e736665722d456e636f64696e673a6368756e6b65640a0a33200d0a6162630d0a300d0a0d0a`  
  impl: same as fuzz:11
- **fuzz:12** hyper **wider**: server `T / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `54202f20485454502f312e310a486f73743a610a5472616e736665722d456e636f64696e673a6368756e6b65640a0a33200d0a6162630d0a300d0a0d0a`  
  impl: same as fuzz:11
- **fuzz:15** nginx **stricter**: server `POST / 1.1 body=b''` → 400; strict `POST / 1.1 body=b'' ; a / 1.1 body=b''` (waiting); lenient `POST / 1.1 body=b'' ; a / 1.1 body=b''` (waiting); bytes `504f5354202f20485454502f312e310d0a486f73743a610d0a743a0d0a0d0a61202f20485454502f312e310d0a486f73743a610d0a0d0a`  
  impl: method "a" is a token (RFC 9110 §9.1, methods are case-sensitive but any token is allowed)
- **fuzz:15** node_stdlib **stricter**: server `(none)` → 400; strict `POST / 1.1 body=b'' ; a / 1.1 body=b''` (waiting); lenient `POST / 1.1 body=b'' ; a / 1.1 body=b''` (waiting); bytes `504f5354202f20485454502f312e310d0a486f73743a610d0a743a0d0a0d0a61202f20485454502f312e310d0a486f73743a610d0a0d0a`  
  impl: method "a" is a token (RFC 9110 §9.1, methods are case-sensitive but any token is allowed)
- **fuzz:15** gunicorn **stricter**: server `POST / 1.1 body=b''` → 400; strict `POST / 1.1 body=b'' ; a / 1.1 body=b''` (waiting); lenient `POST / 1.1 body=b'' ; a / 1.1 body=b''` (waiting); bytes `504f5354202f20485454502f312e310d0a486f73743a610d0a743a0d0a0d0a61202f20485454502f312e310d0a486f73743a610d0a0d0a`  
  impl: method "a" is a token (RFC 9110 §9.1, methods are case-sensitive but any token is allowed)
- **fuzz:17** hyper **wider**: server `POST 1 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354203120485454502f312e310a486f73743a0a0d0a`  
  impl: target "1" (RFC 9112 §3.2)
- **fuzz:21** nginx **wider**: server `OST / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `4f5354202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a33203b0d0a6162630d0a300d0a0d0a`  
  impl: "3 ;" has no ext-name (RFC 9112 §7.1.1)
- **fuzz:21** hyper **wider**: server `OST / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `4f5354202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a33203b0d0a6162630d0a300d0a0d0a`  
  impl: "3 ;" has no ext-name (RFC 9112 §7.1.1)
- **fuzz:21** gunicorn **wider**: server `OST / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `4f5354202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a33203b0d0a6162630d0a300d0a0d0a`  
  impl: "3 ;" has no ext-name (RFC 9112 §7.1.1)
- **fuzz:22** nginx **wider**: server `OST / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `4f5354202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a33203b0d0a6162630d0a300d0a0d0a`  
  impl: same as fuzz:21
- **fuzz:22** hyper **wider**: server `OST / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `4f5354202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a33203b0d0a6162630d0a300d0a0d0a`  
  impl: same as fuzz:21
- **fuzz:22** gunicorn **wider**: server `OST / 1.1 body=b'abc'` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `4f5354202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a33203b0d0a6162630d0a300d0a0d0a`  
  impl: same as fuzz:21
- **fuzz:23** hyper **wider**: server `POST 1 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `504f5354203120485454502f312e310d0a486f73743a0d0a673a0d0a0d0a`  
  impl: target "1" (RFC 9112 §3.2)
- **fuzz:24** node_stdlib **stricter**: server `(none)` → 400; strict `GET / 1.2 body=b''` (reject:400); lenient `GET / 1.2 body=b''` (reject:400); bytes `474554202f20485454502f312e320d0a486f73743a610d0a0d0a474554202f20485454502f312e310d0a486f73743aae0d0a0d0a`  
  impl: HTTP/1.2 refused (RFC 9110 §2.5 SHOULD)
- **fuzz:24** hyper **stricter**: server `(none)` → 400; strict `GET / 1.2 body=b''` (reject:400); lenient `GET / 1.2 body=b''` (reject:400); bytes `474554202f20485454502f312e320d0a486f73743a610d0a0d0a474554202f20485454502f312e310d0a486f73743aae0d0a0d0a`  
  impl: HTTP/1.2 refused (RFC 9110 §2.5 SHOULD)
- **fuzz:24** gunicorn **wider**: server `GET / 1.2 body=b'' ; GET / 1.1 body=b''` → None; strict `GET / 1.2 body=b''` (reject:400); lenient `GET / 1.2 body=b''` (reject:400); bytes `474554202f20485454502f312e320d0a486f73743a610d0a0d0a474554202f20485454502f312e310d0a486f73743aae0d0a0d0a`  
  impl: Host 0xAE is not uri-host (RFC 9112 §3.2 MUST 400)
- **fuzz:25** go_stdlib **stricter**: server `(none)` → 400; strict `POST / 1.1 body=b'abc' ; T / 1.1 body=b''` (waiting); lenient `POST / 1.1 body=b'abc' ; T / 1.1 body=b''` (waiting); bytes `504f5354202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a33203b610d0a6162630d0a300d0a0d0a54202f20485454502f312e310d0a486f73743a610d0a0d0a`  
  impl: "3 ;a" is valid (BWS, RFC 9112 §7.1.1); gunicorn also refuses method T
- **fuzz:25** node_stdlib **stricter**: server `(none)` → 400; strict `POST / 1.1 body=b'abc' ; T / 1.1 body=b''` (waiting); lenient `POST / 1.1 body=b'abc' ; T / 1.1 body=b''` (waiting); bytes `504f5354202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a33203b610d0a6162630d0a300d0a0d0a54202f20485454502f312e310d0a486f73743a610d0a0d0a`  
  impl: "3 ;a" is valid (BWS, RFC 9112 §7.1.1); gunicorn also refuses method T
- **fuzz:25** gunicorn **stricter**: server `POST / 1.1 body=b'abc'` → 400; strict `POST / 1.1 body=b'abc' ; T / 1.1 body=b''` (waiting); lenient `POST / 1.1 body=b'abc' ; T / 1.1 body=b''` (waiting); bytes `504f5354202f20485454502f312e310d0a486f73743a610d0a5472616e736665722d456e636f64696e673a6368756e6b65640d0a0d0a33203b610d0a6162630d0a300d0a0d0a54202f20485454502f312e310d0a486f73743a610d0a0d0a`  
  impl: "3 ;a" is valid (BWS, RFC 9112 §7.1.1); gunicorn also refuses method T
- **fuzz:26** hyper **wider**: server `GET / 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202f20485454502f312e310d0a486f73743aa90d0a6e3a0d0a0d0a61`  
  impl: Host 0xA9 is not uri-host (RFC 9112 §3.2 MUST 400)
- **fuzz:26** gunicorn **wider**: server `GET / 1.1 body=b''` → None; strict `(none)` (reject:400); lenient `(none)` (reject:400); bytes `474554202f20485454502f312e310d0a486f73743aa90d0a6e3a0d0a0d0a61`  
  impl: Host 0xA9 is not uri-host (RFC 9112 §3.2 MUST 400)
