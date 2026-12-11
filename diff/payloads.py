"""Differential corpus: each entry is (name, raw bytes sent on one connection).

The second request on a connection (`GET /2`) makes framing disagreements
visible: a target that frames the first request differently sees a different
second request, or none."""

H = b"Host: a\r\n"
G2 = b"GET /2 HTTP/1.1\r\nHost: a\r\n\r\n"

def post(headers: bytes, body: bytes) -> bytes:
    return b"POST /1 HTTP/1.1\r\n" + H + headers + b"\r\n" + body + G2

PAYLOADS = [
    # --- baseline ---
    ("get", b"GET /1 HTTP/1.1\r\n" + H + b"\r\n" + G2),
    ("cl", post(b"Content-Length: 3\r\n", b"abc")),
    ("chunked", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("http10-close", b"GET /1 HTTP/1.0\r\n\r\n" + G2),
    ("http10-keepalive", b"GET /1 HTTP/1.0\r\nConnection: keep-alive\r\n\r\n" + G2),
    ("connection-close", b"GET /1 HTTP/1.1\r\n" + H + b"Connection: close\r\n\r\n" + G2),
    # --- line endings ---
    ("bare-lf-head", b"GET /1 HTTP/1.1\n" + H + b"\n" + G2),
    ("bare-lf-field", b"GET /1 HTTP/1.1\r\nHost: a\n\r\n" + G2),
    ("bare-lf-chunk-size", post(b"Transfer-Encoding: chunked\r\n", b"3\nabc\r\n0\r\n\r\n")),
    ("bare-lf-chunk-data", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\n0\r\n\r\n")),
    ("bare-lf-last-chunk", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r\n0\n\r\n")),
    ("bare-lf-trailer-end", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r\n0\r\n\n")),
    # Garden fuzz: with two pipelined requests after "0\r\n\n", a parser that does
    # not end the trailer section at the bare LF swallows /2 as trailer lines
    ("bare-lf-trailer-end-pipelined", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r\n0\r\n\n") + b"GET /3 HTTP/1.1\r\nHost: a\r\n\r\n"),
    ("bare-cr-field", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: a\rb\r\n\r\n" + G2),
    ("leading-crlf", b"\r\nGET /1 HTTP/1.1\r\n" + H + b"\r\n" + G2),
    ("leading-2crlf", b"\r\n\r\nGET /1 HTTP/1.1\r\n" + H + b"\r\n" + G2),
    # --- request line ---
    ("reqline-double-sp", b"GET  /1 HTTP/1.1\r\n" + H + b"\r\n" + G2),
    ("reqline-tab", b"GET\t/1\tHTTP/1.1\r\n" + H + b"\r\n" + G2),
    ("reqline-trailing-sp", b"GET /1 HTTP/1.1 \r\n" + H + b"\r\n" + G2),
    ("reqline-lower-http", b"GET /1 http/1.1\r\n" + H + b"\r\n" + G2),
    ("version-1.2", b"GET /1 HTTP/1.2\r\n" + H + b"\r\n" + G2),
    ("version-2.0", b"GET /1 HTTP/2.0\r\n" + H + b"\r\n" + G2),
    ("version-0.9", b"GET /1 HTTP/0.9\r\n" + H + b"\r\n" + G2),
    ("version-11", b"GET /1 HTTP/11\r\n" + H + b"\r\n" + G2),
    ("method-weird", b"G!T /1 HTTP/1.1\r\n" + H + b"\r\n" + G2),
    # methods are case-sensitive tokens (RFC 9110 §9.1): "get" is a different, valid method
    ("method-lowercase", b"get /1 HTTP/1.1\r\n" + H + b"\r\n" + G2),
    ("target-obs-text", b"GET /\xff HTTP/1.1\r\n" + H + b"\r\n" + G2),
    # --- fields ---
    ("no-host-11", b"GET /1 HTTP/1.1\r\n\r\n" + G2),
    # an empty Host is valid (RFC 9112 §3.2: sent when the authority is undefined)
    ("host-empty", b"GET /1 HTTP/1.1\r\nHost:\r\n\r\n" + G2),
    # uri-host has no obs-text (RFC 3986 reg-name); the spec does not check Host syntax (approximation 5)
    ("host-obs-text", b"GET /1 HTTP/1.1\r\nHost: \xae\r\n\r\n" + G2),
    ("two-hosts", b"GET /1 HTTP/1.1\r\n" + H + b"Host: b\r\n\r\n" + G2),
    ("space-before-colon", b"GET /1 HTTP/1.1\r\n" + H + b"X : y\r\n\r\n" + G2),
    ("ws-line-after-start", b"GET /1 HTTP/1.1\r\n X: y\r\n" + H + b"\r\n" + G2),
    ("obs-fold", b"GET /1 HTTP/1.1\r\n" + H + b"X: a\r\n b\r\n\r\n" + G2),
    ("no-colon", b"GET /1 HTTP/1.1\r\n" + H + b"X\r\n\r\n" + G2),
    ("empty-name", b"GET /1 HTTP/1.1\r\n" + H + b": x\r\n\r\n" + G2),
    ("nul-in-value", b"GET /1 HTTP/1.1\r\n" + H + b"X: a\x00b\r\n\r\n" + G2),
    ("vt-in-value", b"GET /1 HTTP/1.1\r\n" + H + b"X: a\x0bb\r\n\r\n" + G2),
    ("obs-text-value", b"GET /1 HTTP/1.1\r\n" + H + b"X: \xff\r\n\r\n" + G2),
    # --- Content-Length ---
    ("cl-zero", post(b"Content-Length: 0\r\n", b"")),
    ("cl-leading-zeros", post(b"Content-Length: 003\r\n", b"abc")),
    ("cl-plus", post(b"Content-Length: +3\r\n", b"abc")),
    ("cl-minus", post(b"Content-Length: -3\r\n", b"abc")),
    ("cl-hex", post(b"Content-Length: 0x3\r\n", b"abc")),
    ("cl-space-inside", post(b"Content-Length: 1 2\r\n", b"abcdefghijkl")),
    ("cl-dup-same", post(b"Content-Length: 3\r\nContent-Length: 3\r\n", b"abc")),
    ("cl-list-same", post(b"Content-Length: 3, 3\r\n", b"abc")),
    ("cl-dup-differ", post(b"Content-Length: 3\r\nContent-Length: 4\r\n", b"abcd")),
    ("cl-empty", post(b"Content-Length: \r\n", b"")),
    ("cl-trailing-comma", post(b"Content-Length: 3,\r\n", b"abc")),
    ("cl-huge", post(b"Content-Length: 99999999999999999999999\r\n", b"abc")),
    ("cl-obs-fold", post(b"Content-Length:\r\n 3\r\n", b"abc")),
    ("cl-on-get", b"GET /1 HTTP/1.1\r\n" + H + b"Content-Length: 3\r\n\r\nabc" + G2),
    # --- Transfer-Encoding ---
    ("te-uppercase", post(b"Transfer-Encoding: CHUNKED\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-trailing-sp", post(b"Transfer-Encoding: chunked \r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-xchunked", post(b"Transfer-Encoding: xchunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-chunked-gzip", post(b"Transfer-Encoding: chunked, gzip\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-gzip-chunked", post(b"Transfer-Encoding: gzip, chunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-identity", post(b"Transfer-Encoding: identity\r\n", b"")),
    ("te-chunked-twice", post(b"Transfer-Encoding: chunked, chunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-two-lines", post(b"Transfer-Encoding: chunked\r\nTransfer-Encoding: identity\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-empty-elems", post(b"Transfer-Encoding: ,chunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-obs-fold", post(b"Transfer-Encoding:\r\n chunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-param", post(b"Transfer-Encoding: chunked;a=b\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-cl", post(b"Content-Length: 4\r\nTransfer-Encoding: chunked\r\n", b"0\r\n\r\n")),
    ("cl-te", post(b"Transfer-Encoding: chunked\r\nContent-Length: 4\r\n", b"0\r\n\r\n")),
    ("te-http10", b"POST /1 HTTP/1.0\r\nTransfer-Encoding: chunked\r\nConnection: keep-alive\r\n\r\n3\r\nabc\r\n0\r\n\r\n" + G2),
    # --- chunked body ---
    ("chunk-uppercase-hex", post(b"Transfer-Encoding: chunked\r\n", b"A\r\n0123456789\r\n0\r\n\r\n")),
    ("chunk-leading-zeros", post(b"Transfer-Encoding: chunked\r\n", b"0003\r\nabc\r\n000\r\n\r\n")),
    ("chunk-size-0x", post(b"Transfer-Encoding: chunked\r\n", b"0x3\r\nabc\r\n0\r\n\r\n")),
    ("chunk-size-sp", post(b"Transfer-Encoding: chunked\r\n", b"3 \r\nabc\r\n0\r\n\r\n")),
    ("chunk-size-overflow", post(b"Transfer-Encoding: chunked\r\n", b"10000000000000003\r\nabc\r\n0\r\n\r\n")),
    ("chunk-ext", post(b"Transfer-Encoding: chunked\r\n", b"3;a=b\r\nabc\r\n0\r\n\r\n")),
    ("chunk-ext-bws", post(b"Transfer-Encoding: chunked\r\n", b"3 ; a = b\r\nabc\r\n0\r\n\r\n")),
    ("chunk-ext-quoted", post(b"Transfer-Encoding: chunked\r\n", b"3;a=\"b;c\"\r\nabc\r\n0\r\n\r\n")),
    ("chunk-ext-bare-lf", post(b"Transfer-Encoding: chunked\r\n", b"3;a\nb\r\nabc\r\n0\r\n\r\n")),
    ("chunk-ext-no-name", post(b"Transfer-Encoding: chunked\r\n", b"3;\r\nabc\r\n0\r\n\r\n")),
    ("chunk-data-too-long", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabcd\r\n0\r\n\r\n")),
    ("chunk-data-cr-only", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r0\r\n\r\n")),
    ("chunk-trailer", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r\n0\r\nT: 1\r\n\r\n")),
    ("chunk-trailer-cl", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r\n0\r\nContent-Length: 5\r\n\r\n")),
    ("chunk-trailer-obs-fold", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r\n0\r\nT: 1\r\n 2\r\n\r\n")),
    ("chunk-no-last", post(b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r\n\r\n")),
    ("chunk-negative", post(b"Transfer-Encoding: chunked\r\n", b"-3\r\nabc\r\n0\r\n\r\n")),
]
