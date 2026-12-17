#!/usr/bin/env python3
"""gRPC's own protocol documents and interop scenarios, run against Grpc.v.

Sources (grpc/grpc commit 10d0588124cf676cba1a963082992aebd355c89a):
  doc/PROTOCOL-HTTP2.md            request/response grammar, RST_STREAM mapping
  doc/http-grpc-status-mapping.md  HTTP status -> gRPC status for responses
                                   without grpc-status
  doc/interop-test-descriptions.md the wire shape of empty_unary,
                                   large_unary, client/server streaming,
                                   client_compressed_unary, custom_metadata,
                                   status_code_and_message,
                                   special_status_message, unimplemented_method

Every case is HTTP/2 frames on stream 1 (no preface): a request goes
through Grpc.grpc_server (the model's own composition of H2Wire, Hpack,
H2Msg and grpc_read_req), a response through H2Wire.front,
Locality.decode_all and Grpc.grpc_read_resp, a status mapping through
Grpc.http_to_grpc.  Nothing talks to a gRPC implementation.

  python3 validation/xcheck/grpc_cases.py _build/default/validation/xcheck/xcheck.exe
"""
import base64
import struct
import subprocess
import sys
import urllib.parse

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from h2spec_cases import data, enc, frame, hdrs, rst  # noqa: E402

CODES = {"OK": 0, "CANCELLED": 1, "UNKNOWN": 2, "INVALID_ARGUMENT": 3, "DEADLINE_EXCEEDED": 4,
         "NOT_FOUND": 5, "RESOURCE_EXHAUSTED": 8, "PERMISSION_DENIED": 7, "UNIMPLEMENTED": 12,
         "INTERNAL": 13, "UNAVAILABLE": 14, "UNAUTHENTICATED": 16}


def lpm(payload, compressed=False):
    """Length-Prefixed-Message."""
    return bytes([1 if compressed else 0]) + struct.pack(">I", len(payload)) + payload


def split(body, size=16384):
    return [body[i:i + size] for i in range(0, len(body), size)] or [b""]


def req(path="/grpc.testing.TestService/UnaryCall", ctype="application/grpc", te="trailers",
        method="POST", extra=(), body=b"", chunks=None):
    fs = [(":method", method), (":scheme", "http"), (":path", path), (":authority", "localhost")]
    if te is not None:
        fs.append(("te", te))
    if ctype is not None:
        fs.append(("content-type", ctype))
    fs += list(extra)
    parts = chunks if chunks is not None else split(body)
    out = hdrs(1, fs, es=False)
    for i, p in enumerate(parts):
        out += data(1, p, es=(i == len(parts) - 1))
    return out


def resp(status="200", ctype="application/grpc", extra=(), body=None, trailers=None, interim=(), rst_code=None,
         chunks=None):
    out = b"".join(hdrs(1, [(":status", s)], es=False) for s in interim)
    fs = [(":status", status)] + ([("content-type", ctype)] if ctype else []) + list(extra)
    if body is None and trailers is None and rst_code is None:
        return out + hdrs(1, fs, es=True)                       # Trailers-Only
    out += hdrs(1, fs, es=False)
    if body is not None:
        parts = chunks if chunks is not None else split(body)
        for p in parts:
            out += data(1, p, es=False)
    if rst_code is not None:
        return out + rst(1, rst_code)
    if trailers is None:
        return out[:-len(parts[-1]) - 9] + data(1, parts[-1], es=True)
    return out + hdrs(1, trailers, es=True)


def zeros(n):
    return b"\x00" * n


# (id, source, command, expected answer(s), note)
#
# How an answer is compared (third external review, T06), by the form of
# the expectation:
#   exact   one expectation not ending in a space: the model's whole
#           output must equal it ("PROTOCOL_ERROR", "NOCALL",
#           "STATUS 0 msg= msgs=[u4]", a full CALL line, a GSTATUS code);
#   status  one expectation ending in a space ("STATUS 8 ", "CALL "): only
#           the leading fields are observed -- the status code, or that a
#           call was read -- the rest of the output is not checked;
#   one-of  several expectations, each compared as above: the sources
#           allow more than one answer, and the note says why.
# The summary line counts each kind, so "77 as expected" is not read as
# 77 whole outputs equal to an independent reference.
C = []


def case(cid, src, cmd, expect, note=""):
    C.append((cid, src, cmd, expect if isinstance(expect, list) else [expect], note))


# ---------------------------------------------- http-grpc-status-mapping.md
for st, code in [("400", "INTERNAL"), ("401", "UNAUTHENTICATED"), ("403", "PERMISSION_DENIED"),
                 ("404", "UNIMPLEMENTED"), ("429", "UNAVAILABLE"), ("502", "UNAVAILABLE"),
                 ("503", "UNAVAILABLE"), ("504", "UNAVAILABLE"), ("500", "UNKNOWN"), ("418", "UNKNOWN"),
                 ("301", "UNKNOWN")]:
    case("map/%s" % st, "status-mapping table", "GSTATUS " + st, str(CODES[code]))
    case("map-resp/%s" % st, "status-mapping table (whole response, no grpc-status)",
         "GRESP " + resp(status=st, ctype="text/html").hex(), "STATUS %d " % CODES[code])
case("map/grpc-status-wins", "status-mapping: \"If grpc-status was provided, it must be used\"",
     "GRESP " + resp(status="503", extra=[("grpc-status", "8"), ("grpc-message", "quota")]).hex(),
     "STATUS 8 ")
case("map/1xx", "status-mapping: \"1xx should have the entire header skipped and a subsequent header be read\"",
     "GRESP " + resp(body=lpm(b"hi"), trailers=[("grpc-status", "0")], interim=["100"]).hex(),
     "STATUS 0 ")
case("map/200-no-status", "status-mapping: \"200 is UNKNOWN because there should be a grpc-status\"",
     "GRESP " + resp().hex(), "STATUS 2 ")

# ------------------------------------------------------- PROTOCOL-HTTP2.md
case("resp/unary", "Response = Response-Headers *Length-Prefixed-Message Trailers",
     "GRESP " + resp(body=lpm(b"\x0a\x02hi"), trailers=[("grpc-status", "0")]).hex(), "STATUS 0 msg= msgs=[u4]")
case("resp/trailers-only", "Response = Trailers-Only",
     "GRESP " + resp(extra=[("grpc-status", "5"), ("grpc-message", "no such thing")]).hex(),
     "STATUS 5 ")
case("resp/no-trailers", "\"Status must be sent in Trailers even if the status code is OK\"",
     # PROTOCOL-HTTP2 calls this a protocol violation (grpc-go: INTERNAL);
     # the status-code mapping doc, which covers any response without
     # grpc-status, reads HTTP 200 as UNKNOWN.  Either source suffices.
     "GRESP " + resp(body=lpm(b"hi")).hex(), ["PROTOCOL_ERROR", "STATUS 13 ", "STATUS 2 "])
case("resp/compressed-no-encoding", "\"If the Message-Encoding header is omitted then the Compressed-Flag must be 0\"",
     "GRESP " + resp(body=lpm(b"hi", compressed=True), trailers=[("grpc-status", "0")]).hex(),
     "PROTOCOL_ERROR")
case("resp/compressed-gzip", "Response-Headers with Message-Encoding, Compressed-Flag 1",
     "GRESP " + resp(extra=[("grpc-encoding", "gzip")], body=lpm(b"\x1f\x8b", compressed=True),
                     trailers=[("grpc-status", "0")]).hex(), "STATUS 0 msg= msgs=[c2]")
case("resp/split-prefix", "\"DATA frame boundaries have no relation to Length-Prefixed-Message boundaries\"",
     "GRESP " + resp(body=lpm(b"abcdef") + lpm(b"xy"), chunks=[b"\x00\x00", b"\x00\x00\x06abc", b"def\x00\x00\x00\x00", b"\x02xy"],
                     trailers=[("grpc-status", "0")]).hex(), "STATUS 0 msg= msgs=[u6,u2]")
for code, grpc in [(0, "INTERNAL"), (1, "INTERNAL"), (2, "INTERNAL"), (3, "INTERNAL"), (6, "INTERNAL"),
                   (7, "UNAVAILABLE"), (8, "CANCELLED"), (9, "INTERNAL"), (11, "RESOURCE_EXHAUSTED"),
                   (12, "PERMISSION_DENIED")]:
    case("rst/%d" % code, "RST_STREAM error code -> gRPC code table",
         "GRESP " + resp(body=lpm(b"hi"), rst_code=code).hex(), "STATUS %d " % CODES[grpc])
case("rst/5", "RST_STREAM STREAM_CLOSED: \"No mapping as there is no open stream to propagate to\"",
     "GRESP " + resp(body=lpm(b"hi"), rst_code=5).hex(), "NOSTATUS")
case("map/101", "RFC 9113 §8.6: 101 is not supported in HTTP/2, so not an interim response either",
     "GRESP " + resp(body=lpm(b"hi"), trailers=[("grpc-status", "0")], interim=["101"]).hex(),
     "PROTOCOL_ERROR")
# Lifecycle (T04): a stream that has not ended has no status yet, which is
# not the same as a stream that ended without one (rst/5).
case("life/pending", "a response whose header section has arrived but whose stream has not ended",
     "GRESP " + hdrs(1, [(":status", "200"), ("content-type", "application/grpc")], es=False).hex(), "PENDING")
case("life/pending-data", "headers and a message, END_STREAM not yet seen",
     "GRESP " + (hdrs(1, [(":status", "200"), ("content-type", "application/grpc")], es=False)
                 + data(1, lpm(b"hi"), es=False)).hex(), "PENDING")

# --------------------- RFC 9113 §8, inherited through H2Resp.accept_resp (T03)
# Responses a gRPC client receives over HTTP/2 are HTTP/2 responses first:
# Grpc.grpc_client reads them through Grpc.h2_resp_stream, which applies
# H2Resp.accept_resp, so whatever RFC 9113 makes malformed is malformed
# for the gRPC client too (reported as PROTOCOL_ERROR, i.e. INTERNAL).
def raw_resp(head, body, trailers):
    return hdrs(1, head, es=False) + data(1, body, es=False) + hdrs(1, trailers, es=True)


_GH = [(":status", "200"), ("content-type", "application/grpc")]
case("h2/pseudo-in-trailers", "RFC 9113 §8.3: \"Pseudo-header fields MUST NOT appear in a trailer section\"",
     "GRESP " + raw_resp(_GH, lpm(b"hi"), [(":status", "200"), ("grpc-status", "0")]).hex(), "PROTOCOL_ERROR")
case("h2/request-pseudo", "RFC 9113 §8.3: request pseudo-header fields MUST NOT appear in responses",
     "GRESP " + raw_resp([(":status", "200"), (":path", "/"), ("content-type", "application/grpc")],
                         lpm(b"hi"), [("grpc-status", "0")]).hex(), "PROTOCOL_ERROR")
case("h2/content-length", "RFC 9113 §8.1.1: content-length that does not equal the DATA payload length",
     "GRESP " + raw_resp(_GH + [("content-length", "1")], lpm(b"hi"), [("grpc-status", "0")]).hex(),
     "PROTOCOL_ERROR")
case("h2/connection-in-trailers", "RFC 9113 §8.2.2: connection-specific field, here in the trailers",
     "GRESP " + raw_resp(_GH, lpm(b"hi"), [("grpc-status", "0"), ("connection", "close")]).hex(),
     "PROTOCOL_ERROR")
case("h2/uppercase", "RFC 9113 §8.2.1: a field name with uppercase characters is malformed",
     "GRESP " + raw_resp(_GH + [("X-Trace", "1")], lpm(b"hi"), [("grpc-status", "0")]).hex(),
     "PROTOCOL_ERROR")

# request side
case("req/ctype-proto", "Content-Type application/grpc+proto",
     "GREQ strict " + req(ctype="application/grpc+proto", body=lpm(b"")).hex(), "CALL ")
case("req/ctype-json", "Content-Type application/grpc+json",
     "GREQ strict " + req(ctype="application/grpc+json", body=lpm(b"{}")).hex(), "CALL ")
case("req/ctype-other", "\"If Content-Type does not begin with application/grpc\": not a gRPC call (415)",
     "GREQ strict " + req(ctype="application/json", body=lpm(b"")).hex(), "NOCALL")
case("req/ctype-prefix", "application/grpcfoo does not match the Content-Type rule",
     "GREQ strict " + req(ctype="application/grpcfoo", body=lpm(b"")).hex(), "NOCALL")
case("req/no-te", "Call-Definition requires TE trailers",
     "GREQ strict " + req(te=None, body=lpm(b"")).hex(), "NOCALL")
case("req/get", "Method -> \":method POST\"",
     "GREQ strict " + req(method="GET", body=lpm(b"")).hex(), "NOCALL")
case("req/path-no-method", "Path -> \"/\" Service-Name \"/\" {method name}",
     "GREQ strict " + req(path="/grpc.testing.TestService", body=lpm(b"")).hex(), "NOCALL")
case("req/compressed-no-encoding", "\"If the Message-Encoding header is omitted then the Compressed-Flag must be 0\"",
     "GREQ strict " + req(body=lpm(b"x", compressed=True)).hex(), "NOCALL")
case("req/compressed-identity", "Compressed-Flag 1 with grpc-encoding identity",
     "GREQ strict " + req(extra=[("grpc-encoding", "identity")], body=lpm(b"x", compressed=True)).hex(), "NOCALL")
case("req/bad-flag", "Compressed-Flag -> 0 / 1",
     "GREQ strict " + req(body=b"\x02\x00\x00\x00\x01x").hex(), "NOCALL")
case("req/truncated", "a Length-Prefixed-Message cut short at EOS",
     "GREQ strict " + req(body=b"\x00\x00\x00\x00\x0aabc").hex(), "NOCALL")
case("req/timeout", "Timeout -> \"grpc-timeout\" TimeoutValue TimeoutUnit",
     "GREQ strict " + req(extra=[("grpc-timeout", "1S")], body=lpm(b"")).hex(), "CALL ")
case("req/bin-padded", "Binary-Header, padded base64 (\"MUST accept padded and un-padded values\")",
     "GREQ strict " + req(extra=[("x-trace-bin", "q6s=")], body=lpm(b"")).hex(), "CALL ")
case("req/bin-unpadded", "Binary-Header, un-padded base64",
     "GREQ strict " + req(extra=[("x-trace-bin", "q6s")], body=lpm(b"")).hex(), "CALL ")
case("req/example", "the unary example of PROTOCOL-HTTP2.md",
     "GREQ strict " + req(path="/google.pubsub.v2.PublisherService/CreateTopic", ctype="application/grpc+proto",
                         extra=[("grpc-timeout", "1S"), ("grpc-encoding", "gzip"),
                                ("authorization", "Bearer y235.wef315yfh138vh31hv93hv8h3v")],
                         body=lpm(b"\x1f\x8b\x08", compressed=True)).hex(),
     "CALL path=/google.pubsub.v2.PublisherService/CreateTopic ctype=application/grpc+proto meta=3 msgs=[c3]")

# ------------------------------------------- interop-test-descriptions.md
case("interop/empty_unary", "empty_unary: zero-length request message",
     "GREQ strict " + req(path="/grpc.testing.TestService/EmptyCall", body=lpm(b"")).hex(),
     "CALL path=/grpc.testing.TestService/EmptyCall ctype=application/grpc meta=0 msgs=[u0]")
case("interop/empty_unary-resp", "empty_unary: zero-length response, status OK",
     "GRESP " + resp(body=lpm(b""), trailers=[("grpc-status", "0")]).hex(), "STATUS 0 msg= msgs=[u0]")
case("interop/large_unary", "large_unary: 271828-byte request payload in 16384-byte DATA frames",
     "GREQ strict " + req(body=lpm(zeros(271828))).hex(), "CALL path=/grpc.testing.TestService/UnaryCall ctype=application/grpc meta=0 msgs=[u271828]")
case("interop/large_unary-resp", "large_unary: 314159-byte response payload",
     "GRESP " + resp(body=lpm(zeros(314159)), trailers=[("grpc-status", "0")]).hex(), "STATUS 0 msg= msgs=[u314159]")
_cs = b"".join(lpm(zeros(n)) for n in (27182, 8, 1828, 45904))
case("interop/client_streaming", "client_streaming: 4 messages, frames cut across message boundaries",
     "GREQ strict " + req(path="/grpc.testing.TestService/StreamingInputCall", chunks=split(_cs, 10000)).hex(),
     "CALL path=/grpc.testing.TestService/StreamingInputCall ctype=application/grpc meta=0 msgs=[u27182,u8,u1828,u45904]")
_ss = b"".join(lpm(zeros(n)) for n in (31415, 9, 2653, 58979))
case("interop/server_streaming", "server_streaming: 4 response messages",
     "GRESP " + resp(body=_ss, chunks=split(_ss, 7000), trailers=[("grpc-status", "0")]).hex(),
     "STATUS 0 msg= msgs=[u31415,u9,u2653,u58979]")
case("interop/client_compressed_unary", "client_compressed_unary: Compressed-Flag 1, grpc-encoding gzip",
     "GREQ strict " + req(extra=[("grpc-encoding", "gzip")], body=lpm(b"\x1f\x8b\x08\x00", compressed=True)).hex(),
     "CALL path=/grpc.testing.TestService/UnaryCall ctype=application/grpc meta=1 msgs=[c4]")
case("interop/client_compressed_unary-probe", "client_compressed_unary: the probe the server must reject (flag 1, no encoding)",
     "GREQ strict " + req(body=lpm(b"\x1f\x8b\x08\x00", compressed=True)).hex(), "NOCALL")
case("interop/custom_metadata", "custom_metadata: x-grpc-test-echo-initial and x-grpc-test-echo-trailing-bin",
     "GREQ strict " + req(extra=[("x-grpc-test-echo-initial", "test_initial_metadata_value"),
                                 ("x-grpc-test-echo-trailing-bin", base64.b64encode(b"\xab\xab\xab").decode())],
                         body=lpm(b"")).hex(), "CALL path=/grpc.testing.TestService/UnaryCall ctype=application/grpc meta=2 msgs=[u0]")
case("interop/custom_metadata-resp", "custom_metadata: echoed trailing binary metadata in the trailers",
     "GRESP " + resp(extra=[("x-grpc-test-echo-initial", "test_initial_metadata_value")], body=lpm(b""),
                     trailers=[("grpc-status", "0"), ("x-grpc-test-echo-trailing-bin", "q6ur")]).hex(),
     "STATUS 0 msg= msgs=[u0]")
case("interop/status_code_and_message", "status_code_and_message: code 2, message \"test status message\"",
     "GRESP " + resp(body=lpm(b""), trailers=[("grpc-status", "2"), ("grpc-message", "test status message")]).hex(),
     "STATUS 2 msg=%s " % b"test status message".hex())
_special = "\t\ntest with whitespace\r\nand Unicode BMP ☺ and non-BMP \U0001f608\t\n"
_pct = urllib.parse.quote(_special.encode("utf-8"), safe=" !\"#$&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~")
case("interop/special_status_message", "special_status_message: percent-encoded grpc-message, decoded by the client",
     "GRESP " + resp(body=lpm(b""), trailers=[("grpc-status", "2"), ("grpc-message", _pct)]).hex(),
     "STATUS 2 msg=%s " % _special.encode("utf-8").hex(), "Grpc.v keeps grpc-message percent-encoded (docs/grpc.md)")
case("interop/unimplemented_method", "unimplemented_method: Trailers-Only with code 12",
     "GRESP " + resp(extra=[("grpc-status", "12")]).hex(), "STATUS 12 ")
case("interop/unimplemented_service", "unimplemented_service: 404 from a server without the service",
     "GRESP " + resp(status="404", ctype=None).hex(), "STATUS 12 ")


def main():
    exe = sys.argv[1]
    lines = [c[2] for c in C]
    res = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
    outs = res.stdout.splitlines()
    assert len(outs) == len(C)
    bad = []
    kinds = {"exact": 0, "status": 0, "one-of": 0}
    for (cid, src, cmd, expect, note), out in zip(C, outs):
        ok = any(out.startswith(e) if e.endswith(" ") else out == e for e in expect)
        kinds["one-of" if len(expect) > 1 else "status" if expect[0].endswith(" ") else "exact"] += 1
        if not ok:
            bad.append((cid, src, expect, out, note))
    print("%d cases, %d as expected (compared: %d exact, %d status or call only, %d one of several allowed)"
          % (len(C), len(C) - len(bad), kinds["exact"], kinds["status"], kinds["one-of"]))
    for cid, src, expect, out, note in bad:
        print("%s: %s\n  expect: %s\n  model:  %s%s" % (cid, src, " | ".join(expect), out[:200],
                                                       ("\n  note:   " + note) if note else ""))


if __name__ == "__main__":
    main()
