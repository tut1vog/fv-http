#!/usr/bin/env python3
"""h2spec's server test cases, transcribed, run against the extracted model.

Source: github.com/summerwind/h2spec at af83a65 (2022-06-25, MIT), the
"http2", "hpack" and "generic" groups.  Each case below is one h2spec
TestCase: the frames its Run function writes after conn.Handshake(), and
the outcome its Verify* call accepts.  Nothing is sent to any server: the
bytes go to xcheck.exe, which feeds them to the model (H2Frame, H2State,
H2Flow, H2Settings, Hpack, H2Msg, H2Resp) one frame at a time.

The model is run under two profiles.  `strict` takes every MAY and SHOULD
the rejecting way, `lenient` the accepting way.  A case that h2spec
derives from a MUST has to pass under both; a case that only a MAY
supports has to pass under at least one.

  python3 validation/xcheck/h2spec_cases.py _build/default/validation/xcheck/xcheck.exe
"""
import subprocess
import struct
import sys

# ------------------------------------------------------------ encoding

def frame(t, flags, sid, payload=b""):
    return struct.pack(">I", len(payload))[1:] + bytes([t, flags]) + struct.pack(">I", sid) + payload


DATA, HEADERS, PRIORITY, RST, SETTINGS, PUSH, PING, GOAWAY, WU, CONT = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9
ES, EH, PADDED, PRIO, ACK = 1, 4, 8, 0x20, 1

ERR = {"NO_ERROR": 0, "PROTOCOL_ERROR": 1, "INTERNAL_ERROR": 2, "FLOW_CONTROL_ERROR": 3,
       "SETTINGS_TIMEOUT": 4, "STREAM_CLOSED": 5, "FRAME_SIZE_ERROR": 6, "REFUSED_STREAM": 7,
       "CANCEL": 8, "COMPRESSION_ERROR": 9}


def hlen(n, prefix=7):
    """RFC 7541 §5.1 integer with an [prefix]-bit prefix, flag bits zero."""
    lim = (1 << prefix) - 1
    if n < lim:
        return bytes([n])
    out = [lim]
    n -= lim
    while n >= 128:
        out.append(0x80 | (n & 0x7f))
        n >>= 7
    out.append(n)
    return bytes(out)


def lit(name, value):
    """Literal Header Field without Indexing, new name, no Huffman (§6.2.2)."""
    n, v = name.encode(), value.encode()
    return b"\x00" + hlen(len(n)) + n + hlen(len(v)) + v


def enc(headers):
    return b"".join(lit(n, v) for n, v in headers)


def common(method="GET"):
    # spec.CommonHeaders with the default config: http, port 80, path "/"
    return [(":method", method), (":scheme", "http"), (":path", "/"), (":authority", "127.0.0.1")]


def dummy(n, length=4000):
    # spec.DummyHeaders(c, n) with the default --max-header-length 4000
    return [("x-dummy%d" % i, "x" * length) for i in range(n)]


def settings(*kv):
    return frame(SETTINGS, 0, 0, b"".join(struct.pack(">HI", k, v) for k, v in kv))


def hdrs(sid, headers, es=True, eh=True, prio=None, pad=None):
    block = enc(headers) if isinstance(headers, list) else headers
    flags = (ES if es else 0) | (EH if eh else 0)
    payload = block
    if prio is not None:
        dep, excl, weight = prio
        payload = struct.pack(">I", dep | (0x80000000 if excl else 0)) + bytes([weight]) + payload
        flags |= PRIO
    if pad is not None:
        payload = bytes([pad]) + payload + b"\x00" * pad
        flags |= PADDED
    return frame(HEADERS, flags, sid, payload)


def cont(sid, headers, eh=True):
    block = enc(headers) if isinstance(headers, list) else headers
    return frame(CONT, EH if eh else 0, sid, block)


def data(sid, body, es=True, pad=None):
    if pad is not None:
        return frame(DATA, (ES if es else 0) | PADDED, sid, bytes([len(pad)]) + body + pad)
    return frame(DATA, ES if es else 0, sid, body)


def rst(sid, code):
    return frame(RST, 0, sid, struct.pack(">I", code))


def prio(sid, dep=0, excl=False, weight=255):
    return frame(PRIORITY, 0, sid, struct.pack(">I", dep | (0x80000000 if excl else 0)) + bytes([weight]))


def ping(payload=b"\x00" * 8, ack=False):
    return frame(PING, ACK if ack else 0, 0, payload)


def wu(sid, inc):
    return frame(WU, 0, sid, struct.pack(">I", inc))


def goaway(last, code, dbg=b""):
    return frame(GOAWAY, 0, 0, struct.pack(">II", last, code) + dbg)


PREFACE = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
# conn.Handshake(): preface, SETTINGS(INITIAL_WINDOW_SIZE=65535), and the
# ACK of the server's SETTINGS.
HANDSHAKE = PREFACE + settings((4, 65535)) + frame(SETTINGS, ACK, 0)

# ---------------------------------------------------------------- cases
#
# (id, description, bytes after the handshake, expectation, basis)
# expectation:
#   ("conn", [codes])        VerifyConnectionError: GOAWAY with one of codes
#   ("stream", [codes])      VerifyStreamError: RST_STREAM or GOAWAY with one of codes
#   ("resp", sid)            VerifyHeadersFrame: the request on sid is accepted
#   ("ping", payload)        VerifyPingFrameWithAck
#   ("ping_or_close", p)     VerifyPingFrameOrConnectionClose
#   ("ack",)                 VerifySettingsFrameWithAck (one more than the handshake's)
#   ("ok",)                  no error (h2spec then waits for a DATA frame)
#   ("win", sid, n)          the server may now send exactly n octets on sid
#   ("raw", None)            the case writes its own preface (no handshake)
# basis: "MUST" when the h2spec Requirement is a MUST of RFC 9113/7541,
#        "7540" when RFC 9113 dropped or changed it, "MAY" for a permission.

C = []


CLOSE = set()


def case(cid, desc, frames, expect, basis="MUST", raw=False, close=False):
    C.append((cid, desc, frames if raw else HANDSHAKE + frames, expect, basis))
    if close:
        CLOSE.add(cid)


P8 = b"h2spec\x00\x00"

# --- http2/3.5 HTTP/2 Connection Preface
case("http2/3.5/1", "Sends client connection preface",
     PREFACE + settings((4, 65535)), ("ack",), raw=True)
case("http2/3.5/2", "Sends invalid connection preface",
     b"INVALID CONNECTION PREFACE\r\n\r\n", ("conn", ["PROTOCOL_ERROR"]), raw=True)

# --- http2/4.1 Frame Format
case("http2/4.1/1", "Sends a frame with unknown type",
     b"\x00\x00\x08\x16\x00\x00\x00\x00\x00" + b"\x00" * 8 + ping(), ("ping", b"\x00" * 8))
case("http2/4.1/2", "Sends a frame with undefined flag",
     b"\x00\x00\x08\x06\x16\x00\x00\x00\x00" + b"\x00" * 8, ("ping", b"\x00" * 8))
case("http2/4.1/3", "Sends a frame with reserved field bit",
     b"\x00\x00\x08\x06\x16\x80\x00\x00\x00" + b"\x00" * 8, ("ping", b"\x00" * 8))

# --- http2/4.2 Frame Size
case("http2/4.2/1", "Sends a DATA frame with 2^14 octets in length",
     hdrs(1, common("POST"), es=False) + data(1, b"x" * 16384), ("resp", 1))
case("http2/4.2/2", "Sends a large size DATA frame that exceeds the SETTINGS_MAX_FRAME_SIZE",
     hdrs(1, common("POST"), es=False) + data(1, b"x" * 16385), ("stream", ["FRAME_SIZE_ERROR"]))
case("http2/4.2/3", "Sends a large size HEADERS frame that exceeds the SETTINGS_MAX_FRAME_SIZE",
     hdrs(1, common() + dummy(5)), ("conn", ["FRAME_SIZE_ERROR"]))

# --- http2/4.3 Header Compression and Decompression
case("http2/4.3/1", "Sends invalid header block fragment",
     b"\x00\x00\x01\x01\x05\x00\x00\x00\x01\x40", ("conn", ["COMPRESSION_ERROR"]))
case("http2/4.3/2", "Sends a PRIORITY frame while sending the header blocks",
     hdrs(1, common(), es=False, eh=False) + prio(1) + cont(1, dummy(1)), ("conn", ["PROTOCOL_ERROR"]))
case("http2/4.3/3", "Sends a HEADERS frame to another stream while sending the header blocks",
     hdrs(1, common(), es=False, eh=False) + hdrs(3, common()) + cont(1, dummy(1)),
     ("conn", ["PROTOCOL_ERROR"]))

# --- http2/5.1 Stream States
case("http2/5.1/1", "idle: Sends a DATA frame", data(1, b"test"),
     ("stream", ["PROTOCOL_ERROR", "STREAM_CLOSED"]))
case("http2/5.1/2", "idle: Sends a RST_STREAM frame", rst(1, ERR["CANCEL"]), ("conn", ["PROTOCOL_ERROR"]))
case("http2/5.1/3", "idle: Sends a WINDOW_UPDATE frame", wu(1, 100), ("conn", ["PROTOCOL_ERROR"]))
case("http2/5.1/4", "idle: Sends a CONTINUATION frame", cont(1, common()), ("conn", ["PROTOCOL_ERROR"]))
case("http2/5.1/5", "half closed (remote): Sends a DATA frame",
     hdrs(1, common()) + data(1, b"test"), ("stream", ["STREAM_CLOSED"]))
case("http2/5.1/6", "half closed (remote): Sends a HEADERS frame",
     hdrs(1, common()) + hdrs(1, common()), ("stream", ["STREAM_CLOSED"]))
case("http2/5.1/7", "half closed (remote): Sends a CONTINUATION frame",
     hdrs(1, common()) + cont(1, common()), ("stream", ["STREAM_CLOSED", "PROTOCOL_ERROR"]))
case("http2/5.1/8", "closed: Sends a DATA frame after sending RST_STREAM frame",
     hdrs(1, common(), es=False) + rst(1, ERR["CANCEL"]) + data(1, b"test"), ("stream", ["STREAM_CLOSED"]))
case("http2/5.1/9", "closed: Sends a HEADERS frame after sending RST_STREAM frame",
     hdrs(1, common(), es=False) + rst(1, ERR["CANCEL"]) + hdrs(1, common()), ("stream", ["STREAM_CLOSED"]),
     basis="MAY")
case("http2/5.1/10", "closed: Sends a CONTINUATION frame after sending RST_STREAM frame",
     hdrs(1, common(), es=False) + rst(1, ERR["CANCEL"]) + cont(1, dummy(1)),
     ("stream", ["STREAM_CLOSED", "PROTOCOL_ERROR"]))
# The next three wait (VerifyStreamClose) for the server to finish its
# response, which closes the stream on the server side too.  The model has
# no server sender in the loop, so with close=True the driver applies the
# server's own HEADERS+END_STREAM through H2State.send_step as soon as the
# request is accepted.
case("http2/5.1/11", "closed: Sends a DATA frame", hdrs(1, common()) + data(1, b"test"),
     ("stream", ["STREAM_CLOSED"]), close=True)
case("http2/5.1/12", "closed: Sends a HEADERS frame", hdrs(1, common()) + hdrs(1, common()),
     ("conn", ["STREAM_CLOSED"]), close=True, basis="MAY")
case("http2/5.1/13", "closed: Sends a CONTINUATION frame", hdrs(1, common()) + cont(1, dummy(1)),
     ("conn", ["STREAM_CLOSED", "PROTOCOL_ERROR"]), close=True)

# --- http2/5.1.1 Stream Identifiers
case("http2/5.1.1/1", "Sends even-numbered stream identifier", hdrs(2, common()), ("conn", ["PROTOCOL_ERROR"]))
case("http2/5.1.1/2", "Sends stream identifier that is numerically smaller than previous",
     hdrs(5, common()) + hdrs(3, common()), ("conn", ["PROTOCOL_ERROR"]))

# --- http2/5.1.2 Stream Concurrency (the harness advertises 100)
case("http2/5.1.2/1", "Sends HEADERS frames that causes their advertised concurrent stream limit to be exceeded",
     settings((4, 0)) + b"".join(hdrs(1 + 2 * i, common()) for i in range(101)),
     ("stream", ["PROTOCOL_ERROR", "REFUSED_STREAM"]))

# --- http2/5.3.1 Stream Dependencies
case("http2/5.3.1/1", "Sends HEADERS frame that depends on itself",
     hdrs(1, common(), prio=(1, False, 255)), ("stream", ["PROTOCOL_ERROR"]), basis="7540")
case("http2/5.3.1/2", "Sends PRIORITY frame that depend on itself",
     prio(2 - 1, dep=1), ("stream", ["PROTOCOL_ERROR"]), basis="7540")

# --- http2/5.4.1 Connection Error Handling
case("http2/5.4.1/1", "Sends an invalid PING frame for connection close",
     b"\x00\x00\x08\x06\x00\x00\x00\x00\x03" + b"\x00" * 8, ("conn", ["PROTOCOL_ERROR"]))
case("http2/5.4.1/2", "Sends an invalid PING frame to receive GOAWAY frame",
     b"\x00\x00\x08\x06\x00\x00\x00\x00\x03" + b"\x00" * 8, ("conn", ["PROTOCOL_ERROR"]))

# --- http2/5.5 Extending HTTP/2
case("http2/5.5/1", "Sends an unknown extension frame",
     b"\x00\x00\x08\x16\x00\x00\x00\x00\x00" + b"\x00" * 8 + ping(), ("ping", b"\x00" * 8))
case("http2/5.5/2", "Sends an unknown extension frame in the middle of a header block",
     hdrs(1, common(), eh=False) + b"\x00\x00\x08\x16\x00\x00\x00\x00\x00" + b"\x00" * 8,
     ("conn", ["PROTOCOL_ERROR"]))

# --- http2/6.1 DATA
case("http2/6.1/1", "Sends a DATA frame with 0x0 stream identifier", data(0, b"test"), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.1/2", "Sends a DATA frame on the stream that is not in \"open\" or \"half-closed (local)\" state",
     hdrs(1, common("POST")) + data(1, b"test"), ("stream", ["STREAM_CLOSED"]))
case("http2/6.1/3", "Sends a DATA frame with invalid pad length",
     hdrs(1, common("POST") + [("content-length", "4")], es=False)
     + b"\x00\x00\x05\x00\x09\x00\x00\x00\x01" + b"\x06\x54\x65\x73\x74", ("conn", ["PROTOCOL_ERROR"]))

# --- http2/6.2 HEADERS
case("http2/6.2/1", "Sends a HEADERS frame without the END_HEADERS flag, and a PRIORITY frame",
     hdrs(1, common(), eh=False) + prio(1) + cont(1, dummy(1)), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.2/2", "Sends a HEADERS frame to another stream while sending a HEADERS frame",
     hdrs(1, common(), eh=False) + hdrs(3, common()) + cont(1, dummy(1)), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.2/3", "Sends a HEADERS frame with 0x0 stream identifier", hdrs(0, common()), ("conn", ["PROTOCOL_ERROR"]))
_blk = enc(common())
case("http2/6.2/4", "Sends a HEADERS frame with invalid pad length",
     struct.pack(">I", len(_blk) + 1)[1:] + b"\x01\x0d\x00\x00\x00\x01" + bytes([len(_blk) + 2]) + _blk,
     ("stream", ["PROTOCOL_ERROR"]))

# --- http2/6.3 PRIORITY
case("http2/6.3/1", "Sends a PRIORITY frame with 0x0 stream identifier", prio(0), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.3/2", "Sends a PRIORITY frame with a length other than 5 octets",
     hdrs(1, common(), es=False) + b"\x00\x00\x04\x02\x00\x00\x00\x00\x01" + b"\x80\x00\x00\x01",
     ("stream", ["FRAME_SIZE_ERROR"]))

# --- http2/6.4 RST_STREAM
case("http2/6.4/1", "Sends a RST_STREAM frame with 0x0 stream identifier", rst(0, ERR["CANCEL"]),
     ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.4/2", "Sends a RST_STREAM frame on a idle stream", rst(1, ERR["CANCEL"]), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.4/3", "Sends a RST_STREAM frame with a length other than 4 octets",
     hdrs(1, common(), es=False) + b"\x00\x00\x03\x03\x00\x00\x00\x00\x01" + b"\x00\x00\x00",
     ("stream", ["FRAME_SIZE_ERROR"]))

# --- http2/6.5 SETTINGS
case("http2/6.5/1", "Sends a SETTINGS frame with ACK flag and payload",
     b"\x00\x00\x01\x04\x01\x00\x00\x00\x00" + b"\x00", ("conn", ["FRAME_SIZE_ERROR"]))
case("http2/6.5/2", "Sends a SETTINGS frame with a stream identifier other than 0x0",
     b"\x00\x00\x06\x04\x00\x00\x00\x00\x01" + b"\x00\x03\x00\x00\x00\x64", ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.5/3", "Sends a SETTINGS frame with a length other than a multiple of 6 octets",
     b"\x00\x00\x03\x04\x00\x00\x00\x00\x00" + b"\x00\x03\x00", ("stream", ["PROTOCOL_ERROR", "FRAME_SIZE_ERROR"]))

# --- http2/6.5.2 Defined SETTINGS Parameters
case("http2/6.5.2/1", "SETTINGS_ENABLE_PUSH (0x2): Sends the value other than 0 or 1", settings((2, 2)),
     ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.5.2/2", "SETTINGS_INITIAL_WINDOW_SIZE (0x4): Sends the value above the maximum flow control window size",
     settings((4, 2147483648)), ("conn", ["FLOW_CONTROL_ERROR"]))
case("http2/6.5.2/3", "SETTINGS_MAX_FRAME_SIZE (0x5): Sends the value below the initial value",
     settings((5, 16383)), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.5.2/4", "SETTINGS_MAX_FRAME_SIZE (0x5): Sends the value above the maximum allowed frame size",
     settings((5, 16777216)), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.5.2/5", "Sends a SETTINGS frame with unknown identifier",
     settings((0xff, 1)) + ping(), ("ping", b"\x00" * 8))

# --- http2/6.5.3 Settings Synchronization
case("http2/6.5.3/1", "Sends multiple values of SETTINGS_INITIAL_WINDOW_SIZE",
     settings((4, 100), (4, 1)) + hdrs(1, common()), ("win", 1, 1))
case("http2/6.5.3/2", "Sends a SETTINGS frame without ACK flag", settings((2, 0)), ("ack",))

# --- http2/6.7 PING
case("http2/6.7/1", "Sends a PING frame", ping(P8), ("ping", P8))
case("http2/6.7/2", "Sends a PING frame with ACK", ping(b"invalid\x00", ack=True) + ping(P8), ("ping", P8))
case("http2/6.7/3", "Sends a PING frame with a stream identifier field value other than 0x0",
     b"\x00\x00\x08\x06\x00\x00\x00\x00\x01" + b"\x00" * 8, ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.7/4", "Sends a PING frame with a length field value other than 8",
     b"\x00\x00\x06\x06\x00\x00\x00\x00\x00" + b"\x00" * 6, ("conn", ["FRAME_SIZE_ERROR"]))

# --- http2/6.8 GOAWAY
case("http2/6.8/1", "Sends a GOAWAY frame with a stream identifier other than 0x0",
     b"\x00\x00\x08\x07\x00\x00\x00\x00\x01" + b"\x00" * 8, ("conn", ["PROTOCOL_ERROR"]))

# --- http2/6.9 WINDOW_UPDATE
case("http2/6.9/1", "Sends a WINDOW_UPDATE frame with a flow control window increment of 0",
     wu(0, 0), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.9/2", "Sends a WINDOW_UPDATE frame with a flow control window increment of 0 on a stream",
     hdrs(1, common(), es=False) + wu(1, 0), ("stream", ["PROTOCOL_ERROR"]))
case("http2/6.9/3", "Sends a WINDOW_UPDATE frame with a length other than 4 octets",
     b"\x00\x00\x03\x08\x00\x00\x00\x00\x00" + b"\x00\x00\x01", ("conn", ["FRAME_SIZE_ERROR"]))

# --- http2/6.9.1 The Flow-Control Window
case("http2/6.9.1/1", "Sends SETTINGS frame to set the initial window size to 1 and sends HEADERS frame",
     settings((4, 1)) + hdrs(1, common()), ("win", 1, 1))
case("http2/6.9.1/2", "Sends multiple WINDOW_UPDATE frames increasing the flow control window to above 2^31-1",
     wu(0, 2147483647) + wu(0, 2147483647), ("conn", ["FLOW_CONTROL_ERROR"]))
case("http2/6.9.1/3", "Sends multiple WINDOW_UPDATE frames increasing the flow control window to above 2^31-1 on a stream",
     hdrs(1, common(), es=False) + wu(1, 2147483647) + wu(1, 2147483647), ("stream", ["FLOW_CONTROL_ERROR"]))

# --- http2/6.9.2 Initial Flow-Control Window Size
case("http2/6.9.2/1", "Changes SETTINGS_INITIAL_WINDOW_SIZE after sending HEADERS frame",
     settings((4, 0)) + hdrs(1, common()) + settings((4, 1)), ("win", 1, 1))
# The server sends 3 octets on stream 1 between the two SETTINGS (h2spec
# waits for that DATA frame); the harness cannot make the server send, so
# the expected window is computed from the client's side only: 3 - 3
# (sent) - 1 (shrink) + 2 (WINDOW_UPDATE) = 1.
case("http2/6.9.2/2", "Sends a SETTINGS frame for window size to be negative",
     settings((4, 3)) + hdrs(1, common()) + settings((4, 2)) + wu(1, 2), ("win", 1, 1))
case("http2/6.9.2/3", "Sends a SETTINGS_INITIAL_WINDOW_SIZE settings with an exceeded maximum window size value",
     b"\x00\x00\x06\x04\x00\x00\x00\x00\x00" + b"\x00\x04\x80\x00\x00\x00", ("conn", ["FLOW_CONTROL_ERROR"]))

# --- http2/6.10 CONTINUATION
case("http2/6.10/1", "Sends multiple CONTINUATION frames preceded by a HEADERS frame",
     hdrs(1, common(), eh=False) + cont(1, dummy(1), eh=False) + cont(1, [("x-dummy1", "x" * 4000)]),
     ("resp", 1))
case("http2/6.10/2", "Sends a CONTINUATION frame followed by any frame other than CONTINUATION",
     hdrs(1, common("POST"), es=False, eh=False) + cont(1, dummy(1), eh=False) + data(1, b"test"),
     ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.10/3", "Sends a CONTINUATION frame with 0x0 stream identifier",
     hdrs(1, common(), eh=False) + cont(0, dummy(1)), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.10/4", "Sends a CONTINUATION frame preceded by a HEADERS frame with END_HEADERS flag",
     hdrs(1, common()) + cont(1, dummy(1)), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.10/5", "Sends a CONTINUATION frame preceded by a CONTINUATION frame with END_HEADERS flag",
     hdrs(1, common(), eh=False) + cont(1, dummy(1)) + cont(1, [("x-dummy1", "x")]), ("conn", ["PROTOCOL_ERROR"]))
case("http2/6.10/6", "Sends a CONTINUATION frame preceded by a DATA frame",
     hdrs(1, common("POST"), es=False) + data(1, b"test") + cont(1, dummy(1), eh=False) + cont(0, dummy(1)),
     ("conn", ["PROTOCOL_ERROR"]))

# --- http2/7 Error Codes
case("http2/7/1", "Sends a GOAWAY frame with unknown error code", goaway(0, 0xff) + ping(P8),
     ("ping_or_close", P8))
case("http2/7/2", "Sends a RST_STREAM frame with unknown error code",
     hdrs(1, common("POST"), es=False) + rst(1, 0xff) + ping(), ("ping_or_close", b"\x00" * 8))

# --- http2/8.1 HTTP Request/Response Exchange
case("http2/8.1/1", "Sends a second HEADERS frame without the END_STREAM flag",
     hdrs(1, common("POST"), es=False) + data(1, b"test", es=False) + hdrs(1, [("x-test", "ok")], es=False),
     ("stream", ["PROTOCOL_ERROR"]))

# --- http2/8.1.2 HTTP Header Fields
case("http2/8.1.2/1", "Sends a HEADERS frame that contains the header field name in uppercase letters",
     hdrs(1, common() + [("X-TEST", "ok")]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.1/1", "Sends a HEADERS frame that contains a unknown pseudo-header field",
     hdrs(1, common() + [(":test", "ok")]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.1/2", "Sends a HEADERS frame that contains the pseudo-header field defined for response",
     hdrs(1, common() + [(":status", "200")]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.1/3", "Sends a HEADERS frame that contains a pseudo-header field as trailers",
     hdrs(1, common("POST"), es=False) + data(1, b"test", es=False) + hdrs(1, [(":method", "POST")], es=False),
     ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.1/4", "Sends a HEADERS frame that contains a pseudo-header field that appears in a header block after a regular header field",
     hdrs(1, [("x-test", "ok")] + common()), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.2/1", "Sends a HEADERS frame that contains the connection-specific header field",
     hdrs(1, common() + [("connection", "keep-alive")]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.2/2", "Sends a HEADERS frame that contains the TE header field with any value other than \"trailers\"",
     hdrs(1, common() + [("trailers", "test"), ("te", "trailers, deflate")]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.3/1", "Sends a HEADERS frame with empty \":path\" pseudo-header field",
     hdrs(1, [(":method", "GET"), (":scheme", "http"), (":path", ""), (":authority", "127.0.0.1")]),
     ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.3/2", "Sends a HEADERS frame that omits \":method\" pseudo-header field",
     hdrs(1, common()[1:]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.3/3", "Sends a HEADERS frame that omits \":scheme\" pseudo-header field",
     hdrs(1, [common()[0]] + common()[2:]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.3/4", "Sends a HEADERS frame that omits \":path\" pseudo-header field",
     hdrs(1, common()[:2] + common()[3:]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.3/5", "Sends a HEADERS frame with duplicated \":method\" pseudo-header field",
     hdrs(1, common() + [(":method", "GET")]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.3/6", "Sends a HEADERS frame with duplicated \":scheme\" pseudo-header field",
     hdrs(1, common() + [(":scheme", "http")]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.3/7", "Sends a HEADERS frame with duplicated \":path\" pseudo-header field",
     hdrs(1, common() + [(":path", "/")]), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.6/1", "Sends a HEADERS frame with the \"content-length\" header field which does not equal the DATA frame payload length",
     hdrs(1, common("POST") + [("content-length", "1")], es=False) + data(1, b"test"), ("stream", ["PROTOCOL_ERROR"]))
case("http2/8.1.2.6/2", "Sends a HEADERS frame with the \"content-length\" header field which does not equal the sum of the multiple DATA frames payload length",
     hdrs(1, common("POST") + [("content-length", "1")], es=False) + data(1, b"test", es=False) + data(1, b"test"),
     ("stream", ["PROTOCOL_ERROR"]))

# --- http2/8.2 Server Push
case("http2/8.2/1", "Sends a PUSH_PROMISE frame",
     frame(PUSH, EH, 1, struct.pack(">I", 3) + enc(common())), ("conn", ["PROTOCOL_ERROR"]))

# --- hpack
_c = enc(common())
case("hpack/2.3.3/1", "Sends a indexed header field representation with invalid index",
     hdrs(1, _c + b"\xC6"), ("conn", ["COMPRESSION_ERROR"]))
case("hpack/2.3.3/2", "Sends a literal header field representation with invalid index",
     hdrs(1, _c + b"\x7F\x07\x00"), ("conn", ["COMPRESSION_ERROR"]))
case("hpack/4.2/1", "Sends a dynamic table size update at the end of header block",
     hdrs(1, _c + b"\x21"), ("conn", ["COMPRESSION_ERROR"]))
case("hpack/5.2/1", "Sends a Huffman-encoded string literal representation with padding longer than 7 bits",
     hdrs(1, _c + b"\x00\x85\xf2\xb2\x4a\x84\xff\x84\x49\x50\x9f\xff"), ("conn", ["COMPRESSION_ERROR"]))
case("hpack/5.2/2", "Sends a Huffman-encoded string literal representation padded by zero",
     hdrs(1, _c + b"\x00\x85\xf2\xb2\x4a\x84\xff\x83\x49\x50\x90"), ("conn", ["COMPRESSION_ERROR"]))
case("hpack/5.2/3", "Sends a Huffman-encoded string literal representation containing the EOS symbol",
     hdrs(1, _c + b"\x00\x85\xf2\xb2\x4a\x84\xff\x87\x49\x51\xff\xff\xff\xfa\x7f"), ("conn", ["COMPRESSION_ERROR"]))
case("hpack/6.1/1", "Sends a indexed header field representation with index 0",
     hdrs(1, _c + b"\x80"), ("conn", ["COMPRESSION_ERROR"]))
# 4097 as a 5-bit prefixed integer with the 001 pattern, before the block
case("hpack/6.3/1", "Sends a dynamic table size update larger than the value of SETTINGS_HEADER_TABLE_SIZE",
     hdrs(1, b"\x3f\xe2\x1f" + _c), ("conn", ["COMPRESSION_ERROR"]))

# --- generic (positive cases: a conforming server answers)
case("generic/1/1", "Sends a client connection preface", PREFACE + settings((4, 65535)), ("ack",), raw=True)
case("generic/2/1", "Sends a PRIORITY frame on idle stream", prio(1) + ping(), ("ping", b"\x00" * 8))
case("generic/2/2", "Sends a WINDOW_UPDATE frame on half-closed (remote) stream",
     settings((4, 0)) + hdrs(1, common()) + wu(1, 1), ("ok",))
case("generic/2/3", "Sends a PRIORITY frame on half-closed (remote) stream",
     settings((4, 0)) + hdrs(1, common()) + prio(1) + wu(1, 1), ("ok",))
case("generic/2/4", "Sends a RST_STREAM frame on half-closed (remote) stream",
     hdrs(1, common()) + rst(1, ERR["CANCEL"]) + ping(), ("ping_or_close", b"\x00" * 8))
case("generic/2/5", "Sends a PRIORITY frame on closed stream", hdrs(1, common()) + prio(1) + ping(), ("ping", b"\x00" * 8),
     close=True)
_hb = enc(common())
case("generic/3.10/1", "Sends a CONTINUATION frame",
     hdrs(1, _hb[:5], eh=False) + cont(1, _hb[5:]), ("resp", 1))
case("generic/3.10/2", "Sends multiple CONTINUATION frames",
     hdrs(1, _hb[:5], eh=False) + cont(1, _hb[5:10], eh=False) + cont(1, _hb[10:]), ("resp", 1))
case("generic/3.1/1", "Sends a DATA frame", hdrs(1, common("POST"), es=False) + data(1, b"test"), ("resp", 1))
case("generic/3.1/2", "Sends multiple DATA frames",
     hdrs(1, common("POST"), es=False) + data(1, b"test", es=False) + data(1, b"test"), ("resp", 1))
case("generic/3.1/3", "Sends a DATA frame with padding",
     hdrs(1, common("POST"), es=False) + data(1, b"test", pad=b"\x00" * 5), ("resp", 1))
case("generic/3.2/1", "Sends a HEADERS frame", hdrs(1, common()), ("resp", 1))
case("generic/3.2/2", "Sends a HEADERS frame with padding", hdrs(1, common(), pad=8), ("resp", 1))
case("generic/3.2/3", "Sends a HEADERS frame with priority", hdrs(1, common(), prio=(0, False, 255)), ("resp", 1))
case("generic/3.3/1", "Sends a PRIORITY frame with priority 1", prio(1, weight=0) + hdrs(1, common()), ("resp", 1))
case("generic/3.3/2", "Sends a PRIORITY frame with priority 256", prio(1, weight=255) + hdrs(1, common()), ("resp", 1))
case("generic/3.3/3", "Sends a PRIORITY frame with stream dependency", prio(3, dep=1, weight=0) + hdrs(1, common()),
     ("resp", 1))
case("generic/3.3/4", "Sends a PRIORITY frame with exclusive", prio(1, excl=True, weight=0) + hdrs(1, common()),
     ("resp", 1))
case("generic/3.3/5", "Sends a PRIORITY frame for an idle stream, then send a HEADER frame for a lower stream ID",
     prio(3) + hdrs(1, common()), ("resp", 1))
case("generic/3.4/1", "Sends a RST_STREAM frame", hdrs(1, common(), es=False) + rst(1, ERR["CANCEL"]) + ping(),
     ("ping_or_close", b"\x00" * 8))
case("generic/3.5/1", "Sends a SETTINGS frame",
     settings((1, 4096), (2, 1), (3, 100), (4, 65535), (5, 16384), (6, 65535)), ("ack",))
case("generic/3.7/1", "Sends a PING frame", ping(P8), ("ping", P8))
case("generic/3.8/1", "Sends a GOAWAY frame", goaway(0, 0) + ping(), ("ping_or_close", b"\x00" * 8))
case("generic/3.9/1", "Sends a WINDOW_UPDATE frame with stream ID 0", wu(0, 1) + ping(), ("ping", b"\x00" * 8))
case("generic/3.9/2", "Sends a WINDOW_UPDATE frame with arbitrary stream ID",
     hdrs(1, common(), es=False) + wu(1, 1) + ping(), ("ping", b"\x00" * 8))
for i, m in enumerate(["GET", "HEAD", "POST"]):
    body = b"" if m != "POST" else b"test"
    fr = hdrs(1, common(m), es=(m != "POST")) + (data(1, body) if m == "POST" else b"")
    case("generic/4/%d" % (i + 1), "Sends a %s request" % m, fr, ("resp", 1))
case("generic/4/4", "Sends a POST request with trailers",
     hdrs(1, common("POST"), es=False) + data(1, b"test", es=False) + hdrs(1, [("x-trailer", "ok")]), ("resp", 1))
# generic/5: HPACK representations the server must accept
for i, rep in enumerate([
        b"\xba",
        b"\x40\x87\xb5\x05\xb1\x61\xcc\x5a\x93\x84\x9c\x48\xac\xa4",
        b"\x40\x0a\x75\x73\x65\x72\x2d\x61\x67\x65\x6e\x74\x06\x68\x32\x73\x70\x65\x63",
        b"\x40\x06\x78\x2d\x74\x65\x73\x74\x06\x68\x32\x73\x70\x65\x63",
        b"\x40\x85\xf2\xb2\x4a\x84\xff\x84\x9c\x48\xac\xa4",
        b"\x00\x0a\x75\x73\x65\x72\x2d\x61\x67\x65\x6e\x74\x06\x68\x32\x73\x70\x65\x63",
        b"\x00\x87\xb5\x05\xb1\x61\xcc\x5a\x93\x84\x9c\x48\xac\xa4",
        b"\x00\x06\x78\x2d\x74\x65\x73\x74\x06\x68\x32\x73\x70\x65\x63",
        b"\x00\x85\xf2\xb2\x4a\x84\xff\x84\x9c\x48\xac\xa4",
        b"\x10\x0a\x75\x73\x65\x72\x2d\x61\x67\x65\x6e\x74\x06\x68\x32\x73\x70\x65\x63",
        b"\x10\x87\xb5\x05\xb1\x61\xcc\x5a\x93\x84\x9c\x48\xac\xa4",
        b"\x10\x06\x78\x2d\x74\x65\x73\x74\x06\x68\x32\x73\x70\x65\x63",
        b"\x10\x85\xf2\xb2\x4a\x84\xff\x84\x9c\x48\xac\xa4",
        b"\x3f\xe1\x1f",
        b"\x20"]):
    # the size updates go first, as h2spec's generic/5 sends them
    blk = (rep + _c) if rep[0] & 0xe0 == 0x20 else (_c + rep)
    case("generic/5/%d" % (i + 1), "HPACK representation %s" % rep[:4].hex(), hdrs(1, blk), ("resp", 1))

# ------------------------------------------------- supplementary cases
# Variants of the h2spec flow-control cases above, written for this check
# (not in h2spec).  They separate the two windows of RFC 9113 §5.2: the
# receive window that DATA debits and the send window that WINDOW_UPDATE
# credits.
case("extra/flow/1", "65535 octets of DATA, then WINDOW_UPDATE(0, 2^31-1): the send window overflows",
     hdrs(1, common("POST"), es=False) + b"".join(data(1, b"x" * 16383, es=False) for _ in range(4))
     + data(1, b"x" * 3, es=False) + wu(0, 2147483647), ("conn", ["FLOW_CONTROL_ERROR"]))
case("extra/flow/2", "WINDOW_UPDATE(0, 2^31-1-65535), then 80000 octets on two streams: past the connection's 65535-octet receive window",
     hdrs(1, common("POST"), es=False) + hdrs(3, common("POST"), es=False) + wu(0, 2147483647 - 65535)
     + b"".join(data(sid, b"x" * 10000, es=False) for _ in range(4) for sid in (1, 3)),
     ("stream", ["FLOW_CONTROL_ERROR"]), basis="MAY")


# -------------------------------------------------------------- runner

def judge(expect, out):
    ev = out.split()
    errs = [e for e in ev if e.startswith("GOAWAY:") or e.startswith("RST:")]
    first = errs[0] if errs else None
    kind = expect[0]
    if kind == "conn":
        if first and first.startswith("GOAWAY:") and first.split(":")[1] in expect[1]:
            return "pass"
        if first and first.startswith("GOAWAY:"):
            return "code"
        if first:
            return "scope"
        return "wider"
    if kind == "stream":
        if first and first.split(":")[-1] in expect[1]:
            return "pass"
        return "code" if first else "wider"
    if kind == "resp":
        if errs:
            return "narrower"
        return "pass" if ("RESP:%d" % expect[1]) in ev else "narrower"
    if kind in ("ping", "ping_or_close"):
        want = "PINGACK:" + expect[1].hex()
        if want in ev and not any(e.startswith("GOAWAY:") for e in ev[:ev.index(want)]):
            return "pass"
        if kind == "ping_or_close" and any(e.startswith("GOAWAY:") for e in ev):
            return "pass"
        return "narrower"
    if kind == "ack":
        acks = ev.count("SETTINGSACK")
        need = 1 if expect == ("ack",) and False else None
        return "pass" if acks >= 1 and not errs else "narrower"
    if kind == "ok":
        return "pass" if not errs else "narrower"
    if kind == "win":
        w = [e for e in ev if e.startswith("WIN:%d=" % expect[1])]
        if errs:
            return "narrower"
        return "pass" if w and w[0].split("=")[1] == str(expect[2]) else "window"
    raise ValueError(kind)


def run_sharded(exe, lines):
    """Answer `lines` with xcheck.exe, split across one process per CPU.

    Each H2 line is a case on its own: xcheck.exe sets the profile (and
    "+close") from the line and keeps nothing from one line to the next,
    so line i goes to process i mod n and the answers are put back in
    input order.  The result is the same as one process reading them all.
    """
    import os
    from concurrent.futures import ThreadPoolExecutor
    n = max(1, min(len(lines), os.cpu_count() or 1))
    def one(j):
        part = lines[j::n]
        res = subprocess.run([exe], input="\n".join(part) + "\n", capture_output=True, text=True, check=True)
        out = res.stdout.splitlines()
        assert len(out) == len(part), (len(out), len(part))
        return out
    with ThreadPoolExecutor(n) as ex:
        parts = list(ex.map(one, range(n)))
    outs = [None] * len(lines)
    for j, part in enumerate(parts):
        outs[j::n] = part
    return outs


def main():
    exe = sys.argv[1]
    md = "--markdown" in sys.argv
    lines = []
    for cid, desc, x, expect, basis in C:
        for p in ("strict", "lenient"):
            lines.append("H2 %s%s %s" % (p, "+close" if cid in CLOSE else "", x.hex()))
    outs = run_sharded(exe, lines)
    assert len(outs) == len(lines), (len(outs), len(lines))
    rows = []
    for i, (cid, desc, x, expect, basis) in enumerate(C):
        so, lo = outs[2 * i], outs[2 * i + 1]
        js, jl = judge(expect, so), judge(expect, lo)
        rows.append((cid, desc, expect, basis, js, jl, so, lo))
    def ok(r):
        basis, js, jl = r[3], r[4], r[5]
        return (js == "pass" and jl == "pass") if basis == "MUST" else (js == "pass" or jl == "pass")
    npass = sum(1 for r in rows if ok(r))
    print("%d cases, %d as expected (MUST: under both profiles; MAY/7540: under at least one)" % (len(rows), npass))
    for r in rows:
        cid, desc, expect, basis, js, jl, so, lo = r
        if ok(r) and not (basis != "MUST" and "--all" in sys.argv):
            continue
        exp = expect[0] + ("" if len(expect) == 1 else " " + (",".join(expect[1]) if isinstance(expect[1], list) else str(expect[1:])))
        def short(o):
            return " ".join(e for e in o.split() if not e.startswith("WIN:conn") and not e.startswith("PEERINIT"))[:160]
        print("%s [%s] %s\n  expect: %s\n  strict:  %s  (%s)\n  lenient: %s  (%s)" % (
            cid, basis, desc, exp, js, short(so), jl, short(lo)))


if __name__ == "__main__":
    main()
