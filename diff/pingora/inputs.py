"""Witness inputs for the Pingora probes (docs/pingora-profile.md).

python3 inputs.py REQ_DIR RESP_DIR writes one file per witness; run
fvprobe on REQ_DIR/* and fvresp on RESP_DIR/* (file names select the
request method for fvresp: head_, connect_, upg_)."""
import os, sys

C = b"\r\n"
def msg(lines, body=b""):
    return b"".join(l.encode() + C for l in lines) + C + body

TE = ['POST / HTTP/1.1', 'Host: a', 'Transfer-Encoding: chunked']
REQ = {
    "target": msg(['GET /a"b HTTP/1.1', 'Host: a']),
    "frag": msg(['GET /a#b HTTP/1.1', 'Host: a']),
    "space": msg(['GET /a b HTTP/1.1', 'Host: a']),
    "nohost": msg(['GET / HTTP/1.1']),
    "te": msg(['POST / HTTP/1.1', 'Host: a', 'Transfer-Encoding: @, chunked'], b"0\r\n\r\n"),
    "conn": msg(['GET / HTTP/1.1', 'Host: a', 'Connection: foo', 'Connection: close']),
    "connect": msg(['CONNECT a:1 HTTP/1.1', 'Host: a:1', 'Content-Length: 1'], b"X"),
    "tecl": msg(['POST / HTTP/1.1', 'Host: a', 'Content-Length: 3', 'Transfer-Encoding: chunked'], b"1\r\nx\r\n0\r\n\r\n"),
    "cl2": msg(['POST / HTTP/1.1', 'Host: a', 'Content-Length: 1, 1'], b"xy"),
    "lf": b"GET / HTTP/1.1\nHost: a\n\n",
    "gzip": msg(['POST / HTTP/1.1', 'Host: a', 'Transfer-Encoding: gzip;q=1, chunked'], b"0\r\n\r\n"),
    "foldtr": msg(TE, b"0\r\na: b\r\n c\r\n\r\n"),
    "te10": msg(['POST / HTTP/1.0', 'Transfer-Encoding: chunked'], b"0\r\n\r\n"),
    "userinfo": msg(['GET http://u@a/ HTTP/1.1', 'Host: a']),
    "ch_empty_size": msg(TE, b"\r\n\r\n"),
    "ch_size_ws": msg(TE, b"1 \r\nx\r\n0\r\n\r\n"),
    "ch_ext_any": msg(TE, b"1;=\r\nx\r\n0\r\n\r\n"),
    "ch_ext_lf": msg(TE, b"1;a\nb\r\nx\r\n0\r\n\r\n"),
    "ch_trailer": msg(TE, b"0\r\nfoo\r\n\r\n"),
    "ch_split": msg(TE, b"5;a\nbcd\r\n\r\n0\r\n\r\n0\r\n\r\n"),
}
RESP = {
    "cl": msg(["HTTP/1.1 200 OK", "Content-Length: 2"], b"hiX"),
    "chunked": msg(["HTTP/1.1 200 OK", "Transfer-Encoding: chunked"], b"1\r\na\r\n0\r\n\r\nX"),
    "te_comma": msg(["HTTP/1.1 200 OK", "Transfer-Encoding: chunked,"], b"0\r\n\r\nX"),
    "te_param": msg(["HTTP/1.1 200 OK", "Transfer-Encoding: chunked;a=b"], b"0\r\n\r\nX"),
    "te_gzip": msg(["HTTP/1.1 200 OK", "Transfer-Encoding: chunked, gzip"], b"0\r\n\r\nX"),
    "tecl": msg(["HTTP/1.1 200 OK", "Content-Length: 1", "Transfer-Encoding: chunked"], b"0\r\n\r\nX"),
    "s101": msg(["HTTP/1.1 101 Switching Protocols", "Content-Length: 1"], b"XY"),
    "upg_101": msg(["HTTP/1.1 101 Switching Protocols", "Connection: upgrade", "Upgrade: websocket"], b"XY"),
    "s100": msg(["HTTP/1.1 100 Continue"], msg(["HTTP/1.1 200 OK", "Content-Length: 1"], b"XY")),
    "s204": msg(["HTTP/1.1 204 No Content", "Content-Length: 1"], b"X"),
    "head_cl": msg(["HTTP/1.1 200 OK", "Content-Length: 5"], b"X"),
    "connect_200": msg(["HTTP/1.1 200 OK", "Content-Length: 1"], b"XY"),
    "conn2": msg(["HTTP/1.1 200 OK", "Content-Length: 1", "Connection: foo", "Connection: close"], b"X"),
    "fold": msg(["HTTP/1.1 200 OK", "X-A: a", " b", "Content-Length: 1"], b"X"),
    "fold_cl": msg(["HTTP/1.1 200 OK", "Content-Length: 1", " 2"], b"XY"),
    "fold_te": msg(["HTTP/1.1 200 OK", "Transfer-Encoding: gzip,", " chunked"], b"0\r\n\r\nX"),
    "wscolon": msg(["HTTP/1.1 200 OK", "Content-Length : 1"], b"XY"),
    "noreason": msg(["HTTP/1.1 200", "Content-Length: 1"], b"XY"),
    "lead_crlf": b"\r\n" + msg(["HTTP/1.1 200 OK", "Content-Length: 1"], b"XY"),
    "v10_ka": msg(["HTTP/1.0 200 OK", "Content-Length: 1"], b"X"),
    "cl_bad": msg(["HTTP/1.1 200 OK", "Content-Length: 1, 2"], b"XY"),
    "close_delim": msg(["HTTP/1.1 200 OK"], b"XY"),
    "s000": msg(["HTTP/1.1 000 X", "Content-Length: 0"]),
    "s600": msg(["HTTP/1.1 600 X", "Content-Length: 0"]),
}

if __name__ == "__main__":
    for d, ws in ((sys.argv[1], REQ), (sys.argv[2], RESP)):
        os.makedirs(d, exist_ok=True)
        for k, v in ws.items():
            with open(os.path.join(d, k), "wb") as f:
                f.write(v)
