"""Black-box TCP checks. Only the standard socket layer drives raw fixtures."""
from contextlib import contextmanager
from pathlib import Path
import os
import select
import socket
import subprocess
import sys
import time

EXE = Path(sys.argv[1]).resolve()
HOST = "127.0.0.1"


@contextmanager
def running(*command):
    with subprocess.Popen(command, stdout=subprocess.PIPE) as process:
        try:
            marker, port = process.stdout.readline().split()
            assert marker == b"READY"
            yield int(port)
        finally:
            process.terminate()


def client(port, args, body=b"", ok=True):
    result = subprocess.run([EXE, "client", HOST, str(port), *args.split()],
                            input=body, capture_output=True, timeout=8)
    assert (result.returncode == 0) == ok, (args, result)
    return result.stdout, result.stderr


def exchange(port, parts):
    with socket.create_connection((HOST, port), timeout=5) as s:
        for data in parts:
            s.sendall(data)
        s.shutdown(socket.SHUT_WR)
        return s.makefile("rb").read()


def self_test(port):
    data = b"a\x00b\xff"
    for flags in ["", " --chunk", " --expect", " --chunk --expect"]:
        out, log = client(port, "POST /chunk --stdin" + flags, data)
        assert out == data and b"status=200 trailers=1" in log, (out, log)
        assert (b"status=100" in log) == ("--expect" in flags), log
    out, log = client(port, "GET / --count=3")
    assert out == b"REF" * 3 and b"owner=2 status=200" in log, (out, log)
    assert client(port, "GET / --count=3 --sequential")[0] == b"REF" * 3
    assert client(port, "HEAD /")[0] == b""
    out, log = client(port, "POST /early --expect --stdin", data)
    assert b"status=413" in log and out == b"Content too large"
    for args in ["CONNECT a:80", "GET / --upgrade"]:
        assert b"switched" in client(port, args)[1]
    for data in [b"GET / HTTP/1.1\r\n\r\n",
                 b"POST / HTTP/1.1\r\nHost:a\r\nContent-Length:3\r\n\r\nx"]:
        assert exchange(port, [data]).startswith(b"HTTP/1.1 400 ")
    with socket.create_connection((HOST, port), timeout=5) as s:
        s.sendall(b"POST / HTTP/1.1\r\nHost:a\r\nExpect:100-continue\r\n"
                  b"Transfer-Encoding:chunked\r\n\r\n")
        f = s.makefile("rb")
        assert f.readline().startswith(b"HTTP/1.1 100 ")
        assert f.readline() == b"\r\n"
        s.sendall(b"bad-size!\r\n")
        s.shutdown(socket.SHUT_WR)
        final = f.read()
        assert final.startswith(b"HTTP/1.1 400 ") and b"connection:close" in final.lower(), final
    # Octets that came with the head are not content yet: 100 is still owed.
    wire = exchange(port, [b"POST / HTTP/1.1\r\nHost:a\r\nExpect:100-continue\r\n"
                           b"Transfer-Encoding:chunked\r\n\r\n0\r\n\r\n"])
    assert wire.startswith(b"HTTP/1.1 100 ") and b"\r\n\r\nHTTP/1.1 200 " in wire, wire
    head = b"POST / HTTP/1.1\r\nHost:a\r\nTransfer-Encoding:chunked\r\n\r\n"
    msg = head + b"2\r\n12\r\n1\r\n3\r\n0\r\nx-ref:ok\r\n\r\n"
    last = b"GET / HTTP/1.1\r\nHost:a\r\nConnection:close\r\n\r\n"
    wire = exchange(port, [bytes([c]) for c in msg] + [last + last])
    assert wire.count(b"HTTP/1.1 200 ") == 2 and b"123HTTP" in wire, wire
    print("PASS REF client/server, binary, chunked, trailers, interim, early, pipeline, close, switch, errors")


def policy_test(port):
    def check(request, status):
        wire = exchange(port, [request])
        assert wire.startswith(b"HTTP/1.1 %d " % status), (request, wire)
        if 200 <= status < 500:
            assert wire.lower().count(b"\r\ndate:") == 1 and b" GMT\r\n" in wire, wire
        return wire

    check(b"GET https://a/ HTTP/1.1\r\nHost:a\r\n\r\n", 421)
    check(b"GET / HTTP/1.1\r\nHost:a\r\nIf-None-Match:*\r\n\r\n", 304)
    check(b"POST / HTTP/1.1\r\nHost:a\r\nIf-None-Match:*\r\n\r\n", 412)
    check(b"POST / HTTP/1.1\r\nHost:a\r\nTransfer-Encoding:gzip,chunked\r\n\r\n0\r\n\r\n", 501)
    check(b"POST / HTTP/1.1\r\nHost:a\r\nContent-Encoding:gzip\r\n\r\n", 415)
    check(b"POST / HTTP/1.1\r\nHost:a\r\nExpect:other\r\n\r\n", 417)
    # a long field value takes no more than linear time to check
    start = time.monotonic()
    check(b"GET / HTTP/1.1\r\nHost:a\r\nUser-Agent:" + b"a b"*700 + b"\r\n\r\n", 200)
    assert time.monotonic() - start < 5
    wire = check(b"GET /chunk HTTP/1.0\r\nHost:a\r\n\r\n", 200)
    assert b"transfer-encoding" not in wire.lower()
    assert b"allow:" in check(b"TRACE / HTTP/1.1\r\nHost:a\r\n\r\n", 405).lower()
    check(b"CONNECT b:80 HTTP/1.1\r\nHost:b:80\r\n\r\n", 403)
    for framing in [b"Content-Length:3", b"Transfer-Encoding:chunked"]:
        wire = check(b"CONNECT a:80 HTTP/1.1\r\nHost:a:80\r\n" + framing + b"\r\n\r\nabc", 400)
        assert b"connection:close" in wire.lower() and not wire.endswith(b"abc")
    # Every spelling of zero is no content, and the tunnel starts at the head.
    for zero in [b"0", b"00", b"0, 0", b"0\r\nContent-Length:0"]:
        wire = check(b"CONNECT a:80 HTTP/1.1\r\nHost:a:80\r\nContent-Length:" + zero + b"\r\n\r\nabc", 200)
        assert wire.endswith(b"\r\n\r\nabc"), wire
    # A folded field line is refused, not unfolded.
    wire = check(b"GET / HTTP/1.1\r\nHost:a\r\nx-a:1\r\n 2\r\n\r\n", 400)
    assert b"connection:close" in wire.lower()
    for encoding in [b"", b"IDENTITY"]:
        check(b"POST / HTTP/1.1\r\nHost:a\r\nContent-Encoding:" + encoding + b"\r\n\r\n", 200)
    assert check(b"GET / HTTP/1.1\r\nHost:a\r\nContent-Length:1\r\n\r\nx", 200).endswith(b"REF")
    tail = b"not-http\x00\xff"
    for request, status in [(b"CONNECT a:80 HTTP/1.1\r\nHost:a:80\r\n\r\n", 200),
                            (b"GET / HTTP/1.1\r\nHost:a\r\nConnection:upgrade\r\nUpgrade:ref\r\n\r\n", 101)]:
        assert check(request + tail, status).split(b"\r\n\r\n", 1)[1] == (b"REF" if status == 101 else b"") + tail
    # A request that says "close" is answered with it (RFC 9112 section 9.6),
    # and there is no switch for it.
    wire = check(b"CONNECT a:80 HTTP/1.1\r\nHost:a:80\r\nConnection:close\r\n\r\n", 403)
    assert b"connection:close" in wire.lower(), wire
    wire = check(b"GET / HTTP/1.1\r\nHost:a\r\nConnection:upgrade, close\r\nUpgrade:ref\r\n\r\n" + tail, 200)
    assert b"connection:close" in wire.lower() and wire.endswith(b"REF"), wire
    # A request that breaks off is refused, and nothing after it is served.
    wire = check(b"POST / HTTP/1.1\r\nHost:a\r\nContent-Length:5\r\n\r\nab", 400)
    assert b"connection:close" in wire.lower() and wire.count(b"HTTP/1.1 ") == 1, wire
    for args in ["GET / --stdin", "TRACE / --stdin", "CONNECT a:80 --stdin",
                 "GET http://other/", f"GET http://127.0.0.1:{port}/", f"GET https://127.0.0.1:{port}/", "GET / --expect"]:
        assert b"unsupported request" in client(port, args, b"x", ok=False)[1]
    assert client(port, "POST / --stdin --count=2", b"ok")[0] == b"okok"
    print("PASS routing, preconditions, framing, timestamp, switching, outbound policy")


def server_closes(port):
    # The client never ends its side here: it is the server that must close.
    # What came with the request, or comes while it answers, is not returned.
    tail = b"not-http\x00\xff"
    connect = b"CONNECT a:80 HTTP/1.1\r\nHost:a:80\r\n"
    upgrade = b"GET / HTTP/1.1\r\nHost:a\r\nUpgrade:ref\r\nConnection:upgrade"
    for request, status in [(connect + b"Connection:close\r\n\r\n", 403),
                            (connect + b"Connection:x-a, Close\r\n\r\n", 403),
                            (upgrade + b", close\r\n\r\n", 200),
                            (b"GET / HTTP/1.1\r\nHost:a\r\nConnection:close\r\n\r\n", 200)]:
        for behind in [b"", tail, b"GET / HTTP/1.1\r\nHost:a\r\n\r\n"]:
            with socket.create_connection((HOST, port), timeout=5) as s:
                s.sendall(request + behind)
                wire = b""
                while True:  # a timeout here means that it did not close
                    try:
                        part = s.recv(4096)
                    except ConnectionResetError:  # closed with octets unread
                        break
                    if not part:
                        break
                    wire += part
            assert wire.startswith(b"HTTP/1.1 %d " % status), (request, wire)
            assert wire.count(b"HTTP/1.1 ") == 1 and b"connection:close" in wire.lower(), wire
            assert tail not in wire and wire.split(b"\r\n\r\n", 1)[1] == (b"REF" if status == 200 else b"403"), wire
    # Without "close" the connection stays, and each octet comes back.
    for request, status, first in [(connect + b"\r\n", 200, b""), (upgrade + b"\r\n\r\n", 101, b"REF")]:
        with socket.create_connection((HOST, port), timeout=5) as s:
            f = s.makefile("rb")
            s.sendall(request + tail)
            assert f.readline().startswith(b"HTTP/1.1 %d " % status)
            while f.readline() != b"\r\n":
                pass
            assert f.read(len(first + tail)) == first + tail
            s.sendall(b"more")
            assert f.read(4) == b"more"
    print("PASS server closes by itself after close, tunnel and upgrade otherwise")


def reuse_after_head():
    # No second request is allowed after an ambiguous first response.
    with socket.socket() as listener:
        listener.bind((HOST, 0))
        listener.listen()
        listener.settimeout(5)
        port = str(listener.getsockname()[1])
        head = ["HEAD", "/", "--sequential", "--count=2"]
        for args, header in [
            (head, b"HTTP/1.1 200 OK\r\nTransfer-Encoding:chunked\r\nContent-Length:9"),
            (head, b"HTTP/1.0 200 OK\r\nTransfer-Encoding:chunked\r\nConnection:keep-alive"),
            (["CONNECT", "a:80"], b"HTTP/1.0 200 OK\r\nTransfer-Encoding:chunked"),
        ]:
            with subprocess.Popen([EXE, "client", HOST, port, *args],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
                sock, _ = listener.accept()
                with sock:
                    sock.settimeout(5)
                    received = b""
                    while b"\r\n\r\n" not in received:
                        part = sock.recv(4096)
                        assert part
                        received += part
                    assert received.count(args[0].encode() + b" ") == 1
                    sock.sendall(header + b"\r\n\r\n")
                    assert sock.recv(4096) == b""
                out, log = p.communicate(timeout=5)
                assert p.returncode != 0 and not out and b"owner=0 status=200" in log, log
                assert b"switched" not in log, log
    print("PASS faulty response framing, no reuse, no tunnel")


def staged_response():
    # Deliberately withhold the remainder until stdout proves delivery.
    with socket.socket() as listener:
        listener.bind((HOST, 0))
        listener.listen()
        listener.settimeout(5)
        port = str(listener.getsockname()[1])
        for framing, first, end, success in [
            (b"Content-Length:6", b"abc", b"def", True),
            (b"Transfer-Encoding:chunked", b"3\r\nabc\r\n", b"3\r\ndef\r\n0\r\n\r\n", True),
            (b"Connection:close", b"abc", b"def", True),
            (b"Content-Length:6", b"abc", b"", False),
        ]:
            with subprocess.Popen([EXE, "client", HOST, port, "GET", "/"],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
                sock, _ = listener.accept()
                with sock:
                    sock.settimeout(5)
                    received = b""
                    while b"\r\n\r\n" not in received:
                        part = sock.recv(4096)
                        assert part
                        received += part
                    sock.sendall(b"HTTP/1.1 103 Early Hints\r\n\r\nHTTP/1.1 200 OK\r\n" +
                                 framing + b"\r\n\r\n" + first)
                    assert select.select([p.stdout], [], [], 3)[0], framing
                    assert os.read(p.stdout.fileno(), 3) == b"abc"
                    sock.sendall(end)
                out, log = p.communicate(timeout=5)
                assert (p.returncode == 0) == success and b"owner=0 status=103" in log, log
                if success:
                    assert out == b"def" and b"owner=0 status=200" in log, (out, log)
    print("PASS streaming before completion, 103 ownership, close delimiting, incomplete body")


if __name__ == "__main__":
    staged_response()
    reuse_after_head()
    with running(EXE, "server", "0") as port:
        self_test(port)
        policy_test(port)
        server_closes(port)
