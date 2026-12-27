"""Black-box TCP checks. Only the standard socket layer drives raw fixtures."""
from contextlib import contextmanager
from pathlib import Path
import os
import select
import socket
import subprocess
import sys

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
    assert b"status=413" in client(port, "POST /early --expect --stdin", data)[1]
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
        assert f.read() == b""  # After W_early, HF allows dropping the body.
    head = b"POST / HTTP/1.1\r\nHost:a\r\nTransfer-Encoding:chunked\r\n\r\n"
    msg = head + b"2\r\n12\r\n1\r\n3\r\n0\r\nx-ref:ok\r\n\r\n"
    last = b"GET / HTTP/1.1\r\nHost:a\r\nConnection:close\r\n\r\n"
    wire = exchange(port, [bytes([c]) for c in msg] + [last + last])
    assert wire.count(b"HTTP/1.1 200 ") == 2 and b"123HTTP" in wire, wire
    print("PASS REF client/server, binary, chunked, trailers, interim, early, pipeline, close, switch, errors")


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
    with running(EXE, "server", "0") as port:
        self_test(port)
