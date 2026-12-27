"""Acceptance only. Never imported by the implementation or proof build."""
import http.client
import http.server
import shutil
import subprocess
import sys

from test import EXE, HOST, client, running


class Origin(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def do_GET(self):
        if self.path == "/missing":
            self.send_error(404)
        else:
            self.send_response(200)
            self.send_header("Content-Length", "3")
            self.end_headers()
            self.wfile.write(b"REF")

    def do_POST(self):
        data = self.rfile.read(int(self.headers["Content-Length"]))
        self.send_response(200)
        self.send_header("Transfer-Encoding", "chunked")
        self.end_headers()
        for part in (data[:1], data[1:]):
            self.wfile.write(b"%x\r\n" % len(part) + part + b"\r\n")
            self.wfile.flush()
        self.wfile.write(b"0\r\n\r\n")

    def log_message(self, *args):
        pass


NODE = r"""
const http = require("node:http");
const server = http.createServer((req, res) => {
  if (req.url === "/missing") { res.writeHead(404); res.end(); return; }
  if (req.method === "GET") { res.end("REF"); return; }
  res.setHeader("Trailer", "X-Ref");
  req.on("data", part => res.write(part));
  req.on("end", () => { res.addTrailers({"X-Ref": "done"}); res.end(); });
});
server.listen(0, "127.0.0.1", () => console.log("READY", server.address().port));
"""


def clients(port):
    data = b"ref\x00\xff"
    c = http.client.HTTPConnection(HOST, port, timeout=5)
    try:
        c.request("GET", "/")
        sock = c.sock
        assert c.getresponse().read() == b"REF"
        c.request("POST", "/chunk", iter([data[:2], data[2:]]), encode_chunked=True)
        assert c.getresponse().read() == data and sock is c.sock
        c.putrequest("GET", "/", skip_host=True)
        c.endheaders()
        assert c.getresponse().status == 400
    finally:
        c.close()
    print("PASS Python http.client -> REF")
    url = f"http://{HOST}:{port}/chunk"
    def curl(*args):
        return subprocess.check_output(["curl", "-q", "-sS", "--noproxy", "*",
                                        "--http1.1", "--max-time", "5", *args], input=data)
    assert curl("-H", "Expect: 100-continue", "--data-binary", "@-", url) == data
    assert curl("-w", "%{num_connects}", url, url) == b"REF1REF0"
    assert curl("-H", "Host:", "-w", "%{http_code}", url) == b"400"
    print("PASS curl -> REF")


def servers():
    for name, cmd in [("Python", [sys.executable, __file__, str(EXE), "origin"]),
                      ("Node", [shutil.which("node"), "-e", NODE])]:
        with running(*cmd) as port:
            assert client(port, "GET / --count=2")[0] == b"REFREF"
            data = b"ref\x00\xff"
            assert client(port, "POST / --stdin", data)[0] == data
            assert b"status=404" in client(port, "GET /missing")[1]
            if name == "Node":
                out, log = client(port, "POST / --stdin --chunk --expect", data)
                assert out == data and b"trailers=1" in log and b"status=100" in log
            print(f"PASS REF -> {name}")


if __name__ == "__main__":
    if sys.argv[-1] == "origin":
        with http.server.HTTPServer((HOST, 0), Origin) as server:
            print("READY", server.server_port, flush=True)
            server.serve_forever()
    else:
        with running(EXE, "server", "0") as port:
            clients(port)
        servers()
