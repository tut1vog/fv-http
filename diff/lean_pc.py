"""Offline target: the Lean 4 parser of Proven-Commons/http (reference only).

`httphead serve` answers `head HEX` (parseHead + framing) and `chunk HEX`
(parseRequest: head, then the body its framing names).  This adapter turns
those answers into a stream like the network targets give: requests in
order, stopping at the first refusal.  The library decides framing only, so
the adapter applies the persistence rule of RFC 9112 §9.3 itself (HTTP/1.0
closes unless Connection has keep-alive; Connection: close closes).  The
adapter is test code, not part of any proof.

A refusal and input that has not fully arrived look the same here
(`parseHead` gives `none` for both), so both end the stream."""
import base64, subprocess

B64 = lambda b: base64.b64encode(b).decode()


class LeanPC:
    def __init__(self, exe):
        self.exe = exe

    def ask(self, op, data: bytes):
        # one process per question: `serve` does not flush stdout per line
        out = subprocess.run([self.exe, "serve"], input=f"{op} {data.hex()}\n",
                             capture_output=True, text=True, timeout=60).stdout
        return out.rstrip("\n").split("\t")

    def stream(self, x: bytes):
        reqs = []
        while x:
            h = self.ask("head", x)
            if h[0] != "OK" or h[3] == "reject":
                break
            c = self.ask("chunk", x)
            if c[0] != "OK":
                break
            lines = bytes.fromhex(h[1]).split(b"\r\n")
            method, target, version = lines[0].split(b" ")
            version = version[5:]  # strip "HTTP/"
            reqs.append([B64(method), B64(target), B64(version), B64(bytes.fromhex(c[2]))])
            conn = b",".join(v for n, _, v in (l.partition(b":") for l in lines[1:])
                             if n.lower() == b"connection").lower()
            opts = {o.strip() for o in conn.split(b",")}
            if b"close" in opts or (version == b"1.0" and b"keep-alive" not in opts):
                break
            x = bytes.fromhex(c[3])
        return reqs
