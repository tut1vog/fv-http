"""Transport adapter for the extracted HTTP/3 worker. No HTTP library calls."""
import argparse
import asyncio
from pathlib import Path
import subprocess
import sys

from aioquic.asyncio import QuicConnectionProtocol, connect, serve
from aioquic.quic.configuration import QuicConfiguration
from aioquic.quic.events import ConnectionTerminated, ProtocolNegotiated, StreamDataReceived, StreamReset

EXE = Path(__file__).resolve().parents[1] / "_build/ref-http"


class Endpoint(QuicConnectionProtocol):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.server = not self._quic.configuration.is_client
        self.worker = None
        self.control = bytearray()
        self.accepted = False
        self.pending = []
        self.waiters = {}
        self.control_ready = asyncio.Event()
        self.failed = None

    def call(self, cmd, data=b""):
        w = self.worker
        w.stdin.write(cmd.encode("ascii") + b"\n" + data)
        w.stdin.flush()
        header = w.stdout.readline()
        if not header:
            raise RuntimeError("endpoint stopped")
        tag, n = header.split()
        data = w.stdout.read(int(n))
        if len(data) != int(n) or tag == b"reject":
            raise RuntimeError("unsupported QUIC stream input")
        return tag, data

    def start(self):
        port = self._transport.get_extra_info("sockname")[1]
        authority = f"127.0.0.1:{port}" if self.server else "-"
        self.worker = subprocess.Popen(
            [EXE, "quic-worker", "server" if self.server else "client", authority],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        _, ctrl = self.call("control")
        self._quic.send_stream_data(self._quic.get_next_available_stream_id(is_unidirectional=True), ctrl)

    def stop(self, reason):
        if self.worker:
            self.worker.stdin.close()
            self.worker.stdout.close()
            self.worker.wait()
            self.worker = None
        self.failed = reason
        self.control_ready.set()
        for f in self.waiters.values():
            if not f.done():
                f.set_exception(reason)

    def quic_event_received(self, event):
        try:
            if isinstance(event, ProtocolNegotiated):
                if event.alpn_protocol != "h3":
                    raise RuntimeError("ALPN mismatch")
                self.start()
            elif isinstance(event, ConnectionTerminated):
                self.stop(ConnectionError("connection closed"))
            elif isinstance(event, StreamReset):
                raise RuntimeError("stream reset")
            elif isinstance(event, StreamDataReceived):
                self.receive(event)
        except (RuntimeError, OSError, ValueError) as exc:
            self.stop(exc)
            self.close(reason_phrase="unsupported input")

    def receive(self, ev):
        i = ev.stream_id
        if i & 2:
            if i != (2 if self.server else 3) or ev.end_stream:
                raise RuntimeError("unsupported control stream")
            self.control.extend(ev.data)
            _, own = self.call("control")
            if len(self.control) >= len(own):
                self.call(f"check {len(self.control)}", self.control)
                self.accepted = True
                self.control_ready.set()
                queued, self.pending = self.pending, []
                for item in queued:
                    self.receive(item)
            return
        if not self.accepted:
            self.pending.append(ev)
            return
        if not self.server and i not in self.waiters:
            raise RuntimeError("unsolicited stream")
        tag, b = self.call(f"step {i} {int(ev.end_stream)} {len(ev.data)}", ev.data)
        if tag == b"write" and self.server:
            self._quic.send_stream_data(i, b, end_stream=True)
        elif tag == b"done" and not self.server:
            self.waiters[i].set_result(b)
        elif tag != b"wait":
            raise RuntimeError("invalid endpoint action")

    async def exchanges(self, authority, jobs):
        await self.control_ready.wait()
        if not self.accepted or self.failed:
            raise self.failed or RuntimeError("no control stream")
        tails = []
        for m, body in jobs:
            _, wire = self.call(f"request {m} {len(authority)} {len(body)}", authority + body)
            i = self._quic.get_next_available_stream_id()
            self.waiters[i] = asyncio.get_running_loop().create_future()
            half = len(wire) // 2
            self._quic.send_stream_data(i, wire[:half])
            tails.append((i, wire[half:]))
        self.transmit()
        await asyncio.sleep(0)
        for i, tail in reversed(tails):
            self._quic.send_stream_data(i, tail, end_stream=True)
        self.transmit()
        return await asyncio.gather(*self.waiters.values())


async def request(host, port, ca, jobs):
    config = QuicConfiguration(is_client=True, alpn_protocols=["h3"], cafile=ca)
    async with connect(host, port, configuration=config, create_protocol=Endpoint) as p:
        return await asyncio.wait_for(p.exchanges(f"{host}:{port}".encode("ascii"), jobs), 15)


async def main():
    parser = argparse.ArgumentParser()
    modes = parser.add_subparsers(dest="mode", required=True)
    s = modes.add_parser("server")
    s.add_argument("port", type=int)
    s.add_argument("cert")
    s.add_argument("key")
    c = modes.add_parser("client")
    c.add_argument("host")
    c.add_argument("port", type=int)
    c.add_argument("ca")
    c.add_argument("method", choices=["GET", "POST"])
    c.add_argument("--count", type=int, default=1, choices=range(1, 33))
    a = parser.parse_args()
    if a.mode == "server":
        # This listener accepts exactly the local IPv4 authority. The
        # client independently verifies the certificate chain and host.
        from cryptography import x509
        from ipaddress import ip_address
        cert = x509.load_pem_x509_certificate(Path(a.cert).read_bytes())
        names = cert.extensions.get_extension_for_class(x509.SubjectAlternativeName).value
        if ip_address("127.0.0.1") not in names.get_values_for_type(x509.IPAddress):
            raise ValueError("the listener requires a certificate covering 127.0.0.1")
        config = QuicConfiguration(is_client=False, alpn_protocols=["h3"])
        config.load_cert_chain(a.cert, a.key)
        server = await serve("127.0.0.1", a.port, configuration=config, create_protocol=Endpoint)
        print("READY", server._transport.get_extra_info("sockname")[1], flush=True)
        try:
            await asyncio.Future()
        finally:
            server.close()
    else:
        body = sys.stdin.buffer.read() if a.method == "POST" else b""
        for b in await request(a.host, a.port, a.ca, [(a.method, body)] * a.count):
            sys.stdout.buffer.write(b)


if __name__ == "__main__":
    asyncio.run(main())
