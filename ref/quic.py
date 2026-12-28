"""QUIC transport for the extracted HTTP/3 controller. No HTTP library calls."""
import argparse
import asyncio
from functools import partial
from pathlib import Path
import signal
import subprocess
import sys

from aioquic.asyncio import QuicConnectionProtocol, connect, serve
from aioquic.quic.configuration import QuicConfiguration
from aioquic.quic.events import ConnectionTerminated, HandshakeCompleted, StopSendingReceived, StreamDataReceived, StreamReset

EXE = Path(__file__).resolve().parents[1] / "_build/ref-http"


class Endpoint(QuicConnectionProtocol):
    """Carries QUIC events to the controller and its actions back. Stream
    numbers, frames, waiting and faults are all the controller's business."""

    def __init__(self, *args, authority=None, jobs=(), table=(), **kwargs):
        super().__init__(*args, **kwargs)
        self.authority, self.jobs = authority, jobs
        self.table = table  # with the dynamic table: its size, and how many streams may wait
        self.worker = None
        self.answers = asyncio.get_running_loop().create_future()

    def start(self):
        mode = ["client", self.authority, str(len(self.jobs))]
        if self.authority is None:
            port = self._transport.get_extra_info("sockname")[1]
            mode = ["server", f"127.0.0.1:{port}"]
        self.worker = subprocess.Popen([EXE, "quic-worker", *mode, *map(str, self.table)], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        for method, path, body in self.jobs:
            self.worker.stdin.write(f"job {method} {path} {len(body)}\n".encode() + body)

    def event(self, line, data=b""):
        w = self.worker
        w.stdin.write(line.encode("ascii") + b"\n" + data)
        w.stdin.flush()
        given = []  # the outcome of each request, in order
        while (action := w.stdout.readline()) != b"end\n":
            match action.split():
                case [b"send", i, fin, n]:
                    self._quic.send_stream_data(int(i), w.stdout.read(int(n)), end_stream=fin == b"1")
                    self.transmit()
                case [b"drop", i, code]:
                    self._quic.reset_stream(int(i), int(code))
                    self.transmit()
                case [b"quit", i, code]:
                    self._quic.stop_stream(int(i), int(code))
                    self.transmit()
                case [b"give", i, what, n]:
                    given.append((int(i), what.decode(), w.stdout.read(int(n))))
                case [b"given"]:
                    if not self.answers.done():
                        self.answers.set_result(given)
                case [b"close", code]:
                    self.close(error_code=int(code))
                case _:
                    raise RuntimeError("the controller stopped")

    def leave(self):
        if self.worker:
            self.event("leave")

    def stop(self):
        w, self.worker = self.worker, None
        if w:
            w.stdin.close()
            w.stdout.close()
            w.wait()
        if not self.answers.done():
            self.answers.set_exception(ConnectionError("connection ended"))
            self.answers.exception()  # a server has nobody waiting for it

    def quic_event_received(self, event):
        try:
            # By now the client has checked the certificate.
            if isinstance(event, HandshakeCompleted):
                self.start()
                name = (event.alpn_protocol or "").encode()
                self.event(f"begin {len(name)}", name)
            elif self.worker is None:
                return
            elif isinstance(event, StreamDataReceived):
                self.event(f"came {event.stream_id} {int(event.end_stream)} {len(event.data)}", event.data)
            elif isinstance(event, StreamReset):
                self.event(f"reset {event.stream_id} {event.error_code}")
            elif isinstance(event, StopSendingReceived):
                self.event(f"stopped {event.stream_id} {event.error_code}")
            elif isinstance(event, ConnectionTerminated):
                self.event("ends")
                self.stop()
        except (RuntimeError, OSError) as exc:
            print(f"connection ended: {exc}", file=sys.stderr, flush=True)
            self.stop()
            self.close(error_code=0x102)  # H3_INTERNAL_ERROR


async def request(host, port, ca, jobs, table=()):
    """The outcome of each job (method, path, content), in order, as
    (stream, "status=200" or why there is none, content)."""
    config = QuicConfiguration(is_client=True, alpn_protocols=["h3"], cafile=ca)
    make = partial(Endpoint, authority=f"{host}:{port}", jobs=jobs, table=table)
    async with connect(host, port, configuration=config, create_protocol=make) as p:
        return await asyncio.wait_for(p.answers, 15)


async def listen(port, cert, key, table=()):
    # This listener accepts exactly the local IPv4 authority. The
    # client independently verifies the certificate chain and host.
    from cryptography import x509
    from ipaddress import ip_address
    names = x509.load_pem_x509_certificate(Path(cert).read_bytes()).extensions.get_extension_for_class(x509.SubjectAlternativeName).value
    if ip_address("127.0.0.1") not in names.get_values_for_type(x509.IPAddress):
        raise ValueError("the listener requires a certificate covering 127.0.0.1")
    config = QuicConfiguration(is_client=False, alpn_protocols=["h3"])
    config.load_cert_chain(cert, key)
    live, leaving = set(), asyncio.Event()

    def leave():
        """SIGTERM: every connection says that it takes no more requests,
        and the program ends with the last of them."""
        leaving.set()
        for p in list(live):
            p.leave()

    class Served(Endpoint):
        def start(self):
            super().start()
            live.add(self)

        def stop(self):
            super().stop()
            live.discard(self)

        def quic_event_received(self, event):
            super().quic_event_received(event)
            if leaving.is_set() and isinstance(event, HandshakeCompleted):
                self.leave()
    asyncio.get_running_loop().add_signal_handler(signal.SIGTERM, leave)
    server = await serve("127.0.0.1", port, configuration=config, create_protocol=partial(Served, table=table))
    print("READY", server._transport.get_extra_info("sockname")[1], flush=True)
    try:
        await leaving.wait()
        while live:
            await asyncio.sleep(0.05)
    finally:
        server.close()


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
    c.add_argument("method")
    c.add_argument("--path", default="/")
    c.add_argument("--count", type=int, default=1, choices=range(1, 33))
    for m in (s, c):
        m.add_argument("--table", type=int, nargs=2, default=(), metavar=("OCTETS", "STREAMS"),
                       help="use the dynamic table: its size, and how many streams may wait for it")
    a = parser.parse_args()
    if a.mode == "server":
        await listen(a.port, a.cert, a.key, a.table)
        return 0
    body = sys.stdin.buffer.read() if a.method == "POST" else b""
    good = True
    for sid, what, b in await request(a.host, a.port, a.ca, [(a.method, a.path, body)] * a.count, a.table):
        print(f"stream={sid} {what}", file=sys.stderr)
        sys.stdout.buffer.write(b)
        good = good and what.startswith("status=")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(asyncio.run(main()))
