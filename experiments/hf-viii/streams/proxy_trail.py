"""Optional end-to-end Trace-Step extension for the proxy role."""
if __package__:
    from .proxy import Proxy
    from .proxy_message import Message, CL, TE, items, token, require
else:
    from proxy import Proxy
    from proxy_message import Message, CL, TE, items, token, require

TRACE = b'trace-step'


def normalize(fields):
    for name, value in fields:
        if name == TRACE:
            parts = [x.strip(b' \t') for x in value.split(b',')]
            members = [x for x in parts if x]
            require(all(map(token, members)), 'invalid Trace-Step')
            if not members:
                continue
            value = b', '.join(members)
        yield name, value


class TraceMessage(Message):
    trace = False

    def receive_trailers(self, fields):
        if not self.trace:
            return super().receive_trailers(fields)
        if TRACE in items(self.fields, b'connection'):
            return
        self.outgoing_trailers = [(k, v) for k, v in normalize(fields) if k == TRACE]

    def prepare_fields(self, fs, dst, early):
        if not self.trace:
            return fs
        fs = list(normalize(fs))
        # The base translator strips inbound TE. We cannot promise to retain
        # arbitrary response trailers, so do not generate TE on the new hop.
        # A split Expect request can acquire trailers after sending its head.
        if self.outgoing_trailers or early:
            fs.append((b'trailer', TRACE))
            if dst == 1:
                self.send_chunked = True
                fs = [(k, v) for k, v in fs if k not in (CL, TE)]
                fs.append((TE, b'chunked'))
        return fs


class TrailProxy(Proxy):
    message_type = TraceMessage

    def before_body(self, leg, sid, msg, final):
        if leg.down:
            msg.trace = msg.method == b'POST' and msg.path == b'/trace'
        elif not msg.info and not msg.empty:
            msg.trace = self.routes[sid][1].trace
        super().before_body(leg, sid, msg, final)
