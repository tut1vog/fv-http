"""Optional Trace-Step trailers on POST /trace."""
from server import Server, elements, frame, h3frame, token
from server_codec import encode

TRACE = b'trace-step'


class TrailServer(Server):
    def __init__(self, version):
        super().__init__(version)
        self.observed = []
        self.h1_steps = []
        self.pending_steps = {}

    def receive_trailers(self, sid, fields):
        steps = self.h1_steps if sid is None else self.requests[sid].setdefault('steps', [])
        for name, value in fields:
            if name == TRACE:
                parts = [part.strip(b' \t') for part in value.split(b',')]
                steps.extend(part for part in parts if token(part))

    def trace(self, fields, steps):
        received = () if TRACE in elements(fields, b'connection') else tuple(steps)
        self.observed.append(received)
        return [(TRACE, step) for step in received + (b'origin',)]

    def respond(self, method, path, fields, body, status=200):
        result = super().respond(method, path, fields, body, status)
        if self.v != 1:
            return result
        steps, self.h1_steps = self.h1_steps, []
        if (method, path, status) != (b'POST', b'/trace', 200):
            return result
        trailers = self.trace(fields, steps)
        headers = [(k, v) for k, v in result[1] if k != b'content-length']
        headers.extend([(b'transfer-encoding', b'chunked'), (b'trailer', TRACE)])
        chunk = b'%x\r\n%s\r\n' % (len(body), body) if body else b''
        lines = b''.join(k + b': ' + v + b'\r\n' for k, v in trailers)
        return status, headers, chunk + b'0\r\n' + lines + b'\r\n'

    def complete_request(self, sid, req):
        if (req['method'], req['path'], req['status']) != (b'POST', b'/trace', 200):
            return super().complete_request(sid, req)
        trailers = self.trace(req['fields'], req.get('steps', ()))
        _, fields, body = super().respond(b'POST', b'/trace', req['fields'], bytes(req['body']))
        fields.append((b'trailer', TRACE))
        initial = encode([(b':status', b'200')] + fields, self.v == 3)
        last = encode(trailers, self.v == 3)
        if self.v == 3:
            data = h3frame(0, body) if body else b''
            self.out.append((sid, h3frame(1, initial) + data + h3frame(1, last), 'fin'))
            return
        self.emit_headers(sid, initial, False)
        if body:
            self.pending_steps[sid] = last
            self.sending[sid] = memoryview(body)
            self.flush()
        else:
            self.emit_headers(sid, last, True)
            self.windows.pop(sid, None)

    def emit_data(self, sid, data, final):
        if final and sid in self.pending_steps:
            super().emit_data(sid, data, False)
            self.emit_headers(sid, self.pending_steps.pop(sid), True)
        else:
            super().emit_data(sid, data, final)

    def retire(self, sid):
        self.pending_steps.pop(sid, None)
        super().retire(sid)
