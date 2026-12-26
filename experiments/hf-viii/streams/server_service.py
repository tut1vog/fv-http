"""One persistent origin, with coded refusal at the HTTP/3 drain boundary."""
from server import fail, h1wire, response, values
from server_codec import Cursor, Decoder
from server_tables import QP
from server_store import http_date
from server_cancel import CancelServer
from server_drain import DrainServer, H3_MAX
from server_ranges import RangeServer


class RequestIntegerLimit(Exception):
    pass


class RequestCursor(Cursor):
    """Distinguish QPACK resource failures from malformed field sections."""

    def number(self, width):
        try:
            n = super().number(width)
        except ValueError:
            # Cursor permits one prefix octet and nine continuation octets.
            raise RequestIntegerLimit from None
        if n >= 1 << 62:
            raise RequestIntegerLimit
        return n


class ServiceDecoder(Decoder):
    def qpack(self, data):
        # Same static subset as Decoder, with explicit request integer limits.
        c = RequestCursor(data)
        if c.number(8) != 0 or c.peek() >= 128:
            raise ValueError()
        c.number(7)
        fields = []
        while c.pos < len(data):
            b = c.peek()
            if b >= 192:
                fields.append(QP[c.number(6)])
            elif b & 0xd0 == 0x50:
                fields.append((QP[c.number(4)][0], c.literal()))
            elif 32 <= b < 64:
                fields.append((c.literal(3), c.literal()))
            else:
                raise ValueError()
        return fields


def ordinary_status(method, path, fields, status):
    if status != 200 or method not in (b'GET', b'HEAD', b'POST'):
        return status
    if path == b'/item' or (method != b'POST' and path in (b'/clock', b'/file')):
        return status
    # Only GET and HEAD select an existing representation. None has a tag.
    exists = method != b'POST'
    required = values(fields, b'if-match')
    if required and not (exists and required == [b'*']):
        return 412
    if exists and values(fields, b'if-none-match') == [b'*']:
        return 304
    return status


class ServiceServer(CancelServer, DrainServer, RangeServer):
    def __init__(self, version):
        # Enter the cooperative initializer at the first applicable layer.
        if version == 3:
            super().__init__(version)
            self.decoder = ServiceDecoder()
        elif version == 2:
            DrainServer.__init__(self, version)
        else:
            RangeServer.__init__(self, version)

    def abort(self, stream, passed=False):
        if self.v != 3:
            raise ValueError('abort requires HTTP/3')
        if passed and stream in self.requests:
            self.completed.append(self.requests[stream]['path'])
        return super().abort(stream, passed)

    def notice(self):
        if self.v == 1:
            raise ValueError('drain requires multiplexing')
        return super().notice()

    def finish_notice(self):
        if self.v == 1:
            raise ValueError('drain requires multiplexing')
        events = super().finish_notice()
        if self.v == 2:
            return events
        # DrainServer lists buffered, unadmitted streams after the control frame.
        # Both directions are still open on these streams.
        result = events[:1]
        for sid, _, _ in events[1:]:
            result.extend(self._terminate(sid, passed=False, read_open=True))
        return result

    def receive(self, event):
        if self.v != 3:
            return DrainServer.receive(self, event)
        sid, _, end = event
        # Signals go straight to CancelServer, including on an unseen stream.
        # Refuse late data before decoding any fields or issuing 100 Continue.
        if end in ('open', 'fin') and 0 <= sid < 1 << 62 and sid % 4 == 0:
            if sid == H3_MAX or (self.limit is not None and sid >= self.limit):
                return self._terminate(sid, passed=False, read_open=end == 'open')
        return super().receive(event)

    def headers(self, sid, data, fin=False):
        try:
            super().headers(sid, data, fin)
        except RequestIntegerLimit:
            self.requests.pop(sid, None)
            self.buffers.pop(sid, None)
            self.closed.add(sid)
            self.cancelled.add(sid)
            fail('QPACK_DECOMPRESSION_FAILED', sid, 'stream')

    def emit(self, data):
        # A stream error may be escalated. Never reset an idle stream.
        if data[3] == 3:
            sid = int.from_bytes(data[5:9], 'big')
            if sid > self.high or sid % 2 == 0:
                fail('FRAME_SIZE_ERROR', sid)
        super().emit(data)

    def reject(self, status):
        _, fields, body = response(None, None, None, status)
        fields.append((b'date', http_date(self.now)))
        self.out.append(h1wire(status, fields, body, close=True))
        self.h1_draining = True

    def reply(self, sid, status, fields, body):
        if status >= 200 and not values(fields, b'date'):
            fields = fields + [(b'date', http_date(self.now))]
        super().reply(sid, status, fields, body)

    def complete_request(self, sid, req):
        fields = req['fields']
        cookies = values(fields, b'cookie')
        if len(cookies) > 1:
            first = fields.index((b'cookie', cookies[0]))
            fields = [pair for pair in fields if pair[0] != b'cookie']
            fields.insert(first, (b'cookie', b'; '.join(cookies)))
            req['fields'] = fields
        # A trace request takes a separate trailer path before respond().
        req['status'] = ordinary_status(req['method'], req['path'], fields, req['status'])
        super().complete_request(sid, req)

    def respond(self, method, path, fields, body, status=200):
        if self.v == 1:
            status = ordinary_status(method, path, fields, status)
        code, headers, content = super().respond(method, path, fields, body, status)
        if code == 304:
            headers = [(n, v) for n, v in headers if n != b'content-length']
        return code, headers, content
