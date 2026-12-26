"""One clock, application state and transport for the persistent service."""
from server import decimal
from server_store import StoreServer, http_date
from server_trail import TrailServer
from server_utc import _read, decide


class ClockStore(StoreServer):
    clock_body = b'abc'
    modified = (2016, 12, 31, 23, 59, 60)

    def respond(self, method, path, fields, body, status=200):
        if path != b'/clock' or method not in (b'GET', b'HEAD', b'PUT') or status != 200:
            return super().respond(method, path, fields, body, status)

        date = http_date(self.now)
        now = _read(self.modified, date)  # Four-digit IMF year needs no century pivot.
        headers = [(b'date', date), (b'cache-control', b'no-store')]
        if method == b'PUT' and not body:
            return 400, headers + [(b'content-length', b'0')], b''

        modified, code, content = decide(now, self.modified, method, fields)
        if code == 412:
            return code, headers + [(b'content-length', b'0')], b''
        if method == b'PUT':
            self.clock_body = body
            self.modified = now
            modified = date
        headers.append((b'last-modified', modified))
        if code == 304:
            return code, headers, b''
        if code == 206:
            content = self.clock_body[:1]
            headers.append((b'content-range', b'bytes 0-0/' + decimal(len(self.clock_body))))
        elif method == b'GET':
            content = self.clock_body
        size = len(self.clock_body) if method == b'HEAD' else len(content)
        headers.extend([(b'content-type', b'application/octet-stream'),
                        (b'content-length', decimal(size))])
        return code, headers, content


class SessionServer(TrailServer, ClockStore):
    """TrailServer delegates both ordinary replies and trace metadata to ClockStore."""
