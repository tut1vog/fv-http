"""Persistent /file resource with ordered byte range support."""
from server import REASONS, decimal, values
from server_session import SessionServer
from server_store import http_date, matches
from server_utc import _read, _render

REASONS.setdefault(204, b'No Content')
REASONS.setdefault(416, b'Range Not Satisfiable')
BINARY = b'application/octet-stream'


def intervals(value, size):
    """None means ignore, [] unsatisfiable. Compare unbounded positions as digits."""
    unit, _, raw = value.partition(b'=')
    if unit.lower() != b'bytes':
        return None
    limit = decimal(size)

    def bounded(digits):
        return size if (len(digits), digits) > (len(limit), limit) else int(digits)

    result = []
    seen = False
    for item in raw.split(b','):
        item = item.strip(b' \t')
        if not item:
            continue
        seen = True
        first, dash, last = item.partition(b'-')
        if not dash or (last and not last.isdigit()):
            return None
        if not first:
            if not last:
                return None
            start = size - bounded(last.lstrip(b'0') or b'0')
            end = size - 1
        else:
            if not first.isdigit():
                return None
            first = first.lstrip(b'0') or b'0'
            start = bounded(first)
            end = size - 1
            if last:
                last = last.lstrip(b'0') or b'0'
                if (len(first), first) > (len(last), last):
                    return None
                end = min(end, bounded(last))
        if start < size:
            result.append((start, end))
    return result if seen else None


def partial(data, spans):
    def description(a, z):
        return b'bytes %d-%d/%d' % (a, z, len(data))

    if len(spans) == 1:
        a, z = spans[0]
        return [(b'content-type', BINARY), (b'content-range', description(a, z))], data[a:z+1]

    boundary = b'FilePart'
    while boundary in data:
        boundary += b"A" if data.count(boundary + b"A") <= data.count(boundary + b"B") else b"B"
    delimiter = b'--' + boundary
    parts = [delimiter + b'\r\nContent-Type: ' + BINARY +
             b'\r\nContent-Range: ' + description(a, z) + b'\r\n\r\n' +
             data[a:z+1] + b'\r\n' for a, z in spans]
    parts.append(delimiter + b'--\r\n')
    return [(b'content-type', b'multipart/byteranges; boundary=' + boundary)], b''.join(parts)


class RangeServer(SessionServer):
    file_body = b'0123456789abcdef'
    file_version = 0
    file_modified = (2016, 12, 31, 23, 59, 59)

    def file_tag(self):
        return b'"f%d"' % self.file_version

    def respond(self, method, path, fields, body, status=200):
        if path != b'/file' or method not in (b'GET', b'HEAD', b'PUT') or status != 200:
            return super().respond(method, path, fields, body, status)
        self.h1_steps = []
        date = http_date(self.now)
        now = _read(self.file_modified, date)
        headers = [(b'date', date), (b'cache-control', b'no-store')]
        empty = [(b'content-length', b'0')]
        write = method == b'PUT'
        if write and (not body or values(fields, b'content-range')):
            return 400, headers + empty, b''

        def instant(name):
            lines = values(fields, name)
            return _read(now, lines[0]) if len(lines) == 1 else None

        tag = self.file_tag()
        required = values(fields, b'if-match')
        if required:
            failed = not matches(required, tag, strong=True)
        else:
            since = instant(b'if-unmodified-since')
            failed = since is not None and self.file_modified > since
        if failed:
            return 412, headers + empty, b''

        excluded = values(fields, b'if-none-match')
        if excluded:
            unchanged = matches(excluded, tag, strong=False)
        else:
            since = instant(b'if-modified-since')
            unchanged = not write and since is not None and self.file_modified <= since
        if unchanged:
            if write:
                return 412, headers + empty, b''
            return 304, headers + [(b'etag', tag)], b''

        if write:
            self.file_body = body
            self.file_version += 1
            self.file_modified = now
            return 204, headers + [(b'etag', self.file_tag()), (b'last-modified', date)], b''

        size = len(self.file_body)
        requested = values(fields, b'range')
        guard = values(fields, b'if-range')
        spans = None
        if method == b'GET' and len(requested) == 1:
            if not guard or guard == [tag] or instant(b'if-range') == self.file_modified:
                spans = intervals(requested[0], size)
        if spans == []:
            return 416, headers + [(b'content-range', b'bytes */%d' % size)] + empty, b''

        headers.append((b'etag', tag))
        if spans is None or not guard:
            headers.extend([(b'last-modified', _render(self.file_modified)), (b'accept-ranges', b'bytes')])
        if spans is None:
            headers.extend([(b'content-type', BINARY), (b'content-length', decimal(size))])
            return 200, headers, b'' if method == b'HEAD' else self.file_body
        metadata, content = partial(self.file_body, spans)
        return 206, headers + metadata + [(b'content-length', decimal(len(content)))], content
