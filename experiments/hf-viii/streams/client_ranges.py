"""Observe complete, known-size /file partial replies without altering replies."""

from client import lines, values
from client_session import SessionClient
from client_store import _tag


def _number(raw):
    digits = raw.lstrip(b'0') or b'0'
    if not raw.isdigit() or len(digits) > 64:
        raise ValueError('invalid or unsupported position')
    return int(digits)


def _part(fields, data):
    value, = values(fields, b'content-range')
    if value[:6].lower() != b'bytes ':
        raise ValueError('unsupported unit')
    span, size = value[6:].split(b'/')
    first, last = map(_number, span.split(b'-'))
    total = _number(size)
    if not (first <= last < total and last - first + 1 == len(data)):
        raise ValueError('inconsistent byte range')
    return first, last, total, data


def _parts(fields, body):
    types = values(fields, b'content-type')
    media, *params = (types[0] if types else b'').split(b';')
    if len(types) > 1:
        raise ValueError('ambiguous media type')
    if media.strip(b' \t').lower() != b'multipart/byteranges':
        return [_part(fields, body)]

    if values(fields, b'content-range'):
        raise ValueError('outer multipart range')
    param, = params
    name, _, boundary = param.strip(b' \t').partition(b'=')
    if name.lower() != b'boundary' or not boundary.isalnum() or len(boundary) > 70:
        raise ValueError('unsupported boundary')

    # Only a delimiter at the beginning of a line separates binary parts.
    prefix, *blocks, close = (b'\r\n' + body).split(b'\r\n--' + boundary)
    if close.endswith(b'\r\n'):
        close = close[:-2]
    if prefix or not blocks or close.rstrip(b' \t') != b'--':
        raise ValueError('invalid multipart envelope')
    result = []
    for block in blocks:
        padding, _, content = block.partition(b'\r\n')
        header, sep, data = content.partition(b'\r\n\r\n')
        if padding.strip(b' \t') or not sep:
            raise ValueError('invalid part framing')
        part = _part(lines(header.split(b'\r\n')), data)
        if result and part[2] != result[0][2]:
            raise ValueError('conflicting complete lengths')
        result.append(part)
    return result


class RangeClient(SessionClient):
    def __init__(self, version):
        super().__init__(version)
        self.parts = {}
        self._file_gets = set()

    def request(self, method, target, fields, body, steps=()):
        if target == b'/file':
            fields = list(fields)
            validators = values(fields, b'if-range')
            if validators:
                tag = _tag([(b'etag', value) for value in validators])
                if (method != b'GET' or len(values(fields, b'range')) != 1
                        or tag is None or tag.startswith(b'W/')):
                    raise ValueError('/file If-Range requires GET, Range and a strong tag')
        number = self.count
        events = super().request(method, target, fields, body, steps)
        if method == b'GET' and target == b'/file':
            self._file_gets.add(number)
        return events

    def receive(self, event):
        events, replies = super().receive(event)
        for number, status, fields, body in replies:
            if status < 200 or number not in self._file_gets:
                continue
            self._file_gets.remove(number)
            if status == 206:
                try:
                    self.parts[number] = _parts(fields, body)
                except ValueError:
                    # A bad part invalidates the entire application observation.
                    self.parts[number] = []
        return events, replies
