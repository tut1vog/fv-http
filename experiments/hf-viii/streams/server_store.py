"""Clocked, connection-local /item origin."""
from server import Server, decimal, response, values


def http_date(now):
    # Unix day zero was Thursday. The supplied interval ends before 2100.
    days, seconds = divmod(now, 86400)
    weekday = b'Thu Fri Sat Sun Mon Tue Wed'.split()[days % 7]
    year = 1970
    while days >= 365 + (year % 4 == 0):
        days -= 365 + (year % 4 == 0)
        year += 1
    months = b'Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split()
    for month, size in zip(months, (31, 28 + (year % 4 == 0), 31, 30, 31, 30,
                                    31, 31, 30, 31, 30, 31)):
        if days < size:
            break
        days -= size
    hour, rest = divmod(seconds, 3600)
    minute, second = divmod(rest, 60)
    return b'%s, %02d %s %04d %02d:%02d:%02d GMT' % (
        weekday, days + 1, month, year, hour, minute, second)


def matches(lines, tag, *, strong):
    """Conditional.etag_list on an existing representation with a strong tag."""
    raw = b','.join(lines).lstrip(b' \t')
    if raw.startswith(b'*'):
        return not raw[1:].strip(b' \t,')
    i = 0
    found = False
    while i < len(raw):
        if raw[i] in b' \t,':
            i += 1
            continue
        weak = raw.startswith(b'W/', i)
        if weak:
            i += 2
        if not raw.startswith(b'"', i):
            return False
        end = raw.find(b'"', i + 1)
        if end < 0 or any(c <= 32 or c == 127 for c in raw[i+1:end]):
            return False
        if (not strong or not weak) and raw[i:end+1] == tag:
            found = True
        i = end + 1
        while i < len(raw) and raw[i] in b' \t':
            i += 1
        if i < len(raw) and raw[i] != 44:
            return False
    return found


class StoreServer(Server):
    now = 1704067200

    def __init__(self, version):
        super().__init__(version)
        self.item = b'alpha'
        self.revision = 1

    def respond(self, method, path, fields, body, status=200):
        date = (b'date', http_date(self.now))
        if path != b'/item' or status != 200 or method not in (b'GET', b'HEAD', b'POST'):
            code, headers, content = super().respond(method, path, fields, body, status)
            return code, [date] + headers, content

        write = method == b'POST'
        private = [date, (b'cache-control', b'no-store')]
        if write and not body:
            return 400, private + [(b'content-length', b'0')], b''

        tag = b'"' + decimal(self.revision) + b'"'
        metadata = [date, (b'cache-control', b'max-age=10'), (b'etag', tag)]
        required = values(fields, b'if-match')
        if required and not matches(required, tag, strong=True):
            status = 412
        elif matches(values(fields, b'if-none-match'), tag, strong=False):
            status = 412 if write else 304
        if status == 412:
            return status, private + [(b'content-length', b'0')], b''
        if status == 304:
            return status, metadata, b''

        if write:
            self.item = body
            self.revision += 1
        code, headers, content = response(method, self.item, body)
        return code, (private if write else metadata) + headers, content
