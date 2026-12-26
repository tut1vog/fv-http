"""Stateful HPACK encoder for one direction."""

from collections import deque
from itertools import chain


# HpackTables.static_table, in lookup order.
_STATIC = (
    (b':authority', b''),
    (b':method', b'GET'),
    (b':method', b'POST'),
    (b':path', b'/'),
    (b':path', b'/index.html'),
    (b':scheme', b'http'),
    (b':scheme', b'https'),
    (b':status', b'200'),
    (b':status', b'204'),
    (b':status', b'206'),
    (b':status', b'304'),
    (b':status', b'400'),
    (b':status', b'404'),
    (b':status', b'500'),
    (b'accept-charset', b''),
    (b'accept-encoding', b'gzip, deflate'),
    (b'accept-language', b''),
    (b'accept-ranges', b''),
    (b'accept', b''),
    (b'access-control-allow-origin', b''),
    (b'age', b''),
    (b'allow', b''),
    (b'authorization', b''),
    (b'cache-control', b''),
    (b'content-disposition', b''),
    (b'content-encoding', b''),
    (b'content-language', b''),
    (b'content-length', b''),
    (b'content-location', b''),
    (b'content-range', b''),
    (b'content-type', b''),
    (b'cookie', b''),
    (b'date', b''),
    (b'etag', b''),
    (b'expect', b''),
    (b'expires', b''),
    (b'from', b''),
    (b'host', b''),
    (b'if-match', b''),
    (b'if-modified-since', b''),
    (b'if-none-match', b''),
    (b'if-range', b''),
    (b'if-unmodified-since', b''),
    (b'last-modified', b''),
    (b'link', b''),
    (b'location', b''),
    (b'max-forwards', b''),
    (b'proxy-authenticate', b''),
    (b'proxy-authorization', b''),
    (b'range', b''),
    (b'referer', b''),
    (b'refresh', b''),
    (b'retry-after', b''),
    (b'server', b''),
    (b'set-cookie', b''),
    (b'strict-transport-security', b''),
    (b'transfer-encoding', b''),
    (b'user-agent', b''),
    (b'vary', b''),
    (b'via', b''),
    (b'www-authenticate', b''),
)


def _integer(out, tag, width, n):
    limit = (1 << width) - 1
    out.append(tag | min(n, limit))
    if n >= limit:
        n -= limit
        while n >= 128:
            out.append(0x80 | (n & 127))
            n >>= 7
        out.append(n)


def _literal(out, data):
    _integer(out, 0, 7, len(data))
    out.extend(data)


def _cost(name, value):
    return 32 + len(name) + len(value)


class Encoder:
    def __init__(self):
        self._maximum = self._capacity = 4096
        self._follow = True
        self._pending_min = None
        self._rows = deque()
        self._used = 0

    def _trim(self):
        while self._used > self._capacity:
            self._used -= _cost(*self._rows.pop())

    def _select(self, n):
        if n == self._capacity:
            return
        self._capacity = n
        self._trim()
        if self._pending_min is None or n < self._pending_min:
            self._pending_min = n

    def settings(self, maximum):
        self._maximum = maximum
        self._select(maximum if self._follow else min(maximum, self._capacity))

    def resize(self, n):
        if not 0 <= n <= self._maximum:
            raise ValueError("size outside the negotiated range")
        self._follow = False
        self._select(n)

    def _field(self, out, name, value, never):
        name_index = 0
        for i, (key, val) in enumerate(chain(_STATIC, self._rows), 1):
            if key == name:
                name_index = name_index or i
                if never:
                    break
                if val == value:
                    _integer(out, 0x80, 7, i)
                    return

        cost = _cost(name, value)
        insert = not never and cost <= self._capacity
        if insert:
            _integer(out, 0x40, 6, name_index)
        else:
            _integer(out, 0x10 if never else 0, 4, name_index)
        if not name_index:
            _literal(out, name)
        _literal(out, value)

        # The name reference uses the table before any eviction for this field.
        if insert:
            self._rows.appendleft((name, value))
            self._used += cost
            self._trim()

    def encode(self, fields):
        out = bytearray()
        if self._pending_min is not None:
            _integer(out, 0x20, 5, self._pending_min)
            if self._capacity != self._pending_min:
                _integer(out, 0x20, 5, self._capacity)
            self._pending_min = None
        for name, value, never in fields:
            self._field(out, name, value, never)
        return bytes(out)
