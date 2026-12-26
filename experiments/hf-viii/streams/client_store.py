"""Private, validation-only /item copy for the clocked stream experiment."""

from client import Client, items, length, values


def _tag(fields):
    tags = values(fields, b'etag')
    if len(tags) != 1:
        return None
    tag = tags[0]
    quoted = tag[2:] if tag.startswith(b'W/') else tag
    if len(quoted) < 2 or quoted[:1] != b'"' or quoted[-1:] != b'"':
        return None
    if all(c == 33 or 35 <= c <= 126 or c >= 128 for c in quoted[1:-1]):
        return tag
    return None


def _no_store(fields):
    return any(d.partition(b'=')[0].rstrip() == b'no-store'
               for d in items(fields, b'cache-control'))


class StoreClient(Client):
    def __init__(self, version):
        super().__init__(version)
        self.now = 0
        self._pending = {}
        self._discard()

    def _discard(self):
        self.current = self._validator = None

    def read(self):
        fields = []
        if self._validator is not None:
            fields.append((b'if-none-match', self._validator))
        return self.request(b'GET', b'/item', fields, b'')

    def request(self, method, target, fields, body):
        fields = list(fields)
        number = self.count
        events = super().request(method, target, fields, body)
        if target == b'/item':
            self._pending[number] = method, _no_store(fields)
        return events

    def receive(self, event):
        events, replies = super().receive(event)
        for number, status, fields, body in replies:
            if status >= 200 and number in self._pending:
                method, private_blocked = self._pending.pop(number)
                self._update(method, private_blocked, status, fields, body)
        return events, replies

    def _update(self, method, private_blocked, status, fields, body):
        if method == b'POST':
            if 200 <= status < 400:
                self._discard()
            return
        if method not in (b'GET', b'HEAD') or status not in (200, 304):
            return

        tag = _tag(fields)
        if private_blocked or _no_store(fields):
            self._discard()
        elif method == b'GET' and status == 200:
            self.current, self._validator = body, tag
        elif self.current is not None:
            # A caller's condition could refer to a different representation.
            # Never attach a new tag to old bytes on HEAD or 304.
            size = length(fields, 'invalid representation length', None)
            if size not in (None, len(self.current)):
                self._discard()
            elif status == 304:
                if tag is None or self._validator is None:
                    self._discard()
                elif tag != self._validator:
                    if tag.startswith(b'W/') and tag[2:] == self._validator:
                        self._validator = tag
                    else:
                        self._discard()
            elif values(fields, b'etag') and (tag is None or tag != self._validator):
                self._discard()
