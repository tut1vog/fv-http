"""Persistent range service with one protocol-specific lifecycle per connection."""
from client_ranges import RangeClient
from client_drain import DrainClient
from client_cancel import CancelClient
from client_trail import TrailReply


class _ServiceReply(TrailReply):
    def headers(self, fields, replies, fin=False):
        initial = self.status is None
        super().headers(fields, replies, fin)
        if initial and self.status is not None:
            self.on_status(self.number, self.status)


class ServiceClient(RangeClient):
    def __new__(cls, version):
        if cls is ServiceClient:
            cls = {2: _HTTP2, 3: _HTTP3}.get(version, cls)
        return super().__new__(cls)

    def _forget(self, index):
        # Abandoning a body never undoes a status-triggered invalidation.
        self._pending.pop(index, None)
        self._file_gets.discard(index)

    def _status(self, index, status):
        if index in self._pending and 200 <= status < 400:
            method, _ = self._pending[index]
            if method not in (b'GET', b'HEAD', b'OPTIONS', b'TRACE'):
                self._discard()

    def reply(self, i, method, sid):
        r = _ServiceReply(i, method, self.v, sid)
        r.record = self.record
        r.on_status = self._status
        return r

    def read1(self, end, replies):
        super().read1(end, replies)
        for index, status, _, _ in replies:
            self._status(index, status)
        # TrailClient retains the validated head while waiting for the body.
        if self.active and b'\r\n\r\n' in self.buf:
            index = next(iter(self.active))
            self._status(index, int(self.buf[9:12]))


# Cooperative super() inserts the lifecycle immediately before the wire Client.
# Thus only delivered finals reach the application observers in RangeClient.
class _HTTP2(ServiceClient, DrainClient):
    def read2(self, t, f, s, data, out, replies):
        super().read2(t, f, s, data, out, replies)
        if t == 3:
            self._forget((s - 1) // 2)
        elif t == 7:
            for index in self._file_gets.union(self._pending):
                if 2 * index + 1 > self.cut:
                    self._forget(index)


class _HTTP3(ServiceClient, CancelClient):
    def _abandon(self, sid):
        super()._abandon(sid)
        self._forget(sid // 4)

    def control3(self, typ, data):
        super().control3(typ, data)
        if typ == 7:
            for sid in list(self.active):
                if sid >= self.cut:
                    self._abandon(sid)
