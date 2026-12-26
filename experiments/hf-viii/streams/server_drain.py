"""Two-stage orderly drain for one origin connection."""
from server import MAX, Server, StreamFault, fail, frame, h3frame, varint

H3_MAX = (1 << 62) - 4


class DrainServer(Server):
    def __init__(self, version):
        if version not in (2, 3):
            raise ValueError('drain requires multiplexing')
        super().__init__(version)
        self.completed = []
        self.admitted = -1
        self.warned = False
        self.limit = None
        self.cancelled = set()

    def _notice(self, limit):
        if self.v == 2:
            return [(None, frame(7, data=limit.to_bytes(4, 'big') + bytes(4)), 'open')]
        return [(3, h3frame(7, varint(limit)), 'open')]

    def notice(self):
        if self.warned:
            raise ValueError('notice already issued')
        self.warned = True
        return self._notice(MAX if self.v == 2 else H3_MAX)

    def finish_notice(self):
        if not self.warned or self.limit is not None:
            raise ValueError('expected one prior notice')
        if self.v == 2:
            self.limit = max(0, self.admitted)
        else:
            self.limit = 0 if self.admitted < 0 else self.admitted + 4
        events = self._notice(self.limit)
        if self.v == 3:
            # A split initial frame may be buffered without admission.
            for sid in list(self.buffers):
                if sid % 4 == 0 and sid >= self.limit:
                    self.buffers.pop(sid)
                    self.cancelled.add(sid)
                    events.append((sid, b'', 'reset'))
        return events

    def receive(self, event):
        sid, _, end = event
        if self.v == 3 and 0 <= sid < 1 << 62 and sid % 4 == 0:
            # The highest encodable request ID is the exclusive first cut.
            if sid == H3_MAX or (self.limit is not None and sid >= self.limit):
                if sid in self.cancelled:
                    return []
                self.cancelled.add(sid)
                return [] if end == 'reset' else [(sid, b'', 'reset')]
        return super().receive(event)

    def headers(self, sid, data, fin=False):
        if self.v == 2 and self.limit is not None and sid > self.limit:
            # Maintain connection compression state, even for a refused stream.
            try:
                self.decoder.hpack(data)
            except (IndexError, ValueError, OverflowError):
                fail('COMPRESSION_ERROR', sid)
            raise StreamFault(7)  # REFUSED_STREAM, before dispatch to application
        super().headers(sid, data, fin)
        if sid in self.requests:
            self.admitted = max(self.admitted, sid)

    def complete_request(self, sid, req):
        if req['status'] == 200:
            self.completed.append(req['path'])
        super().complete_request(sid, req)
