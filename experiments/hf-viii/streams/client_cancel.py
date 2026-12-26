"""HTTP/3 request cancellation on a connection with FIN-only uploads."""
from client import Client, check


REJECTED = 267
CANCELLED = 268


class CancelClient(Client):
    def __init__(self, version):
        check(version == 3, 'HTTP/3 required')
        super().__init__(version)
        self._complete = set()
        self._rejected = set()

    def knowledge(self, index):
        if not 0 <= index < self.count:
            raise IndexError(index)
        sid = 4 * index
        if sid in self._complete:
            return 'complete'
        if sid in self._rejected or (self.cut is not None and sid >= self.cut):
            return 'unprocessed'
        return 'uncertain'

    def _abandon(self, sid):
        self.active.pop(sid, None)
        self.streams.pop(sid, None)
        self.done.add(sid)

    def cancel(self, index):
        if not 0 <= index < self.count:
            raise IndexError(index)
        sid = 4 * index
        if sid not in self.active:
            return []
        self._abandon(sid)
        # request() already sent FIN. Only the response direction is open.
        return [(sid, b'', ('stop', CANCELLED))]

    def receive(self, event):
        sid, data, end = event
        check(isinstance(sid, int) and 0 <= sid < 1 << 62, 'H3_STREAM_CREATION_ERROR')
        request = sid % 4 == 0 and sid // 4 < self.count
        if isinstance(end, tuple):
            check(len(end) == 2 and end[0] in ('reset', 'stop') and not data
                  and isinstance(end[1], int) and end[1] >= 0, 'invalid transport signal')
            signal, code = end
            if request:
                # Keep evidence even when the other signal arrived first.
                if code == REJECTED:
                    self._rejected.add(sid)
                if signal == 'reset':
                    self._abandon(sid)
                return [], []
            if signal == 'stop':
                check(self.started and sid in (2, 6, 10), 'H3_STREAM_CREATION_ERROR')
                check(False, 'H3_CLOSED_CRITICAL_STREAM')
            event = (sid, data, 'reset')

        if request and sid in self.done:
            return [], []
        events, replies = super().receive(event)
        self._complete.update(4 * i for i, status, _, _ in replies if status >= 200)
        return events, replies
