"""HTTP/3 origin with explicit QUIC request cancellation."""
from server import Server, fail

REQUEST_REJECTED = 267
REQUEST_CANCELLED = 268


class CancelServer(Server):
    def __init__(self, version):
        if version != 3:
            raise ValueError('HTTP/3 required')
        super().__init__(version)
        self.cancelled = set()

    def _terminate(self, sid, passed, *, read_open):
        if sid in self.closed:
            return []
        req = self.requests.pop(sid, None)
        self.buffers.pop(sid, None)
        self.closed.add(sid)
        self.cancelled.add(sid)
        # CONNECT already received a final refusal at HEADERS.
        if req and req['method'] == b'CONNECT':
            return []
        code = REQUEST_CANCELLED if passed else REQUEST_REJECTED
        # Adapter owns the RESET even when STOP has closed the HTTP view.
        events = [(sid, b'', ('reset', code))]
        if read_open:
            events.append((sid, b'', ('stop', code)))
        return events

    def abort(self, stream, passed=False):
        if stream not in self.requests:
            return []
        return self._terminate(stream, passed, read_open=True)

    def receive(self, event):
        sid, data, end = event
        if sid in self.cancelled:
            return []
        if isinstance(end, tuple):
            signal, code = end
            if data or signal not in ('reset', 'stop') or not isinstance(code, int):
                raise ValueError('invalid transport signal')
        elif end == 'reset':
            signal = 'reset'
        else:
            return super().receive(event)

        if 0 <= sid < 1 << 62 and sid % 4 == 0:
            # Until FIN the ordinary application has only buffered bytes.
            # Only RESET has already ended the request direction.
            return self._terminate(sid, passed=False, read_open=signal != 'reset')
        if signal == 'stop':
            if sid == 3:
                fail('H3_CLOSED_CRITICAL_STREAM', sid)
            fail('H3_STREAM_CREATION_ERROR', sid)
        return super().receive((sid, data, 'reset'))
