"""One persistent origin, with coded refusal at the HTTP/3 drain boundary."""
from server_cancel import CancelServer
from server_drain import DrainServer, H3_MAX
from server_ranges import RangeServer


class ServiceServer(CancelServer, DrainServer, RangeServer):
    def __init__(self, version):
        # Enter the cooperative initializer at the first applicable layer.
        if version == 3:
            super().__init__(version)
        elif version == 2:
            DrainServer.__init__(self, version)
        else:
            RangeServer.__init__(self, version)

    def abort(self, stream, passed=False):
        if self.v != 3:
            raise ValueError('abort requires HTTP/3')
        if passed and stream in self.requests:
            self.completed.append(self.requests[stream]['path'])
        return super().abort(stream, passed)

    def notice(self):
        if self.v == 1:
            raise ValueError('drain requires multiplexing')
        return super().notice()

    def finish_notice(self):
        if self.v == 1:
            raise ValueError('drain requires multiplexing')
        events = super().finish_notice()
        if self.v == 2:
            return events
        # DrainServer lists buffered, unadmitted streams after the control frame.
        # Both directions are still open on these streams.
        result = events[:1]
        for sid, _, _ in events[1:]:
            result.extend(self._terminate(sid, passed=False, read_open=True))
        return result

    def receive(self, event):
        if self.v != 3:
            return DrainServer.receive(self, event)
        sid, _, end = event
        # Signals go straight to CancelServer, including on an unseen stream.
        # Refuse late data before decoding any fields or issuing 100 Continue.
        if end in ('open', 'fin') and 0 <= sid < 1 << 62 and sid % 4 == 0:
            if sid == H3_MAX or (self.limit is not None and sid >= self.limit):
                return self._terminate(sid, passed=False, read_open=end == 'open')
        return super().receive(event)
