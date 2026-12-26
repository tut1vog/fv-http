"""Orderly upstream drain with a persistent, independent downstream."""
if __package__:
    from .proxy import Proxy
else:
    from proxy import Proxy


class DrainProxy(Proxy):
    def reset(self, leg, sid):
        if leg.v == 3:
            leg.buf.pop(sid, None)
        super().reset(leg, sid)

    def receive(self, side, event):
        sid, _, end = event
        # QUIC stream cancellation can follow the control-stream cutoff.
        # The base shutdown handler already released this request's slot.
        if (side == 'up' and self.up.v == 3 and end == 'reset'
                and isinstance(sid, int) and sid % 4 == 0
                and sid in self.up.closed and self.up.goaway <= sid):
            return self.drain()
        return super().receive(side, event)
