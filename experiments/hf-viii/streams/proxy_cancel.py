"""Buffered HTTP/3 gateway with independent request-stream cancellation."""
if __package__:
    from .proxy import Proxy, require
else:
    from proxy import Proxy, require

REJECTED = 267
CANCELLED = 268


class CancelProxy(Proxy):
    def __init__(self, down_version, up_version):
        require((down_version, up_version) == (3, 3))
        super().__init__(down_version, up_version)
        self.answered = set()
        self.origin_rejections = set()

    def before_body(self, leg, sid, msg, final):
        # Disable the base proxy's early Expect forwarding. The caller sends
        # through FIN without waiting for 100.
        super().before_body(leg, sid, msg, final or leg.down)

    def reply(self, sid, msg, local=False):
        super().reply(sid, msg, local)
        if not msg.info:
            self.answered.add(sid)

    @staticmethod
    def abandon(leg, sid):
        leg.buf.pop(sid, None)
        leg.active.pop(sid, None)
        leg.closed.add(sid)

    def downstream_cancel(self, sid, kind):
        if sid in self.cancelled or (sid in self.answered and sid in self.down.closed):
            return
        uid = next((u for u, (d, _) in self.routes.items() if d == sid), None)
        # A forwarded request may already have had effects. A client's own
        # code cannot certify otherwise.
        code = CANCELLED if uid is not None or sid in self.answered else REJECTED
        if sid not in self.answered:
            self.down.emit(b'', sid, ('reset', code))
        if kind == 'stop' and sid not in self.down.closed:
            self.down.emit(b'', sid, ('stop', code))
        self.cancelled.add(sid)
        self.abandon(self.down, sid)
        if uid is not None:
            del self.routes[uid]
            self.up.emit(b'', uid, ('stop', CANCELLED))
            self.abandon(self.up, uid)

    def upstream_cancel(self, uid, kind, code):
        require(uid in self.up.closed or uid in self.routes, 'connection H3_ID_ERROR')
        # Evidence can arrive after the other signal retired the route.
        if code == REJECTED:
            self.origin_rejections.add(uid)
        if uid in self.up.closed:
            return
        if kind == 'stop':
            # The request FIN is already sent. An early response can still
            # arrive unless the peer explicitly announces cancellation.
            if code not in (CANCELLED, REJECTED):
                return
            self.up.emit(b'', uid, ('stop', CANCELLED))
        self.abandon(self.up, uid)
        self.fail(*self.routes.pop(uid))

    def receive(self, side, event):
        sid, data, end = event
        require(side in ('down', 'up') and isinstance(sid, int) and 0 <= sid < 1 << 62)
        leg = self.down if side == 'down' else self.up
        if end == 'reset':
            end = ('reset', None)
        if isinstance(end, tuple):
            require(not data and len(end) == 2 and end[0] in ('reset', 'stop'))
            kind, code = end
            if sid % 4:
                if kind == 'stop':
                    require(sid != (3 if leg.down else 2), 'connection H3_CLOSED_CRITICAL_STREAM')
                    raise ValueError('connection H3_STREAM_CREATION_ERROR')
                return super().receive(side, (sid, data, 'reset'))
            if leg.down:
                self.downstream_cancel(sid, kind)
            else:
                self.upstream_cancel(sid, kind, code)
            return self.drain()
        if not sid % 4 and sid in leg.closed:
            return self.drain()
        return super().receive(side, event)
