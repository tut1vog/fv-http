"""One clocked gateway session with independent request and response lifetimes."""
from cache_proxy import render

if __package__:
    from .proxy import Proxy, items
    from .proxy_cancel import CancelProxy, CANCELLED, REJECTED
    from .proxy_ranges import RangeProxy, RangeMessage, CONDITIONS
    from .proxy_trail import TrailProxy
else:
    from proxy import Proxy, items
    from proxy_cancel import CancelProxy, CANCELLED, REJECTED
    from proxy_ranges import RangeProxy, RangeMessage, CONDITIONS
    from proxy_trail import TrailProxy


class ServiceProxy(CancelProxy, RangeProxy):
    def __init__(self, down_version, up_version):
        # CancelProxy's standalone constructor restricts both legs to QUIC.
        RangeProxy.__init__(self, down_version, up_version)
        self.answered = set()
        self.origin_rejections = set()

    def receive(self, side, event):
        leg = {'down': self.down, 'up': self.up}[side]
        if leg.v == 3:
            return super().receive(side, event)
        return Proxy.receive(self, side, event)

    def before_body(self, leg, sid, msg, final):
        if leg.down:
            blocked = CONDITIONS.intersection(items(msg.fields, b'connection'))
            if any(k in blocked for k, _ in msg.fields):
                leg.active[sid] = msg
                msg.refused = True
                self.fail(sid, msg, 400)
                return
        else:
            msg.received_at = self.now
            # Invalidation depends on the origin status, even if the client
            # disappears before the body or H1 is draining a canceled slot.
            req = self.routes[sid][1]
            if req.path == b'/item' and req.method == b'POST' and 200 <= msg.st < 400:
                self.cache.db.pop(req.path, None)
        # Buffer through request completion even with Expect. This also makes
        # every QUIC origin write DataSent before a STOP can arrive.
        TrailProxy.before_body(self, leg, sid, msg, final or leg.down)

    def pump(self):
        # A blocked H2 queue can precede the one serial cache transaction.
        # Look up that request now, even if no new stream can be allocated.
        if not self.pending_exchange:
            for i, (sid, req) in enumerate(self.queue):
                if req.path == b'/item' and sid not in self.cancelled:
                    if i:
                        # Earlier entries already stalled on credit. Restore
                        # their position before the next credit change.
                        self.queue.insert(0, self.queue.pop(i))
                    super().pump()
                    if i and self.queue and self.queue[0][0] == sid:
                        self.queue.insert(i, self.queue.pop(0))
                    return
        Proxy.pump(self)

    def deliver(self, sid, method, result):
        # StoreProxy.deliver emits directly, including on a fresh hit.
        if result is None:
            self.fail(sid, RangeMessage(method, []))
            return
        super().deliver(sid, method, result)
        self.answered.add(sid)

    def reply(self, sid, msg, local=False):
        if sid in self.cancelled:
            return
        if local and not any(k == b'date' for k, _ in msg.fields):
            msg.fields.append((b'date', render(self.now)))
        # Expose StoreProxy's serial continuation only to its own reply.
        pending = self.pending_exchange
        if pending and pending[0] != sid:
            self.pending_exchange = None
            try:
                return super().reply(sid, msg, local)
            finally:
                self.pending_exchange = pending
        return super().reply(sid, msg, local)

    def downstream_cancel(self, sid, kind):
        if sid in self.cancelled or (sid in self.answered and sid in self.down.closed):
            return
        passed = any(key == sid for key, _ in self.routes.values())
        code = CANCELLED if passed or sid in self.answered else REJECTED
        if sid not in self.answered:
            self.down.emit(b'', sid, ('reset', code))
        if kind == 'stop' and sid not in self.down.closed:
            self.down.emit(b'', sid, ('stop', code))
        self.reset(self.down, sid)

    def reset(self, leg, sid):
        if leg.v == 3:
            leg.buf.pop(sid, None)
        if leg.down:
            self.queue[:] = [(key, req) for key, req in self.queue if key != sid]
            if self.pending_exchange and self.pending_exchange[0] == sid:
                self.pending_exchange = None
            # H1 keeps its response slot until complete. H2 uses the base
            # reset path. H3 already sent FIN, so only stop reading.
            for uid, (key, req) in list(self.routes.items()):
                if key != sid:
                    continue
                if (req.path == b'/item' and req.method == b'POST'
                        and uid not in self.up.active):
                    # The result of a handed-off write is unknown. Evict
                    # conservatively before any subsequent read can hit.
                    self.cache.db.pop(req.path, None)
                if self.up.v == 3:
                    self.up.emit(b'', uid, ('stop', CANCELLED))
                    self.abandon(self.up, uid)
                    del self.routes[uid]
        super().reset(leg, sid)
