"""One clocked gateway session with independent request and response lifetimes."""
from cache_proxy import render

if __package__:
    from .proxy import Proxy, items, Leg, StreamFault
    from .proxy_pack import Reader
    from .proxy_cancel import CancelProxy, CANCELLED, REJECTED
    from .proxy_ranges import RangeProxy, RangeMessage, CONDITIONS
    from .proxy_trail import TrailProxy
else:
    from proxy import Proxy, items, Leg, StreamFault
    from proxy_pack import Reader
    from proxy_cancel import CancelProxy, CANCELLED, REJECTED
    from proxy_ranges import RangeProxy, RangeMessage, CONDITIONS
    from proxy_trail import TrailProxy


class SectionReader(Reader):
    def number(self, width):
        try:
            n = super().number(width)
        except ValueError:
            raise OverflowError from None
        if n >= 1 << 62:
            raise OverflowError
        return n


class SectionDecoder:
    def decode(self, version, raw):
        try:
            return list(SectionReader(raw).qpack())
        except OverflowError:
            raise ValueError(f'stream {self.sid} QPACK_DECOMPRESSION_FAILED') from None
        except (IndexError, ValueError):
            raise ValueError('connection QPACK_DECOMPRESSION_FAILED') from None


class ServiceLeg(Leg):
    def __init__(self, owner, version, down):
        super().__init__(owner, version, down)
        if version == 3:
            self.decoder = SectionDecoder()

    def quic(self, sid, data, end):
        self.decoder.sid = sid
        try:
            super().quic(sid, data, end)
        except StreamFault as fault:
            self.emit(b'', sid, ('stop', fault.code))
            self.owner.reset(self, sid)

    def send(self, sid, msg, src, early=False, rest=False):
        if self.v == 1 and rest and msg.send_chunked:
            # The initial Trace-Step announcement selected chunks even with
            # a known inbound length. That length has already been checked.
            size, msg.size = msg.size, None
            try:
                return super().send(sid, msg, src, early, rest)
            finally:
                msg.size = size
        return super().send(sid, msg, src, early, rest)

    def frame2(self, t, f, s, p):
        # Materialize only skipped identifiers actually encountered.
        if self.down and s % 2 and s < self.last and s not in self.windows:
            self.closed.add(s)
        super().frame2(t, f, s, p)


class ServiceProxy(CancelProxy, RangeProxy):
    def __init__(self, down_version, up_version):
        # CancelProxy's standalone constructor restricts both legs to QUIC.
        RangeProxy.__init__(self, down_version, up_version)
        self.down = ServiceLeg(self, down_version, True)
        self.up = ServiceLeg(self, up_version, False)
        self.answered = set()
        self.write_reset = set()
        self.origin_rejections = set()

    def receive(self, side, event):
        leg = {'down': self.down, 'up': self.up}[side]
        if leg is self.up and leg.v == 1 and leg.eof and leg.goaway == 0:
            # The peer may still deliver bytes coalesced with its final FIN.
            return self.drain()
        if leg.v == 3:
            return super().receive(side, event)
        return Proxy.receive(self, side, event)

    def http1(self, leg, data, end):
        try:
            super().http1(leg, data, end)
        except ValueError:
            leg.buf.clear()
            leg.active.clear()
            leg.await_fin = end == 'open'
            if leg.down:
                sid = leg.serial
                leg.close_after = sid
                if sid not in self.answered:
                    self.reply(sid, RangeMessage(b'GET', [], 400), True)
                elif sid < self.next_reply:
                    leg.emit(b'', end='fin')
                self.reset(leg, sid)
            self.lost(leg)
        if (leg is self.up and leg.eof and
                not any(kind in ('fin', 'reset') for _, _, kind in leg.out)):
            leg.emit(b'', end='fin')

    def upstream_cancel(self, uid, kind, code):
        if uid in self.routes and self.routes[uid][1].started:
            self.stop_upload(uid, code if kind == 'stop' else CANCELLED)
        super().upstream_cancel(uid, kind, code)

    def stop_upload(self, uid, code):
        if uid not in self.write_reset:
            self.up.emit(b'', uid, ('reset', CANCELLED if code == REJECTED else code))
            self.write_reset.add(uid)

    def finish(self, leg, sid):
        if (leg.down and self.up.v == 1 and self.up.goaway == 0
                and sid in leg.active and leg.active[sid].started):
            leg.active[sid].refused = True
        if leg.down and getattr(leg.active.get(sid), 'uid', None) in self.write_reset:
            # STOP terminated the origin write. A final reply can still arrive.
            leg.active[sid].refused = True
        if not leg.down and sid in self.routes and self.routes[sid][1].started:
            if leg.v == 3:
                self.stop_upload(sid, CANCELLED)

        super().finish(leg, sid)

    def headers(self, leg, sid, fields, final):
        # Even an empty trailer section is forbidden on 204 and 304. Check
        # after decompression but before filtering or updating a cache entry.
        if not leg.down and sid in leg.active and leg.active[sid].st in (204, 304):
            raise StreamFault(1 if leg.v == 2 else 270)
        super().headers(leg, sid, fields, final)

    def before_body(self, leg, sid, msg, final):
        if leg.down:
            cookies = [v for k, v in msg.fields if k == b'cookie']
            if leg.v != 1 and len(cookies) > 1:
                msg.fields = [(k, v) for k, v in msg.fields if k != b'cookie']
                msg.fields.append((b'cookie', b'; '.join(cookies)))
            blocked = CONDITIONS.intersection(items(msg.fields, b'connection'))
            if any(k in blocked for k, _ in msg.fields):
                leg.active[sid] = msg
                msg.refused = True
                self.fail(sid, msg, 400)
                return
        else:
            msg.received_at = self.now
            if leg.v == 1 and b'close' in items(msg.fields, b'connection'):
                leg.goaway = 0  # refuse allocation immediately, finish reading this reply
            # Invalidation depends on the origin status, even if the client
            # disappears before the body or H1 is draining a canceled slot.
            req = self.routes[sid][1]
            if req.path == b'/item' and req.method == b'POST' and 200 <= msg.st < 400:
                self.cache.db.pop(req.path, None)
        TrailProxy.before_body(self, leg, sid, msg, final)
        if leg is self.up and leg.v == 1 and leg.goaway == 0 and msg.info:
            # K_interim closes without consuming the pending final slot.
            # Discard coalesced later responses before the parser loops.
            leg.buf[None].clear()
            self.lost(leg)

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
            if not leg.down and sid in self.routes and self.routes[sid][1].started:
                self.stop_upload(sid, CANCELLED)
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
                    if req.started:
                        self.stop_upload(uid, CANCELLED)
                    self.up.emit(b'', uid, ('stop', CANCELLED))
                    self.abandon(self.up, uid)
                    del self.routes[uid]
        super().reset(leg, sid)
