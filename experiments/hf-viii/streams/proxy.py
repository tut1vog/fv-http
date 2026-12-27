"""One independent reverse proxy per pair of established channels."""
if __package__:
    from .proxy_wire import Leg, StreamFault, h2, word
    from .proxy_message import (Message, TE, HEX, require, request_line, lines, clean,
                                items, status, split_fields)
else:
    from proxy_wire import Leg, StreamFault, h2, word
    from proxy_message import (Message, TE, HEX, require, request_line, lines, clean,
                               items, status, split_fields)


class Proxy:
    message_type = Message

    def __init__(self, down_version, up_version):
        self.down = Leg(self, down_version, True)
        self.up = Leg(self, up_version, False)
        self.queue = []       # requests waiting for upstream credit or an H1 boundary
        self.routes = {}      # upstream id -> (downstream id, request)
        self.ready = {}       # replies waiting behind an earlier H1 request
        self.next_reply = 0
        self.busy = None
        self.cancelled = set()

    def drain(self):
        result = self.down.out, self.up.out
        self.down.out, self.up.out = [], []
        return result

    def start(self):
        self.down.start()
        self.up.start()
        return self.drain()

    def receive(self, side, event):
        leg = {'down': self.down, 'up': self.up}[side]
        sid, data, end = event
        require(end in ('open', 'fin', 'reset'))
        # Connection: close retires the HTTP channel at its message boundary.
        # TCP may still deliver the clean end separately from the last byte.
        if leg.await_fin and sid is None and not data and end in ('open', 'fin'):
            leg.await_fin = end == 'open'
            return self.drain()
        require(not leg.eof, 'connection closed')
        if leg.v == 3:
            require(isinstance(sid, int) and 0 <= sid < 1 << 62)
            leg.quic(sid, data, end)
        else:
            require(sid is None)
            if end == 'reset':
                self.lost(leg)
            elif leg.v == 2:
                leg.tcp(data, end)
            else:
                try:
                    self.http1(leg, data, end)
                except ValueError as exc:
                    err = '400 Bad Request' if leg.down else '502 Bad Gateway'
                    raise ValueError(f'connection {err} {exc}') from None
        return self.drain()

    def reply(self, sid, msg, local=False):
        if sid in self.cancelled:
            return
        src = 0 if local else self.up.v
        if self.down.v != 1:
            self.down.send(sid, msg, src)
            return
        self.ready.setdefault(sid, []).append((msg, src))
        while self.next_reply in self.ready:
            batch = self.ready.pop(self.next_reply)
            for response, version in batch:
                self.down.send(self.next_reply, response, version)
                if not response.info:
                    self.next_reply += 1

    def fail(self, sid, req, code=502):
        self.reply(sid, Message(req.method, [], code), True)

    def pump(self):
        leg = self.up
        while self.queue and self.busy is None:
            active = len(leg.windows) if leg.v == 2 else len(self.routes)
            if active >= leg.limit and not leg.eof and leg.goaway == 1 << 62:
                break
            sid, msg = self.queue.pop(0)
            if sid in self.cancelled:
                continue
            if leg.eof or leg.goaway < 1 << 62:
                self.fail(sid, msg)
                continue
            uid = (leg.serial, 2*leg.serial+1, 4*leg.serial)[leg.v-1]
            leg.serial += 1
            self.routes[uid] = sid, msg
            msg.uid = uid
            if msg.started and leg.v == 1:
                self.busy = uid
            leg.send(uid, msg, self.down.v, early=msg.started)

    def shutdown(self, leg, cutoff):
        if not leg.down:
            for uid in list(self.routes):
                if uid >= cutoff:
                    self.reset(leg, uid)
            self.pump()

    def lost(self, leg):
        leg.eof = True
        if leg.down:
            require(not leg.active, 'connection incomplete request')
        else:
            self.shutdown(leg, 0)

    def reset(self, leg, sid):
        leg.active.pop(sid, None)
        leg.pending.pop(sid, None)
        leg.closed.add(sid)
        if leg.v == 2:
            leg.windows.pop(sid, None)
            leg.rx_windows.pop(sid, None)
            leg.sent_end.discard(sid)
        if not leg.down:
            if sid in self.routes:
                self.fail(*self.routes.pop(sid))
            if self.busy == sid:
                self.busy = None
            self.pump()
            return
        self.cancelled.add(sid)
        for uid, (key, req) in list(self.routes.items()):
            if key != sid:
                continue
            if self.up.v == 1:
                if self.busy == uid:
                    self.up.emit(b'', end='reset')
                    self.lost(self.up)
                continue
            if self.up.v == 2:
                self.up.emit(h2(3, uid, 0, word(8)))
            else:
                self.up.emit(b'', uid, 'reset')
            self.reset(self.up, uid)

    def before_body(self, leg, sid, msg, final):
        if msg.info:
            require(not final or leg.v == 1, 'informational response ended stream')
            self.reply(self.routes[sid][0], msg)
            return
        leg.active[sid] = msg
        if leg.down and leg.v != 1 and msg.method == b'CONNECT':
            # The head completes CONNECT. Keep only the receive half open.
            msg.refused = True
            self.fail(sid, msg, 501)
            return
        if msg.max_forwards == 0:
            if msg.method == b'OPTIONS':
                fields = [(b'allow', b'GET, HEAD, POST, OPTIONS')]
                self.reply(sid, Message(msg.method, fields, 200), True)
            else:
                self.fail(sid, msg, 501)
            return
        if (leg.down and not final and msg.method != b'CONNECT' and
                b'100-continue' in items(msg.fields, b'expect') and msg.size != 0):
            msg.started = True
            self.queue.append((sid, msg))
            self.pump()

    def finish(self, leg, sid):
        if sid not in leg.active:
            reason = 'H3_REQUEST_INCOMPLETE' if leg.down else 'H3_MESSAGE_ERROR'
            raise ValueError(f'stream {sid} {reason}')
        msg = leg.active.pop(sid)
        try:
            if not msg.refused:
                msg.finish()
        except ValueError as exc:
            if leg.v == 2:
                raise StreamFault(1) from exc
            error = 'H3_MESSAGE_ERROR' if leg.v == 3 else 'PROTOCOL_ERROR'
            raise ValueError(f'stream {sid} {error} {exc}') from None
        if leg.v == 2:
            leg.end_stream(sid, False)
        else:
            leg.closed.add(sid)
        if leg.v == 1:
            leg.serial += int(leg.down)
            if not leg.down:
                leg.reader += 1
        if leg.down:
            if msg.refused or msg.max_forwards == 0:
                return  # Answered locally at the head, any body has been drained.
            if msg.method == b'CONNECT':
                self.fail(sid, msg, 501)
            elif msg.started:
                msg.started = False
                if hasattr(msg, 'uid') and msg.uid in self.routes:
                    self.up.send(msg.uid, msg, leg.v, rest=True)
                    if self.busy == msg.uid:
                        self.busy = None
            else:
                self.queue.append((sid, msg))
        else:
            key, req = self.routes.pop(sid)
            self.reply(key, msg)
            if leg.v == 2 and req.started:
                # An early final arrived before the Expect body was available.
                leg.emit(h2(3, sid, 0, word(8)))
                self.reset(leg, sid)
            if self.busy == sid:
                # An early final response leaves the H1 request boundary uncertain.
                self.busy = None
                leg.eof = True
        self.pump()

    def data(self, leg, sid, payload):
        if leg.v == 2 and sid not in leg.active:
            raise StreamFault(1)
        err = 'H3_FRAME_UNEXPECTED' if leg.v == 3 else 'PROTOCOL_ERROR'
        require(sid in leg.active and not leg.active[sid].trailers,
                f'connection {err} stream {sid}')
        msg = leg.active[sid]
        if not msg.refused:
            msg.body.extend(payload)

    def headers(self, leg, sid, fields, final):
        require(sid not in leg.closed, f'stream {sid} STREAM_CLOSED')
        if not leg.down:
            error = 'H3_ID_ERROR' if leg.v == 3 else 'PROTOCOL_ERROR'
            require(sid in self.routes, f'connection {error} unsolicited stream {sid}')
        if leg.v == 3 and sid in leg.active and leg.active[sid].trailers:
            raise ValueError(f'connection H3_FRAME_UNEXPECTED stream {sid}')
        if leg.v == 2 and leg.down and sid not in leg.active:
            require(sid > leg.last, 'connection PROTOCOL_ERROR')
            leg.last = sid
            leg.open_stream(sid)
        try:
            ps, fs = split_fields(fields, leg.down, sid in leg.active)
            if sid in leg.active:
                msg = leg.active[sid]
                require(not msg.refused, 'unexpected CONNECT trailers')
                require(not msg.trailers and (leg.v == 3 or final))
                msg.receive_trailers(fs)
                msg.trailers = True
                return
            if leg.down:
                method = ps.get(b':method', b'')
                path, auth = request_line(method, ps.get(b':path', b''), fs, ps, leg.v)
                msg = self.message_type(method, fs, path=path, auth=auth)
            else:
                require(set(ps) == {b':status'})
                msg = self.message_type(self.routes[sid][1].method, fs, status(ps[b':status']))
            self.before_body(leg, sid, msg, final)
        except ValueError as exc:
            if leg.v == 2:
                raise StreamFault(1) from exc
            err = 'H3_MESSAGE_ERROR' if leg.v == 3 else 'PROTOCOL_ERROR'
            raise ValueError(f'stream {sid} {err} {exc}') from None

    def http1(self, leg, data, end):
        b = leg.buf.setdefault(None, bytearray())
        b.extend(data)
        while b or leg.active:
            sid = leg.serial if leg.down else leg.reader
            if sid not in leg.active:
                pos = b.find(b'\r\n\r\n')
                if pos < 0:
                    break
                raw = bytes(b[:pos]).split(b'\r\n')
                del b[:pos+4]
                fs = lines(raw[1:])
                parts = raw[0].split(b' ', 2)
                require(len(parts) == 3)
                a, second, c = parts
                if leg.down:
                    require(c == b'HTTP/1.1')
                    path, auth = request_line(a, second, fs, upstream=self.up.v)
                    msg = self.message_type(a, fs, path=path, auth=auth)
                    if b'close' in items(fs, b'connection'):
                        leg.close_after = sid
                else:
                    require(a == b'HTTP/1.1' and clean(c) and sid in self.routes)
                    msg = self.message_type(self.routes[sid][1].method, fs, status(second))
                raw_coding = items(fs, TE)
                coding = [c for c in raw_coding if c]
                require(not raw_coding or coding == [b'chunked'], 'unsupported transfer coding')
                require(not coding or not (msg.info or msg.st == 204))
                msg.chunked = bool(coding)
                msg.chunk_size = None
                self.before_body(leg, sid, msg, msg.empty or not (coding or msg.size))
                if msg.info:
                    continue
            msg = leg.active[sid]
            if not msg.empty:
                if msg.chunked:
                    if not chunks(msg, b):
                        break
                elif msg.size is not None:
                    if len(b) < msg.size:
                        break
                    msg.body.extend(b[:msg.size])
                    del b[:msg.size]
                elif not leg.down:
                    if end != 'fin':
                        break
                    msg.body.extend(b)
                    b.clear()
            self.finish(leg, sid)
            if b'close' in items(msg.fields, b'connection'):
                leg.await_fin = end == 'open'
                self.lost(leg)
                return
        if end == 'fin':
            require(not b and not leg.active, 'incomplete message')
            self.lost(leg)


def chunks(msg, buf):
    while True:
        if msg.chunk_size is None:
            pos = buf.find(b'\r\n')
            if pos < 0:
                return False
            size, _, ext = bytes(buf[:pos]).partition(b';')
            size = size.rstrip(b' \t')
            require(size and len(size) <= 64 and all(c in HEX for c in size) and clean(ext))
            msg.chunk_size = int(size, 16)
            del buf[:pos+2]
        n = msg.chunk_size
        if n == 0:
            if buf.startswith(b'\r\n'):
                del buf[:2]
                return True
            pos = buf.find(b'\r\n\r\n')
            if pos < 0:
                return False
            msg.receive_trailers(lines(bytes(buf[:pos]).split(b'\r\n')))
            del buf[:pos+4]
            return True
        if len(buf) < n + 2:
            return False
        require(buf[n:n+2] == b'\r\n')
        msg.body.extend(buf[:n])
        del buf[:n+2]
        msg.chunk_size = None
