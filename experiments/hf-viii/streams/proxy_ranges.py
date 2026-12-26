"""Relay /file through SessionProxy's non-cache path."""
from cache_proxy import render

if __package__:
    from .proxy_session import SessionProxy
    from .proxy_trail import TraceMessage
    from .proxy_message import items
else:
    from proxy_session import SessionProxy
    from proxy_trail import TraceMessage
    from proxy_message import items


CONDITIONS = {b'if-match', b'if-none-match', b'if-modified-since',
              b'if-unmodified-since', b'if-range', b'range'}


class RangeMessage(TraceMessage):
    received_at = None

    def prepare_fields(self, fs, dst, early):
        fs = super().prepare_fields(fs, dst, early)
        # Generate after hop removal, even if Connection nominated Date.
        if self.received_at is not None and not any(k == b'date' for k, _ in fs):
            fs.append((b'date', render(self.received_at)))
        return fs


class RangeProxy(SessionProxy):
    """Range selection and all /file preconditions belong to the origin."""
    message_type = RangeMessage

    def before_body(self, leg, sid, msg, final):
        if leg.down and msg.path == b'/file':
            nominated = CONDITIONS.intersection(items(msg.fields, b'connection'))
            if any(k in nominated for k, _ in msg.fields):
                # Reject before Expect can open an origin stream. The transport
                # still consumes this request's framing before the next one.
                leg.active[sid] = msg
                msg.refused = True
                self.reply(sid, RangeMessage(msg.method, [(b'date', render(self.now))], 400), True)
                return
        elif not leg.down and self.routes[sid][1].path == b'/file':
            msg.received_at = self.now
        super().before_body(leg, sid, msg, final)

    def reply(self, sid, msg, local=False):
        # Only forwarded /file responses carry a receipt timestamp. Wait until
        # finish has consumed and validated the entire origin message.
        if not local and msg.st == 206 and msg.received_at is not None and self.up.v == 1:
            nominated = items(msg.fields, b'connection')
            for name, value in msg.fields:
                if name not in nominated:
                    continue
                if name == b'content-range' or (
                        name == b'content-type' and
                        value.partition(b';')[0].strip().lower() == b'multipart/byteranges'):
                    fields = [(b'date', render(msg.received_at)), (b'cache-control', b'no-store')]
                    return super().reply(sid, RangeMessage(msg.method, fields, 502), True)
        return super().reply(sid, msg, local)
