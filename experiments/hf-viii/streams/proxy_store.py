"""Clocked shared cache on the complete-message boundaries of Proxy."""
from cache_proxy import Cache, VIA

if __package__:
    from .proxy import Proxy
    from .proxy_message import Message, CL, require
else:
    from proxy import Proxy
    from proxy_message import Message, CL, require


def ordinary(msg):
    # Reuse the forwarding filter with no new Via. Retain normalized
    # representation length for HEAD comparison, never request framing.
    return [(k, v) for k, v in msg.forward(0, 2)
            if not k.startswith(b':') and (msg.st or k != CL)]


class NeedOrigin(Exception):
    """Pause exchange at its first fetch, before any cache mutation."""


class StoreProxy(Proxy):
    def __init__(self, down_version, up_version):
        super().__init__(down_version, up_version)
        self.now = 0
        self.cache = Cache()
        self.pending_exchange = None

    def pump(self):
        # Proxy may also call pump on credit changes while a miss is queued.
        if self.queue and self.pending_exchange is None:
            sid, req = self.queue[0]
            if req.method in (b'GET', b'HEAD', b'POST') and not req.started:
                args = self.now, req.method, req.path, ordinary(req), bytes(req.body)
                try:
                    result = self.cache.exchange(*args, self.defer)
                except NeedOrigin as miss:
                    method, path, fields, body = miss.args
                    require(fields[-1] == VIA)
                    forwarded = self.message_type(method, fields[:-1], path=path, auth=req.auth)
                    forwarded.body.extend(body)
                    self.pending_exchange = sid, args, miss.args
                    self.queue[0] = sid, forwarded
                else:
                    self.queue.pop(0)
                    self.deliver(sid, req.method, result)
        super().pump()

    @staticmethod
    def defer(method, path, fields, body):
        raise NeedOrigin(method, path, fields, body)

    def reply(self, sid, msg, local=False):
        if not self.pending_exchange or msg.info:
            return super().reply(sid, msg, local)
        key, args, sent = self.pending_exchange
        require(key == sid, 'overlapping transactions')
        self.pending_exchange = None
        if local:
            return super().reply(sid, msg, local)

        # One transaction, unchanged clock and state. Replay the decision,
        # giving it the completed response without emitting a second request.
        def completed(*request):
            require(request == sent, 'cache decision changed during fetch')
            return msg.st, ordinary(msg), bytes(msg.body), 0

        self.deliver(sid, msg.method, self.cache.exchange(*args, completed))

    def deliver(self, sid, method, result):
        if result is None:
            return super().reply(sid, Message(method, [], 502), True)
        status, fields, body = result
        # Cache appends a fixed Via. Let the transport use the actual version.
        local = fields[-1:] != [VIA]
        response = Message(method, fields if local else fields[:-1], status)
        response.body.extend(body)
        response.finish()
        super().reply(sid, response, local)
