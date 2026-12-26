"""One serial proxy session, with caching confined to /item."""
if __package__:
    from .proxy import Proxy
    from .proxy_store import StoreProxy
    from .proxy_trail import TrailProxy
else:
    from proxy import Proxy
    from proxy_store import StoreProxy
    from proxy_trail import TrailProxy


class SessionProxy(TrailProxy, StoreProxy):
    def pump(self):
        # Keep non-item requests intact (including their trailer section).
        if self.queue and self.queue[0][1].path != b'/item':
            return Proxy.pump(self)
        return super().pump()
