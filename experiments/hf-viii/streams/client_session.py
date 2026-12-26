"""One transport, a private /item copy and separate trailer observations."""

from client_store import StoreClient
from client_trail import TrailClient


class SessionClient(StoreClient, TrailClient):
    def request(self, method, target, fields, body, steps=()):
        # StoreClient tracks only /item. Its super() reaches TrailClient, so
        # every final response goes through the same trailer-aware parser.
        if target == b'/item':
            return super().request(method, target, fields, body)
        return TrailClient.request(self, method, target, fields, body, steps)
