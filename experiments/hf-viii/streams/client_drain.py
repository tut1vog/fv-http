"""Per-request knowledge across orderly multiplexed shutdown."""
from client import Client, check, uint


class DrainClient(Client):
    def __init__(self, version):
        check(version in (2, 3), 'multiplexed protocol required')
        super().__init__(version)
        self._complete = set()
        self._refused = set()

    def read2(self, t, f, s, data, out, replies):
        super().read2(t, f, s, data, out, replies)
        # Record only a successfully parsed peer RST_STREAM(REFUSED_STREAM).
        if t == 3 and uint(data) == 7:
            self._refused.add((s - 1) // 2)

    def receive(self, event):
        events, replies = super().receive(event)
        self._complete.update(i for i, status, _, _ in replies if status >= 200)
        return events, replies

    def knowledge(self, index):
        if not 0 <= index < self.count:
            raise IndexError(index)
        if index in self._complete:
            return 'complete'
        if index in self._refused:
            return 'unprocessed'
        if self.cut is not None:
            # HTTP/2 names the last possibly handled stream. HTTP/3 names
            # the first excluded one. Both notices cover later stream IDs.
            excluded = 2*index + 1 > self.cut if self.v == 2 else 4*index >= self.cut
            if excluded:
                return 'unprocessed'
        return 'uncertain'
