"""Clocked wire evaluation. Roles communicate exclusively by bytes."""
from collections import deque
from pathlib import Path
import sys
import unittest

sys.path.append(str(Path(__file__).resolve().parents[1] / 'cache'))
from test_channels import Transport
from client_store import StoreClient
from server_store import StoreServer
from proxy_store import StoreProxy

START = 1735689600
ONE = b'"1"'
TWO = b'"2"'
TAG = b'etag'
INM = b'if-none-match'


def values(fields, name):
    return [v for k, v in fields if k.lower() == name]


class ObservedServer(StoreServer):
    def __init__(self, version):
        super().__init__(version)
        self.statuses = []

    def respond(self, *args, **kwargs):
        result = super().respond(*args, **kwargs)
        self.statuses.append(result[0])
        return result


class Channel(Transport):
    client_type = StoreClient
    server_type = ObservedServer
    proxy_type = StoreProxy

    def __init__(self, down, up, stride):
        self.stride = stride
        self.upstream = up or down
        self.client = self.client_type(down)
        self.server = self.server_type(self.upstream)
        self.proxy = self.proxy_type(down, up) if up else None
        self.inbox = deque()
        self.held = []
        self.replies = []
        self.counts = {}
        self.tick(0)
        self.send('down', self.client.start())
        self.send('up', self.server.start())
        if self.proxy:
            self.relay(self.proxy.start())
        self.flush()

    def tick(self, offset):
        for role in (self.client, self.proxy, self.server):
            if role is not None:
                role.now = START + offset

    def exchange(self, offset, method=None, fields=(), body=b''):
        self.tick(offset)
        before = self.counts.get('origin', 0)
        size = len(self.replies)
        if method is None:
            self.send('down', self.client.read())
        else:
            self.ask(method, b'/item', body, fields)
        self.flush()
        new = self.replies[size:]
        if len(new) != 1 or new[0][0] != size:
            raise AssertionError(('expected one final response', offset, method, new))
        _, status, headers, content = new[0]
        return status, headers, content, self.counts.get('origin', 0) > before


class StoreReview(unittest.TestCase):
    def check_reads(self, t):
        status, fields, data, contacted = t.exchange(0)
        self.assertEqual((status, data, contacted), (200, b'alpha', True))
        self.assertEqual(values(fields, TAG), [ONE])
        self.assertEqual(values(fields, b'date'), [b'Wed, 01 Jan 2025 00:00:00 GMT'])
        self.assertEqual(t.client.current, b'alpha')
        # Exercise the participants' chosen caching and validation policies.
        for instant in (1, 9, 10, 11):
            status, fields, data, contacted = t.exchange(instant)
            self.assertEqual((instant, status, data), (instant, 304, b''))
            self.assertEqual(values(fields, TAG), [ONE])
            self.assertEqual(t.client.current, b'alpha')
            if t.proxy:
                self.assertEqual((instant, contacted), (instant, instant == 10))
        status, fields, data, contacted = t.exchange(12, b'GET')
        self.assertEqual((status, data), (200, b'alpha'))
        if t.proxy:
            self.assertFalse(contacted)
            self.assertEqual(values(fields, b'age'), [b'2'])

    def check_writes(self, t):
        self.assertEqual(t.exchange(0)[2], b'alpha')
        failed = t.exchange(1, b'POST', [(b'if-match', b'W/"1"')], b'bad')
        self.assertEqual((failed[0], failed[3]), (412, True))
        self.assertEqual(t.exchange(2, b'GET')[2], b'alpha')
        updated = t.exchange(3, b'POST', [(b'if-match', b'"0", "1"')], b'beta')
        self.assertEqual((updated[0], updated[2], updated[3]), (200, b'beta', True))
        self.assertIn(b'no-store', b','.join(values(updated[1], b'cache-control')))
        status, fields, data, contacted = t.exchange(4)
        self.assertEqual((status, data, contacted), (200, b'beta', True))
        self.assertEqual(values(fields, TAG), [TWO])
        self.assertEqual(t.client.current, b'beta')
        head = t.exchange(5, b'HEAD')
        self.assertEqual((head[0], head[2]), (200, b''))
        self.assertEqual(values(head[1], TAG), [TWO])
        for condition in (b'*', b'"a", W/"2"'):
            status, fields, data, _ = t.exchange(6, b'GET', [(INM, condition)])
            self.assertEqual((status, data), (304, b''))
            self.assertEqual(values(fields, TAG), [TWO])

    def check_validation(self, t):
        self.assertEqual(t.exchange(0)[2], b'alpha')
        status, fields, data, contacted = t.exchange(10, b'GET', [(INM, b'"other"')])
        self.assertEqual((status, data, contacted), (200, b'alpha', True))
        self.assertEqual(t.server.statuses, [200, 304 if t.proxy else 200])
        self.assertEqual(values(fields, b'date'), [b'Wed, 01 Jan 2025 00:00:10 GMT'])
        if t.proxy:
            version = {1: b'1.1', 2: b'2', 3: b'3'}[t.upstream]
            self.assertEqual(values(fields, b'via'), [version + b' edge'])
        status, fields, data, contacted = t.exchange(11, b'HEAD', [(INM, ONE)])
        self.assertEqual((status, data, contacted), (304, b'', not t.proxy))
        self.assertEqual(values(fields, TAG), [ONE])
        if t.proxy:
            self.assertEqual(values(fields, b'age'), [b'1'])
        self.assertEqual(t.exchange(12, b'POST', [(INM, b'*')], b'bad')[0], 412)
        self.assertEqual(t.exchange(13, b'GET')[2], b'alpha')
        write = t.exchange(14, b'POST', [(b'if-match', b'*')], b'new')
        self.assertEqual((write[0], write[2], write[3]), (200, b'new', True))
        self.assertEqual(t.exchange(15)[2], b'new')

    def test_clocked(self):
        for down in (1, 2, 3):
            for up in (None, 1, 2, 3):
                for stride in (0, 1):
                    for check in (self.check_reads, self.check_writes, self.check_validation):
                        with self.subTest(down=down, up=up, stride=stride, scenario=check.__name__):
                            check(Channel(down, up, stride))

    def test_origin_wildcard_policy(self):
        # The origin's selected malformed-field policy is under test.
        # A list of tags still tolerates empty members.
        match = b'if-match'
        for version in (1, 2, 3):
            with self.subTest(version=version):
                t = Channel(version, None, 1)
                for fields in ([(match, b'*,')], [(match, b'*'), (match, b'')]):
                    self.assertEqual(t.exchange(0, b'POST', fields, b'bad')[0], 412)
                self.assertEqual(t.exchange(1, b'GET', [(INM, b'*,')])[0:3:2],
                                 (200, b'alpha'))
                valid = t.exchange(2, b'POST', [(match, b', "1",')], b'new')
                self.assertEqual((valid[0], valid[2]), (200, b'new'))
