"""Evaluator checks for validation request generation, RFC 9111 §4.3."""
from test_cache import Fixture, TAG, date, reply, values


class Generate(Fixture):
    def test_partial_union(self):
        # A cache-only tag in a union cannot yield a body made only
        # from a stored interval when the validation response is 304.
        interval = (b'range', b'bytes=0-2')
        client = (b'if-none-match', b'"other"')
        fields = [TAG, (b'content-range', b'bytes 0-2/7')]
        self.seed(reply(0, b'max-age=0', fields, 206, b'abc'), headers=[interval])
        combined = []

        def source(h):
            tags = b','.join(values(h, client[0]))
            if TAG[1] in tags and client[1] in tags:
                combined.append(True)
                return reply(1, extra=[TAG], status=304, data=b'')
            if interval[1] in values(h, interval[0]):
                return reply(1, extra=fields, status=206, data=b'abc')
            return reply(1, extra=[TAG], data=b'abcdefg')

        result = self.ask(1, source, [interval, client])
        self.assertTrue(self.calls)
        if combined:
            self.assertEqual((result[0], result[2]), (200, b'abcdefg'))
        else:
            self.assertIn((result[0], result[2]), ((206, b'abc'), (200, b'abcdefg')))

    def test_full_union(self):
        self.seed(reply(0, b'max-age=0', [TAG]))
        client = (b'if-none-match', b'"other"')

        def source(h):
            if TAG[1] in b','.join(values(h, client[0])):
                return reply(1, extra=[TAG], status=304, data=b'')
            return reply(1, extra=[TAG])

        result = self.ask(1, source, [client])
        self.assertEqual((result[0], result[2]), (200, b'old'))

    def test_missing_date_forwarded(self):
        self.seed(reply(0, b'max-age=0', [TAG]))
        result = self.ask(1, (304, [TAG], b'', 3), [(b'if-none-match', TAG[1])])
        self.assertEqual(result[0], 304)
        self.assertEqual(values(result[1], b'date'), [date(4)])
