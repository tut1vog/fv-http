"""Independent public-interface checks. Run python3 -B -m unittest test_receipt."""
from test_cache import Cache, Fixture, TAG, date, reply, values

INM = b'if-none-match'
IMS = b'if-modified-since'
EXPIRES = b'expires'


class Receipt(Fixture):
    def check_status(self, condition):
        # RFC 9110 §13.2.1. Redirects and errors take precedence on hits.
        for status in (301, 308, 404, 410):
            for method in (b'GET', b'HEAD'):
                with self.subTest(status=status, method=method):
                    self.cache = Cache()
                    fields = [TAG, (b'last-modified', date(-5))]
                    if status < 400:
                        fields.append((b'location', b'/other'))
                    self.seed(reply(0, extra=fields, status=status))
                    body = b'old' if method == b'GET' else b''
                    out = self.ask(1, reply(1, extra=fields, status=status, data=body),
                                   [condition], method=method)
                    self.assertEqual((out[0], out[2]), (status, body),
                                     'forwarded' if self.calls else 'local hit')

    def test_tag_on_redirect_or_error(self):
        self.check_status((INM, b'W/"a"'))

    def test_date_on_redirect_or_error(self):
        self.check_status((IMS, date(0)))

    def test_wildcard_on_redirect_or_error(self):
        self.check_status((INM, b'*'))

    def test_forward_on_miss(self):
        # RFC 9110 §13.2.1 and RFC 9111 §4.3.2.
        for method, field in [(b'GET', (INM, b'*')), (b'GET', (IMS, date(-5))),
                              (b'PUT', (b'if-match', b'"a"')),
                              (b'PUT', (INM, b'*')),
                              (b'DELETE', (b'if-unmodified-since', date(-5)))]:
            with self.subTest(method=method, field=field):
                self.cache = Cache()
                response = reply(0, None, status=304 if method == b'GET' else 412,
                                 data=b'')
                out = self.ask(0, response, [field], method=method)
                self.assertTrue(self.calls)
                self.assertEqual(values(self.calls[0][2], field[0]), [field[1]])
                self.assertEqual(out[0], response[0])

    def test_partial_tag_excluded_from_full_validation(self):
        # RFC 9111 §4.3.2. The client asks for the whole representation.
        self.seed(reply(0, b'max-age=0', [TAG, (b'content-range', b'bytes 0-2/6')],
                        206, b'abc'), headers=[(b'range', b'bytes=0-2')])
        out = self.ask(1, reply(1, extra=[TAG], data=b'abcdef'), [(INM, b'"b"')])
        self.assertTrue(self.calls)
        for _, _, headers, _ in self.calls:
            if not values(headers, b'range'):
                self.assertNotIn(TAG[1], b','.join(values(headers, INM)))
        self.assertEqual((out[0], out[2]), (200, b'abcdef'))

    def test_replacement_after_validation(self):
        # RFC 9111 §§4.3.1, 4.3.3. A full response supersedes the candidate.
        self.seed(reply(0, b'max-age=0', [TAG, (b'last-modified', date(-80))]))
        self.require_new(2)
        headers = self.calls[0][2]
        if values(headers, IMS) or values(headers, INM):
            self.assertIn(TAG[1], b','.join(values(headers, INM)))

    def validate_expiry(self, supplied):
        # RFC 9110 §5.6.7. At t=0 the two-digit year denotes 1973.
        # At t=2 the identical date/time digits would denote 2073.
        old = b'Wednesday, 14-Nov-73 22:13:21 GMT'
        self.seed(reply(0, None, [TAG, (EXPIRES, old)]))

        def validate(headers):
            if TAG[1] in b','.join(values(headers, INM)):
                return reply(2, None, [TAG] + supplied, 304, b'')
            return reply(2, data=b'full')

        out = self.ask(2, validate)
        self.assertTrue(self.calls, 'original expiry reinterpreted before validation')
        if TAG[1] not in b','.join(values(self.calls[0][2], INM)):
            self.skipTest('no tag validation')
        if len(self.calls) > 1:
            self.skipTest('retried upstream')
        self.assertEqual((out[0], out[2]), (200, b'old'))

    def test_retained_expiry_keeps_original_receipt_time(self):
        # RFC 9111 §§3.2, 4.3.4. The 304 provides Date and ETag only.
        self.validate_expiry([])
        self.require_new(3)

    def test_replaced_expiry_uses_new_receipt_time(self):
        self.validate_expiry([(EXPIRES, b'Tuesday, 14-Nov-73 22:13:21 GMT')])
        out = self.ask(3, reply(3, data=b'new'))
        if self.calls:
            self.skipTest('declined reuse after 304')
        self.assertEqual((out[0], out[2]), (200, b'old'))


class ValidationAge(Fixture):
    def check_latest(self, method, incoming, expected):
        self.seed(reply(0, b'max-age=120', [TAG, (b'age', b'90')]))
        code = 304 if method == b'GET' else 200
        update = reply(101, b'max-age=120', [TAG] + incoming, code, b'', delay=1)
        self.ask(100, update, method=method)
        self.assertTrue(self.calls)
        hit = self.ask(102, reply(102, data=b'new'))
        self.assertFalse(self.calls, 'this experiment exercises the retained entry')
        self.assertEqual((hit[0], hit[2]), (200, b'old'))
        self.assertEqual(values(hit[1], b'age'), [expected])

    def test_304_age(self):
        self.check_latest(b'GET', [], b'2')

    def test_head_age(self):
        self.check_latest(b'HEAD', [], b'2')

    def test_304_with_age(self):
        self.check_latest(b'GET', [(b'age', b'7')], b'9')


class CalendarComparison(Fixture):
    def test_leap_second_order(self):
        inserted = b'Sat, 31 Dec 2016 23:59:60 GMT'
        midnight = b'Sun, 01 Jan 2017 00:00:00 GMT'
        for lm, ims, status in [(midnight, inserted, 200), (inserted, inserted, 304),
                                (inserted, midnight, 304), (midnight, midnight, 304)]:
            with self.subTest(lm=lm, ims=ims):
                self.cache = Cache()
                self.seed(reply(0, extra=[(b'last-modified', lm)]))
                result = self.ask(1, None, [(IMS, ims)])
                self.assertFalse(self.calls)
                self.assertEqual((result[0], result[2]),
                                 (status, b'old' if status == 200 else b''))

    def test_leap_second_sent_intact(self):
        stored = b'Sat, 31 Dec 2016 23:59:60 GMT'
        self.seed(reply(0, b'max-age=0', [(b'last-modified', stored)]))
        self.require_new(1)
        self.assertEqual(values(self.calls[0][2], IMS), [stored])

    def test_head_must_not_freshen_another_version(self):
        old = b'Sat, 31 Dec 2016 23:59:60 GMT'
        new = b'Sun, 01 Jan 2017 00:00:00 GMT'
        self.seed(reply(0, b'max-age=0', [(b'last-modified', old)]))
        self.ask(1, reply(1, extra=[(b'last-modified', new)], data=b''), method=b'HEAD')
        self.require_new(2)

    def test_304_selects_only_matching_date(self):
        old = b'Sat, 31 Dec 2016 23:59:60 GMT'
        new = b'Sun, 01 Jan 2017 00:00:00 GMT'
        for current, matches in ((old, True), (new, False)):
            with self.subTest(current=current):
                self.cache = Cache()
                self.seed(reply(0, b'max-age=0', [(b'last-modified', old)]))
                upstream = reply(1, extra=[(b'last-modified', current)], status=304, data=b'')
                response = self.ask(1, upstream, [(IMS, new)])
                self.assertEqual(response[0], 304)
                self.assertEqual(values(self.calls[0][2], IMS), [new])
                following = self.ask(2, reply(2, data=b'new'))
                self.assertEqual(bool(self.calls), not matches)
                self.assertEqual(following[2], b'old' if matches else b'new')

    def test_range_validation_keeps_leap_second(self):
        old = b'Sat, 31 Dec 2016 23:59:60 GMT'
        self.seed(reply(0, b'max-age=0', [(b'last-modified', old)]))
        self.require_new(1, headers=[(b'range', b'bytes=0-0')])
        self.assertEqual(values(self.calls[0][2], b'if-unmodified-since'), [old])
