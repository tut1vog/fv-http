"""Independent civil date checks against the origin decision interface."""
import unittest

from server_utc import decide

LEAP = (2016, 12, 31, 23, 59, 60)
NEXT = (2017, 1, 1, 0, 0, 0)
NOW = (2017, 1, 1, 0, 0, 1)
OLD = b'Sat, 31 Dec 2016 23:59:60 GMT'
NEW = b'Sun, 01 Jan 2017 00:00:00 GMT'
IMS = b'if-modified-since'
IUS = b'if-unmodified-since'
RANGE = (b'range', b'bytes=0-0')
IR = b'if-range'


class CivilReview(unittest.TestCase):
    def test_stamp(self):
        for now, changed, expected in ((LEAP, NEXT, OLD), (NEXT, LEAP, OLD),
                                       (NEXT, NEXT, NEW)):
            self.assertEqual(decide(now, changed, b'GET', []), (expected, 200, b'abc'))

    def test_condition_matrix(self):
        for changed, stamp in ((LEAP, OLD), (NEXT, NEW)):
            for condition, wire in ((LEAP, OLD), (NEXT, NEW)):
                with self.subTest(changed=changed, condition=condition):
                    same = changed == condition
                    later = changed > condition
                    checks = [
                        (b'GET', [(IMS, wire)], (200, b'abc') if later else (304, b'')),
                        (b'HEAD', [(IMS, wire)], (200 if later else 304, b'')),
                        (b'PUT', [(IUS, wire)], (412, b'') if later else (200, b'ok')),
                        (b'PUT', [(IMS, wire)], (200, b'ok')),
                        (b'GET', [RANGE, (IR, wire)], (206, b'a') if same else (200, b'abc')),
                        (b'GET', [RANGE, (IR, wire), (IMS, wire)],
                         (200, b'abc') if later else (304, b'')),
                    ]
                    for method, fields, response in checks:
                        self.assertEqual(decide(NOW, changed, method, fields),
                                         (stamp,) + response, (method, fields))

    def test_precedence(self):
        fields = [(IMS, NEW), (IUS, OLD), RANGE, (IR, NEW)]
        self.assertEqual(decide(NOW, NEXT, b'GET', fields), (NEW, 412, b''))

    def test_legacy_forms(self):
        for wire in (b'Saturday, 31-Dec-16 23:59:60 GMT', b'Sat Dec 31 23:59:60 2016'):
            self.assertEqual(decide(NOW, LEAP, b'GET', [(IMS, wire)]), (OLD, 304, b''))
            self.assertEqual(decide(NOW, NEXT, b'GET', [(IMS, wire)]), (NEW, 200, b'abc'))

    def test_exact_cutoff(self):
        now = (2023, 11, 14, 22, 13, 20)
        for wire, status in ((b'Tuesday, 14-Nov-73 22:13:20 GMT', 304),
                             (b'Wednesday, 14-Nov-73 22:13:21 GMT', 200)):
            self.assertEqual(decide(now, NEXT, b'GET', [(IMS, wire)])[1], status)

    def test_future_metadata(self):
        self.assertEqual(decide(LEAP, NEXT, b'GET', [(IMS, OLD)]), (OLD, 304, b''))
        self.assertEqual(decide(LEAP, NEXT, b'GET', [RANGE, (IR, OLD)]), (OLD, 206, b'a'))
