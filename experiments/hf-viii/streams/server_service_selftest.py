"""Run python3 -B server_service_selftest.py in streams."""
from server import h3frame
from server_cancel_selftest import actions
from server_codec import encode
from server_service import ServiceServer
import server_cancel_selftest as cancel
import server_drain_selftest as drain
import server_ranges_selftest as ranges
import server_session_selftest as session


def regressions():
    # Reuse the existing wire tests against the integrated origin.
    for suite, name, test, cases in [
        (ranges, 'RangeServer', ranges.check, [(1,), (2,), (3,)]),
        (session, 'SessionServer', session.check, [(1,), (2,), (3,)]),
        (cancel, 'CancelServer', cancel.check, [()]),
        (drain, 'DrainServer', drain.h2, [()]),
    ]:
        old = getattr(suite, name)
        try:
            setattr(suite, name, ServiceServer)
            for args in cases:
                test(*args)
        finally:
            setattr(suite, name, old)


def head(path):
    return h3frame(1, encode([(b':method', b'POST'), (b':scheme', b'https'),
                              (b':authority', b'example.org'), (b':path', path)], True))


def start():
    s = ServiceServer(3)
    s.start()
    assert not s.receive((2, b'\0\4\0', 'open'))
    return s


def interleaved():
    payload = h3frame(0, b'change')
    for passed in (True, False):
        for when in ('before', 'during', 'after'):
            s = start()
            assert s.receive((0, head(b'/done') + payload, 'fin'))[0][2] == 'fin'
            assert not s.receive((4, head(b'/echo'), 'open'))
            assert not s.receive((12, head(b'/item') + payload[:-1], 'open'))
            assert not s.receive((16, head(b'/split')[:1], 'open'))
            abort = actions(12, 268 if passed else 267, 'reset', 'stop')
            if when == 'before':
                assert s.abort(12, passed) == abort
            assert s.notice() == [(3, b'\7\10' + b'\xff' * 7 + b'\xfc', 'open')]
            if when == 'during':
                assert s.abort(12, passed) == abort
            assert s.finish_notice() == [(3, b'\7\1\20', 'open')] + actions(16, 267, 'reset', 'stop')
            if when == 'after':
                assert s.abort(12, passed) == abort
            assert not s.abort(12, True)
            assert not s.receive((12, payload[-1:], 'fin'))
            assert not s.receive((16, head(b'/split')[1:], 'fin'))
            assert s.item == b'alpha' and s.revision == 1
            for sid in (0, 12, 16):
                for event in actions(sid, 268, 'stop', 'reset'):
                    assert not s.receive(event)
            assert s.receive((4, payload, 'fin'))[0][1].endswith(payload)
            trailers = h3frame(1, encode([(b'trace-step', b'late')], True))
            assert s.receive((8, head(b'/trace') + trailers, 'fin'))[0][2] == 'fin'
            assert s.observed == [(b'late',)]
            assert s.completed == [b'/done'] + ([b'/item'] if passed else []) + [b'/echo', b'/trace']


def peer():
    for first, second in [('stop', 'reset'), ('reset', 'stop')]:
        for before in (False, True):
            s = start()
            s.notice()
            if before:
                assert not s.receive((0, head(b'/trace'), 'open'))
            else:
                assert s.finish_notice() == [(3, b'\7\1\0', 'open')]
            signals = ('reset', 'stop') if first == 'stop' else ('reset',)
            assert s.receive((0, b'', (first, 268))) == actions(0, 267, *signals)
            if before:
                assert s.finish_notice() == [(3, b'\7\1\4', 'open')]
            assert not s.receive((0, b'', (second, 268)))
            assert not s.receive((0, h3frame(0, b'pending'), 'fin'))
            assert s.receive((4, head(b'/late'), 'fin')) == actions(4, 267, 'reset')
            assert s.receive((8, head(b'/later'), 'open')) == actions(8, 267, 'reset', 'stop')
            assert not s.receive((8, b'', 'fin'))
            assert not s.completed and not s.observed


if __name__ == '__main__':
    regressions()
    interleaved()
    peer()
