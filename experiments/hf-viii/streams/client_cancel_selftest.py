"""Run with python3 -B client_cancel_selftest.py."""
from client import h3, qencode, vi
from client_cancel import CancelClient


def pending():
    c = CancelClient(3)
    assert c.start() and not c.start()
    for sid in (0, 4, 8):
        [(s, _, end)] = c.request(b'POST', b'/', [], b'upload')
        assert (s, end) == (sid, 'fin')
    return c


def headers(status):
    return h3(1, qencode([(b':status', status)]))


def silent(c, sid, end, data=b''):
    assert c.receive((sid, data, end)) == ([], [])


def finish(c, index):
    assert c.receive((4 * index, wire, 'fin')) == ([], [(index, 200, [], b'ok')])
    assert c.knowledge(index) == 'complete'
    assert c.cancel(index) == []


wire = headers(b'200') + h3(0, b'ok')
c = pending()
silent(c, 4, 'open', wire[:-1])
assert c.cancel(1) == [(4, b'', ('stop', 268))]
assert not c.cancel(1)
silent(c, 4, 'fin', wire[-1:])
assert c.knowledge(1) == 'uncertain'
silent(c, 4, ('reset', 267))
assert c.knowledge(1) == 'unprocessed'
finish(c, 2)
finish(c, 0)

for code in (256, 267, 268, 269, 999):
    for first, second in [('reset', 'stop'), ('stop', 'reset')]:
        c = pending()
        assert c.receive((0, headers(b'103'), 'open')) == ([], [(0, 103, [], b'')])
        silent(c, 0, 'open', wire[:-1])
        for kind in (first, first, second, second):
            silent(c, 0, (kind, code))
            assert c.knowledge(0) == ('unprocessed' if code == 267 else 'uncertain')
        silent(c, 0, 'fin', wire[-1:])
        assert not c.cancel(0)
        finish(c, 1)
        finish(c, 2)

c = pending()
silent(c, 0, ('stop', 256))
finish(c, 0)
silent(c, 0, ('reset', 268))
silent(c, 0, ('stop', 267))
assert c.knowledge(0) == 'complete'
silent(c, 4, ('reset', 268))
silent(c, 4, ('stop', 267))
assert c.knowledge(1) == 'unprocessed'
silent(c, 8, 'reset')
assert c.knowledge(2) == 'uncertain'
silent(c, 3, 'open', b'\0' + h3(4, b'') + h3(7, vi(8)))
assert c.knowledge(2) == 'unprocessed'
for sid, signal in [(3, 'reset'), (6, 'stop')]:
    try:
        c.receive((sid, b'', (signal, 268)))
    except ValueError as e:
        assert e.args[0] == 'H3_CLOSED_CRITICAL_STREAM'
    else:
        raise AssertionError('critical stream closure accepted')

# HFH3CancelWire.reorder and rejection_evidence allow distinct codes.
for stop_code in (267, 268, 999):
    for reset_code in (267, 268, 999):
        pair = [('stop', stop_code), ('reset', reset_code)]
        for order in (pair, pair[::-1]):
            c = pending()
            rejected = False
            for signal in order:
                rejected |= signal[1] == 267
                for _ in range(2):
                    silent(c, 4, signal)
                    assert c.knowledge(1) == ('unprocessed' if rejected else 'uncertain')
            assert not c.cancel(1)
            finish(c, 0)

# STOP leaves reading open even when carrying rejection evidence.
c = pending()
silent(c, 0, ('stop', 267))
assert c.cancel(0) == [(0, b'', ('stop', 268))]
assert c.knowledge(0) == 'unprocessed'

# DataSent + defer_fin under lossless delivery, with response bytes in flight.
c = pending()
silent(c, 0, 'open', wire[:-1])
for _ in range(2):
    silent(c, 0, ('stop', 268))
    assert c.knowledge(0) == 'uncertain'
assert c.receive((0, wire[-1:], 'fin')) == ([], [(0, 200, [], b'ok')])
silent(c, 0, ('stop', 268))
assert c.knowledge(0) == 'complete'
