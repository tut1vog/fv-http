"""Run with python3 -B client_selftest.py."""

from client import early_streams, finish, resume, use


def test_methods():
    for method in (b"GET", b"HEAD", b"OPTIONS", b"TRACE"):
        assert use(method, True)
        assert not use(method, False)
    for method in (b"PUT", b"DELETE", b"CONNECT", b"POST", b"get", b"OTHER"):
        assert not use(method, True)
        assert use(method, True, True)
        assert not use(method, False, True)


def test_streams():
    settings = bytes.fromhex("000000 04 00 00000000")
    priority = bytes.fromhex("000005 02 00 00000003 0000000000")
    get = bytes.fromhex("000006 01 05 00000001 828701016184")
    head = bytes.fromhex("000003 01 00 00000003 828701")
    more = bytes.fromhex("000003 09 04 00000003 016184")
    data = bytes.fromhex("000000 00 01 00000003")
    controls = settings + priority
    wire = controls + get + head + more + data
    assert early_streams(b"", 0) == set()
    for cut in range(len(wire) + 1):
        expected = set()
        if cut > len(controls):
            expected.add(1)
        if cut > len(controls + get):
            expected.add(3)
        assert early_streams(wire, cut) == expected, cut


def test_resume():
    cases = [
        ({}, {}, set()),
        ({1: 0, 7: 0}, {}, set()),
        ({}, {1: 16, 7: 2}, set()),
        ({1: 8}, {1: 8}, set()),
        ({1: 8}, {1: 16}, {514}),
        ({1: 8}, {1: 4}, {265, 514}),
        ({1: 8}, {}, {265, 514}),
        ({7: 2}, {}, {265}),
        ({7: 2}, {7: 1}, {265}),
        ({6: 0}, {}, {265}),
        ({}, {6: 100}, {265}),
        ({6: 100}, {6: 99}, {265}),
        ({6: 100}, {6: 101}, set()),
        ({1: 8, 6: 3}, {1: 16}, {265, 514}),
    ]
    for old, fresh, expected in cases:
        assert resume(old, fresh) == expected, (old, fresh)


def test_finish():
    assert finish(True, True, None) == "restart"
    assert finish(False, True, None) == "done"
    assert finish(True, False, 425) == "retry-late"
    assert finish(False, False, 425) == "done"
    for early in (False, True):
        assert finish(early, False, 200) == "done"
        assert finish(early, False, 503) == "done"


if __name__ == "__main__":
    test_methods()
    test_streams()
    test_resume()
    test_finish()
