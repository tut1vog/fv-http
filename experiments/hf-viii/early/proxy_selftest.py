"""Run directly with python3 -B proxy_selftest.py."""

from proxy import on425, relay


def check():
    ordinary = [(b"x", b"a"), (b"x", b"b")]
    flag = (b"early-data", b"1")
    malformed = [ordinary[0], (flag[0], b""), ordinary[1], (flag[0], b"0")]
    original = malformed.copy()
    assert relay(malformed, False, True, False, False, False, True, False) == (
        "send", ordinary + [flag], True)
    assert malformed == original
    assert relay(ordinary, True, False, False, True, True, True, True) == (
        "wait", [], False)
    assert relay(ordinary, True, True, False, True, True, False, True) == (
        "send", ordinary + [flag], False)
    assert relay(ordinary, True, False, True, False, False, False, False) == (
        "send", ordinary + [flag], False)
    assert relay(ordinary, True, True, True, False, False, True, False) == (
        "send", ordinary, True)
    assert relay(ordinary, False, True, False, False, False, True, True) == (
        "send", ordinary, True)
    for replay, prior in [(True, False), (False, True), (False, False)]:
        assert relay(ordinary, False, True, True, replay, prior, True, False) == (
            "send", ordinary, False)
    assert relay([], False, True, True, True, True, True, False) == (
        "send", [flag], False)
    for complete in (False, True):
        assert on425(malformed, True, complete) == "pass"
        assert on425([flag], True, complete) == "pass"
        assert on425([], False, complete) == "pass"
    assert on425(ordinary, True, False) == "wait"
    assert on425(ordinary, True, True) == "retry-late"


if __name__ == "__main__":
    check()
