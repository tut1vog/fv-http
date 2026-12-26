"""Run directly with python3 -B server_selftest.py."""

from server import accept, decide


def test_origin():
    marker = (b"early-data", b"1")
    unrelated = (b"x-early-data", b"1")
    for fields in ([marker], [(b"early-data", b"")],
                   [unrelated, (b"early-data", b"0"), (b"early-data", b"n")]):
        for early in (False, True):
            for complete in (False, True):
                assert decide(fields, early, complete, True, True, False, True) == 425
    assert decide([unrelated], False, True, False, False, False, False) == "perform"
    assert decide([marker], False, True, False, False, True, False) == "perform"

    # Remove each prerequisite for immediate execution separately.
    for config, agreement, safe in [(False, True, True), (True, False, True),
                                    (True, True, False)]:
        assert decide([], True, False, config, agreement, safe, True) == "wait"
        assert decide([], True, True, config, agreement, safe, True) == "perform"
        assert decide([], True, False, config, agreement, safe, False) == 425
    assert decide([], True, True, True, True, True, False) == 425
    assert decide([], True, False, True, True, True, False) == "perform"


def test_flight():
    requests = [
        ([], True, False, True, True, True, True),
        ([(b"early-data", b"0")], True, False, True, True, False, True),
        ([], True, False, True, False, True, True),
    ]
    assert accept(requests, False) == (True, ["perform", 425, "wait"])
    assert accept(requests, True) == (False, [])
    assert accept(requests[1:2], False) == (True, [425])
    assert accept([], False) == (True, [])


if __name__ == "__main__":
    test_origin()
    test_flight()
