"""Gateway decisions for ordered, already validated HTTP/2 or HTTP/3 fields."""

_FLAG = b"early-data"


def _marked(fields):
    return any(name == _FLAG for name, value in fields)


def relay(fields, early, complete, capable, replay, prior, available, safe):
    if early and not complete and not capable:
        return "wait", [], False

    marked = _marked(fields)
    outgoing = [pair for pair in fields if pair[0] != _FLAG]
    if marked or not complete or (replay and prior):
        outgoing.append((_FLAG, b"1"))

    # Only inbound evidence or independent permission licenses early output.
    use_early = available and (early or marked or safe)
    return "send", outgoing, use_early


def on425(fields, early, complete):
    if _marked(fields) or not early:
        return "pass"
    return "retry-late" if complete else "wait"
