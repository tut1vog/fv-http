"""Client decisions for authenticated, already framed HTTP transactions."""


def use(method, available, extra=False):
    return available and (extra or method in (b"GET", b"HEAD", b"OPTIONS", b"TRACE"))


def early_streams(wire, cut):
    streams = set()
    start = 0
    # The complete header is available even when only its first byte was early.
    while start < cut:
        size = int.from_bytes(wire[start:start + 3], "big")
        if wire[start + 3] in (0, 1, 9):  # Data, Headers, More
            stream = int.from_bytes(wire[start + 5:start + 9], "big")
            streams.add(stream & 0x7fffffff)
        start += 9 + size
    return streams


def resume(old, fresh):
    errors = set()
    # Missing 1 and 7 default to zero. Missing 6 has no upper bound.
    reduced = any(fresh.get(i, 0) < old.get(i, 0) for i in (1, 7))
    tighter = 6 in fresh and (6 not in old or fresh[6] < old[6])
    # Even a relaxation by omission must repeat a remembered explicit limit.
    if reduced or tighter or (6 in old and 6 not in fresh):
        errors.add(265)
    if old.get(1, 0) and fresh.get(1) != old[1]:
        errors.add(514)
    return errors


def finish(early, tls_rejected, status):
    if early and tls_rejected:
        return "restart"
    if early and status == 425:
        return "retry-late"
    return "done"
