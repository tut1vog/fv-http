"""Origin decisions for a single request or an entire early flight."""


def decide(fields, early, complete, configured, consistent, processable, protected):
    marked = any(name == b"early-data" for name, _ in fields)
    if marked and not processable:
        # Completing this handshake cannot remove an upstream replay risk.
        return 425
    if not early:
        return "perform"
    if not complete and configured and consistent and processable:
        return "perform"
    if not protected:
        # Even a completed handshake would fail origin_action.
        return 425
    return "perform" if complete else "wait"


def accept(requests, under_load):
    if under_load:
        return False, []
    return True, [decide(*request) for request in requests]
