"""Origin decisions for an existing, untagged representation with a strong date."""

_MONTHS = b"Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()
_LONG = b"Monday Tuesday Wednesday Thursday Friday Saturday Sunday".split()
_SHORT = [name[:3] for name in _LONG]


def _days(year):
    leap = year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)
    return (31, 28 + leap, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)


def _render(t):
    y, m, d, h, minute, s = t
    # Count years [0, y), including leap year zero.
    days = 365*y + (y+3)//4 - (y+99)//100 + (y+399)//400
    weekday = _SHORT[(days + sum(_days(y)[:m-1]) + d - 1 + 5) % 7]
    return b"%s, %02d %s %04d %02d:%02d:%02d GMT" % (
        weekday, d, _MONTHS[m-1], y, h, minute, s)


def _number(value, width):
    if len(value) != width or not value.isdigit():
        raise ValueError
    return int(value)


def _read(now, value):
    if not 24 <= len(value) <= 33:
        return None
    try:
        obsolete = False
        if b"," in value:
            weekday, _, rest = value.partition(b", ")
            if weekday in _SHORT:
                day, month, year, clock, zone = rest.split(b" ")
            elif weekday in _LONG:
                obsolete = True
                date, clock, zone = rest.split(b" ")
                day, month, year = date.split(b"-")
            else:
                return None
            if zone != b"GMT":
                return None
        else:
            if len(value) != 24 or value[:3] not in _SHORT or value[3:4] != b" ":
                return None
            month, day = value[4:7], value[8:10]
            if value[7:8] != b" " or value[10:11] != b" ":
                return None
            clock, year = value[11:].split(b" ")
            if day.startswith(b" "):
                day = b"0" + day[1:]
        m = _MONTHS.index(month) + 1
        d = _number(day, 2)
        h, minute, s = (_number(n, 2) for n in clock.split(b":"))
        y = _number(year, 2 if obsolete else 4)
    except ValueError:
        return None

    if obsolete:
        y += now[0] // 100 * 100
        if y > now[0] + 50:
            y = max(0, y - 100)
        elif y + 50 < now[0]:
            y += 100
    if y > 9999 or not 1 <= d <= _days(y)[m-1] or h > 23 or minute > 59 or s > 60:
        return None
    tail = m, d, h, minute, s
    # ReadDate validates the initial candidate before resolving the exact cutoff.
    if obsolete and (y, *tail) > (now[0] + 50, *now[1:]):
        y = max(0, y - 100)
        if d > _days(y)[m-1]:
            return None
    return (y, *tail)


def decide(now, modified, method, fields):
    now = tuple(now)
    lm = min(now, tuple(modified))
    wire = _render(lm)
    if isinstance(method, str):
        method = method.encode("ascii")
    values = {}
    for name, value in fields:
        values.setdefault(name.lower(), []).append(value)

    def date(name):
        vs = values.get(name, ())
        return _read(now, vs[0]) if len(vs) == 1 else None

    def wildcard(name):
        vs = values[name]
        return len(vs) == 1 and vs[0].strip(b" \t") == b"*"

    reading = method in (b"GET", b"HEAD")
    if b"if-match" in values:
        if not wildcard(b"if-match"):
            return wire, 412, b""
    else:
        since = date(b"if-unmodified-since")
        if since is not None and since < lm:
            return wire, 412, b""

    if b"if-none-match" in values:
        if wildcard(b"if-none-match"):
            return wire, 304 if reading else 412, b""
    elif reading:
        since = date(b"if-modified-since")
        if since is not None and since >= lm:
            return wire, 304, b""

    if method == b"HEAD":
        return wire, 200, b""
    if method == b"PUT":
        return wire, 200, b"ok"
    if method != b"GET":
        raise ValueError("unsupported method")
    if b"range" in values and (b"if-range" not in values or date(b"if-range") == lm):
        return wire, 206, b"a"
    return wire, 200, b"abc"
