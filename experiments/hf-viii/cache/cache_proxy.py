"""Volatile shared cache. Times are integer UTC seconds."""
HEURISTIC = {200, 203, 204, 206, 300, 301, 308, 404, 405, 410, 414, 501}
KNOWN = {*range(200, 207), *range(300, 309), *range(400, 419),
         421, 422, 426, *range(500, 506)}
EXPLICIT = {b'max-age', b's-maxage'}
REVALIDATE = {b'must-revalidate', b'proxy-revalidate', b's-maxage'}
OMIT = {b'proxy-authenticate', b'proxy-authorization', b'proxy-authentication-info',
        b'connection'}
KEEP304 = {b'cache-control', b'content-location', b'date', b'etag',
           b'expires', b'vary', b'age'}
VIA = (b'via', b'1.1 edge')
MONTHS = b'Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split()
DAYS = b'Mon Tue Wed Thu Fri Sat Sun'.split()


def values(h, key):
    return [v.strip() for n, v in h if n == key]


def one(h, key):
    vals = values(h, key)
    return vals[0] if len(vals) == 1 else None


def omit(h, keys):
    return [(n, v) for n, v in h if n not in keys]


def replace(h, fields):
    return fields + omit(h, {n for n, _ in fields})


def members(vals, escape=True):
    for val in vals:
        start = 0
        quoted = escaped = False
        for i, char in enumerate(val):
            if escaped:
                escaped = False
            elif char == 92 and quoted and escape:
                escaped = True
            elif char == 34:
                quoted = not quoted
            elif char == 44 and not quoted:
                item = val[start:i].strip()
                if item:
                    yield item
                start = i + 1
        if val[start:].strip():
            yield val[start:].strip()


def directives(h):
    result = {}
    for item in members(values(h, b'cache-control')):
        name, sep, arg = item.partition(b'=')
        arg = arg.strip()
        if len(arg) >= 2 and arg[:1] == arg[-1:] == b'"':
            raw = iter(arg[1:-1])
            arg = bytes(next(raw, 92) if b == 92 else b for b in raw)
        result.setdefault(name.strip().lower(), []).append(arg if sep else None)
    return result


def qualified(cc, name):
    fields = set()
    for arg in cc.get(name, []):
        names = {s.lower() for s in members([arg or b''])}
        if not names:
            return None
        fields.update(names)
    return fields


def number(v, default=None):
    if not v or not v.isdigit():
        return default
    n = 0
    for digit in v:
        n = 10 * n + digit - 48
    return n


def year_start(y):
    n = y - 1
    return n * 365 + n // 4 - n // 100 + n // 400 - 719162


def month_lengths(y):
    return [31, year_start(y+1) - year_start(y) - 337, 31, 30, 31, 30,
            31, 31, 30, 31, 30, 31]


def year_of(t):
    y = 1970 + (t // 86400 * 400) // 146097
    while year_start(y) > t // 86400:
        y -= 1
    while year_start(y+1) <= t // 86400:
        y += 1
    return y


def civil(t):
    d, s = divmod(t, 86400)
    y = year_of(t)
    day = d - year_start(y)
    for i, length in enumerate(month_lengths(y)):
        if day < length:
            break
        day -= length
    return y, i, day+1, s//3600, s//60 % 60, s % 60


def seconds(instant):
    # Duration arithmetic projects :60 and the next :00 to the same second.
    y, i, day, hh, mm, ss = instant
    days = year_start(y) + sum(month_lengths(y)[:i]) + day - 1
    return days * 86400 + hh * 3600 + mm * 60 + ss


def render(t):
    return render_civil(civil(t))


def render_civil(instant):
    y, i, day, hh, mm, ss = instant
    t = seconds(instant) - ss
    return b'%s, %02d %s %04d %02d:%02d:%02d GMT' % (
        DAYS[(t//86400+3) % 7], day, MONTHS[i], y, hh, mm, ss)


def date(v, now, fallback=None):
    if not v:
        return fallback
    try:
        parts = v.title().split()
        short = len(parts) == 4
        if short:
            wd, day, clock, zone = parts
            if wd not in b'Monday, Tuesday, Wednesday, Thursday, Friday, Saturday, Sunday,'.split():
                return fallback
            d, mon, y = day.split(b'-')
        elif len(parts) == 6:
            wd, d, mon, y, clock, zone = parts
            if not wd.endswith(b',') or wd[:-1] not in DAYS:
                return fallback
        else:
            wd, mon, d, clock, y = parts
            if wd not in DAYS:
                return fallback
            zone = b'Gmt'
            d = d.zfill(2)
        hh, mm, ss = clock.split(b':')
        if (zone != b'Gmt' or len(y) != (2 if short else 4) or not y.isdigit()
                or any(len(x) != 2 or not x.isdigit() for x in (d, hh, mm, ss))):
            return fallback
        y, d, h, m, s = map(int, (y, d, hh, mm, ss))
        if short:
            current = year_of(now)
            y += current // 100 * 100
            if y > current + 50:
                y -= 100
            elif y + 50 < current:
                y += 100
        month = MONTHS.index(mon)
        lengths = month_lengths(y)
        if not (1 <= d <= lengths[month] and h <= 23 and m <= 59 and s <= 60):
            return fallback
        # ReadDate resolves a two-digit year again at the exact calendar boundary.
        if short and y == current + 50 and (month, d, h, m, s) > civil(now)[1:]:
            y -= 100
            lengths = month_lengths(y)
            if d > lengths[month]:
                return fallback
        return y, month, d, h, m, s
    except ValueError:
        return fallback


def resolve(path, loc):
    loc = loc.split(b'#', 1)[0]
    if loc.startswith(b'//'):
        loc = b'https:' + loc
    if b':' in loc.split(b'/', 1)[0].split(b'?', 1)[0]:
        if not loc.lower().startswith(b'https://'):
            return None
        host, slash, tail = loc[8:].partition(b'/')
        authority, query, rest = host.partition(b'?')
        if authority.lower() not in (b'example.org', b'example.org:443'):
            return None
        loc = b'/' + query + rest + (slash if query else b'') + tail
    base = path.split(b'?', 1)[0]
    if not loc:
        return path
    if loc.startswith(b'?'):
        return base + loc
    if not loc.startswith(b'/'):
        loc = base.rpartition(b'/')[0] + b'/' + loc
    target, sep, query = loc.partition(b'?')
    stack = []
    for item in target.split(b'/')[1:]:
        if item == b'..':
            if stack:
                stack.pop()
        elif item != b'.':
            stack.append(item)
    if target.endswith((b'/.', b'/..')):
        stack.append(b'')
    return b'/' + b'/'.join(stack) + sep + query


def vary_value(q, n):
    vals = values(q, n)
    if vals and n in (b'accept-encoding', b'accept-language', b'accept-charset'):
        return [b','.join(x.lower() for x in members(vals))]
    if vals and n in (b'accept', b'cache-control', b'if-none-match'):
        return [b','.join(members(vals))]
    return vals


def weak(tag):
    return tag[2:] if tag and tag.startswith(b'W/') else tag


def matches_client(q, tag):
    return any(t == b'*' or weak(t) == weak(tag)
               for t in members(values(q, b'if-none-match'), False))


def admission(method, path, q, status, h):
    cc = directives(h)
    if method not in (b'GET', b'HEAD', b'POST') or status not in KNOWN or status == 304:
        return None
    if b'no-store' in directives(q) or (b'no-store' in cc and b'must-understand' not in cc):
        return None
    private = qualified(cc, b'private')
    if private is None:
        return None
    explicit = bool(EXPLICIT.intersection(cc) or values(h, b'expires'))
    if method == b'POST' and not (explicit and one(h, b'content-location') is not None
                                 and resolve(path, one(h, b'content-location')) == path):
        return None
    if not explicit and status not in HEURISTIC and b'public' not in cc:
        return None
    if values(q, b'authorization') and not ({b'public', b'must-revalidate'}.intersection(cc)
            or number(cc.get(b's-maxage', [None])[0]) is not None):
        return None
    if private.intersection({b'cache-control', b'vary'}):
        return None
    return omit(h, private | OMIT)


DATE_FIELDS = (b'date', b'last-modified', b'expires')


class Entry:
    def __init__(self, method, q, status, h, data, sent, received, clocks=None, latest=None):
        self.method, self.q, self.status = method, list(q), status
        self.h, self.data, self.received = h, data, received
        self.cc = directives(h)
        self.vary = {v.lower() for v in members(values(h, b'vary'))}
        self.tag = one(h, b'etag')
        # A refresh resets age timing but only replaced fields get new clocks.
        self.clocks = {n: (clocks or {}).get(n, received) for n in DATE_FIELDS
                       if values(h, n)}
        self.lm = self.read(b'last-modified')
        self.date = self.read(b'date', civil(received))
        # A refresh may retain Age in merged fields. Only the latest
        # message contributes the Age input for this request/receipt pair.
        source = h if latest is None else latest
        age = number(next(members(values(source, b'age')), None), 0)
        self.initial = max(received - seconds(self.date), age + received - sent)
        self.life = self.lifetime()
        self.start, self.total = 0, len(data)

    def read(self, name, fallback=None):
        return date(one(self.h, name), self.clocks.get(name, self.received), fallback)

    def lifetime(self):
        for n in (b's-maxage', b'max-age'):
            if n in self.cc:
                args = self.cc[n]
                return number(args[0], 0) if len(args) == 1 else 0
        if values(self.h, b'expires'):
            return max(0, seconds(self.read(b'expires', self.date)) - seconds(self.date))
        return max(0, (seconds(self.date) - seconds(self.lm))//10) if self.lm is not None else 0

    def fits(self, method, q):
        return (method in (b'GET', b'HEAD') and (method == b'HEAD' or self.method != b'HEAD')
                and b'*' not in self.vary
                and all(vary_value(q, n) == vary_value(self.q, n) for n in self.vary))

    def age(self, now):
        return self.initial + now - self.received

    def allowed(self, now, cc, disconnected=False):
        blocked = qualified(self.cc, b'no-cache')
        if blocked is None or b'age' in blocked or b'no-cache' in cc:
            return False
        age = self.age(now)
        if b'max-age' in cc:
            if age > number(cc[b'max-age'][0], 0) or (
                    age >= self.life and b'max-stale' not in cc):
                return False
        if b'min-fresh' in cc and age + number(cc[b'min-fresh'][0], 0) > self.life:
            return False
        if age < self.life:
            return True
        if REVALIDATE.intersection(self.cc):
            return False
        if b'max-stale' in cc:
            bound = cc[b'max-stale'][0]
            return bound is None or age - self.life <= number(bound, -1)
        return disconnected

    def span(self, method, q):
        """A half-open byte interval, an empty interval for 416, or full."""
        v = one(q, b'range')
        if method != b'GET' or not v or not self.total or self.status not in (200, 206):
            return None
        if values(q, b'if-range') and not (
                self.tag and self.tag == weak(self.tag) == one(q, b'if-range')):
            return None
        unit, _, spec = v.partition(b'=')
        if unit.lower() != b'bytes' or b',' in spec:
            return None
        a, dash, z = spec.strip().partition(b'-')
        if not dash or not (a + z).isdigit():
            return None
        if not a:
            return max(0, self.total - number(z)), self.total
        start = number(a)
        end = number(z) + 1 if z else self.total
        if z and end <= start:
            return None
        return min(start, self.total), min(end, self.total)

    def covers(self, method, q):
        if self.status != 206:
            return True
        span = self.span(method, q)
        return span and self.start <= span[0] < span[1] <= self.start + len(self.data)

    def answer(self, method, q, now, validated=False):
        h = self.h
        if not validated:
            h = omit(h, qualified(self.cc, b'no-cache') | {b'age'})
            h.append((b'age', b'%d' % self.age(now)))
        if 200 <= self.status < 300 or self.status == 412:
            ims = date(one(q, b'if-modified-since'), now)
            lm = self.lm if self.lm is not None else self.date
            if (matches_client(q, self.tag) if values(q, b'if-none-match')
                    else ims is not None and lm <= ims):
                return 304, [(n, v) for n, v in h if n in KEEP304] + [VIA], b''
            span = self.span(method, q)
            if span:
                a, end = span
                h = omit(h, {b'content-range', b'content-length'})
                if a == end:
                    return 416, h + [(b'content-range', b'bytes */%d' % self.total), VIA], b''
                cr = b'bytes %d-%d/%d' % (a, end-1, self.total)
                return 206, h + [(b'content-range', cr), VIA], self.data[a-self.start:end-self.start]
        return self.status, h + [VIA], b'' if method == b'HEAD' else self.data

    def prepare_partial(self, pool):
        if self.method != b'GET':
            return False
        cr = one(self.h, b'content-range') or b''
        unit, _, spec = cr.partition(b' ')
        region, _, length = spec.partition(b'/')
        a, _, z = region.partition(b'-')
        if unit.lower() != b'bytes' or not all(x.isdigit() for x in (a, z, length)):
            return False
        self.start, self.total = number(a), number(length)
        end = number(z) + 1
        if end > self.total or end - self.start != len(self.data) or not self.data:
            return False
        if self.tag and weak(self.tag) == self.tag:
            parts = [e for e in pool if e.status == 206 and e.tag == self.tag
                     and e.total == self.total and e.vary == self.vary]
            for e in sorted(parts, key=lambda x: abs(x.start - self.start)):
                stop = e.start + len(e.data)
                if e.start > end or stop < self.start:
                    continue
                if e.start < self.start:
                    self.data = e.data[:self.start-e.start] + self.data
                    self.start = e.start
                if stop > end:
                    self.data += e.data[end-e.start:]
                    end = stop
                self.clocks = {**e.clocks, **self.clocks}
                self.h = replace(e.h, omit(self.h, {b'content-range', b'content-length'}))
        self.h = omit(self.h, {b'content-range', b'content-length'})
        if self.start == 0 and end == self.total:
            self.status = 200
        else:
            cr = b'bytes %d-%d/%d' % (self.start, end-1, self.total)
            self.h.append((b'content-range', cr))
        return True


def targets(pool, h, now):
    tag = one(h, b'etag')
    lm = date(one(h, b'last-modified'), now)
    if tag and weak(tag) == tag:
        return [e for e in pool if e.tag == tag]
    if tag or lm is not None:
        candidates = [e for e in pool if (tag and weak(e.tag) == weak(tag))
                      or (lm is not None and lm == e.lm)]
        return sorted(candidates, key=lambda e: e.date, reverse=True)[:1]
    if len(pool) == 1 and pool[0].tag is None and pool[0].lm is None:
        return pool
    return []


def validation_request(method, q, e):
    client_tags = values(q, b'if-none-match')
    if e is None or b'*' in members(client_tags, False):
        return q
    # present_list distinguishes [] from [b'']. Decline a list union for
    # fragments, but allow ordinary generated validation when absent.
    if e.status == 206 and client_tags:
        return q
    out = list(q)
    if e.tag and e.tag not in members(client_tags, False):
        out.append((b'if-none-match', e.tag))
    if e.lm is not None:
        lm = render_civil(e.lm)
        if method != b'GET' or not values(q, b'range'):
            if not values(q, b'if-modified-since'):
                out.append((b'if-modified-since', lm))
        elif not e.tag and not values(q, b'if-unmodified-since'):
            out.append((b'if-unmodified-since', lm))
    return out


class Cache:
    def __init__(self):
        self.db = {}

    def refresh(self, path, pool, h, sent, received, request_cc):
        updated = []
        db = self.db.get(path, [])
        for old in pool:
            incoming = omit(h, OMIT | {b'content-length'})
            merged = replace(old.h, incoming)
            clocks = {n: t for n, t in old.clocks.items() if not values(incoming, n)}
            new = Entry(old.method, old.q, old.status, merged, old.data, sent, received, clocks, latest=h)
            new.start, new.total = old.start, old.total
            updated.append(new)
            db.remove(old)
            kept = admission(old.method, path, old.q, old.status, merged)
            if kept is not None and b'no-store' not in request_cc:
                saved = Entry(old.method, old.q, old.status, kept, old.data, sent, received, clocks, latest=h)
                saved.start, saved.total = old.start, old.total
                db.append(saved)
        return updated

    def exchange(self, now, method, path, headers, body, fetch):
        q = list(headers)
        cc = directives(q)
        pool = [e for e in reversed(self.db.get(path, [])) if e.fits(method, q)]
        pool.sort(key=lambda e: (bool(e.vary), e.date), reverse=True)
        candidates = [e for e in pool if e.covers(method, q)]
        for e in candidates:
            if e.allowed(now, cc):
                return e.answer(method, q, now)
        if b'only-if-cached' in cc:
            return 504, [(b'date', render(now))], b''

        candidate = candidates[0] if candidates else None
        sent_q = validation_request(method, q, candidate)
        if candidate and not candidate.fits(method, sent_q):
            sent_q = q
        result = fetch(method, path, sent_q + [VIA], body)
        if result is None:
            for e in candidates:
                if e.allowed(now, cc, disconnected=True):
                    return e.answer(method, q, now)
            if any(e.age(now) >= e.life and REVALIDATE.intersection(e.cc) for e in candidates):
                return 504, [(b'date', render(now))], b''
            return None

        status, fields, data, elapsed = result
        received = now + elapsed
        h = omit(fields, OMIT)
        # Date the received message before using it for storage or refresh.
        if not values(h, b'date'):
            h.append((b'date', render(received)))
        reply = status, h + [VIA], b'' if method == b'HEAD' or status == 304 else data
        if method not in (b'GET', b'HEAD') and 200 <= status < 400:
            self.db.pop(path, None)
            for loc in values(h, b'location') + values(h, b'content-location'):
                self.db.pop(resolve(path, loc), None)

        if status == 304:
            eligible = [e for e in reversed(self.db.get(path, [])) if e.fits(method, sent_q)]
            hits = targets(eligible, h, received)
            changes = self.refresh(path, hits, h, now, received, cc)
            if sent_q == q or matches_client(q, one(h, b'etag')):
                return reply
            # A 304 for a cache-only member of an augmented client list
            # requires the refreshed full response. Ordinary validation
            # without a client list can still select a requested interval.
            tag = one(h, b'etag')
            combined = (values(q, b'if-none-match') and tag is not None and
                        values(sent_q, b'if-none-match') != values(q, b'if-none-match'))
            for old, new in zip(hits, changes):
                if old in pool and new.covers(method, q):
                    if combined:
                        if old.status != 200 or weak(old.tag) != weak(tag):
                            continue
                        return 200, new.h + [VIA], b'' if method == b'HEAD' else old.data
                    return new.answer(method, q, now, validated=True)
            return None

        if method == b'HEAD' and status == 200:
            for e in pool:
                if e.method != b'GET':
                    continue
                lm = date(one(h, b'last-modified'), received)
                same_lm = not values(h, b'last-modified') or (lm is not None and lm == e.lm)
                if same_lm and all(not values(h, n) or values(h, n) == values(e.h, n)
                                   for n in (b'etag', b'content-length')):
                    self.refresh(path, [e], h, now, received, cc)
                else:
                    self.db[path].remove(e)

        kept = admission(method, path, q, status, h)
        if kept is not None and not (candidate and status >= 500):
            entry = Entry(method, q, status, kept, data, now, received)
            if status == 206:
                if not entry.prepare_partial(pool):
                    return reply
                merged = admission(method, path, q, entry.status, entry.h)
                if merged is None:
                    return reply
                saved = Entry(method, q, entry.status, merged, entry.data, now, received, entry.clocks, latest=h)
                saved.start, saved.total = entry.start, entry.total
                entry = saved
            db = self.db.setdefault(path, [])
            if status != 206 or entry.status == 200:
                db[:] = [e for e in db if not (e.vary == entry.vary and e.fits(method, q)
                                              and (method != b'HEAD' or e.method == b'HEAD'))]
            db.append(entry)
        return reply
