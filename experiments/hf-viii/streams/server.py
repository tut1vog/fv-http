"""Independent origin for the byte-event interface."""
from server_codec import Cursor, Decoder, encode, number

TOKEN = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!#$%&'*+-.^_\x60|~"
HEX = b"0123456789abcdefABCDEF"
UNRESERVED = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._~"
REG = UNRESERVED + b"!$&'()*+,;="
PATH = REG + b':@/?'
ORIGIN = (b'example.org', b'443')
MAGIC = b'PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n'
REASONS = {100:b'Continue', 200:b'OK', 206:b'Partial Content', 304:b'Not Modified', 400:b'Bad Request',
           412:b'Precondition Failed', 417:b'Expectation Failed',
           421:b'Misdirected Request', 501:b'Not Implemented', 505:b'HTTP Version Not Supported'}
MAX = (1 << 31) - 1


def fail(code, stream=None, scope='connection'):
    raise ValueError(f'{scope} {code} stream={stream}')


def decimal(n):
    return str(n).encode()


def token(x):
    return bool(x) and all(c in TOKEN for c in x)


def valid_value(x):
    return x.strip(b' \t') == x and all(c == 9 or 32 <= c != 127 for c in x)


def ip_literal(x):
    if x[:1].lower() == b'v':
        version, _, tail = x[1:].partition(b'.')
        return (bool(version and tail) and all(c in HEX for c in version)
                and all(c in REG + b':' for c in tail))
    if b'.' in x:
        prefix, colon, suffix = x.rpartition(b':')
        parts = suffix.split(b'.')
        if not colon or len(parts) != 4 or not all(
                1 <= len(p) <= 3 and p.isdigit() and int(p) <= 255
                and (len(p) == 1 or p[0] != 48) for p in parts):
            return False
        x = prefix + b':0:0'
    left, gap, right = x.partition(b'::')
    words = (left.split(b':') if left else []) + (right.split(b':') if right else [])
    return ((len(words) < 8 if gap else len(words) == 8)
            and all(1 <= len(w) <= 4 and all(c in HEX for c in w) for w in words))


def authority_key(raw, scheme=b'https', *, allow_empty=False, connect=False):
    # Grammar.host_value permits an empty reg-name. Web targets require host_ne.
    if raw.startswith(b'['):
        end = raw.find(b']')
        if end < 0 or not ip_literal(raw[1:end]):
            raise ValueError()
        host = raw[:end+1].lower()
        tail = raw[end+1:]
        if tail and not tail.startswith(b':'):
            raise ValueError()
        port = tail[1:]
    else:
        name, _, port = raw.partition(b':')
        buf = bytearray()
        i = 0
        while i < len(name):
            if name[i] in REG:
                buf.append(name[i])
                i += 1
            elif name[i] == 37 and i+2 < len(name) and name[i+1] in HEX and name[i+2] in HEX:
                octet = int(name[i+1:i+3], 16)
                if octet in UNRESERVED:
                    buf.append(octet)
                else:
                    buf.extend(name[i:i+3])
                i += 3
            else:
                raise ValueError()
        host = bytes(buf).lower()
    if (not host and not allow_empty) or (port and not port.isdigit()):
        raise ValueError()
    # Keep decimal text to avoid an unbounded integer conversion.
    if port:
        port = port.lstrip(b'0') or b'0'
    if connect and (not port or port == b'0' or len(port) > 5 or int(port) > 65535):
        raise ValueError()
    return host, port or (b'443' if scheme == b'https' else b'80')


def h1_target(m, target, hosts):
    if not token(m) or len(hosts) != 1:
        raise ValueError()
    key = authority_key(hosts[0], allow_empty=True)
    if m == b'CONNECT':
        return target, authority_key(target, connect=True) == ORIGIN
    scheme = b'https'
    if target.lower().startswith((b'https://', b'http://')):
        scheme, _, rest = target.partition(b'://')
        scheme = scheme.lower()
        before_query, sep, query = rest.partition(b'?')
        authority, _, suffix = before_query.partition(b'/')
        key = authority_key(authority, scheme)
        target = b'/' + suffix + sep + query
    if not key[0] or not path_ok(m, target):
        raise ValueError()
    return target, scheme == b'https' and key == ORIGIN


def web_target(version, pseudo, hosts):
    m = pseudo.get(b':method', b'')
    auth = pseudo.get(b':authority')
    path = pseudo.get(b':path', b'')
    scheme = pseudo.get(b':scheme', b'https').lower()
    if not token(m) or len(hosts) > 1 or (auth is None and not hosts):
        raise ValueError()
    if m == b'CONNECT':
        if auth is None or b':path' in pseudo or b':scheme' in pseudo:
            raise ValueError()
        path = auth
    elif (b':scheme' not in pseudo or scheme not in (b'http', b'https')
          or not path_ok(m, path)):
        raise ValueError()
    source = auth if auth is not None else hosts[0]
    key = authority_key(source, scheme, connect=m == b'CONNECT')
    if hosts and auth is not None:
        if version == 3 and auth != hosts[0]:
            raise ValueError()
        if authority_key(hosts[0], scheme) != key:
            raise ValueError()
    return m, path, scheme == b'https' and key == ORIGIN


def path_ok(m, x):
    if x == b'*':
        return m == b'OPTIONS'
    if not x.startswith(b'/'):
        return False
    for i, c in enumerate(x):
        if c not in PATH:
            if c != 37 or i + 2 >= len(x) or x[i+1] not in HEX or x[i+2] not in HEX:
                return False
    return True


def values(fs, key):
    return [v for n, v in fs if n == key]


def elements(fs, key):
    return [s.strip(b' \t').lower() for v in values(fs, key) for s in v.split(b',') if s.strip(b' \t')]


def length(fs):
    vs = values(fs, b'content-length')
    if not vs:
        return None
    if len(vs) != 1 or not vs[0].isdigit():
        raise ValueError()
    stripped = vs[0].lstrip(b'0')
    if len(stripped) > 19:
        raise ValueError()
    return int(stripped or b'0')


def h1field(line):
    n, sep, v = line.partition(b':')
    v = v.strip(b' \t')
    if not sep or not token(n) or not valid_value(v):
        raise ValueError()
    return n.lower(), v


def chunk_size(line):
    i = 0
    while i < len(line) and line[i] in HEX:
        i += 1
    if not i or len(line[:i].lstrip(b'0')) > 16:
        raise ValueError()
    size = int(line[:i], 16)
    while i < len(line):
        while line[i] in b' \t':
            i += 1
        if line[i] != 59:
            raise ValueError()
        i += 1
        while line[i] in b' \t':
            i += 1
        start = i
        while i < len(line) and line[i] in TOKEN:
            i += 1
        if i == start:
            raise ValueError()
        j = i
        while j < len(line) and line[j] in b' \t':
            j += 1
        if line[j:j+1] != b'=':
            continue
        i = j + 1
        while line[i] in b' \t':
            i += 1
        if line[i] == 34:
            i += 1
            while line[i] != 34:
                if line[i] == 92:
                    i += 1
                if line[i] != 9 and (line[i] < 32 or line[i] == 127):
                    raise ValueError()
                i += 1
            i += 1
        else:
            start = i
            while i < len(line) and line[i] in TOKEN:
                i += 1
            if i == start:
                raise ValueError()
    return size


def response(m, target, body, status=200):
    if status == 200 and m not in (b'GET', b'HEAD', b'POST'):
        status = 501
    content = (body if m == b'POST' else target) if status == 200 else b''
    fields = [] if status == 100 else [(b'content-length', decimal(len(content)))]
    if status == 200:
        fields.append((b'content-type', b'application/octet-stream'))
    return status, fields, b'' if m == b'HEAD' else content


def h1wire(status, fields, body, close=False):
    data = b'HTTP/1.1 ' + decimal(status) + b' ' + REASONS[status] + b'\r\n'
    for n, v in fields:
        data += n + b': ' + v + b'\r\n'
    if close:
        data += b'connection: close\r\n'
    return None, data + b'\r\n' + body, 'fin' if close else 'open'


def frame(k, flags=0, sid=0, data=b''):
    return len(data).to_bytes(3, 'big') + bytes([k, flags]) + sid.to_bytes(4, 'big') + data


def varint(n):
    for prefix, width in enumerate((1, 2, 4, 8)):
        shift = width * 8 - 2
        if n < 1 << shift:
            return (n | prefix << shift).to_bytes(width, 'big')
    raise ValueError()


def h3frame(k, data):
    return varint(k) + varint(len(data)) + data


class StreamFault(Exception):
    """HTTP/2 error reported by RST_STREAM without interrupting the batch."""


class Server:
    def respond(self, method, path, fields, body, status=200):
        return response(method, path, body, status)

    def __init__(self, version):
        self.v = version
        self.buffers = {}
        self.closed = set()
        self.requests = {}
        self.decoder = Decoder()
        self.head = None
        self.scanned = 0
        self.h1_draining = False
        self.chunk = None
        self.magic = False
        self.settings = False
        self.ack = False
        self.high = 0
        self.pending = None
        self.windows = {0:65535}  # response credit from the peer
        self.incoming = {0:65535}  # request credit granted to the peer
        self.reset_sent = set()
        self.initial = 65535
        self.encoder_capacity = 4096
        self.pending_minimum = None
        self.sending = {}
        self.types = {}
        self.goaway = None
        self.max_push = -1

    def start(self):
        if self.v == 1:
            return []
        if self.v == 2:
            return [(None, frame(4), 'open')]
        if self.v == 3:
            return [(3, b'\0' + h3frame(4, b''), 'open')]
        raise ValueError('version')

    def receive(self, event):
        sid, data, end = event
        if sid in self.closed:
            fail('STREAM_CLOSED', sid)
        # A response FIN stops request processing. The peer may still
        # deliver bytes already in flight, followed by its own TCP FIN.
        if self.v == 1 and self.h1_draining:
            if end != 'open':
                self.closed.add(sid)
            return []
        self.out = []
        buf = self.buffers.setdefault(sid, bytearray())
        buf.extend(data)
        if self.v == 3:
            self.h3(sid, buf, end)
        elif end == 'reset':
            self.closed.add(None)
        elif self.v == 1:
            try:
                self.h1(buf)
            except (ValueError, IndexError):
                self.reject(400)
            if self.h1_draining:
                self.buffers.pop(sid, None)
            elif end == 'fin':
                if buf or self.head:
                    self.reject(400)
                else:
                    self.out.append((None, b'', 'fin'))
        else:
            self.h2(buf)
            # The peer cannot have spent grants generated during this call.
            for i, remaining in self.incoming.items():
                if remaining < 65535:
                    self.emit(frame(8, 0, i, (65535 - remaining).to_bytes(4, 'big')))
                    self.incoming[i] = 65535
            if end == 'fin':
                if buf or self.pending or not self.settings or self.requests or self.sending:
                    fail('PROTOCOL_ERROR incomplete')
                self.out.append((None, b'', 'fin'))
        if end != 'open':
            self.closed.add(sid)
            self.buffers.pop(sid, None)
        return self.out

    def reject(self, status):
        self.out.append(h1wire(*response(None, None, None, status), close=True))
        self.h1_draining = True

    def receive_trailers(self, sid, fields):
        # Default application discards validated trailer fields.
        pass

    def h1(self, buf):
        while True:
            if self.head is None:
                stop = buf.find(b'\r\n\r\n', max(0, self.scanned - 3))
                limit = len(buf) if stop < 0 else stop + 4
                for i in range(self.scanned, limit):
                    if buf[i] == 10 and (i == 0 or buf[i-1] != 13):
                        raise ValueError()
                if stop < 0:
                    self.scanned = limit
                    return
                self.scanned = 0
                lines = bytes(buf[:stop]).split(b'\r\n')
                del buf[:stop+4]
                m, path, ver = lines[0].split(b' ')
                if ver != b'HTTP/1.1':
                    other = (len(ver) == 8 and ver.startswith(b'HTTP/') and ver[5:6].isdigit()
                             and ver[5] != 49 and ver[6] == 46 and ver[7:].isdigit())
                    return self.reject(505 if other else 400)
                fs = [h1field(line) for line in lines[1:]]
                path, served = h1_target(m, path, values(fs, b'host'))
                if not served:
                    return self.reject(421)
                count = length(fs)
                te = elements(fs, b'transfer-encoding')
                if values(fs, b'transfer-encoding'):
                    if count is not None or not te or te[-1] != b'chunked' or te.count(b'chunked') != 1:
                        raise ValueError()
                    if len(te) > 1:
                        return self.reject(501)
                expect = elements(fs, b'expect')
                if any(x != b'100-continue' for x in expect):
                    return self.reject(417)
                if expect and (te or count):
                    self.out.append(h1wire(100, [], b''))
                self.head = m, path, count or 0, bool(te), fs, b'close' in elements(fs, b'connection')
                self.body = bytearray()
                self.chunk = None
            m, path, count, chunked, fs, close = self.head
            if chunked:
                if self.chunk is None or self.chunk == 0:
                    stop = buf.find(b'\r\n')
                    if stop < 0:
                        return
                    line = bytes(buf[:stop])
                    del buf[:stop+2]
                    if self.chunk is None:
                        self.chunk = chunk_size(line)
                        continue
                    if line:
                        self.receive_trailers(None, [h1field(line)])
                        continue
                else:
                    n = self.chunk
                    if len(buf) < n + 2:
                        return
                    if buf[n:n+2] != b'\r\n':
                        raise ValueError()
                    self.body.extend(buf[:n])
                    del buf[:n+2]
                    self.chunk = None
                    continue
            else:
                if len(buf) < count:
                    return
                self.body = buf[:count]
                del buf[:count]
            self.out.append(h1wire(*self.respond(m, path, fs, bytes(self.body)), close=close))
            self.head = None
            if close:
                self.h1_draining = True
                return

    def retire(self, sid):
        self.requests.pop(sid, None)
        self.windows.pop(sid, None)
        self.incoming.pop(sid, None)
        self.sending.pop(sid, None)

    def malformed(self, sid):
        if self.v == 2:
            raise StreamFault(1)
        self.requests.pop(sid, None)
        self.closed.add(sid)
        self.buffers.pop(sid, None)
        fail('H3_MESSAGE_ERROR', sid, 'stream')

    def headers(self, sid, data, fin=False):
        try:
            fs = self.decoder.hpack(data) if self.v == 2 else self.decoder.qpack(data)
        except (IndexError, ValueError, OverflowError):
            fail('COMPRESSION_ERROR' if self.v == 2 else 'QPACK_DECOMPRESSION_FAILED', sid)
        # Decode queued sections even on a reset stream to preserve HPACK state.
        if self.v == 2:
            if sid in self.reset_sent:
                return
            if sid in self.sending:
                raise StreamFault(5)
        trailer = sid in self.requests
        pseudo = {}
        regular = False
        for n, v in fs:
            if n != n.lower() or not valid_value(v):
                self.malformed(sid)
            if n.startswith(b':'):
                if trailer or regular or n in pseudo or n not in (b':method', b':path', b':scheme', b':authority'):
                    self.malformed(sid)
                pseudo[n] = v
            else:
                regular = True
                if not token(n) or n in (b'connection', b'proxy-connection', b'keep-alive',
                                         b'transfer-encoding', b'upgrade'):
                    self.malformed(sid)
        te = elements(fs, b'te')
        if values(fs, b'te') and (trailer or (self.v == 2 and not te)
                                  or any(t != b'trailers' for t in te)):
            self.malformed(sid)
        if trailer:
            req = self.requests[sid]
            if req['method'] == b'CONNECT' or req['trailers'] or (self.v == 2 and not fin):
                self.malformed(sid)
            self.requests[sid]['trailers'] = True
            self.receive_trailers(sid, fs)
            return
        try:
            m, path, served = web_target(self.v, pseudo, values(fs, b'host'))
            count = length(fs)
        except ValueError:
            self.malformed(sid)
        expect = elements(fs, b'expect')
        status = 417 if any(e != b'100-continue' for e in expect) else 200
        if not served:
            status = 421
        self.requests[sid] = dict(method=m, path=path, body=bytearray(), count=count,
                                  trailers=False, status=status, fields=fs)
        if m == b'CONNECT':
            # The request ends at HEADERS. Keep the peer's half open only
            # to drain in-flight DATA and account for H2 receive credit.
            self.reply(sid, *response(m, path, b'', status))
        elif expect and status == 200 and not fin and count != 0:
            self.reply(sid, 100, [], b'')

    def request_data(self, sid, data):
        req = self.requests[sid]
        if req['method'] != b'CONNECT':
            req['body'].extend(data)

    def finish(self, sid):
        if sid not in self.requests:
            fail('H3_REQUEST_INCOMPLETE', sid, 'stream')
        req = self.requests.pop(sid)
        if req['method'] == b'CONNECT':
            return  # Already answered, no request content to measure.
        if req['count'] is not None and len(req['body']) != req['count']:
            self.malformed(sid)
        self.complete_request(sid, req)

    def complete_request(self, sid, req):
        self.reply(sid, *self.respond(req['method'], req['path'], req['fields'],
                                      bytes(req['body']), req['status']))

    def reply(self, sid, status, fields, body):
        section = encode([(b':status', decimal(status))] + fields, self.v == 3)
        final = status != 100
        if self.v == 3:
            data = h3frame(1, section) + (h3frame(0, body) if body else b'')
            self.out.append((sid, data, 'fin' if final else 'open'))
        else:
            self.emit_headers(sid, section, final and not body)
            if body:
                self.sending[sid] = memoryview(body)
                self.flush()
            elif final:
                self.windows.pop(sid, None)

    def emit_headers(self, sid, section, final):
        # HFHpackTable.signals applies to the next block, even a 100.
        if self.pending_minimum is not None:
            updates = number(self.pending_minimum, 5, 32)
            if self.encoder_capacity != self.pending_minimum:
                updates += number(self.encoder_capacity, 5, 32)
            self.pending_minimum = None
            section = updates + section
        for offset in range(0, len(section), 16384):
            flags = int(final and offset == 0)
            if offset + 16384 >= len(section):
                flags |= 4
            self.emit(frame(9 if offset else 1, flags, sid, section[offset:offset+16384]))

    def emit_data(self, sid, data, final):
        self.emit(frame(0, int(final), sid, data))

    def emit(self, data):
        self.out.append((None, data, 'open'))

    def flush(self):
        for sid in list(self.sending):
            while sid in self.sending:
                body = self.sending[sid]
                n = min(16384, self.windows[0], self.windows[sid], len(body))
                if n <= 0:
                    break
                self.emit_data(sid, bytes(body[:n]), n == len(body))
                self.windows[0] -= n
                self.windows[sid] -= n
                if n == len(body):
                    del self.sending[sid], self.windows[sid]
                else:
                    self.sending[sid] = body[n:]

    def h2(self, buf):
        if not self.magic:
            if not MAGIC.startswith(buf[:len(MAGIC)]):
                fail('PROTOCOL_ERROR preface')
            if len(buf) < len(MAGIC):
                return
            del buf[:len(MAGIC)]
            self.magic = True
        while len(buf) >= 9:
            n = int.from_bytes(buf[:3], 'big')
            k, flags = buf[3:5]
            sid = int.from_bytes(buf[5:9], 'big') & MAX
            if not self.settings and (k != 4 or flags & 1):
                fail('PROTOCOL_ERROR preface', sid)
            if (k in (0, 1, 2, 3, 5, 9) and not sid) or (k in (4, 6, 7) and sid):
                fail('PROTOCOL_ERROR', sid)
            if (self.pending is None) != (k != 9) or (self.pending and self.pending[0] != sid):
                fail('PROTOCOL_ERROR continuation', sid)
            minimum = {0:0, 1:5 if flags & 32 else 0, 5:4, 7:8}.get(k, 0)
            if k in (0, 1, 5) and flags & 8:
                minimum += 1
            bad_size = (n > 16384 or n < minimum or n != {2:5, 3:4, 6:8, 8:4}.get(k, n)
                        or (k == 4 and (n % 6 or (flags & 1 and n))))
            if bad_size and (not sid or k in (1, 3, 4, 5, 6, 7, 8, 9)):
                fail('FRAME_SIZE_ERROR', sid)
            if k == 0 and n > self.incoming[0]:
                fail('FLOW_CONTROL_ERROR', 0)
            if len(buf) < n + 9:
                return
            data = bytes(buf[9:n+9])
            del buf[:n+9]
            # HFH2StateFlow.receipt includes padding and discarded DATA.
            if k == 0:
                self.incoming[0] -= n
            try:
                if bad_size:
                    raise StreamFault(6)
                self.dispatch(sid, k, flags, data)
            except StreamFault as fault:
                self.retire(sid)
                if sid not in self.reset_sent:
                    self.emit(frame(3, 0, sid, fault.args[0].to_bytes(4, 'big')))
                    self.reset_sent.add(sid)

    def dispatch(self, sid, k, flags, data):
        fin = bool(flags & 1)
        if k == 4:
            if fin:
                if self.ack:
                    fail('PROTOCOL_ERROR extra ack')
                self.ack = True
                return
            self.settings = True
            for i in range(0, len(data), 6):
                key = int.from_bytes(data[i:i+2], 'big')
                v = int.from_bytes(data[i+2:i+6], 'big')
                if (key == 2 and v > 1) or (key == 5 and not 16384 <= v <= 16777215):
                    fail('PROTOCOL_ERROR settings')
                if key == 1:
                    # The peer bounds our encoder, independently of request decoding.
                    selected = min(4096, v)
                    if selected != self.encoder_capacity:
                        self.encoder_capacity = selected
                        if self.pending_minimum is None or selected < self.pending_minimum:
                            self.pending_minimum = selected
                if key == 4:
                    if v > MAX:
                        fail('FLOW_CONTROL_ERROR', 0)
                    shifted = {s: w + v - self.initial for s, w in self.windows.items() if s}
                    if any(w > MAX for w in shifted.values()):
                        fail('FLOW_CONTROL_ERROR', 0)
                    self.windows.update(shifted)
                    self.initial = v
            self.emit(frame(4, 1))
            self.flush()
        elif k == 6:
            if not fin:
                self.emit(frame(6, 1, 0, data))
        elif k == 7:
            last = int.from_bytes(data[:4], 'big') & MAX
            if self.goaway is not None and last > self.goaway:
                fail('PROTOCOL_ERROR goaway')
            self.goaway = last
        elif k == 5:
            fail('PROTOCOL_ERROR push', sid)
        elif k in (3, 8):
            if sid and (sid > self.high or not sid % 2):
                fail('PROTOCOL_ERROR idle', sid)
            if k == 3:
                self.retire(sid)
                self.reset_sent.discard(sid)
            elif sid in self.windows:
                inc = int.from_bytes(data, 'big') & MAX
                if not inc or self.windows[sid] + inc > MAX:
                    if sid:
                        raise StreamFault(3 if inc else 1)
                    fail('FLOW_CONTROL_ERROR' if inc else 'PROTOCOL_ERROR', 0)
                self.windows[sid] += inc
                self.flush()
        elif k in (0, 1, 9):
            charge = len(data)
            if k != 9 and flags & 8:
                if data[0] >= charge:
                    fail('PROTOCOL_ERROR padding', sid)
                data = data[1:charge-data[0]]
            if k == 0:
                if sid in self.reset_sent:
                    return  # possible queued DATA after a local reset
                if sid in self.sending:
                    raise StreamFault(5)  # HalfRemote
                if sid not in self.requests:
                    fail('STREAM_CLOSED' if sid <= self.high and sid % 2 else 'PROTOCOL_ERROR', sid)
                if charge > self.incoming[sid]:
                    raise StreamFault(3)
                self.incoming[sid] -= charge
                self.request_data(sid, data)
            else:
                if k == 1:
                    if sid not in self.requests and sid not in self.reset_sent and sid not in self.sending:
                        if sid <= self.high or sid % 2 == 0:
                            fail('PROTOCOL_ERROR identifier', sid)
                        self.high = sid
                        self.windows[sid] = self.initial
                        self.incoming[sid] = 65535
                    if flags & 32:
                        if len(data) < 5:
                            fail('FRAME_SIZE_ERROR', sid)
                        data = data[5:]
                    self.pending = sid, fin, bytearray()
                _, fin, block = self.pending
                block.extend(data)
                if not flags & 4:
                    return
                self.pending = None
                self.headers(sid, block, fin)
                if sid in self.reset_sent:
                    return
            if fin:
                self.incoming.pop(sid)
                self.finish(sid)

    def h3(self, sid, buf, end):
        if sid < 0 or sid >= 1 << 62 or sid % 2:
            fail('H3_STREAM_CREATION_ERROR', sid)
        kind = None
        if sid % 4 == 2:
            if sid not in self.types:
                c = Cursor(buf)
                try:
                    kind = c.quic()
                except IndexError:
                    return
                del buf[:c.pos]
                if kind == 1 or (kind in (0, 2, 3) and kind in self.types.values()):
                    fail('H3_STREAM_CREATION_ERROR', sid)
                self.types[sid] = kind
            kind = self.types[sid]
            if kind > 3:
                buf.clear()
                return
            if end != 'open':
                fail('H3_CLOSED_CRITICAL_STREAM', sid)
            if kind in (2, 3):
                self.instructions(sid, kind, buf)
                return
        while buf:
            c = Cursor(buf)
            try:
                k = c.quic()
                data = bytes(c.take(c.quic()))
            except IndexError:
                if end == 'fin':
                    fail('H3_FRAME_ERROR', sid)
                break
            del buf[:c.pos]
            if kind == 0:
                try:
                    self.control(sid, k, data)
                except IndexError:
                    fail('H3_FRAME_ERROR', sid)
            elif k == 1:
                if sid in self.requests and self.requests[sid]['trailers']:
                    fail('H3_FRAME_UNEXPECTED', sid)
                self.headers(sid, data)
            elif k == 0:
                if sid not in self.requests or self.requests[sid]['trailers']:
                    fail('H3_FRAME_UNEXPECTED', sid)
                self.request_data(sid, data)
            elif k in (2, 3, 4, 5, 6, 7, 8, 9, 13):
                fail('H3_FRAME_UNEXPECTED', sid)
        if end == 'fin':
            self.finish(sid)
        elif end == 'reset':
            self.requests.pop(sid, None)

    def instructions(self, sid, kind, buf):
        # No inserts or outstanding dynamic references. Only capacity zero
        # and stream cancellations can succeed.
        while buf:
            c = Cursor(buf)
            try:
                if kind == 2:
                    if buf[0] & 224 != 32 or c.number(5):
                        raise ValueError()
                else:
                    if buf[0] & 192 != 64:
                        raise ValueError()
                    c.number(6)
            except IndexError:
                return
            except ValueError:
                fail('QPACK_ENCODER_STREAM_ERROR' if kind == 2 else 'QPACK_DECODER_STREAM_ERROR', sid)
            del buf[:c.pos]

    def control(self, sid, k, data):
        c = Cursor(data)
        if not self.settings:
            if k != 4:
                fail('H3_MISSING_SETTINGS', sid)
            seen = set()
            while c.pos < len(data):
                key = c.quic()
                c.quic()
                if key in seen or key in (2, 3, 4, 5):
                    fail('H3_SETTINGS_ERROR', sid)
                seen.add(key)
            self.settings = True
        elif k in (3, 7, 13):
            ident = c.quic()
            if c.pos != len(data):
                fail('H3_FRAME_ERROR', sid)
            if k == 7:
                if self.goaway is not None and ident > self.goaway:
                    fail('H3_ID_ERROR', sid)
                self.goaway = ident
            elif k == 13 and ident >= self.max_push:
                self.max_push = ident
            else:
                fail('H3_ID_ERROR', sid)
        elif k in (0, 1, 2, 4, 5, 6, 8, 9):
            fail('H3_FRAME_UNEXPECTED', sid)
