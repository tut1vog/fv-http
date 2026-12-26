"""Message validation and translation shared by the two legs of Proxy."""
HOST = b'example.org'
CL = b'content-length'
TE = b'transfer-encoding'
HOPS = {TE, b'connection', b'proxy-connection', b'keep-alive', b'upgrade'}
DIGITS = b'0123456789'
HEX = DIGITS + b'abcdefABCDEF'
TOKEN = DIGITS + b'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ!#$%&\'*+-.^_`|~'
REG = DIGITS + b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ-._~!$&'()*+,;="
PATH = REG + b'%/:?@'


def require(ok, reason='malformed message'):
    if not ok:
        raise ValueError(reason)


def decimal(n):
    return str(n).encode()


def values(fields, key):
    return [v for k, v in fields if k == key]


def items(fields, key):
    return [s.strip(b' \t').lower() for v in values(fields, key) for s in v.split(b',')]


def length(fields):
    nums = items(fields, CL)
    if nums:
        require(all(n.isdigit() and len(n) <= 64 for n in nums), 'invalid length')
        ns = set(map(int, nums))
        require(len(ns) == 1, 'conflicting lengths')
        return ns.pop()


def token(s):
    return s and all(c in TOKEN for c in s)


def clean(value):
    return all(c == 9 or (c >= 32 and c != 127) for c in value)


def lines(raw):
    fields = []
    for line in raw:
        key, sep, value = line.partition(b':')
        require(token(key) and sep and clean(value), 'invalid field')
        fields.append((key.lower(), value.strip(b' \t')))
    return fields


def split_fields(fields, request, trailer):
    pseudo = {}
    ordinary = []
    for k, v in fields:
        require(k == k.lower() and clean(v) and v == v.strip(b' \t'))
        if k.startswith(b':'):
            require(not trailer and not ordinary and k not in pseudo)
            pseudo[k] = v
        else:
            require(token(k) and k not in HOPS)
            ordinary.append((k, v))
    if values(fields, b'te'):
        require(request and not trailer and set(items(fields, b'te')) == {b'trailers'})
    return pseudo, ordinary


def check_trailers(fields):
    for k, v in fields:
        require(k not in HOPS | {CL, b'host', b'te', b'trailer'}, 'forbidden trailer')


def literal(ip):
    # Grammar.IP_literal, including an optional IPv4 tail.
    if ip[:1].lower() == b'v':
        version, _, address = ip[1:].partition(b'.')
        return (version and all(c in HEX for c in version) and address and
                all(c in REG + b':' for c in address))
    if b'.' in ip:
        prefix, colon, tail = ip.rpartition(b':')
        octets = tail.split(b'.')
        if not colon or len(octets) != 4 or not all(
                1 <= len(o) <= 3 and o.isdigit() and decimal(int(o)) == o and
                int(o) <= 255 for o in octets):
            return False
        ip = prefix + b':0:0'
    left, compressed, right = ip.partition(b'::')
    parts = (left.split(b':') if left else []) + (right.split(b':') if right else [])
    return ((len(parts) < 8 if compressed else len(parts) == 8) and
            all(1 <= len(p) <= 4 and all(c in HEX for c in p) for p in parts))


def host_value(raw):
    # Syntax applies even to a Host superseded by an absolute target.
    if raw.startswith(b'['):
        ip, end, suffix = raw[1:].partition(b']')
        require(end and literal(ip) and (not suffix or suffix.startswith(b':')))
        host, port = b'[' + ip + b']', suffix[1:]
    else:
        name, _, port = raw.partition(b':')
        host = bytearray()
        i = 0
        while i < len(name):
            if name[i] == 37:
                require(i+2 < len(name) and name[i+1] in HEX and name[i+2] in HEX)
                host.append(int(name[i+1:i+3], 16))
                i += 3
            else:
                require(name[i] in REG)
                host.append(name[i])
                i += 1
    require(not port or port.isdigit())
    return bytes(host).lower(), port


def check_origin(auth, connect=False):
    name, port = host_value(auth)
    # Only one allowed origin. All its name bytes are unreserved.
    require(name == HOST and ((not port and not connect) or port.lstrip(b'0') == b'443'),
            'misdirected request')


def request_line(method, path, fields, pseudo=None, version=1, upstream=1):
    require(token(method), 'invalid method')
    hosts = values(fields, b'host')
    require(len(hosts) <= 1)
    connect = method == b'CONNECT'
    if pseudo is None:
        require(hosts)
        auth = hosts[0]
        if connect:
            host_value(auth)
            auth = path
        elif path[:8].lower() == b'https://':
            host_value(auth)
            net, sep, query = path[8:].partition(b'?')
            auth, slash, rest = net.partition(b'/')
            if method == b'OPTIONS' and not slash and not sep:
                path = b'*'
            else:
                path = b'/' + rest + sep + query
        elif ((upstream == 1 and path.startswith(b'/')) or
              b'host' in items(fields, b'connection')):
            # Check the incoming route before regenerating from gateway config.
            check_origin(auth)
            auth = HOST
    else:
        require(set(pseudo) <= {b':method', b':path', b':authority', b':scheme'})
        if connect:
            require(set(pseudo) == {b':method', b':authority'})
        else:
            require(pseudo.get(b':scheme', b'').lower() == b'https')
        require(hosts or b':authority' in pseudo)
        if b':authority' in pseudo:
            auth = pseudo[b':authority']
            if hosts:
                if version == 3:
                    require(auth == hosts[0], 'authority conflict')
                else:
                    # Both values must identify our single HTTPS origin.
                    check_origin(hosts[0])
        else:
            auth = hosts[0]
    check_origin(auth, connect)
    if connect:
        return auth, auth
    if path == b'*' and method == b'OPTIONS':
        return path, auth
    require(path.startswith(b'/'), 'invalid target')
    for i, c in enumerate(path):
        require(c in PATH, 'invalid target byte')
        if c == 37:
            require(i+2 < len(path) and path[i+1] in HEX and path[i+2] in HEX)
    return path, auth


def status(code):
    require(len(code) == 3 and code.isdigit() and 100 <= int(code) <= 599)
    require(code != b'101', 'unexpected upgrade')
    return int(code)


def bodyless(method, st):
    return bool(st and (method == b'HEAD' or st < 200 or st in (204, 304)))


class Message:
    outgoing_trailers = ()
    send_chunked = False

    def receive_trailers(self, fields):
        check_trailers(fields)

    def prepare_fields(self, fs, dst, early):
        return fs

    def __init__(self, method, fields, st=0, path=b'', auth=HOST):
        self.method, self.fields, self.st = method, fields, st
        self.path, self.auth = path, auth
        self.size = length(fields)
        self.body = bytearray()
        self.trailers = False
        self.empty = bodyless(method, st)
        self.info = 0 < st < 200
        self.started = False
        self.refused = False
        self.max_forwards = None
        if not st and method in (b'OPTIONS', b'TRACE'):
            mf = values(fields, b'max-forwards')
            if mf:
                require(len(mf) == 1 and mf[0].isdigit() and len(mf[0]) <= 64)
                self.max_forwards = int(mf[0])
        require(not (self.info or st == 204) or self.size is None)
        require(not (self.size is not None and values(fields, TE)))

    def finish(self):
        if self.empty or self.st == 205:
            require(not self.body, 'unexpected content')
        if self.size is not None and not self.empty:
            require(self.size == len(self.body), 'length mismatch')

    def forward(self, src, dst, early=False):
        opts = set(items(self.fields, b'connection'))
        require(all(token(o) for o in opts if o))
        drop = opts | HOPS | {CL, b'te', b'trailer'}
        if not self.st:
            drop.update((b'host', b'proxy-authorization'))
        else:
            drop.update((b'proxy-authenticate', b'proxy-authentication-info'))
        fs = [(k, v) for k, v in self.fields if k not in drop]
        if self.max_forwards is not None:
            require(self.max_forwards > 0, 'Max-Forwards exhausted')
            fs = [(k, v) for k, v in fs if k != b'max-forwards']
            fs.append((b'max-forwards', decimal(min(self.max_forwards-1, 255))))
        if src != 1 and dst == 1:
            cookies = values(fs, b'cookie')
            if len(cookies) > 1:
                fs = [(k, v) for k, v in fs if k != b'cookie']
                fs.append((b'cookie', b'; '.join(cookies)))
        if src:
            fs.append((b'via', {1: b'1.1', 2: b'2', 3: b'3'}[src] + b' edge'))
        size = self.size
        if not early and not self.empty and (self.st or self.body or self.method == b'POST'):
            size = len(self.body)
        if size is not None:
            fs.append((CL, decimal(size)))
        elif early and dst == 1:
            fs.append((TE, b'chunked'))
        fs = self.prepare_fields(fs, dst, early)
        if dst == 1:
            if self.st:
                start = b'HTTP/1.1 ' + decimal(self.st) + b' '
            else:
                start = self.method + b' ' + self.path + b' HTTP/1.1'
                fs.insert(0, (b'host', self.auth))
            return start + b'\r\n' + b''.join(k+b': '+v+b'\r\n' for k, v in fs) + b'\r\n'
        if self.st:
            return [(b':status', decimal(self.st))] + fs
        ps = [(b':method', self.method), (b':scheme', b'https'), (b':path', self.path)]
        if dst == 3 and self.path == b'*':
            return ps + [(b'host', self.auth)] + fs
        return ps + [(b':authority', self.auth)] + fs
