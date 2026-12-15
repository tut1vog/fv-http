#!/usr/bin/env python3
"""Grammar-based differential testing of the strict profile against the
RFC ABNF.

The generator draws messages from the RFC 9112/9110/3986 grammars that
validation/abnf/ extracts from the RFC sources, so it shares no code with
the Rocq spec.  Two directions:

  too narrow  A message that the RFC grammar generates and that meets the
              RFC's semantic MUSTs (one Host in HTTP/1.1, authority-form
              only with CONNECT, ...) must be accepted by [spec strict],
              with the same method, target, version, fields (values
              without surrounding OWS), body and trailers.

  too wide    A one-octet mutation of such a message, such that the octets
              the strict parser consumed are NOT in the RFC language, must
              not be accepted.  Only bodiless messages are mutated in the
              head, so the consumed octets must match
              request-line CRLF *( field-line CRLF ) CRLF  (requests) or
              status-line CRLF *( field-line CRLF ) CRLF   (responses to HEAD).
              Chunked bodies are mutated separately and checked against a
              reference reader written from RFC 9112 §7.1.

The response direction and chunked bodies are tested the same way.

Usage: gen.py ORACLE_EXE [--n N] [--seed S] [--lenient] [--markdown OUT.md]
"""
import os, random, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'abnf'))
import abnf_check as A  # noqa: E402

G = A.load_rfc()
R = lambda e: G.expr(e)

RE = {k: R(v) for k, v in {
    'method': 'method', 'token': 'token', 'origin': 'origin-form',
    'http_rest': '"//" ( IP-literal / IPv4address / 1*( unreserved / pct-encoded / sub-delims ) ) [ ":" port ] path-abempty [ "?" query ]',
    'absuri': 'absolute-URI', 'conn_auth': 'uri-host ":" 1*DIGIT',
    'host': 'Host', 'fvalue': 'field-value', 'ows': 'OWS',
    'chunk_ext': 'chunk-ext', 'hexsize': 'chunk-size',
    'status_code': 'status-code', 'reason': 'reason-phrase',
    'req_head': 'request-line CRLF *( field-line CRLF ) CRLF',
    'rsp_head': 'status-line CRLF *( field-line CRLF ) CRLF',
    'field_line': 'field-line', 'chunk_line': 'chunk-size [ chunk-ext ]',
    'last_line': '1*("0") [ chunk-ext ]',
}.items()}

SPECIAL = {b'host', b'content-length', b'transfer-encoding', b'connection',
           b'te', b'upgrade', b'trailer', b'keep-alive', b'expect'}

# ---------------------------------------------------------------- sampling
from functools import lru_cache

@lru_cache(maxsize=None)
def canon(r):
    """A string for [r] that does not depend on hash order, so that a
    seed always draws the same messages."""
    t = r[0]
    if t in ('e', '0'): return t
    if t == 'c': return f'c{r[1]:x}'
    if t == 's': return f's({canon(r[1])},{canon(r[2])})'
    if t == 'a': return 'a(' + ','.join(sorted(canon(x) for x in r[1])) + ')'
    return f'*({canon(r[1])})'

def sample(r, rnd, depth=0):
    t = r[0]
    if t == 'e': return b''
    if t == '0': raise ValueError('empty language')
    if t == 'c':
        bs = [c for c in range(256) if (r[1] >> c) & 1]
        if rnd.random() < 0.3: return bytes([rnd.choice([bs[0], bs[-1]])])
        return bytes([rnd.choice(bs)])
    if t == 's': return sample(r[1], rnd, depth) + sample(r[2], rnd, depth)
    if t == 'a':
        xs = sorted(r[1], key=canon)
        return sample(rnd.choice(xs), rnd, depth + 1)
    out = b''
    p = 0.55 if depth < 6 else 0.2
    while rnd.random() < p and len(out) < 40:
        out += sample(r[1], rnd, depth + 1)
    return out

def matches(r, w):
    for c in w:
        r = A.deriv(r, c)
        if r == A.EMPTY: return False
    return A.nullable(r)

def S(name, rnd): return sample(RE[name], rnd)

def trim_ows(v):
    return v.strip(b' \t')

def gen_fields(rnd, k):
    fs = []
    while len(fs) < k:
        n = S('token', rnd)
        if n.lower() in SPECIAL: continue
        v = S('fvalue', rnd)
        fs.append((n, S('ows', rnd), v, S('ows', rnd)))
    return fs

def gen_chunked(rnd):
    """chunked-body = *chunk last-chunk trailer-section CRLF"""
    raw = b''; data = b''
    for _ in range(rnd.randint(0, 3)):
        d = bytes(rnd.randrange(256) for _ in range(rnd.randint(1, 20)))
        size = format(len(d), rnd.choice(['x', 'X']))
        size = '0' * rnd.randint(0, 2) + size
        raw += size.encode() + (S('chunk_ext', rnd) if rnd.random() < 0.5 else b'') + b'\r\n' + d + b'\r\n'
        data += d
    raw += b'0' * rnd.randint(1, 3) + (S('chunk_ext', rnd) if rnd.random() < 0.5 else b'') + b'\r\n'
    trailers = gen_fields(rnd, rnd.randint(0, 2))
    for n, o1, v, o2 in trailers: raw += n + b':' + o1 + v + o2 + b'\r\n'
    raw += b'\r\n'
    return raw, data, [(n, v) for n, _, v, _ in trailers]

def gen_request(rnd, body_kind):
    form = rnd.choice(['origin'] * 5 + ['absolute'] * 2 + ['authority', 'asterisk'])
    if form == 'authority':
        m = b'CONNECT'
        # RFC 9110 §9.3.6: an empty or invalid port MUST be rejected; an
        # empty host names no tunnel destination (validation V13)
        h = S('conn_auth', rnd).rpartition(b':')[0] or b'a'
        t = h + b':' + str(rnd.randint(1, 65535)).encode()
    elif form == 'asterisk':
        m = b'OPTIONS'; t = b'*'
    else:
        while True:
            m = rnd.choice([b'GET', b'POST', b'OPTIONS', S('method', rnd)])
            if m != b'CONNECT': break
        if form == 'origin': t = S('origin', rnd)
        else:
            if rnd.random() < 0.7: t = rnd.choice([b'http:', b'HTTPS:', b'hTtP:']) + S('http_rest', rnd)
            else:
                t = S('absuri', rnd)
                if t.split(b':')[0].lower() in (b'http', b'https'): t = b'x' + t
    minor = rnd.choice([b'1'] * 4 + [b'0', b'9'])
    fs = gen_fields(rnd, rnd.randint(0, 4))
    if minor != b'0' or rnd.random() < 0.5:
        fs.insert(rnd.randint(0, len(fs)), (rnd.choice([b'Host', b'host', b'HOST']), S('ows', rnd), S('host', rnd), S('ows', rnd)))
    body = b''; raw_body = b''; trailers = []
    if form == 'authority': body_kind = 'none'
    if body_kind == 'cl':
        body = bytes(rnd.randrange(256) for _ in range(rnd.randint(0, 30)))
        fs.append((b'Content-Length', S('ows', rnd), str(len(body)).encode(), S('ows', rnd)))
        raw_body = body
    elif body_kind == 'chunked' and minor != b'0':
        fs.append((b'Transfer-Encoding', S('ows', rnd), rnd.choice([b'chunked', b'Chunked']), S('ows', rnd)))
        raw_body, body, trailers = gen_chunked(rnd)
    head = m + b' ' + t + b' HTTP/1.' + minor + b'\r\n'
    for n, o1, v, o2 in fs: head += n + b':' + o1 + v + o2 + b'\r\n'
    head += b'\r\n'
    exp = dict(method=m, target=t, version='1.' + minor.decode(),
               fields=[(n, v) for n, _, v, _ in fs], body=body, trailers=trailers)
    return head + raw_body, len(head), exp

def gen_response(rnd):
    code = S('status_code', rnd)
    reason = S('reason', rnd) if rnd.random() < 0.8 else b''
    minor = rnd.choice([b'1', b'1', b'0'])
    fs = gen_fields(rnd, rnd.randint(0, 4))
    head = b'HTTP/1.' + minor + b' ' + code + b' ' + reason + b'\r\n'
    for n, o1, v, o2 in fs: head += n + b':' + o1 + v + o2 + b'\r\n'
    head += b'\r\n'
    return head, dict(status=int(code), reason=reason, fields=[(n, v) for n, _, v, _ in fs])

def mutate(rnd, x, lo, hi):
    i = rnd.randrange(lo, hi)
    op = rnd.choice(['ins', 'del', 'sub'])
    c = rnd.choice([0x00, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x20, 0x22, 0x23, 0x25, 0x2c, 0x2f, 0x3a,
                    0x3b, 0x3d, 0x40, 0x5b, 0x5c, 0x5d, 0x7f, 0x80, 0xff, rnd.randrange(256)])
    if op == 'ins': return x[:i] + bytes([c]) + x[i:]
    if op == 'del': return x[:i] + x[i + 1:]
    return x[:i] + bytes([c]) + x[i + 1:]

# ------------------------------------------------- RFC 9112 §7.1 reference
def ref_chunked(x):
    """Reads a chunked body at the start of x by the RFC grammar alone.
    Returns (data, trailers, rest) or None if x does not start with a valid,
    complete chunked-body."""
    data = b''; i = 0
    while True:
        j = x.find(b'\r\n', i)
        if j < 0: return None
        line = x[i:j]
        if matches(RE['last_line'], line):
            i = j + 2; break
        if not matches(RE['chunk_line'], line): return None
        k = 0
        while k < len(line) and chr(line[k]) in '0123456789abcdefABCDEF': k += 1
        n = int(line[:k], 16)
        d = x[j + 2:j + 2 + n]
        if len(d) < n or x[j + 2 + n:j + 4 + n] != b'\r\n': return None
        data += d; i = j + 4 + n
    trailers = []
    while True:
        j = x.find(b'\r\n', i)
        if j < 0: return None
        line = x[i:j]; i = j + 2
        if line == b'': return data, trailers, x[i:]
        if not matches(RE['field_line'], line): return None
        n, v = line.split(b':', 1); trailers.append((n, trailers and v or v))

# ------------------------------------------------------------------ oracle
class Oracle:
    def __init__(self, exe):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    def ask(self, *words):
        self.p.stdin.write((' '.join(words) + '\n').encode()); self.p.stdin.flush()
        return self.p.stdout.readline().decode().rstrip('\n').split('\t')

def unhex_fields(s):
    if s == '': return []
    return [tuple(bytes.fromhex(h) for h in f.split(':')) for f in s.split(',')]

def main():
    exe = sys.argv[1]
    n = int(sys.argv[sys.argv.index('--n') + 1]) if '--n' in sys.argv else 2000
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    rnd = random.Random(seed)
    o = Oracle(exe)
    # --lenient: a sanity check of the harness itself; the lenient profile
    # must show up as too wide.
    RQ, RS = ('REQL', 'RESPL') if '--lenient' in sys.argv else ('REQ', 'RESP')
    findings = {}
    stats = {k: 0 for k in ['req_pos', 'req_neg', 'rsp_pos', 'rsp_neg', 'chunk_neg']}

    def note(kind, x, why):
        key = (kind, why.split(':')[0])
        if key not in findings or len(x) < len(findings[key][0]): findings[key] = (x, why)

    for _ in range(n):
        kind = rnd.choice(['none', 'none', 'cl', 'chunked'])
        x, hlen, exp = gen_request(rnd, kind)
        r = o.ask(RQ, x.hex()); stats['req_pos'] += 1
        if r[0] != 'ACCEPT':
            note('too narrow (request)', x, 'rejected: ' + ' '.join(r))
        else:
            got = dict(method=bytes.fromhex(r[1]), target=bytes.fromhex(r[2]), version=r[3],
                       fields=unhex_fields(r[4]), body=bytes.fromhex(r[5]), trailers=unhex_fields(r[6]))
            want = dict(exp, fields=[(a, trim_ows(b)) for a, b in exp['fields']],
                        trailers=[(a, trim_ows(b)) for a, b in exp['trailers']])
            for k in want:
                if got[k] != want[k]:
                    note('too narrow (request)', x, f'different {k}: got {got[k]!r} want {want[k]!r}')
            if r[7] != '':
                note('too narrow (request)', x, 'left octets unread')
        # too wide: mutate the head of a bodiless request
        if kind == 'none' and exp['method'] != b'CONNECT':
            for _ in range(3):
                y = mutate(rnd, x, 0, hlen)
                r = o.ask(RQ, y.hex()); stats['req_neg'] += 1
                if r[0] == 'ACCEPT':
                    rest = bytes.fromhex(r[7]); used = y[:len(y) - len(rest)]
                    if bytes.fromhex(r[5]) == b'' and not matches(RE['req_head'], used):
                        note('too wide (request head)', used, 'accepted a head outside the RFC grammar')
        # too wide: mutate the chunked body
        if kind == 'chunked' and len(x) > hlen and exp['version'] != '1.0':
            for _ in range(3):
                y = mutate(rnd, x, hlen, len(x))
                r = o.ask(RQ, y.hex()); stats['chunk_neg'] += 1
                ref = ref_chunked(y[hlen:])
                if r[0] == 'ACCEPT':
                    if ref is None:
                        note('too wide (chunked)', y, 'accepted a chunked body the RFC reader rejects')
                    elif bytes.fromhex(r[5]) != ref[0] or bytes.fromhex(r[7]) != ref[2]:
                        note('too wide (chunked)', y, 'different data or boundary than the RFC reader')
                elif r[0] == 'REJECT' and ref is not None:
                    tr_ok = all(a.lower() not in SPECIAL for a, _ in ref[1])
                    if tr_ok: note('too narrow (chunked)', y, 'rejected a chunked body the RFC reader accepts: ' + ' '.join(r))

    for _ in range(n):
        x, exp = gen_response(rnd)
        r = o.ask(RS, b'HEAD'.hex(), '0', x.hex()); stats['rsp_pos'] += 1
        if r[0] != 'ACCEPT':
            note('too narrow (response)', x, 'rejected: ' + ' '.join(r))
        else:
            got = dict(status=int(r[2]), reason=bytes.fromhex(r[3]), fields=unhex_fields(r[4]))
            want = dict(exp, fields=[(a, trim_ows(b)) for a, b in exp['fields']])
            for k in want:
                if got[k] != want[k]:
                    note('too narrow (response)', x, f'different {k}: got {got[k]!r} want {want[k]!r}')
        for _ in range(3):
            y = mutate(rnd, x, 0, len(x))
            r = o.ask(RS, b'HEAD'.hex(), '0', y.hex()); stats['rsp_neg'] += 1
            if r[0] == 'ACCEPT':
                rest = bytes.fromhex(r[7]); used = y[:len(y) - len(rest)]
                if not matches(RE['rsp_head'], used):
                    note('too wide (response head)', used, 'accepted a head outside the RFC grammar')

    lines = [f'种子 {seed}，每个方向 {n} 条生成报文。', '',
             '| 检查 | 次数 |', '| --- | --- |'] + [f'| {k} | {v} |' for k, v in stats.items()]
    lines += ['', f'发现 {len(findings)} 类：' if findings else '没有发现分歧。', '']
    for (kind, why), (x, full) in sorted(findings.items()):
        lines.append(f'- **{kind}**：{full}  \n  最短见证：`{x!r}`')
    text = '\n'.join(lines)
    print(text)
    if '--markdown' in sys.argv:
        open(sys.argv[sys.argv.index('--markdown') + 1], 'w').write(text + '\n')

if __name__ == '__main__':
    main()
