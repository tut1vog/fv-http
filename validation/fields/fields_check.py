#!/usr/bin/env python3
"""The recipient-side field parsers of the S4/caching part against the RFC.

For each parser, values are drawn from the RFC 9110/9111 ABNF (validation/abnf),
and one-octet mutants of them are made.  A value is classified by the RFC
language L (with the recipient list rule of RFC 9110 §5.6.1.2 where the
field is a list) and by an independent reading written here from the RFC
text.  Disagreements are reported as

  too narrow   in L (and semantically valid), but the parser refuses it
               or reads it differently from the reference;
  too wide     not in L, but the parser accepts it.

Parsers: http_date (HTTP-date, §5.6.7), etag_list (If-Match/If-None-Match,
§8.8.3, §13.1.1–2), parse_ranges (Range, §14.1–2), parse_content_range
(Content-Range, §14.4), delta (delta-seconds, RFC 9111 §1.2.2), cc
(Cache-Control, RFC 9111 §5.2).

Usage: fields_check.py FIELDS_EXE [--n N] [--seed S] [--markdown OUT.md]
"""
import calendar, datetime, os, random, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'abnf'))
sys.path.insert(0, os.path.join(HERE, '..', 'gen'))
import abnf_check as A  # noqa: E402
import gen  # noqa: E402

G = A.load_rfc()
E = lambda s, chain=('HTTP', 'CACHING', 'URI', 'core'): G.expr(s, chain)
# recipient form of a #list: [ element ] *( OWS "," OWS [ element ] )  (RFC 9110 §5.6.1.2)
def rlist(el, at_least_one=False):
    r = f'[ {el} ] *( OWS "," OWS [ {el} ] )'
    return r

LANG = {
    'DATE': E('HTTP-date'),
    'ETAG': E(f'"*" / {rlist("entity-tag")}'),
    'RANGE': E(f'range-unit "=" {rlist("range-spec")}'),
    'CRANGE': E('Content-Range'),
    'DELTA': E('delta-seconds'),
}
GEN = {
    'DATE': E('HTTP-date'),
    'ETAG': E('If-None-Match'),
    'RANGE': E('"bytes" "=" range-set'),
    'CRANGE': E('"bytes" SP ( range-resp / unsatisfied-range )'),
    'DELTA': E('delta-seconds'),
    'CC': E('Cache-Control'),
}

# ------------------------------------------------------------ references
MON = {m: i for i, m in enumerate(calendar.month_abbr) if m}
DAYS = list(calendar.day_abbr)
DAYS_L = list(calendar.day_name)

def ref_date(v):
    """IMF-fixdate / rfc850-date / asctime-date (RFC 9110 §5.6.7); the
    two-digit year by the 50-year rule against 2026.  Returns seconds, or
    'bad-date' for a syntactically valid value that names no calendar day,
    or None."""
    s = v.decode('latin-1')
    m = re.fullmatch(r'(\w{3}), (\d\d) (\w{3}) (\d{4}) (\d\d):(\d\d):(\d\d) GMT', s)
    if m and m.group(1) in DAYS and m.group(3) in MON:
        d, mo, y, H, M, S = int(m.group(2)), MON[m.group(3)], int(m.group(4)), *map(int, m.group(5, 6, 7))
    else:
        m = re.fullmatch(r'(\w+), (\d\d)-(\w{3})-(\d\d) (\d\d):(\d\d):(\d\d) GMT', s)
        if m and m.group(1) in DAYS_L and m.group(3) in MON:
            yy = int(m.group(4)); y = 2000 + yy if 2000 + yy <= 2026 + 50 else 1900 + yy
            d, mo, H, M, S = int(m.group(2)), MON[m.group(3)], *map(int, m.group(5, 6, 7))
        else:
            m = re.fullmatch(r'(\w{3}) (\w{3}) ([ \d]\d) (\d\d):(\d\d):(\d\d) (\d{4})', s)
            if not (m and m.group(1) in DAYS and m.group(2) in MON): return None
            mo, d, y = MON[m.group(2)], int(m.group(3)), int(m.group(7))
            H, M, S = map(int, m.group(4, 5, 6))
    try:
        t = datetime.datetime(y, mo, d, H, M, min(S, 59))
    except ValueError:
        return 'bad-date'
    if H > 23 or M > 59 or S > 60: return 'bad-date'
    return f'OK\t{calendar.timegm(t.timetuple()) + (S - min(S, 59))}'

def split_list(v):
    """Comma split outside quoted strings (RFC 9110 §5.6.1, §5.6.4)."""
    out, cur, q, i = [], b'', False, 0
    while i < len(v):
        c = v[i:i + 1]
        if q and c == b'\\' and i + 1 < len(v): cur += v[i:i + 2]; i += 2; continue
        if c == b'"': q = not q
        if c == b',' and not q: out.append(cur); cur = b''
        else: cur += c
        i += 1
    out.append(cur)
    return [e.strip(b' \t') for e in out]

ETAG_RE = re.compile(rb'(W/)?"([\x21\x23-\x7e\x80-\xff]*)"')
def ref_etag(v):
    if v.strip(b' \t') == b'*': return 'STAR'
    out = []
    for e in split_list(v):
        if not e: continue
        m = ETAG_RE.fullmatch(e)
        if not m: return 'BAD'
        out.append(('W' if m.group(1) else 'S') + m.group(2).hex())
    return 'LIST\t' + ','.join(out)

def ref_range(v):
    unit, eq, rest = v.partition(b'=')
    if not eq or not re.fullmatch(rb"[!#$%&'*+\-.^_`|~0-9A-Za-z]+", unit): return 'INVALID'
    if unit.lower() != b'bytes': return 'OTHER'
    specs = []
    for e in split_list(rest):
        if not e: continue
        m = re.fullmatch(rb'(\d+)-(\d*)', e)
        if m:
            a = int(m.group(1))
            if m.group(2):
                b = int(m.group(2))
                if b < a: return 'INVALID'   # §14.1.1: invalid if last-pos < first-pos
                specs.append(f'{a}-{b}')
            else: specs.append(f'{a}-')
            continue
        m = re.fullmatch(rb'-(\d+)', e)
        if m: specs.append(f'-{int(m.group(1))}'); continue
        return 'INVALID'
    return 'BYTES\t' + ','.join(specs) if specs else 'INVALID'

def ref_crange(v):
    m = re.fullmatch(rb"([!#$%&'*+\-.^_`|~0-9A-Za-z]+) (\d+)-(\d+)/(\d+|\*)", v)
    if m and m.group(1).lower() == b'bytes':
        a, b = int(m.group(2)), int(m.group(3))
        if m.group(4) == b'*': return 'NONE' if b < a else 'SAT-UNKNOWN'   # §14.4: invalid
        n = int(m.group(4))
        if b < a or n <= b: return 'NONE'          # §14.4: invalid
        return f'SAT\t{a}\t{b}\t{n}'
    m = re.fullmatch(rb"([!#$%&'*+\-.^_`|~0-9A-Za-z]+) \*/(\d+)", v)
    if m and m.group(1).lower() == b'bytes': return f'UNSAT\t{int(m.group(2))}'
    return 'NONE'

def ref_delta(v):
    if not re.fullmatch(rb'\d+', v): return 'NONE'
    return f'OK\t{min(int(v), 2 ** 31)}'

def unq(a):
    if len(a) >= 2 and a[:1] == b'"' and a[-1:] == b'"':
        return re.sub(rb'\\(.)', rb'\1', a[1:-1], flags=re.S)
    return a

def ref_cc(v):
    out = []
    for e in split_list(v):
        if not e: continue
        n, eq, a = e.partition(b'=')
        out.append(n.strip(b' \t').lower().hex() + ('=' + unq(a.strip(b' \t')).hex() if eq else ''))
    return 'DIRS\t' + ';'.join(out)

REF = {'DATE': lambda v: ref_date(v) or 'NONE', 'ETAG': ref_etag, 'RANGE': ref_range, 'CRANGE': ref_crange,
       'DELTA': ref_delta, 'CC': ref_cc}

def gen_date(rnd):
    t = rnd.randrange(0, 4102444800)
    d = datetime.datetime.fromtimestamp(t, datetime.timezone.utc)
    k = rnd.randrange(3)
    if k == 0: s = d.strftime('%a, %d %b %Y %H:%M:%S GMT')
    elif k == 1:
        if not 1977 <= d.year <= 2076: return gen_date(rnd)
        s = d.strftime('%A, %d-%b-%y %H:%M:%S GMT')
    else: s = d.strftime('%a %b ') + f'{d.day:2d}' + d.strftime(' %H:%M:%S %Y')
    return s.encode()

def matches(r, w): return gen.matches(r, w)

def main():
    exe = sys.argv[1]
    n = int(sys.argv[sys.argv.index('--n') + 1]) if '--n' in sys.argv else 1500
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    rnd = random.Random(seed)
    qs = []
    for kind in ['DATE', 'ETAG', 'RANGE', 'CRANGE', 'DELTA', 'CC']:
        for i in range(n):
            if kind == 'DATE' and i % 2 == 0: v = gen_date(rnd)
            else: v = gen.sample(GEN[kind], rnd)
            qs.append((kind, v, True))
            if kind != 'CC' and v:
                qs.append((kind, gen.mutate(rnd, v, 0, len(v)), False))
    out = subprocess.run([exe], input=''.join(f'{k} {v.hex()}\n' for k, v, _ in qs),
                         capture_output=True, text=True, timeout=3600).stdout.split('\n')
    finds = {}; counts = {}
    def note(kind, cls, v, got, want):
        key = (kind, cls, str(want).split('\t')[0], got.split('\t')[0])
        c = finds.setdefault(key, [0, v, got, want]); c[0] += 1
        if len(v) < len(c[1]): c[1:] = [v, got, want]
    for (kind, v, _), got in zip(qs, out):
        # a field value reaches these parsers without surrounding OWS
        # (RFC 9112 §5), so such inputs are outside their domain
        if v[:1] in (b' ', b'\t') or v[-1:] in (b' ', b'\t'): continue
        counts[kind] = counts.get(kind, 0) + 1
        want = REF[kind](v)
        if kind == 'CC':
            if got != want: note(kind, 'reads differently', v, got, want)
            continue
        inL = matches(LANG[kind], v)
        bad = got.split('\t')[0] in ('NONE', 'BAD', 'INVALID')
        if kind == 'CRANGE' and want == 'SAT-UNKNOWN':
            # "bytes a-b/*": valid (unknown complete length); spec has no form for it
            if bad: note(kind, 'too narrow', v, got, want)
            continue
        if inL:
            if want == 'bad-date':
                if not bad: note(kind, 'accepts a syntactically valid value naming no calendar day', v, got, want)
            elif got != want and not (kind == 'RANGE' and want == 'INVALID' and bad) \
                    and not (kind == 'CRANGE' and want == 'NONE' and bad):
                note(kind, 'too narrow' if bad else 'reads differently', v, got, want)
        elif not bad:
            note(kind, 'too wide', v, got, want)
    lines = [f'种子 {seed}；' + '，'.join(f'{k} {c} 条' for k, c in counts.items()) + '。', '']
    if not finds: lines.append('没有发现分歧。')
    for (kind, cls, w, g), (cnt, v, got, want) in sorted(finds.items()):
        lines.append(f'- **{kind} {cls}**（{cnt} 次）：最短见证 `{v!r}`，规约 `{got}`，参照 `{want}`')
    text = '\n'.join(lines)
    print(text)
    if '--markdown' in sys.argv:
        open(sys.argv[sys.argv.index('--markdown') + 1], 'w').write(text + '\n')

if __name__ == '__main__':
    main()
