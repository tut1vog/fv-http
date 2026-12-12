#!/usr/bin/env python3
"""Every HTTP message example of RFC 9110, 9111 and 9112, run through the
extracted spec.

  extract:  examples.py --extract DRAFT.xml...   > rfc-examples.json
  check:    examples.py ORACLE_EXE [--markdown OUT.md]

Extraction takes each <sourcecode type="http-message"> block of the
httpwg/http-core sources, with its document and section, and turns
<x:length-of target=".."/> into the CRLF length of the body it names, as
xml2rfc does.

Checking classifies each example:
  request    starts with a request-line: [spec strict] must accept it with
             the same method, target, version and fields.  An example that
             shows only a request-line gets the Host field the text says
             goes with it.
  response   starts with a status-line: [spec_resp rstrict] (after a GET,
             or the request the example answers) must accept it with the
             same status, reason, fields and body; a body the RFC elides
             ("...") gives MORE.
  fields     field lines only: each line must match field-line of the RFC
             grammar, and the block, inside a minimal request, must be
             accepted with the same field values.  Date and entity-tag
             fields are also read by [http_date] / [etag_list] and compared
             with an independent reading (Python datetime; the RFC 9110
             §8.8.3 grammar).
Line breaks that only wrap a long field value in the RFC's layout (an
indented continuation line) are joined with one SP before checking.

Known RFC example errata are listed in KNOWN with the expected result.
"""
import calendar, datetime, html, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'abnf'))

def extract(paths):
    out = []
    for p in paths:
        doc = {'messaging': 'RFC 9112', 'semantics': 'RFC 9110', 'cache': 'RFC 9111'}[
            re.search(r'(messaging|semantics|cache)', p).group(1)]
        s = open(p, encoding='utf-8').read()
        spans = {a: html.unescape(re.sub(r'<[^>]+>', '', t)).lstrip('\n')
                 for a, t in re.findall(r'<x:span anchor="([^"]+)">(.*?)</x:span>', s, re.S)}
        for m in re.finditer(r'<sourcecode type="http-message"[^>]*>(.*?)</sourcecode>', s, re.S):
            t = m.group(1)
            t = re.sub(r'<x:length-of target="([^"]+)"/>',
                       lambda mm: str(len(spans[mm.group(1)].replace('\n', '\r\n').encode())), t)
            t = html.unescape(re.sub(r'<[^>]+>', '', t))
            nums = []; titles = []
            # section path of the block
            depth = 0; counters = [0]
            for sm in re.finditer(r'<section\b[^>]*>|</section>', s[:m.start()]):
                if sm.group(0) == '</section>':
                    counters.pop(); titles.pop()
                else:
                    counters[-1] += 1; counters.append(0)
                    tt = re.search(r'title="([^"]*)"', sm.group(0))
                    titles.append(tt.group(1) if tt else '')
            sec = '.'.join(str(c) for c in counters[:-1])
            out.append({'doc': doc, 'sec': sec, 'title': titles[-1] if titles else '',
                        'text': t.strip('\n') + '\n'})
    for i, e in enumerate(out): e['id'] = i
    return out

# ----------------------------------------------------------------------
# What the examples need, beyond their own text.
# For request-line-only examples: the Host the surrounding text gives.
HOST_FOR = {
    'GET http://www.example.org/pub/WWW/TheProject.html HTTP/1.1': 'www.example.org',
    'OPTIONS * HTTP/1.1': 'www.example.org:8001',
    'OPTIONS http://www.example.org:8001 HTTP/1.1': 'www.example.org:8001',
}
# Known quirks of the examples themselves: id-independent keys (doc, first line).
KNOWN = {
    ('RFC 9110', 'Last-Modified: Tue, 14 July 04:58:08 GMT'):
        'RFC 9110 §14.6 的例子本身不是 HTTP-date（缺年份，月份写成 "July"），http_date 必须拒绝',
}

def lines_of(text):
    """Splits an example into lines, joining layout continuations."""
    raw = text.rstrip('\n').split('\n')
    out = []
    for ln in raw:
        if out and ln[:1] in (' ', '\t') and out[-1] != '':
            out[-1] = out[-1].rstrip() + ' ' + ln.strip()
        else:
            out.append(ln)
    return out

class Oracle:
    def __init__(self, exe):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    def ask(self, *w):
        self.p.stdin.write((' '.join(w) + '\n').encode()); self.p.stdin.flush()
        return self.p.stdout.readline().decode().rstrip('\n').split('\t')

def unhex_fields(s):
    return [] if s == '' else [tuple(bytes.fromhex(h) for h in f.split(':')) for f in s.split(',')]

def head_and_body(text):
    """Head lines (with continuations joined) and the body octets (CRLF)."""
    raw = text.rstrip('\n').split('\n') if text.endswith('\n') else text.split('\n')
    if '' in raw:
        k = raw.index('')
        head = lines_of('\n'.join(raw[:k]) + '\n')
        body = '\n'.join(raw[k + 1:])
        body = (body + '\n') if text.endswith('\n') and body else body
        return head, body.replace('\n', '\r\n').encode(), True
    return lines_of(text), b'', False

def parse_fields(lines):
    fs = []
    for ln in lines:
        n, v = ln.split(':', 1)
        fs.append((n.encode(), v.strip(' \t').encode()))
    return fs

MONTHS = {m: i for i, m in enumerate(calendar.month_abbr) if m}
def ref_date(v):
    """IMF-fixdate / rfc850-date / asctime-date, by RFC 9110 §5.6.7."""
    for fmt in ('%a, %d %b %Y %H:%M:%S GMT', '%A, %d-%b-%y %H:%M:%S GMT', '%a %b %d %H:%M:%S %Y'):
        try:
            d = datetime.datetime.strptime(v, fmt)
        except ValueError:
            continue
        return calendar.timegm(d.timetuple())
    return None

ETAG = re.compile(r'(W/)?"([\x21\x23-\x7e\x80-\xff]*)"')
def ref_etags(v):
    v = v.strip()
    if v == '*': return 'STAR'
    out = []
    for el in v.split(','):
        el = el.strip(' \t')
        if not el: continue
        m = ETAG.fullmatch(el)
        if not m: return 'BAD'
        out.append(('W' if m.group(1) else 'S') + m.group(2).encode('latin-1').hex())
    return 'LIST\t' + ','.join(out)

DATE_FIELDS = {'date', 'last-modified', 'if-modified-since', 'if-unmodified-since', 'expires', 'retry-after'}
ETAG_FIELDS = {'etag', 'if-match', 'if-none-match'}

def check(exe, examples):
    import abnf_check as A
    G = A.load_rfc(); FL = G.expr('field-line')
    def fl_ok(b):
        r = FL
        for c in b:
            r = A.deriv(r, c)
        return A.nullable(r)
    o = Oracle(exe)
    rows = []; fails = 0; last_req_method = 'GET'
    for e in examples:
        text = e['text']; first = text.split('\n', 1)[0]
        res = []; ok = True
        def bad(msg):
            nonlocal ok; ok = False; res.append('✗ ' + msg)
        if re.match(r'^[!-~]+ \S+ HTTP/\d\.\d$', first):
            kind = 'request'
            head, body, _ = head_and_body(text)
            fs = parse_fields(head[1:])
            if not any(n.lower() == b'host' for n, _ in fs) and first in HOST_FOR:
                head = head + ['Host: ' + HOST_FOR[first]]; fs = parse_fields(head[1:])
                res.append(f'加上正文给出的 Host: {HOST_FOR[first]}')
            msg = ('\r\n'.join(head) + '\r\n\r\n').encode() + body
            r = o.ask('REQ', msg.hex())
            m, t, v = first.split(' ')
            cl = [int(x) for n, x in fs if n.lower() == b'content-length']
            if cl and cl[0] > len(body):
                # the example shows the head only (e.g. Expect: 100-continue)
                if r[0] == 'MORE': res.append(f'只给了头部，Content-Length {cl[0]} 的内容还没到：MORE')
                else: bad('内容未到时应为 MORE：' + ' '.join(r))
            elif r[0] != 'ACCEPT': bad('strict 不接受：' + ' '.join(r))
            else:
                if (bytes.fromhex(r[1]), bytes.fromhex(r[2]), r[3]) != (m.encode(), t.encode(), v[5:]):
                    bad('请求行读得不同')
                if unhex_fields(r[4]) != fs: bad('字段读得不同')
                if bytes.fromhex(r[7]) != b'': bad('有未读字节')
                if ok: res.append(f'ACCEPT {m} {t}')
            last_req_method = m
        elif first.startswith('HTTP/'):
            kind = 'response'
            head, body, has_body = head_and_body(text)
            fs = parse_fields(head[1:])
            msg = ('\r\n'.join(head) + '\r\n\r\n').encode() + body
            meth = last_req_method if e['doc'] == 'RFC 9110' and first.startswith('HTTP/1.1 101') else 'GET'
            cl0 = [int(v) for n, v in fs if n.lower() == b'content-length']
            short = bool(cl0) and cl0[0] > len(body)
            # eof=1 except when the RFC elides the body: then the rest of
            # the message has not arrived yet
            r = o.ask('RESP', meth.encode().hex(), '0' if short else '1', msg.hex())
            status = int(first.split(' ')[1]); reason = first.split(' ', 2)[2].encode()
            cl = [int(v) for n, v in fs if n.lower() == b'content-length']
            elided = b'...' in body and cl and cl[0] != len(body)
            if elided:
                if r[0] == 'MORE':
                    res.append('正文被 RFC 省略（"..."），Content-Length 未满足：' + r[0])
                else: bad('正文被省略时应为 MORE：' + ' '.join(r))
            elif r[0] != 'ACCEPT': bad('rstrict 不接受：' + ' '.join(r))
            else:
                if int(r[2]) != status or bytes.fromhex(r[3]) != reason: bad('状态行读得不同')
                if unhex_fields(r[4]) != fs: bad('字段读得不同')
                if r[8] == 'tunnel':
                    if bytes.fromhex(r[7]) != body: bad('隧道之后的字节不对')
                    res.append(f'ACCEPT {status}，之后切换协议（tunnel），后续字节留在连接上')
                else:
                    if bytes.fromhex(r[5]) != body: bad(f'正文不同：{bytes.fromhex(r[5])[:40]!r}')
                    if ok: res.append(f'ACCEPT {status}，正文 {len(body)} 字节，连接 {r[8]}')
        else:
            kind = 'fields'
            lines = lines_of(text)
            for ln in lines:
                if not fl_ok(ln.encode()): bad(f'不符合 field-line：{ln!r}')
            fs = parse_fields(lines)
            names = {n.lower() for n, _ in fs}
            extra = b''
            if b'transfer-encoding' in names:
                extra = b'0\r\n\r\n'
            for n, v in fs:
                if n.lower() == b'content-length': extra = b'x' * int(v)
            msg = (b'POST / HTTP/1.1\r\nHost: a\r\n' + b''.join(n + b': ' + v + b'\r\n' for n, v in fs)
                   + b'\r\n' + extra)
            r = o.ask('REQ', msg.hex())
            te = [v for n, v in fs if n.lower() == b'transfer-encoding']
            if te and b'gzip' in te[0]:
                # §6.1: chunked is last, gzip is a coding the strict profile
                # does not decode -> 501 (SHOULD), or lenient keeps chunked framing
                rl = o.ask('REQL', msg.hex())
                if r[:2] == ['REJECT', '501'] and rl[0] == 'ACCEPT':
                    res.append('strict：501（不认识 gzip，RFC 9112 §6.1 SHOULD）；lenient：按 chunked 分帧接受')
                else: bad(f'Transfer-Encoding 例子：strict {r[:2]} lenient {rl[0]}')
            elif r[0] != 'ACCEPT': bad('包进请求后不接受：' + ' '.join(r))
            elif unhex_fields(r[4])[1:] != fs: bad('字段值读得不同')
            else: res.append(f'{len(fs)} 行字段，均接受且值相同')
            for n, v in fs:
                key = (e['doc'], f'{n.decode()}: {v.decode()}')
                if n.lower().decode() in DATE_FIELDS and not v.isdigit():
                    got = o.ask('DATE', v.hex()); want = ref_date(v.decode())
                    if key in KNOWN:
                        if got[0] == 'NONE': res.append('已知例子问题：' + KNOWN[key])
                        else: bad('已知坏日期却被接受')
                    elif want is None or got != ['OK', str(want)]: bad(f'{n.decode()} 日期：{got} 期望 {want}')
                    else: res.append(f'{n.decode()} = {want}')
                if n.lower().decode() in ETAG_FIELDS:
                    got = '\t'.join(o.ask('ETAG', v.hex())); want = ref_etags(v.decode('latin-1'))
                    if got != want: bad(f'{n.decode()} 实体标签：{got} 期望 {want}')
            if not ok: pass
        if kind == 'response' and e['doc'] == 'RFC 9110':
            for ln in head[1:]:
                n, v = ln.split(':', 1); v = v.strip()
                key = (e['doc'], ln)
                if n.lower() in DATE_FIELDS and not v.isdigit():
                    got = o.ask('DATE', v.encode().hex()); want = ref_date(v)
                    if key in KNOWN:
                        if got[0] == 'NONE': res.append('已知例子问题：' + KNOWN[key])
                        else: bad('已知坏日期却被接受')
                    elif want is None or got != ['OK', str(want)]: bad(f'{n} 日期：{got} 期望 {want}')
                if n.lower() in ETAG_FIELDS:
                    got = '\t'.join(o.ask('ETAG', v.encode().hex())); want = ref_etags(v)
                    if got != want: bad(f'{n} 实体标签：{got} 期望 {want}')
        if not ok: fails += 1
        rows.append((e, kind, ok, res))
    out = ['| # | 出处 | 类型 | 结果 | 说明 |', '| --- | --- | --- | --- | --- |']
    for e, kind, ok, res in rows:
        first = e['text'].split('\n', 1)[0].replace('|', '\\|')
        out.append(f"| {e['id']} | {e['doc']} §{e['sec']} {e['title']} | {kind} | {'ok' if ok else 'FAIL'} | `{first}`：{'；'.join(res).replace('|', '\\|')} |")
    text = '\n'.join(out)
    print(text)
    print(f'\n{len(rows)} examples, {fails} failures', file=sys.stderr)
    if '--markdown' in sys.argv:
        open(sys.argv[sys.argv.index('--markdown') + 1], 'w').write(text + '\n')
    return fails

if __name__ == '__main__':
    if sys.argv[1] == '--extract':
        json.dump(extract(sys.argv[2:]), sys.stdout, ensure_ascii=False, indent=1)
    else:
        ex = json.load(open(os.path.join(HERE, 'rfc-examples.json'), encoding='utf-8'))
        sys.exit(1 if check(sys.argv[1], ex) else 0)
