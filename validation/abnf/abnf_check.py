#!/usr/bin/env python3
"""Compares the hand-written ABNF of the Rocq spec with the RFC grammars.

Inputs
  - rfc/*.abnf: the collected ABNF of RFC 5234 (core), RFC 3986, RFC 9110,
    RFC 9112 and RFC 9111, extracted mechanically (see fetch.sh).
  - the hand-written rules, printed by dump.exe from the extracted Rocq
    terms (validation/abnf/GrammarDump.v), one per line: NAME<TAB>sexp.
  - MAPPING below: which RFC expression each Rocq rule transcribes, and
    whether the two languages must be equal or the Rocq rule is a
    deliberate refinement (with the reason).

Method
  Both sides are regular expressions over octets.  Language equivalence is
  decided exactly: Brzozowski derivatives with ACI-normalised alternation
  give finite automata, and a breadth-first walk over pairs of derivatives
  finds the shortest string on which the two differ, if any.  This shares
  no code with Abnf.matchb.

Usage: abnf_check.py HAND.tsv [--markdown OUT.md]
Exit status 1 if any rule disagrees with its expectation.
"""
import os, re, sys
from collections import deque
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
FULL = (1 << 256) - 1

# --------------------------------------------------------------------------
# Regular expressions with smart constructors (hash-consed tuples)
EMPTY = ('0',)
EPS = ('e',)

def CH(mask):
    return EMPTY if mask == 0 else ('c', mask)

def SEQ(a, b):
    if a == EMPTY or b == EMPTY: return EMPTY
    if a == EPS: return b
    if b == EPS: return a
    if a[0] == 's':                     # right-associate
        return SEQ(a[1], SEQ(a[2], b))
    return ('s', a, b)

def ALT(*xs):
    items = set(); mask = 0
    stack = list(xs)
    while stack:
        x = stack.pop()
        if x == EMPTY: continue
        if x[0] == 'a': stack.extend(x[1]); continue
        if x[0] == 'c': mask |= x[1]; continue
        items.add(x)
    if mask: items.add(('c', mask))
    if not items: return EMPTY
    if len(items) == 1: return next(iter(items))
    return ('a', frozenset(items))

def STAR(a):
    if a == EMPTY or a == EPS: return EPS
    if a[0] == '*': return a
    return ('*', a)

def seqs(*xs):
    r = EPS
    for x in reversed(xs): r = SEQ(x, r)
    return r

@lru_cache(maxsize=None)
def nullable(r):
    t = r[0]
    if t == 'e' or t == '*': return True
    if t == '0' or t == 'c': return False
    if t == 's': return nullable(r[1]) and nullable(r[2])
    return any(nullable(x) for x in r[1])

@lru_cache(maxsize=None)
def deriv(r, c):
    t = r[0]
    if t in ('0', 'e'): return EMPTY
    if t == 'c': return EPS if (r[1] >> c) & 1 else EMPTY
    if t == 's':
        d = SEQ(deriv(r[1], c), r[2])
        return ALT(d, deriv(r[2], c)) if nullable(r[1]) else d
    if t == 'a': return ALT(*(deriv(x, c) for x in r[1]))
    return SEQ(deriv(r[1], c), r)

def masks(r, acc):
    t = r[0]
    if t == 'c': acc.add(r[1])
    elif t == 's': masks(r[1], acc); masks(r[2], acc)
    elif t == 'a':
        for x in r[1]: masks(x, acc)
    elif t == '*': masks(r[1], acc)
    return acc

def classes(*rs):
    """Representative octets of the coarsest partition of 0..255 that every
    character set occurring in [rs] respects."""
    ms = set()
    for r in rs: masks(r, ms)
    sig = {}
    for c in range(256):
        k = tuple(sorted(m for m in ms if (m >> c) & 1))
        sig.setdefault(k, c)
    return sorted(sig.values())

def compare(a, b, limit=200000):
    """Returns (a_minus_b, b_minus_a): shortest witnesses or None."""
    reps = classes(a, b)
    seen = {(a, b)}
    q = deque([(a, b, b'')])
    wa = wb = None
    while q:
        x, y, w = q.popleft()
        nx, ny = nullable(x), nullable(y)
        if nx and not ny and wa is None: wa = w
        if ny and not nx and wb is None: wb = w
        if wa is not None and wb is not None: break
        for c in reps:
            p = (deriv(x, c), deriv(y, c))
            if p not in seen:
                if len(seen) > limit: raise RuntimeError('state limit')
                seen.add(p); q.append((p[0], p[1], w + bytes([c])))
    return wa, wb

# --------------------------------------------------------------------------
# ABNF (RFC 5234 + RFC 7405 %s/%i)
def rng(lo, hi): return CH(((1 << (hi + 1)) - 1) ^ ((1 << lo) - 1))
def ci_char(ch):
    o = ord(ch)
    if ch.isalpha(): return CH((1 << ord(ch.lower())) | (1 << ord(ch.upper())))
    return CH(1 << o)

DOCS = {'core': 'rfc5234-core.abnf', 'URI': 'rfc3986-appA.abnf', 'HTTP': 'rfc9110-appA.abnf',
        'HTTP11': 'rfc9112-appA.abnf', 'CACHING': 'rfc9111-appA.abnf'}

class Grammar:
    """Rule names are case-insensitive (RFC 5234 §2.1), so each document
    keeps its own namespace: RFC 9110's Host field and RFC 3986's host are
    different rules.  A rule body is resolved in its own document, then in
    the core rules; a prose value <x, see [DOC] ...> names rule x of DOC."""
    def __init__(self):
        self.rules = {}      # (doc, name) -> body text, or ('->', doc2, name2)

    def load(self, doc, path):
        cur = None; buf = []
        def flush():
            if cur is None: return
            name, op, body = cur[0], cur[1], ' '.join(buf)
            key = (doc, name.lower())
            m = re.fullmatch(r'\s*<([^>]*)>\s*', body)
            if m:
                p = m.group(1)
                d = re.search(r'\[([A-Za-z0-9]+)\]', p)
                self.rules[key] = ('->', d.group(1), p.split(',')[0].strip().lower())
                return
            if op == '=/':
                self.rules[key] = self.rules[key] + ' / ' + body
            elif key in self.rules:
                raise ValueError(f'{name} redefined in {path}')
            else:
                self.rules[key] = body
        for line in open(path, encoding='utf-8'):
            line = line.rstrip('\n')
            if not line.strip() or line.lstrip().startswith(';'): continue
            m = re.match(r'^([A-Za-z][A-Za-z0-9-]*)\s*(=/|=)\s*(.*)$', line)
            if m and not line[0].isspace():
                flush(); cur = (m.group(1), m.group(2)); buf = [strip_comment(m.group(3))]
            else:
                buf.append(strip_comment(line.strip()))
        flush()

    def find(self, chain, name):
        for d in chain:
            v = self.rules.get((d, name.lower()))
            if v is None: continue
            if isinstance(v, tuple): return self.find((v[1], 'core'), v[2])
            return (d, name.lower())
        raise KeyError(f'undefined rule {name} in {chain}')

    @lru_cache(maxsize=None)
    def rule(self, chain, name, _stack=()):
        key = self.find(chain, name)
        if key in _stack: raise RecursionError(f'recursive rule {name}')
        return Parser(self, self.rules[key], (key[0], 'core'), _stack + (key,)).parse()

    def expr(self, text, chain=('HTTP11', 'HTTP', 'URI', 'core')):
        return Parser(self, text, chain, ()).parse()

def strip_comment(s):
    out = []; q = False; i = 0
    while i < len(s):
        ch = s[i]
        if ch == '"': q = not q
        elif ch == '<' and not q:
            j = s.index('>', i); out.append(s[i:j + 1]); i = j + 1; continue
        elif ch == ';' and not q: break
        out.append(ch); i += 1
    return ''.join(out).rstrip()

class Parser:
    def __init__(self, g, text, chain, stack):
        self.g, self.s, self.i, self.chain, self.stack = g, text, 0, chain, stack
    def ws(self):
        while self.i < len(self.s) and self.s[self.i] in ' \t\r\n': self.i += 1
    def peek(self):
        self.ws(); return self.s[self.i] if self.i < len(self.s) else ''
    def parse(self):
        r = self.alternation()
        if self.peek() != '': raise SyntaxError(f'trailing {self.s[self.i:]!r} in {self.s!r}')
        return r
    def alternation(self):
        xs = [self.concatenation()]
        while self.peek() == '/':
            self.i += 1; xs.append(self.concatenation())
        return ALT(*xs)
    def concatenation(self):
        xs = []
        while self.peek() not in ('', '/', ')', ']'):
            xs.append(self.repetition())
        return seqs(*xs)
    def repetition(self):
        self.ws()
        m = re.match(r'(\d*)\*(\d*)|(\d+)', self.s[self.i:])
        lo, hi = 1, 1
        if m:
            self.i += m.end()
            if m.group(3) is not None: lo = hi = int(m.group(3))
            else:
                lo = int(m.group(1)) if m.group(1) else 0
                hi = int(m.group(2)) if m.group(2) else None
        e = self.element()
        r = seqs(*([e] * lo))
        if hi is None: return SEQ(r, STAR(e))
        opt = EPS
        for _ in range(hi - lo): opt = ALT(EPS, SEQ(e, opt))
        return SEQ(r, opt)
    def element(self):
        c = self.peek()
        if c == '(':
            self.i += 1; r = self.alternation()
            assert self.peek() == ')'; self.i += 1; return r
        if c == '[':
            self.i += 1; r = self.alternation()
            assert self.peek() == ']'; self.i += 1; return ALT(EPS, r)
        if c == '"' or self.s.startswith(('%s"', '%i"'), self.i):
            sens = self.s.startswith('%s"', self.i)
            if c != '"': self.i += 2
            j = self.s.index('"', self.i + 1)
            lit = self.s[self.i + 1:j]; self.i = j + 1
            return seqs(*[(CH(1 << ord(ch)) if sens else ci_char(ch)) for ch in lit])
        if c == '%':
            m = re.match(r'%([xdb])([0-9A-Fa-f]+)((?:\.[0-9A-Fa-f]+)+|-[0-9A-Fa-f]+)?', self.s[self.i:])
            self.i += m.end()
            base = {'x': 16, 'd': 10, 'b': 2}[m.group(1)]
            a = int(m.group(2), base); rest = m.group(3) or ''
            if rest.startswith('-'): return rng(a, int(rest[1:], base))
            vals = [a] + [int(v, base) for v in rest.split('.')[1:]]
            return seqs(*[CH(1 << v) for v in vals])
        if c == '<': raise ValueError(f'prose value in expression: {self.s!r}')
        m = re.match(r'[A-Za-z][A-Za-z0-9-]*', self.s[self.i:])
        if not m: raise SyntaxError(f'at {self.s[self.i:]!r}')
        self.i += m.end()
        return self.g.rule(self.chain, m.group(0), self.stack)

def load_rfc():
    g = Grammar()
    for d, f in DOCS.items():
        g.load(d, os.path.join(HERE, 'rfc', f))
    return g

# --------------------------------------------------------------------------
# The hand-written side
def from_sexp(s):
    toks = re.findall(r'\(|\)|[^\s()]+', s)
    pos = 0
    def go():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == 'E': return EPS
        assert t == '('
        h = toks[pos]; pos += 1
        if h == 'R':
            lo, hi = int(toks[pos]), int(toks[pos + 1]); pos += 2
            r = rng(lo, hi) if lo <= hi else EMPTY
        elif h in ('S', 'A'):
            a = go(); b = go(); r = SEQ(a, b) if h == 'S' else ALT(a, b)
        elif h == 'T': r = STAR(go())
        assert toks[pos] == ')'; pos += 1
        return r
    return go()

# --------------------------------------------------------------------------
# What each Rocq rule transcribes.
#   (rocq name, RFC expression, expectation, note)
#   expectation: '='  the languages are equal
#                '<'  the Rocq rule is a strict subset (deliberate refinement)
#                '>'  the Rocq rule is a strict superset (deliberate)
EQ, SUB, SUP = '=', '<', '>'
MAPPING = [
    ('ALPHA', 'ALPHA', EQ, ''), ('DIGIT', 'DIGIT', EQ, ''), ('HEXDIG', 'HEXDIG', EQ, ''),
    ('SP_r', 'SP', EQ, ''), ('HTAB_r', 'HTAB', EQ, ''), ('DQUOTE', 'DQUOTE', EQ, ''),
    ('VCHAR', 'VCHAR', EQ, ''), ('CRLF', 'CRLF', EQ, ''), ('WSP', 'WSP', EQ, ''),
    ('OWS', 'OWS', EQ, ''), ('RWS', 'RWS', EQ, ''), ('BWS', 'BWS', EQ, ''),
    ('tchar', 'tchar', EQ, ''), ('token', 'token', EQ, ''), ('obs_text', 'obs-text', EQ, ''),
    ('qdtext', 'qdtext', EQ, ''), ('quoted_pair', 'quoted-pair', EQ, ''),
    ('quoted_string', 'quoted-string', EQ, ''), ('field_name', 'field-name', EQ, ''),
    ('field_vchar', 'field-vchar', EQ, ''), ('field_content', 'field-content', EQ, ''),
    ('field_value', 'field-value', EQ, ''),
    ('field_line_rest', 'OWS field-value OWS', EQ, 'RFC 9112 §5 field-line after ":"'),
    ('HTTP_name', 'HTTP-name', EQ, ''), ('HTTP_version', 'HTTP-version', EQ, ''),
    ('method_r', 'method', EQ, ''),
    ('unreserved', 'unreserved', EQ, ''), ('pct_encoded', 'pct-encoded', EQ, ''),
    ('sub_delims', 'sub-delims', EQ, ''), ('pchar', 'pchar', EQ, ''),
    ('segment', 'segment', EQ, ''), ('segment_nz', 'segment-nz', EQ, ''),
    ('query', 'query', EQ, ''), ('scheme_r', 'scheme', EQ, ''), ('userinfo', 'userinfo', EQ, ''),
    ('dec_octet', 'dec-octet', EQ, ''), ('IPv4address', 'IPv4address', EQ, ''),
    ('h16', 'h16', EQ, ''), ('ls32', 'ls32', EQ, ''), ('IPv6address', 'IPv6address', EQ, ''),
    ('IPvFuture', 'IPvFuture', EQ, ''), ('IP_literal', 'IP-literal', EQ, ''),
    ('reg_name', 'reg-name', EQ, ''), ('uri_host', 'uri-host', EQ, ''), ('port', 'port', EQ, ''),
    ('authority', 'authority', EQ, ''), ('path_abempty', 'path-abempty', EQ, ''),
    ('path_absolute', 'path-absolute', EQ, ''), ('path_rootless', 'path-rootless', EQ, ''),
    ('hier_part', 'hier-part', EQ, ''), ('absolute_URI', 'absolute-URI', EQ, ''),
    ('absolute_path', 'absolute-path', EQ, ''), ('origin_form', 'origin-form', EQ, ''),
    ('absolute_form', 'absolute-form', EQ, ''), ('authority_form', 'authority-form', EQ, ''),
    ('connect_authority', 'authority-form', SUB,
     'RFC 9110 §9.3.6: CONNECT has no default port; an empty port MUST be rejected'),
    ('host_value', 'Host', EQ, ''),
    ('host_ne', 'uri-host', SUB, 'RFC 9110 §4.2.1/§4.2.2: an http(s) URI MUST NOT have an empty host'),
    ('http_rest_ui', '"//" authority path-abempty [ "?" query ]', SUB,
     'http-URI after "http:" (RFC 9110 §4.2.1), with a non-empty host'),
    ('http_rest_noui', '"//" authority path-abempty [ "?" query ]', SUB,
     'as http_rest_ui, without userinfo (RFC 9110 §4.2.4: SHOULD treat as an error)'),
    ('asterisk_form', 'asterisk-form', EQ, ''), ('request_target', 'request-target', EQ, ''),
    ('chunk_size', 'chunk-size', EQ, ''), ('chunk_ext_val', 'chunk-ext-val', EQ, ''),
    ('chunk_ext', 'chunk-ext', EQ, ''), ('zeros', '1*("0")', EQ, 'last-chunk prefix'),
    ('transfer_parameter', 'transfer-parameter', EQ, ''),
    ('transfer_coding', 'transfer-coding', EQ, ''),
    ('content_length', 'Content-Length', EQ, ''),
    ('status_code', 'status-code', EQ, ''), ('reason_phrase', '[ reason-phrase ]', EQ, 'optional in status-line, so Rocq uses *'),
]

# Extra properties of the refinements: the Rocq rule equals the RFC rule
# minus exactly the documented strings.
REFINES = {
    'connect_authority': 'uri-host ":" 1*DIGIT',
    'host_ne': 'IP-literal / IPv4address / 1*( unreserved / pct-encoded / sub-delims )',
    'http_rest_ui': '"//" [ userinfo "@" ] ( IP-literal / IPv4address / 1*( unreserved / pct-encoded / sub-delims ) ) [ ":" port ] path-abempty [ "?" query ]',
    'http_rest_noui': '"//" ( IP-literal / IPv4address / 1*( unreserved / pct-encoded / sub-delims ) ) [ ":" port ] path-abempty [ "?" query ]',
}

def show(w):
    return 'ε' if w == b'' else repr(w)[1:]

def canon(r):
    """A string for [r] that does not depend on hash order."""
    t = r[0]
    if t in ('e', '0'): return t
    if t == 'c': return f'c{r[1]:x}'
    if t == 's': return f's({canon(r[1])},{canon(r[2])})'
    if t == 'a': return 'a(' + ','.join(sorted(canon(x) for x in r[1])) + ')'
    return f'*({canon(r[1])})'

def mutants(r):
    """Every rule obtained from [r] by dropping one octet from one
    character set (or deleting a one-octet set): small changes that a
    working comparison must notice, unless the change is absorbed by an
    overlapping alternative."""
    t = r[0]
    if t == 'c':
        m = r[1]
        if m & (m - 1) == 0: yield EPS; return
        lowest = m & -m
        highest = 1 << (m.bit_length() - 1)
        yield CH(m & ~lowest); yield CH(m & ~highest)
    elif t == 's':
        for x in mutants(r[1]): yield SEQ(x, r[2])
        for y in mutants(r[2]): yield SEQ(r[1], y)
    elif t == 'a':
        xs = sorted(r[1], key=canon)
        for i, x in enumerate(xs):
            for y in mutants(x): yield ALT(y, *(xs[:i] + xs[i + 1:]))
    elif t == '*':
        for x in mutants(r[1]): yield STAR(x)

def selftest(hand, tries=2000):
    missed = []
    for n, h in hand.items():
        for k, m in enumerate(mutants(h)):
            if k >= tries: missed.append(n); break
            a, b = compare(h, m)
            if a is not None or b is not None: break
        else:
            missed.append(n)
    print(f'self-test: {len(hand) - len(missed)}/{len(hand)} rules told apart from a mutant; not: {missed}', file=sys.stderr)
    return missed

def main():
    hand = {}
    for line in open(sys.argv[1]):
        n, s = line.rstrip('\n').split('\t'); hand[n] = from_sexp(s)
    if '--selftest' in sys.argv and selftest(hand): sys.exit(1)
    g = load_rfc()
    rows = []; bad = 0
    mapped = {m[0] for m in MAPPING}
    for n in hand:
        if n not in mapped:
            rows.append((n, '', '', 'UNMAPPED', '')); bad += 1
    for n, expr, exp, note in MAPPING:
        h = hand[n]; r = g.expr(expr)
        hm, rm = compare(h, r)
        if hm is None and rm is None: got = EQ
        elif hm is None: got = SUB
        elif rm is None: got = SUP
        else: got = '≠'
        wit = []
        if hm is not None: wit.append(f'Rocq only: {show(hm)}')
        if rm is not None: wit.append(f'RFC only: {show(rm)}')
        ok = got == exp
        if ok and n in REFINES:
            a, b = compare(h, g.expr(REFINES[n]))
            if a is not None or b is not None:
                ok = False; wit.append(f'refinement not as documented ({show(a or b)})')
        status = 'ok' if ok else 'MISMATCH'
        if not ok: bad += 1
        rows.append((n, expr, exp + ' / ' + got, status, '; '.join(wit) + (f' — {note}' if note else '')))
    out = ['| Rocq | RFC | 期望 / 实际 | 结果 | 见证 / 说明 |', '| --- | --- | --- | --- | --- |']
    for n, e, eg, st, w in rows:
        out.append(f'| `{n}` | `{e}` | {eg} | {st} | {w.replace("|", "\\|")} |')
    text = '\n'.join(out)
    print(text)
    print(f'\n{len(MAPPING)} rules compared, {bad} mismatches', file=sys.stderr)
    if '--markdown' in sys.argv:
        open(sys.argv[sys.argv.index('--markdown') + 1], 'w').write(text + '\n')
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
