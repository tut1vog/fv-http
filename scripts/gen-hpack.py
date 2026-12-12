#!/usr/bin/env python3
"""Generate theories/HpackTables.v from the text of RFC 7541.

Usage: python3 -I scripts/gen-hpack.py rfc7541.txt > theories/HpackTables.v

Emitted: the Huffman code of Appendix B, the static table of Appendix A,
and the test vectors of Appendix C.  Transcribing these by hand is where
a formalization quietly stops being about the RFC, so they are generated
from the published text instead.
"""
import re
import sys

src = open(sys.argv[1], encoding='utf-8', errors='replace').read().splitlines()
res = []


def emit(s=''):
    res.append(s)


def bl(s):
    return '[' + '; '.join('x%02x' % ord(c) for c in s) + ']'


# ---- Appendix B: the Huffman code ----------------------------------------
huff = {}
eos = None
for ln in src:
    m = re.match(r"\s*(?:'.' |\s)?\(\s*(\d+)\)\s+\|[01|]+\s+([0-9a-f]+)\s+\[\s*(\d+)\]\s*$", ln)
    if m:
        huff[int(m.group(1))] = (int(m.group(2), 16), int(m.group(3)))
        continue
    m = re.match(r"\s*EOS\s+\(256\)\s+\|[01|]+\s+([0-9a-f]+)\s+\[\s*(\d+)\]\s*$", ln)
    if m:
        eos = (int(m.group(1), 16), int(m.group(2)))
assert len(huff) == 256, len(huff)
assert eos is not None
# Kraft equality: the code is complete, so the parse above lost no row.
assert sum(2 ** (32 - l) for (_, l) in list(huff.values()) + [eos]) == 2 ** 32

# ---- Appendix A: the static table ---------------------------------------
a = next(i for i, l in enumerate(src) if l.startswith('Appendix A.'))
b = next(i for i, l in enumerate(src) if l.startswith('Appendix B.'))
stat = {}
for ln in src[a:b]:
    m = re.match(r'\s*\|\s*(\d+)\s*\|\s*(\S+)\s*\|(.*)\|\s*$', ln)
    if m:
        i = int(m.group(1))
        if 1 <= i <= 61 and i not in stat:
            stat[i] = (m.group(2), m.group(3).strip())
assert len(stat) == 61, sorted(set(range(1, 62)) - set(stat))

# ---- Appendix C: test vectors -------------------------------------------
want = ['C.2.1', 'C.2.2', 'C.2.3', 'C.2.4',
        'C.3.1', 'C.3.2', 'C.3.3', 'C.4.1', 'C.4.2', 'C.4.3']
hexes = {}
lists = {}
cur = None
for i, l in enumerate(src):
    m = re.match(r'^(C\.\d(?:\.\d)?)\.\s', l)
    if m:
        cur = m.group(1)
    if cur not in want:
        continue
    if l.strip().startswith('Hex dump of encoded data') and cur not in hexes:
        acc = []
        for l2 in src[i + 1:]:
            if '|' in l2 and re.match(r'^\s*[0-9a-f]{2,}', l2):
                acc.append(l2.split('|')[0].strip())
            elif acc and l2.strip() == '':
                continue
            elif acc:
                break
        hexes[cur] = ''.join(acc).replace(' ', '')
    if l.strip() in ('Header list to encode:', 'Header field to encode:') \
            and cur not in lists:
        fs = []
        for l2 in src[i + 1:]:
            s = l2.strip()
            if not s:
                if fs:
                    break
                continue
            m2 = re.match(r'^(:?[A-Za-z0-9\-]+):\s*(.*)$', s)
            if not m2:
                break
            fs.append((m2.group(1), m2.group(2)))
        lists[cur] = fs
for n in want:
    assert n in hexes and n in lists, n

# ---- output --------------------------------------------------------------
emit('(** * HPACK tables and test vectors, generated from RFC 7541')
emit('')
emit('    GENERATED FILE.  Produced by [scripts/gen-hpack.py] from the text of')
emit('    RFC 7541; do not edit by hand.  Three things come from the RFC and')
emit('    not from this formalization: the Huffman code of Appendix B, the')
emit('    static table of Appendix A, and the test vectors of Appendix C.')
emit('    [theories/Hpack.v] is where they are used. *)')
emit('')
emit('From Stdlib Require Import List.')
emit('From FvHttp Require Import Bytes.')
emit('Import ListNotations.')
emit('')
emit("(** Appendix B, one row per symbol: the symbol's code as its bits, most")
emit('    significant first.  Row 256 is EOS.  Bits rather than an integer and a')
emit('    length: the codes run to 30 bits, and this development counts in [nat],')
emit('    where a 30-bit numeral is a 2^30-deep term. *)')
emit('Definition huff_table : list (list bool) :=')
items = [huff[i] for i in range(256)] + [eos]


def bits(c, l):
    return '[' + ';'.join('true' if (c >> (l - 1 - k)) & 1 else 'false'
                          for k in range(l)) + ']'


emit('  [ ' + ';\n    '.join(bits(c, l) for (c, l) in items) + ' ].')
emit('')
emit('(** Appendix A, Table 1: the static table, index 1 to 61. *)')
emit('Definition static_table : list (bytes * bytes) :=')
rows = ['(%s, %s) (* %d %s %s *)' % (bl(n), bl(v), i, n, v if v else '""')
        for i, (n, v) in sorted(stat.items())]
emit('  [ ' + ';\n    '.join(rows) + ' ].')
emit('')
emit('(** Appendix C: the RFC\'s own test vectors.  [_bytes] is the hex dump of')
emit('    the encoded field block, [_fields] the header list it encodes. *)')
for n in want:
    h = hexes[n]
    ident = 'v_' + n.lower().replace('.', '')
    emit('')
    emit('(* %s: %s *)' % (n, '  '.join(k + ': ' + v for k, v in lists[n])))
    emit('Definition %s_bytes : bytes :=' % ident)
    emit('  [' + '; '.join('x' + h[i:i + 2] for i in range(0, len(h), 2)) + '].')
    emit('Definition %s_fields : list (bytes * bytes) :=' % ident)
    emit('  [' + ';\n   '.join('(%s, %s)' % (bl(k), bl(v)) for k, v in lists[n]) + '].')
emit('')
print('\n'.join(res))
