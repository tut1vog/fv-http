#!/usr/bin/env python3
"""IL-IV-C2 independence audit (IL91): the receiver grammar of
theories/ILRecv.v (sections IL92 to IL94) mentions neither the executable
parser nor its relations, and the canonicality clauses (section IL97)
mention neither the sender grammar nor an interoperability language."""
import re, sys

src = open('theories/ILRecv.v').read()

def section(start, end):
    i = src.index(start); j = src.index(end, i)
    return re.sub(r'\(\*.*?\*\)', ' ', src[i:j], flags=re.S)

parser = ['spec', 'exec_fuel', 'be_spec', 'Req', 'ReqLine', 'Head', 'Body', 'Fields', 'Chunked',
          'Framing', 'pline', 'line', 'flush']
sender = ['SendBO', 'SendBOg', 'SendFree', 'SendHead', 'SendChunks', 'SendLen', 'qw_ok', 'Sat',
          'ILp', 'ILs', 'ILw', 'qwrite', 'qser', 'chunk_enc']
bad = 0
for name, text, words in [('receiver grammar (IL92-IL94)', section('(** ** IL92', '(** ** IL95'), parser),
                          ('canonicality (IL97)', section('(** ** IL97', '(** ** IL98'), parser + sender)]:
    for w in words:
        if re.search(r'(?<![A-Za-z0-9_\'.])' + re.escape(w) + r'(?![A-Za-z0-9_\'])', text):
            print(f'error: {name} mentions {w}', file=sys.stderr); bad = 1
if bad:
    sys.exit(1)
print('ok: receiver grammar and canonicality clauses are independent of the parser and the sender')
