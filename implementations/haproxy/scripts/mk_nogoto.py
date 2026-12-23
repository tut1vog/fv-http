#!/usr/bin/env python3
"""Build c/hap_chunk_nogoto.c from c/hap_chunk.c (VST has no rule for goto).

1. h1_parse_chunk_ext: its label "out:" is followed only by "return -ridx;",
   so each "goto out;" becomes "return -ridx;" and the label is removed.
2. h1_parse_chunk_size: the code between "restart:" and "need_more:" moves to
   a helper, h1_chunk_size_line, that returns 1 / 0 / -1 where the original
   falls into the success path / jumps to need_more / jumps to error; the
   caller loops for "goto restart".
3. h1_parse_chunk (src/h1_htx.c): the switch with its fall-through and
   "goto new_chunk" becomes a sequence of ifs (scripts/nogoto_parse_chunk.c).
The result is checked against the original by scripts/difftest (TCB).
"""
import sys
s = open('c/hap_chunk.c').read()
a = s.index('static forceinline ssize_t h1_parse_chunk_ext')
b = s.index('static inline int h1_parse_chunk_size')
ext = s[a:b]
assert ext.count('goto out;') == 4
ext2 = ext.replace('goto out;', 'return -ridx;')
old_tail = '\t}\n out:\n\treturn -ridx;\n}\n'
assert ext2.count(old_tail) == 1
ext2 = ext2.replace(old_tail, '\t}\n}\n')
size_old = s[b:]
size_old = size_old[:size_old.index('\n}\n') + 3]
helper = open('scripts/nogoto_chunk_size.c').read()
t = s[:a] + ext2 + s[b:].replace(size_old, helper)
i = t.index('static size_t h1_parse_chunk(struct h1m')
j = t.index('\n}\n', i) + 3
assert t[i:j].count('goto new_chunk;') == 1
t = t[:i] + open('scripts/nogoto_parse_chunk.c').read() + t[j:]
t = t.replace('/* Prelude for the verbatim extract',
              '/* GOTO-FREE COPY of c/hap_chunk.c, made by scripts/mk_nogoto.py.\n * Prelude for the verbatim extract', 1)
open('c/hap_chunk_nogoto.c', 'w').write(t)
