#!/usr/bin/env python3
"""Build c/hap_clen_nogoto.c from c/hap_clen.c, in the form VST can read.

1. VST has no rule for goto.  The label "fail:" is followed only by
   "return -1;", so each of the 7 "goto fail;" becomes "return -1;" and the
   label and its statement, which nothing else reaches, are removed.
2. VST has no rule for assigning a whole struct (CompCert copies it with
   memcpy).  "*value = word;" becomes the two field assignments
   "value->ptr = word.ptr; value->len = word.len;" (struct ist has exactly
   these two fields).
The result is checked against the original by scripts/difftest/run_clen.sh
(TCB).
"""
s = open('c/hap_clen.c').read()
a = s.index('int http_parse_cont_len_header(')
f = s[a:]
assert f.count('goto fail;') == 7
f2 = f.replace('goto fail;', 'return -1;')
old_tail = '\treturn !not_first;\n fail:\n\treturn -1;\n}\n'
assert f2.count(old_tail) == 1
f2 = f2.replace(old_tail, '\treturn !not_first;\n}\n')
assert f2.count('\t\t*value = word;\n') == 1
f2 = f2.replace('\t\t*value = word;\n', '\t\tvalue->ptr = word.ptr; value->len = word.len;\n')
t = s[:a] + f2
t = t.replace('/* Prelude for the verbatim extract',
              '/* GOTO-FREE COPY of c/hap_clen.c, made by scripts/mk_nogoto_clen.py.\n * Prelude for the verbatim extract', 1)
open('c/hap_clen_nogoto.c', 'w').write(t)
