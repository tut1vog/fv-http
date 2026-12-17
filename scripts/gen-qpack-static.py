#!/usr/bin/env python3
"""Generate theories/QpackStatic.v: the QPACK static table (RFC 9204 Appendix A).

Usage: python3 -I scripts/gen-qpack-static.py nghttp3_qpack.c lsqpack.c > theories/QpackStatic.v

The table is read from two independent implementations' transcriptions of
RFC 9204 Appendix A (nghttp3 lib/nghttp3_qpack.c, ls-qpack lsqpack.c) and
emitted only if the two agree entry by entry and have the 99 entries of
the RFC.  Fetch them with
  curl -sfLO https://raw.githubusercontent.com/ngtcp2/nghttp3/main/lib/nghttp3_qpack.c
  curl -sfLO https://raw.githubusercontent.com/litespeedtech/ls-qpack/master/lsqpack.c
"""
import re
import sys


def table(path, start, pat):
    c = open(path, encoding='utf-8').read()
    a = c.index(start)
    b = c.index('};', a)
    return re.findall(pat, c[a:b])


ng = table(sys.argv[1], 'static nghttp3_qpack_static_header stable[] = {',
           r'MAKE_STATIC_HD\(\s*"([^"]*)",\s*"([^"]*)"')
ls = table(sys.argv[2], 'static const struct static_table_entry static_table[] =',
           r'\{\s*"([^"]*)"\s*,\s*"([^"]*)"')
assert len(ng) == 99, len(ng)
assert ng == ls, [i for i, (x, y) in enumerate(zip(ng, ls)) if x != y]


def bl(s):
    return '[' + '; '.join('x%02x' % ord(c) for c in s) + ']'


print('''(** * The QPACK static table (RFC 9204 Appendix A)

    GENERATED FILE.  Produced by [scripts/gen-qpack-static.py] from two
    independent transcriptions of RFC 9204 Appendix A (nghttp3 and
    ls-qpack), emitted only when they agree on all 99 entries; do not
    edit by hand.  Elsewhere the static table is a parameter [sget];
    [rfc_sget] is the RFC's. *)

From Stdlib Require Import List.
From FvHttp Require Import Bytes.
Import ListNotations.

Definition qpack_static : list (bytes * bytes) :=
  [''')
for i, (n, v) in enumerate(ng):
    sep = ';' if i + 1 < len(ng) else ''
    print('    (* %2d %s: %s *) (%s, %s)%s' % (i, n, v if v else '""', bl(n), bl(v), sep))
print('''  ].

Definition rfc_sget (i : nat) : option (bytes * bytes) := nth_error qpack_static i.

Lemma qpack_static_length : length qpack_static = 99.
Proof. reflexivity. Qed.''')
