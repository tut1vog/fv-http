#!/bin/sh
# Differential test of c/hap_clen.c against c/hap_clen_nogoto.c (TCB item).
set -e
cd "$(dirname "$0")/../.."
T=$(mktemp -d)
F="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -Wno-unused-function"
for v in O N; do
  src=c/hap_clen.c; [ $v = N ] && src=c/hap_clen_nogoto.c
  { cat $src; echo "int clen_$v(struct ist *v, unsigned long long *b, int nf) { return http_parse_cont_len_header(v, b, nf); }"; } > $T/$v.c
  gcc $F -Dhttp_char_classes=http_char_classes_$v -Dhttp_parse_cont_len_header=hpclh_$v -c $T/$v.c -o $T/$v.o
done
gcc $F scripts/difftest/main_clen.c $T/O.o $T/N.o -o $T/difftest_clen
$T/difftest_clen "${1:-1000000}" "${2:-1}"
