#!/bin/sh
# Differential test of c/hap_chunk.c against c/hap_chunk_nogoto.c (TCB item).
set -e
cd "$(dirname "$0")/../.."
T=$(mktemp -d)
F="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -Wno-unused-function"
for v in O N; do
  src=c/hap_chunk.c; [ $v = N ] && src=c/hap_chunk_nogoto.c
  { cat $src; echo "#define V $v"; cat scripts/difftest/wrap.c; } > $T/$v.c
  gcc $F -Dhttp_char_classes=http_char_classes_$v -Dhap_keep_parse_chunk_size=k1_$v -Dhap_keep_skip_chunk_crlf=k2_$v -Dhap_keep_parse_chunk_ext=k3_$v -Dh1_parse_msg_data=msg_data_$v -c $T/$v.c -o $T/$v.o
done
gcc $F scripts/difftest/main.c $T/O.o $T/N.o -o $T/difftest
$T/difftest "${1:-2000000}" "${2:-1}"
