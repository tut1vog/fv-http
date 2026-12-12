(** * HPACK tables and test vectors, generated from RFC 7541

    GENERATED FILE.  Produced by [scripts/gen-hpack.py] from the text of
    RFC 7541; do not edit by hand.  Three things come from the RFC and
    not from this formalization: the Huffman code of Appendix B, the
    static table of Appendix A, and the test vectors of Appendix C.
    [theories/Hpack.v] is where they are used. *)

From Stdlib Require Import List.
From FvHttp Require Import Bytes.
Import ListNotations.

(** Appendix B, one row per symbol: the symbol's code as its bits, most
    significant first.  Row 256 is EOS.  Bits rather than an integer and a
    length: the codes run to 30 bits, and this development counts in [nat],
    where a 30-bit numeral is a 2^30-deep term. *)
Definition huff_table : list (list bool) :=
  [ [true;true;true;true;true;true;true;true;true;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true];
    [false;true;false;true;false;false];
    [true;true;true;true;true;true;true;false;false;false];
    [true;true;true;true;true;true;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;false;false;true];
    [false;true;false;true;false;true];
    [true;true;true;true;true;false;false;false];
    [true;true;true;true;true;true;true;true;false;true;false];
    [true;true;true;true;true;true;true;false;true;false];
    [true;true;true;true;true;true;true;false;true;true];
    [true;true;true;true;true;false;false;true];
    [true;true;true;true;true;true;true;true;false;true;true];
    [true;true;true;true;true;false;true;false];
    [false;true;false;true;true;false];
    [false;true;false;true;true;true];
    [false;true;true;false;false;false];
    [false;false;false;false;false];
    [false;false;false;false;true];
    [false;false;false;true;false];
    [false;true;true;false;false;true];
    [false;true;true;false;true;false];
    [false;true;true;false;true;true];
    [false;true;true;true;false;false];
    [false;true;true;true;false;true];
    [false;true;true;true;true;false];
    [false;true;true;true;true;true];
    [true;false;true;true;true;false;false];
    [true;true;true;true;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;false;false];
    [true;false;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;false;true;true];
    [true;true;true;true;true;true;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;false;true;false];
    [true;false;false;false;false;true];
    [true;false;true;true;true;false;true];
    [true;false;true;true;true;true;false];
    [true;false;true;true;true;true;true];
    [true;true;false;false;false;false;false];
    [true;true;false;false;false;false;true];
    [true;true;false;false;false;true;false];
    [true;true;false;false;false;true;true];
    [true;true;false;false;true;false;false];
    [true;true;false;false;true;false;true];
    [true;true;false;false;true;true;false];
    [true;true;false;false;true;true;true];
    [true;true;false;true;false;false;false];
    [true;true;false;true;false;false;true];
    [true;true;false;true;false;true;false];
    [true;true;false;true;false;true;true];
    [true;true;false;true;true;false;false];
    [true;true;false;true;true;false;true];
    [true;true;false;true;true;true;false];
    [true;true;false;true;true;true;true];
    [true;true;true;false;false;false;false];
    [true;true;true;false;false;false;true];
    [true;true;true;false;false;true;false];
    [true;true;true;true;true;true;false;false];
    [true;true;true;false;false;true;true];
    [true;true;true;true;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;false;false];
    [true;false;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;false;true];
    [false;false;false;true;true];
    [true;false;false;false;true;true];
    [false;false;true;false;false];
    [true;false;false;true;false;false];
    [false;false;true;false;true];
    [true;false;false;true;false;true];
    [true;false;false;true;true;false];
    [true;false;false;true;true;true];
    [false;false;true;true;false];
    [true;true;true;false;true;false;false];
    [true;true;true;false;true;false;true];
    [true;false;true;false;false;false];
    [true;false;true;false;false;true];
    [true;false;true;false;true;false];
    [false;false;true;true;true];
    [true;false;true;false;true;true];
    [true;true;true;false;true;true;false];
    [true;false;true;true;false;false];
    [false;true;false;false;false];
    [false;true;false;false;true];
    [true;false;true;true;false;true];
    [true;true;true;false;true;true;true];
    [true;true;true;true;false;false;false];
    [true;true;true;true;false;false;true];
    [true;true;true;true;false;true;false];
    [true;true;true;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;false;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;false;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;true];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;true;true;true;false];
    [true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true] ].

(** Appendix A, Table 1: the static table, index 1 to 61. *)
Definition static_table : list (bytes * bytes) :=
  [ ([x3a; x61; x75; x74; x68; x6f; x72; x69; x74; x79], []) (* 1 :authority "" *);
    ([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54]) (* 2 :method GET *);
    ([x3a; x6d; x65; x74; x68; x6f; x64], [x50; x4f; x53; x54]) (* 3 :method POST *);
    ([x3a; x70; x61; x74; x68], [x2f]) (* 4 :path / *);
    ([x3a; x70; x61; x74; x68], [x2f; x69; x6e; x64; x65; x78; x2e; x68; x74; x6d; x6c]) (* 5 :path /index.html *);
    ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70]) (* 6 :scheme http *);
    ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70; x73]) (* 7 :scheme https *);
    ([x3a; x73; x74; x61; x74; x75; x73], [x32; x30; x30]) (* 8 :status 200 *);
    ([x3a; x73; x74; x61; x74; x75; x73], [x32; x30; x34]) (* 9 :status 204 *);
    ([x3a; x73; x74; x61; x74; x75; x73], [x32; x30; x36]) (* 10 :status 206 *);
    ([x3a; x73; x74; x61; x74; x75; x73], [x33; x30; x34]) (* 11 :status 304 *);
    ([x3a; x73; x74; x61; x74; x75; x73], [x34; x30; x30]) (* 12 :status 400 *);
    ([x3a; x73; x74; x61; x74; x75; x73], [x34; x30; x34]) (* 13 :status 404 *);
    ([x3a; x73; x74; x61; x74; x75; x73], [x35; x30; x30]) (* 14 :status 500 *);
    ([x61; x63; x63; x65; x70; x74; x2d; x63; x68; x61; x72; x73; x65; x74], []) (* 15 accept-charset "" *);
    ([x61; x63; x63; x65; x70; x74; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67], [x67; x7a; x69; x70; x2c; x20; x64; x65; x66; x6c; x61; x74; x65]) (* 16 accept-encoding gzip, deflate *);
    ([x61; x63; x63; x65; x70; x74; x2d; x6c; x61; x6e; x67; x75; x61; x67; x65], []) (* 17 accept-language "" *);
    ([x61; x63; x63; x65; x70; x74; x2d; x72; x61; x6e; x67; x65; x73], []) (* 18 accept-ranges "" *);
    ([x61; x63; x63; x65; x70; x74], []) (* 19 accept "" *);
    ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x6f; x72; x69; x67; x69; x6e], []) (* 20 access-control-allow-origin "" *);
    ([x61; x67; x65], []) (* 21 age "" *);
    ([x61; x6c; x6c; x6f; x77], []) (* 22 allow "" *);
    ([x61; x75; x74; x68; x6f; x72; x69; x7a; x61; x74; x69; x6f; x6e], []) (* 23 authorization "" *);
    ([x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c], []) (* 24 cache-control "" *);
    ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x64; x69; x73; x70; x6f; x73; x69; x74; x69; x6f; x6e], []) (* 25 content-disposition "" *);
    ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67], []) (* 26 content-encoding "" *);
    ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x6c; x61; x6e; x67; x75; x61; x67; x65], []) (* 27 content-language "" *);
    ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x6c; x65; x6e; x67; x74; x68], []) (* 28 content-length "" *);
    ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x6c; x6f; x63; x61; x74; x69; x6f; x6e], []) (* 29 content-location "" *);
    ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x72; x61; x6e; x67; x65], []) (* 30 content-range "" *);
    ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], []) (* 31 content-type "" *);
    ([x63; x6f; x6f; x6b; x69; x65], []) (* 32 cookie "" *);
    ([x64; x61; x74; x65], []) (* 33 date "" *);
    ([x65; x74; x61; x67], []) (* 34 etag "" *);
    ([x65; x78; x70; x65; x63; x74], []) (* 35 expect "" *);
    ([x65; x78; x70; x69; x72; x65; x73], []) (* 36 expires "" *);
    ([x66; x72; x6f; x6d], []) (* 37 from "" *);
    ([x68; x6f; x73; x74], []) (* 38 host "" *);
    ([x69; x66; x2d; x6d; x61; x74; x63; x68], []) (* 39 if-match "" *);
    ([x69; x66; x2d; x6d; x6f; x64; x69; x66; x69; x65; x64; x2d; x73; x69; x6e; x63; x65], []) (* 40 if-modified-since "" *);
    ([x69; x66; x2d; x6e; x6f; x6e; x65; x2d; x6d; x61; x74; x63; x68], []) (* 41 if-none-match "" *);
    ([x69; x66; x2d; x72; x61; x6e; x67; x65], []) (* 42 if-range "" *);
    ([x69; x66; x2d; x75; x6e; x6d; x6f; x64; x69; x66; x69; x65; x64; x2d; x73; x69; x6e; x63; x65], []) (* 43 if-unmodified-since "" *);
    ([x6c; x61; x73; x74; x2d; x6d; x6f; x64; x69; x66; x69; x65; x64], []) (* 44 last-modified "" *);
    ([x6c; x69; x6e; x6b], []) (* 45 link "" *);
    ([x6c; x6f; x63; x61; x74; x69; x6f; x6e], []) (* 46 location "" *);
    ([x6d; x61; x78; x2d; x66; x6f; x72; x77; x61; x72; x64; x73], []) (* 47 max-forwards "" *);
    ([x70; x72; x6f; x78; x79; x2d; x61; x75; x74; x68; x65; x6e; x74; x69; x63; x61; x74; x65], []) (* 48 proxy-authenticate "" *);
    ([x70; x72; x6f; x78; x79; x2d; x61; x75; x74; x68; x6f; x72; x69; x7a; x61; x74; x69; x6f; x6e], []) (* 49 proxy-authorization "" *);
    ([x72; x61; x6e; x67; x65], []) (* 50 range "" *);
    ([x72; x65; x66; x65; x72; x65; x72], []) (* 51 referer "" *);
    ([x72; x65; x66; x72; x65; x73; x68], []) (* 52 refresh "" *);
    ([x72; x65; x74; x72; x79; x2d; x61; x66; x74; x65; x72], []) (* 53 retry-after "" *);
    ([x73; x65; x72; x76; x65; x72], []) (* 54 server "" *);
    ([x73; x65; x74; x2d; x63; x6f; x6f; x6b; x69; x65], []) (* 55 set-cookie "" *);
    ([x73; x74; x72; x69; x63; x74; x2d; x74; x72; x61; x6e; x73; x70; x6f; x72; x74; x2d; x73; x65; x63; x75; x72; x69; x74; x79], []) (* 56 strict-transport-security "" *);
    ([x74; x72; x61; x6e; x73; x66; x65; x72; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67], []) (* 57 transfer-encoding "" *);
    ([x75; x73; x65; x72; x2d; x61; x67; x65; x6e; x74], []) (* 58 user-agent "" *);
    ([x76; x61; x72; x79], []) (* 59 vary "" *);
    ([x76; x69; x61], []) (* 60 via "" *);
    ([x77; x77; x77; x2d; x61; x75; x74; x68; x65; x6e; x74; x69; x63; x61; x74; x65], []) (* 61 www-authenticate "" *) ].

(** Appendix C: the RFC's own test vectors.  [_bytes] is the hex dump of
    the encoded field block, [_fields] the header list it encodes. *)

(* C.2.1: custom-key: custom-header *)
Definition v_c21_bytes : bytes :=
  [x40; x0a; x63; x75; x73; x74; x6f; x6d; x2d; x6b; x65; x79; x0d; x63; x75; x73; x74; x6f; x6d; x2d; x68; x65; x61; x64; x65; x72].
Definition v_c21_fields : list (bytes * bytes) :=
  [([x63; x75; x73; x74; x6f; x6d; x2d; x6b; x65; x79], [x63; x75; x73; x74; x6f; x6d; x2d; x68; x65; x61; x64; x65; x72])].

(* C.2.2: :path: /sample/path *)
Definition v_c22_bytes : bytes :=
  [x04; x0c; x2f; x73; x61; x6d; x70; x6c; x65; x2f; x70; x61; x74; x68].
Definition v_c22_fields : list (bytes * bytes) :=
  [([x3a; x70; x61; x74; x68], [x2f; x73; x61; x6d; x70; x6c; x65; x2f; x70; x61; x74; x68])].

(* C.2.3: password: secret *)
Definition v_c23_bytes : bytes :=
  [x10; x08; x70; x61; x73; x73; x77; x6f; x72; x64; x06; x73; x65; x63; x72; x65; x74].
Definition v_c23_fields : list (bytes * bytes) :=
  [([x70; x61; x73; x73; x77; x6f; x72; x64], [x73; x65; x63; x72; x65; x74])].

(* C.2.4: :method: GET *)
Definition v_c24_bytes : bytes :=
  [x82].
Definition v_c24_fields : list (bytes * bytes) :=
  [([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54])].

(* C.3.1: :method: GET  :scheme: http  :path: /  :authority: www.example.com *)
Definition v_c31_bytes : bytes :=
  [x82; x86; x84; x41; x0f; x77; x77; x77; x2e; x65; x78; x61; x6d; x70; x6c; x65; x2e; x63; x6f; x6d].
Definition v_c31_fields : list (bytes * bytes) :=
  [([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54]);
   ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70]);
   ([x3a; x70; x61; x74; x68], [x2f]);
   ([x3a; x61; x75; x74; x68; x6f; x72; x69; x74; x79], [x77; x77; x77; x2e; x65; x78; x61; x6d; x70; x6c; x65; x2e; x63; x6f; x6d])].

(* C.3.2: :method: GET  :scheme: http  :path: /  :authority: www.example.com  cache-control: no-cache *)
Definition v_c32_bytes : bytes :=
  [x82; x86; x84; xbe; x58; x08; x6e; x6f; x2d; x63; x61; x63; x68; x65].
Definition v_c32_fields : list (bytes * bytes) :=
  [([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54]);
   ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70]);
   ([x3a; x70; x61; x74; x68], [x2f]);
   ([x3a; x61; x75; x74; x68; x6f; x72; x69; x74; x79], [x77; x77; x77; x2e; x65; x78; x61; x6d; x70; x6c; x65; x2e; x63; x6f; x6d]);
   ([x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c], [x6e; x6f; x2d; x63; x61; x63; x68; x65])].

(* C.3.3: :method: GET  :scheme: https  :path: /index.html  :authority: www.example.com  custom-key: custom-value *)
Definition v_c33_bytes : bytes :=
  [x82; x87; x85; xbf; x40; x0a; x63; x75; x73; x74; x6f; x6d; x2d; x6b; x65; x79; x0c; x63; x75; x73; x74; x6f; x6d; x2d; x76; x61; x6c; x75; x65].
Definition v_c33_fields : list (bytes * bytes) :=
  [([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54]);
   ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70; x73]);
   ([x3a; x70; x61; x74; x68], [x2f; x69; x6e; x64; x65; x78; x2e; x68; x74; x6d; x6c]);
   ([x3a; x61; x75; x74; x68; x6f; x72; x69; x74; x79], [x77; x77; x77; x2e; x65; x78; x61; x6d; x70; x6c; x65; x2e; x63; x6f; x6d]);
   ([x63; x75; x73; x74; x6f; x6d; x2d; x6b; x65; x79], [x63; x75; x73; x74; x6f; x6d; x2d; x76; x61; x6c; x75; x65])].

(* C.4.1: :method: GET  :scheme: http  :path: /  :authority: www.example.com *)
Definition v_c41_bytes : bytes :=
  [x82; x86; x84; x41; x8c; xf1; xe3; xc2; xe5; xf2; x3a; x6b; xa0; xab; x90; xf4; xff].
Definition v_c41_fields : list (bytes * bytes) :=
  [([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54]);
   ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70]);
   ([x3a; x70; x61; x74; x68], [x2f]);
   ([x3a; x61; x75; x74; x68; x6f; x72; x69; x74; x79], [x77; x77; x77; x2e; x65; x78; x61; x6d; x70; x6c; x65; x2e; x63; x6f; x6d])].

(* C.4.2: :method: GET  :scheme: http  :path: /  :authority: www.example.com  cache-control: no-cache *)
Definition v_c42_bytes : bytes :=
  [x82; x86; x84; xbe; x58; x86; xa8; xeb; x10; x64; x9c; xbf].
Definition v_c42_fields : list (bytes * bytes) :=
  [([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54]);
   ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70]);
   ([x3a; x70; x61; x74; x68], [x2f]);
   ([x3a; x61; x75; x74; x68; x6f; x72; x69; x74; x79], [x77; x77; x77; x2e; x65; x78; x61; x6d; x70; x6c; x65; x2e; x63; x6f; x6d]);
   ([x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c], [x6e; x6f; x2d; x63; x61; x63; x68; x65])].

(* C.4.3: :method: GET  :scheme: https  :path: /index.html  :authority: www.example.com  custom-key: custom-value *)
Definition v_c43_bytes : bytes :=
  [x82; x87; x85; xbf; x40; x88; x25; xa8; x49; xe9; x5b; xa9; x7d; x7f; x89; x25; xa8; x49; xe9; x5b; xb8; xe8; xb4; xbf].
Definition v_c43_fields : list (bytes * bytes) :=
  [([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54]);
   ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70; x73]);
   ([x3a; x70; x61; x74; x68], [x2f; x69; x6e; x64; x65; x78; x2e; x68; x74; x6d; x6c]);
   ([x3a; x61; x75; x74; x68; x6f; x72; x69; x74; x79], [x77; x77; x77; x2e; x65; x78; x61; x6d; x70; x6c; x65; x2e; x63; x6f; x6d]);
   ([x63; x75; x73; x74; x6f; x6d; x2d; x6b; x65; x79], [x63; x75; x73; x74; x6f; x6d; x2d; x76; x61; x6c; x75; x65])].

