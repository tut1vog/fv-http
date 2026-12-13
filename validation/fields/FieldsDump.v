(** Extraction of the recipient-side field parsers of the S4/caching part
    (HTTP-date, entity tags, Range, Content-Range, Cache-Control,
    delta-seconds) for validation/fields/fields_check.py.  Not part of the
    spec. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlChar Arith.
From FvHttp Require Import Conditional Range Cache.

Extract Inductive nat => "Z.t" ["Z.zero" "Z.succ"]
  "(fun fO fS n -> if Z.sign n <= 0 then fO () else fS (Z.pred n))".
Extract Constant Init.Nat.add => "Z.add".
Extract Constant Init.Nat.mul => "Z.mul".
Extract Constant Init.Nat.sub => "(fun a b -> Z.max Z.zero (Z.sub a b))".
Extract Constant Init.Nat.eqb => "Z.equal".
Extract Constant Init.Nat.leb => "Z.leq".
Extract Constant Init.Nat.ltb => "Z.lt".
Extract Constant Init.Nat.pow => "(fun a b -> Z.pow a (Z.to_int b))".
Extract Constant Init.Nat.div => "(fun a b -> if Z.sign b = 0 then Z.zero else Z.div a b)".
Extract Constant Init.Nat.modulo => "(fun a b -> if Z.sign b = 0 then a else Z.rem a b)".
Extract Constant PeanoNat.Nat.add => "Z.add".
Extract Constant PeanoNat.Nat.mul => "Z.mul".
Extract Constant PeanoNat.Nat.sub => "(fun a b -> Z.max Z.zero (Z.sub a b))".
Extract Constant PeanoNat.Nat.eqb => "Z.equal".
Extract Constant PeanoNat.Nat.leb => "Z.leq".
Extract Constant PeanoNat.Nat.ltb => "Z.lt".
Extract Constant PeanoNat.Nat.pow => "(fun a b -> Z.pow a (Z.to_int b))".
Extract Constant PeanoNat.Nat.div => "(fun a b -> if Z.sign b = 0 then Z.zero else Z.div a b)".
Extract Constant PeanoNat.Nat.modulo => "(fun a b -> if Z.sign b = 0 then a else Z.rem a b)".
Extract Inlined Constant Byte.to_nat => "(fun c -> Z.of_int (Char.code c))".
Extract Inlined Constant Byte.of_nat =>
  "(fun n -> if Z.lt n (Z.of_int 256) then Some (Char.chr (Z.to_int n)) else None)".
Extraction Language OCaml.
Set Warnings "-extraction-default-directory".
Extraction "Fields_dump.ml" http_date etag_list parse_ranges parse_content_range cc delta.
