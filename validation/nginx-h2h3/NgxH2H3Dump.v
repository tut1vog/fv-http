(** Extraction of nginx's HTTP/2 and HTTP/3 request-section models
    ([NgxH2.ngx_h2_section], [NgxH3.ngx3_section]) and the RFC sides
    ([NgxH2.rfc_rejects], [NgxH3.h3_rejects]) for the measurement against a
    real nginx in validation/nginx-h2h3/.  Not part of the spec. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlChar Arith.
From FvHttp Require Import NgxH2 NgxH3.

Extract Inductive nat => "Z.t" ["Z.zero" "Z.succ"]
  "(fun fO fS n -> if Z.sign n <= 0 then fO () else fS (Z.pred n))".
Extract Constant Init.Nat.add => "Z.add".
Extract Constant Init.Nat.mul => "Z.mul".
Extract Constant Init.Nat.sub => "(fun a b -> Z.max Z.zero (Z.sub a b))".
Extract Constant Init.Nat.eqb => "Z.equal".
Extract Constant Init.Nat.leb => "Z.leq".
Extract Constant Init.Nat.ltb => "Z.lt".
Extract Constant PeanoNat.Nat.add => "Z.add".
Extract Constant PeanoNat.Nat.mul => "Z.mul".
Extract Constant PeanoNat.Nat.sub => "(fun a b -> Z.max Z.zero (Z.sub a b))".
Extract Constant PeanoNat.Nat.eqb => "Z.equal".
Extract Constant PeanoNat.Nat.leb => "Z.leq".
Extract Constant PeanoNat.Nat.ltb => "Z.lt".
Extract Inlined Constant Byte.to_nat => "(fun c -> Z.of_int (Char.code c))".
Extract Inlined Constant Byte.of_nat =>
  "(fun n -> if Z.lt n (Z.of_int 256) then Some (Char.chr (Z.to_int n)) else None)".
Extraction Language OCaml.
Set Warnings "-extraction-default-directory".
Extraction "Ngx_h2h3_dump.ml" ngx_h2_section ngx3_section rfc_rejects h3_rejects.
