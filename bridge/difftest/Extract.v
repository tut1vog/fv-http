(** Differential testing of the fv-http nginx models against the fv-nginx
    models (which the VST proofs tie to the C code).  Test harness only. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOcamlZBigInt Arith ZArith.
From FvHttp Require Import NgxReqLine NgxHeaders NgxChunked NgxReq.
From NginxFV Require SpecRequestLine SpecHeader SpecChunked SpecHost.

Extract Inductive nat => "Big_int_Z.big_int" ["Big_int_Z.zero_big_int" "Big_int_Z.succ_big_int"]
  "(fun fO fS n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fS (Big_int_Z.pred_big_int n))".
Extract Constant Init.Nat.add => "Big_int_Z.add_big_int".
Extract Constant Init.Nat.mul => "Big_int_Z.mult_big_int".
Extract Constant Init.Nat.sub => "(fun a b -> Big_int_Z.max_big_int Big_int_Z.zero_big_int (Big_int_Z.sub_big_int a b))".
Extract Constant Init.Nat.eqb => "Big_int_Z.eq_big_int".
Extract Constant Init.Nat.leb => "Big_int_Z.le_big_int".
Extract Constant Init.Nat.ltb => "Big_int_Z.lt_big_int".
Extract Constant PeanoNat.Nat.add => "Big_int_Z.add_big_int".
Extract Constant PeanoNat.Nat.mul => "Big_int_Z.mult_big_int".
Extract Constant PeanoNat.Nat.sub => "(fun a b -> Big_int_Z.max_big_int Big_int_Z.zero_big_int (Big_int_Z.sub_big_int a b))".
Extract Constant PeanoNat.Nat.eqb => "Big_int_Z.eq_big_int".
Extract Constant PeanoNat.Nat.leb => "Big_int_Z.le_big_int".
Extract Constant PeanoNat.Nat.ltb => "Big_int_Z.lt_big_int".
Extract Constant PeanoNat.Nat.lor => "Big_int_Z.or_big_int".
Extract Constant PeanoNat.Nat.div => "(fun a b -> if Big_int_Z.sign_big_int b = 0 then Big_int_Z.zero_big_int else Big_int_Z.div_big_int a b)".
Extract Constant PeanoNat.Nat.modulo => "(fun a b -> if Big_int_Z.sign_big_int b = 0 then a else Big_int_Z.mod_big_int a b)".
Extract Inlined Constant Byte.to_nat => "(fun c -> Big_int_Z.big_int_of_int (Char.code c))".
Extract Inlined Constant Byte.of_nat =>
  "(fun n -> if Big_int_Z.lt_big_int n (Big_int_Z.big_int_of_int 256) then Some (Char.chr (Big_int_Z.int_of_big_int n)) else None)".
Extraction Language OCaml.
Set Warnings "-extraction-default-directory".
Extraction "Bridge_diff.ml" ngx_reqline ngx_headers ngx_chunked validate_host rl_host ngx_req
  SpecRequestLine.parse SpecRequestLine.fresh SpecHeader.parse SpecHeader.fresh
  SpecChunked.chunked SpecHost.host_model.
