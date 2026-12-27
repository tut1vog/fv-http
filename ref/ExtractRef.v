From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlChar Arith.
From FvHttp Require Import RefCore RefTimed RefLife RefStream RefOutbound RefTransport RefClient RefServer RSer HFClientConn HFServerConn.

Extract Inductive nat => "Z.t" ["Z.zero" "Z.succ"]
  "(fun fO fS n -> if Z.sign n <= 0 then fO () else fS (Z.pred n))".
Extract Constant Init.Nat.add => "Z.add".
Extract Constant Init.Nat.mul => "Z.mul".
Extract Constant Init.Nat.sub => "(fun a b -> Z.max Z.zero (Z.sub a b))".
Extract Constant Init.Nat.eqb => "Z.equal".
Extract Constant Init.Nat.leb => "Z.leq".
Extract Constant Init.Nat.ltb => "Z.lt".
(* PeanoNat.Nat re-exports these as separate constants. *)
Extract Constant PeanoNat.Nat.add => "Z.add".
Extract Constant PeanoNat.Nat.mul => "Z.mul".
Extract Constant PeanoNat.Nat.div => "(fun a b -> if Z.equal b Z.zero then Z.zero else Z.div a b)".
Extract Constant PeanoNat.Nat.modulo => "(fun a b -> if Z.equal b Z.zero then a else Z.rem a b)".
Extract Constant PeanoNat.Nat.sub => "(fun a b -> Z.max Z.zero (Z.sub a b))".
Extract Constant PeanoNat.Nat.eqb => "Z.equal".
Extract Constant PeanoNat.Nat.leb => "Z.leq".
Extract Constant PeanoNat.Nat.ltb => "Z.lt".
Extract Inlined Constant Byte.to_nat => "(fun c -> Z.of_int (Char.code c))".
Extract Inlined Constant Byte.of_nat =>
  "(fun n -> if Z.lt n (Z.of_int 256) then Some (Char.chr (Z.to_int n)) else None)".
Extraction Language OCaml.
Set Warnings "-extraction-default-directory".
Extraction "Ref_http.ml" opening run_server paced_client can_pipeline guarded_poll partial_q partial_r build_safe cfresh.
