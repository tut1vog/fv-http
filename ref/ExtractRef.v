From Stdlib Require Import ZArith Extraction ExtrOcamlBasic ExtrOcamlChar Arith.
From FvHttp Require Abnf RefMatch.
From FvHttp Require Import RefDesk RefH3Dynamic RefH3Run RefH3Fault RefH2Run RefRelay RefUser RefBridgeWire RefH2 RefH3 RefProxy RefCore RefTimed RefLife RefStream RefOutbound RefTransport RefClient RefServer RSer HFClientConn HFServerConn.


Extract Inductive nat => "Ref_nat.t" ["Ref_nat.zero" "Ref_nat.succ"]
  "(fun fO fS n -> if Ref_nat.sign n <= 0 then fO () else fS (Ref_nat.pred n))".
Extract Constant Init.Nat.add => "Ref_nat.add".
Extract Constant Init.Nat.mul => "Ref_nat.mul".
Extract Constant Init.Nat.sub => "(fun a b -> Ref_nat.max Ref_nat.zero (Ref_nat.sub a b))".
Extract Constant Init.Nat.eqb => "Ref_nat.equal".
Extract Constant Init.Nat.leb => "Ref_nat.leq".
Extract Constant Init.Nat.ltb => "Ref_nat.lt".
(* PeanoNat.Nat re-exports these as separate constants. *)
Extract Constant PeanoNat.Nat.add => "Ref_nat.add".
Extract Constant PeanoNat.Nat.mul => "Ref_nat.mul".
Extract Constant PeanoNat.Nat.div => "(fun a b -> if Ref_nat.equal b Ref_nat.zero then Ref_nat.zero else Ref_nat.div a b)".
Extract Constant PeanoNat.Nat.modulo => "(fun a b -> if Ref_nat.equal b Ref_nat.zero then a else Ref_nat.rem a b)".
Extract Constant PeanoNat.Nat.sub => "(fun a b -> Ref_nat.max Ref_nat.zero (Ref_nat.sub a b))".
Extract Constant PeanoNat.Nat.eqb => "Ref_nat.equal".
Extract Constant PeanoNat.Nat.leb => "Ref_nat.leq".
Extract Constant PeanoNat.Nat.ltb => "Ref_nat.lt".
Extract Inlined Constant Byte.to_nat => "(fun c -> Ref_nat.of_int (Char.code c))".
Extract Inlined Constant Byte.of_nat =>
  "(fun n -> if Ref_nat.lt n (Ref_nat.of_int 256) then Some (Char.chr (Ref_nat.to_int n)) else None)".
(* Avoid unary recursion on large frame lengths, flow windows and
   decimal constants. Positive.of_succ_nat n represents n+1. *)
Extract Constant Init.Nat.tail_mul => "Ref_nat.mul".
Extract Constant PeanoNat.Nat.max => "Ref_nat.max".
Extract Constant PeanoNat.Nat.min => "Ref_nat.min".
Extract Constant PeanoNat.Nat.even => "Ref_nat.is_even".
Extract Constant Pos.of_succ_nat =>
  "(let rec pos x = if Ref_nat.equal x Ref_nat.one then XH else
     let q = pos (Ref_nat.shift_right x 1) in
     if Ref_nat.is_odd x then XI q else XO q in fun n -> pos (Ref_nat.succ n))".
Extraction Language OCaml.
Set Warnings "-extraction-default-directory".
(* RefMatch.quick_ok: quick is Abnf.matchb, in time linear in the word. *)
Extraction "Ref_match.ml" RefMatch.quick.
Extract Inductive Abnf.rule => "Ref_match.rule"
  ["Ref_match.REps" "Ref_match.RRange" "Ref_match.RSeq" "Ref_match.RAlt" "Ref_match.RStar"].
Extract Constant Abnf.matchb => "Ref_match.quick".
Extraction "Ref_http.ml" bridge_request_as bridge_response relay_open relay_next relay_did desk_open desk_decide desk_next desk_did desk_shown user_session user_next user_did arriving mux_server mux_client mux_next mux_did mux_shown reason_code blame conn3_server conn3_client conn3_did blame3 dyn3_server dyn3_client dyn3_did.
