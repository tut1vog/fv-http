(** * [ngx_atoof] on a decimal length

    The converse of [NgxReq.atoof_spec]: digits whose value fits in 63 bits
    are read as that value.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes.
From FvHttp Require NgxReqLine NgxReq.
Import ListNotations.

Definition digits (u : bytes) : Prop := Forall (fun b => NgxReqLine.is_digit b = true) u.
Definition dstep (a : nat) (b : byte) : nat := a * 10 + (bnat b - 48).

Lemma fold_ge u : forall a, a <= fold_left dstep u a.
Proof. induction u as [|b u IH]; intros a; [apply le_n|]. cbn [fold_left]. etransitivity; [|apply IH]. unfold dstep. lia. Qed.

Lemma atoof_go_ok u : digits u -> forall acc,
  (N.of_nat (fold_left dstep u (N.to_nat acc)) <= NgxReq.max_off)%N ->
  NgxReq.atoof_go acc u = Some (N.of_nat (fold_left dstep u (N.to_nat acc))).
Proof.
  induction 1 as [|b u Hb _ IH]; intros acc L; [cbn; rewrite N2Nat.id; reflexivity|].
  cbn [NgxReq.atoof_go fold_left] in *. rewrite Hb. cbn [negb]. cbv zeta.
  assert (E : dstep (N.to_nat acc) b = N.to_nat (acc * 10 + N.of_nat (bnat b - 48))) by (unfold dstep; lia).
  rewrite E in L |- *. pose proof (fold_ge u (N.to_nat (acc * 10 + N.of_nat (bnat b - 48)))) as G.
  replace (NgxReq.max_off <? acc * 10 + N.of_nat (bnat b - 48))%N with false by (symmetry; apply N.ltb_ge; lia).
  apply IH. exact L.
Qed.

Lemma atoof_ok v n : v <> [] -> digits v -> decimal_value v = n -> (N.of_nat n < 2 ^ 63)%N -> NgxReq.atoof v = Some (N.of_nat n).
Proof.
  intros N D <- L. unfold NgxReq.atoof. destruct v as [|b v]; [contradiction N; reflexivity|].
  apply (atoof_go_ok _ D 0%N). change (N.of_nat (decimal_value (b :: v)) <= NgxReq.max_off)%N.
  unfold NgxReq.max_off. change (2 ^ 63)%N with 9223372036854775808%N in L. lia.
Qed.
