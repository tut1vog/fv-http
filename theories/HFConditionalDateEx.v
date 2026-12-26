(** One second beyond the fiftieth anniversary. Use symbolic seconds
    throughout so that a unary timestamp never has to be computed. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes HFUri Grammar Spec Conditional HFContext HFConditional
  HFFieldPolicyDate HFConditionalDate.
Import ListNotations String.StringSyntax.

Definition clock := mkCivil 2025 1 1 0 0 0.
Definition obsolete := B "Wednesday, 01-Jan-75 00:00:01 GMT".
Definition past := mkCivil 1975 1 1 0 0 1.
Definition future := mkCivil 2075 1 1 0 0 1.

Example split_year :
  ReadDate clock obsolete = Some past /\
  http_date_civil 2025 obsolete = Some future /\
  ReadDate (mkCivil 2025 1 1 0 0 1) obsolete = Some future.
Proof. repeat split; reflexivity. Qed.

Lemma days_increase a b : a < b -> days_before_year a < days_before_year b.
Proof.
  intros H. induction H.
  - cbn [days_before_year]. destruct (leap a); lia.
  - cbn [days_before_year]. lia.
Qed.

Definition stamp y := to_seconds (mkCivil y 1 1 0 0 1).
Lemma stamp_increase a b : a < b -> stamp a < stamp b.
Proof.
  intros H. unfold stamp, to_seconds.
  cbn [c_year c_month c_day c_hour c_min c_sec days_before_month].
  repeat apply Nat.add_lt_mono_r.
  apply Nat.mul_lt_mono_pos_r; [apply Nat.lt_0_succ|].
  repeat apply Nat.add_lt_mono_r. apply days_increase. exact H.
Qed.

Definition query n := mkRequest s_GET (B "/") (1,1) [(n,obsolete)] [] [].
Definition partial := mkRequest s_GET (B "/") (1,1)
  [(s_if_range,obsolete);(s_range,B "bytes=0-1")] [] [].

Section Witness.
Variable b : resp.
Definition origin t := origin_ctx 2025 200 (mkRep true None (Some t) true) false true b [].

Theorem modified_change lm :
  to_seconds past < lm -> lm <= to_seconds future ->
  Prec Should (origin lm) (query s_if_modified_since) S1 VNotModified /\
  admitted clock Should (origin lm) (query s_if_modified_since) (VGo false).
Proof.
  intros P F. apply Nat.leb_gt in P. apply Nat.leb_le in F.
  split.
  - apply prec_should_iff.
    change (VNotModified = if lm <=? to_seconds future then VNotModified else VGo false).
    rewrite F. reflexivity.
  - split; [reflexivity|]. split; [repeat split; reflexivity|].
    apply strict_order.
    change (VGo false = if lm <=? to_seconds past then VNotModified else VGo false).
    rewrite P. reflexivity.
Qed.

Theorem unmodified_change lm :
  to_seconds past < lm -> lm <= to_seconds future ->
  Prec Should (origin lm) (query s_if_unmodified_since) S1 (VGo false) /\
  admitted clock Should (origin lm) (query s_if_unmodified_since) (VFail true).
Proof.
  intros P F. apply Nat.ltb_lt in P. apply Nat.ltb_ge in F.
  split.
  - apply prec_should_iff.
    change (VGo false = if to_seconds future <? lm then VFail true else VGo false).
    rewrite F. reflexivity.
  - split; [reflexivity|]. split; [repeat split; reflexivity|].
    apply strict_order.
    change (VFail true = if to_seconds past <? lm then VFail true else VGo false).
    rewrite P. reflexivity.
Qed.

Example different_verdict :
  exists x q, Prec Should x q S1 VNotModified /\
              admitted clock Should x q (VGo false) /\
              ~ PrecAt clock Should x q VNotModified.
Proof.
  assert (P : to_seconds past < stamp 2000) by (apply (stamp_increase 1975 2000); apply Nat.ltb_lt; reflexivity).
  assert (F : stamp 2000 <= to_seconds future) by (apply Nat.lt_le_incl, (stamp_increase 2000 2075); apply Nat.ltb_lt; reflexivity).
  destruct (modified_change _ P F) as [A B0].
  exists (origin (stamp 2000)), (query s_if_modified_since).
  split; [exact A|]. split; [exact B0|].
  destruct B0 as [_ [_ D]]. rewrite strict_order in D |- *. congruence.
Qed.

Lemma range_comparison lm :
  Prec Should (origin lm) partial S1 (VGo (lm =? to_seconds future)) /\
  admitted clock Should (origin lm) partial (VGo (lm =? to_seconds past)).
Proof.
  split; [apply prec_should_iff; reflexivity|].
  split; [reflexivity|]. split; [repeat split; reflexivity|]. apply strict_order. reflexivity.
Qed.

Example range_change :
  Prec Should (origin (to_seconds past)) partial S1 (VGo false) /\
  admitted clock Should (origin (to_seconds past)) partial (VGo true).
Proof.
  assert (N : to_seconds past <> to_seconds future) by
    (apply Nat.lt_neq, (stamp_increase 1975 2075); apply Nat.ltb_lt; reflexivity).
  apply Nat.eqb_neq in N.
  pose proof (range_comparison (to_seconds past)) as R.
  rewrite N, Nat.eqb_refl in R. exact R.
Qed.
End Witness.
