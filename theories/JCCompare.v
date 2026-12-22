(** * JDC02, JDC05, JDC06, JDC09, JDC10 (file JCCompare): T0 and T1 on one interface

    Two candidates are compared on what both can be asked about.  The
    interface is a connection of [JDProfile.conn]: the chunks written, the
    outcomes of the reads, the message ends of the reader; [conn_exec]
    reads it as an execution of D1.

    - [t0]: Profile v3's observation IF-2 ([obs_pair]) with the SD v1.0
      verdict on the carrier it gives.  SD v1.0 has one verdict, so it is
      the answer to both targets.
    - [t1]: the observation [JCLocal.t1_obs] of the execution, one boolean
      function per target.

    On the whole of [CReach]
    - [t1_right]: T1 is right on both targets;
    - [info_inc]: the observations are incomparable: T0 keeps bytes and
      requests, T1 the reader's message ends;
    - [targets_strict]: for the two targets T1 is strictly better:
      T1 suffices for both, T0 for neither.
    - [other_inc]: with a property of the bytes in the family, they are
      incomparable also as to properties.
    Where message ends are consumption ends ([Exact])
    - [info_lt]: T1 keeps strictly less than T0;
    - [targets_eq]: both suffice for both targets;
    - [t0_cross], [t0_not_end]: T0's verdict is right on [QCross] and wrong
      on [QEnd].

    So "simpler" and "stronger" change with the domain, and neither statement
    says how a reader's message ends are obtained: T1 asks for them, it does
    not produce them.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Coverage ParserSpace PrefixSufficient P3Core P3Embed P3Inc PSRealize MTSufficiency MTSDCarrier
  JDDomain JDCarrier JDProfile JCOrder JCLocal JCBound.
Import ListNotations.

Inductive target := CROSS | END.
Definition Goal_of (q : target) (x : conn) : Prop := match q with CROSS => QCross (conn_exec x) | END => QEnd (conn_exec x) end.
Definition Targets (Q : conn -> Prop) : Prop := exists q, Q = Goal_of q.
Definition CExact (x : conn) : Prop := CReach x /\ Exact x.

Definition see1 (x : conn) := t1_obs (conn_exec x).

Definition t0 : @Cand conn target := @Build_Cand conn target _ obs_pair (fun _ o => ~ SDsafe (sd_hop (pair_exec o))).
Definition t1 : @Cand conn target := @Build_Cand conn target _ see1 (fun q o => match q with CROSS => t1_cross o = true | END => t1_end o = true end).

Theorem t1_right q : Right CReach Goal_of t1 q.
Proof. intros x _. symmetry. destruct q; apply (t1_exact (conn_exec x)). Qed.

(** ** Witnesses *)
Definition second_byte : conn := Cn [[by2]; [by2]] [OAccept q0 [by2] false; OAccept q0 [] false; ONeedMore] [1; 2].
Definition half_close : conn := Cn [[by1; by1]] [OAccept q0 [by1] true] [1].
Definition half : parser := fun x => match x with [_; b] => OAccept q0 [b] true | _ => ONeedMore end.

Lemma two_chunks_in : CExact two_chunks.
Proof. split; [apply reach_one; [reflexivity|legal]|reflexivity]. Qed.

Lemma second_in : CExact second_byte.
Proof.
  split; [|reflexivity]. split; [|split; [reflexivity|legal]]. exists (of_parser one_by_one). split; [exact one_suffix|]. apply of_parser_obs.
  eapply CCont; [reflexivity|]. eapply CCont; [reflexivity|]. apply CEnd. reflexivity.
Qed.

Lemma half_in : CExact half_close.
Proof.
  split; [|reflexivity]. split; [|split; [reflexivity|legal]]. exists (of_parser half). split; [|apply of_parser_obs, CEnd; reflexivity].
  apply suffix_isuffix. intros [|a [|b [|c x]]] r rest k E; try discriminate E. injection E as _ <- _. exists [a]. reflexivity.
Qed.

(** T1 merges two connections with different bytes. *)
Lemma t1_drops_bytes : see1 two_chunks = see1 second_byte /\ obs_pair two_chunks <> obs_pair second_byte.
Proof. split; [reflexivity|discriminate]. Qed.

(** ** The whole interface *)
Theorem info_inc : InfoInc CReach obs_pair see1.
Proof.
  split; intros F.
  - assert (A : CReach stops_at_1) by (apply reach_close; legal). assert (B : CReach takes_both) by (apply reach_close; legal).
    discriminate (F _ _ A B eq_refl).
  - exact (proj2 t1_drops_bytes (F _ _ (proj1 two_chunks_in) (proj1 second_in) (proj1 t1_drops_bytes))).
Qed.

Lemma t1_suff W q : (forall x, W x -> CReach x) -> ObsSufficient conn _ W see1 (Goal_of q).
Proof. intros I. exists (c_says _ t1 q). intros x Wx. exact (t1_right q x (I x Wx)). Qed.

Theorem targets_strict : PropLe CReach Targets obs_pair see1 /\ (forall q, ~ ObsSufficient conn _ CReach obs_pair (Goal_of q)) /\ ~ PropLe CReach Targets see1 obs_pair.
Proof.
  assert (N : forall q, ~ ObsSufficient conn _ CReach obs_pair (Goal_of q)) by (intros []; apply split_insufficient).
  split; [intros Q (q & ->) _; apply t1_suff; auto|]. split; [exact N|].
  intros H. apply (N CROSS), (H (Goal_of CROSS) (ex_intro _ CROSS eq_refl)), t1_suff. auto.
Qed.

Definition starts_with (b : byte) (x : conn) : Prop := exists s, concat (c_ws x) = b :: s.

Theorem other_inc : let Qf := fun Q => Targets Q \/ Q = starts_with by1 in
  ~ PropLe CReach Qf obs_pair see1 /\ ~ PropLe CReach Qf see1 obs_pair.
Proof.
  intros Qf. split; intros H.
  - assert (S : ObsSufficient conn _ CReach obs_pair (starts_with by1)).
    { exists (fun o => exists s, concat (fst o) = by1 :: s). intros x _. reflexivity. }
    apply (H _ (or_intror eq_refl)) in S. apply obs_sufficient_iff in S.
    destruct (proj1 (S _ _ (proj1 two_chunks_in) (proj1 second_in) (proj1 t1_drops_bytes)) (ex_intro _ [by1] eq_refl)) as (s & E). discriminate E.
  - apply (proj1 split_insufficient). apply (H (Goal_of CROSS)); [left; exists CROSS; reflexivity|]. apply (t1_suff CReach CROSS). auto.
Qed.

(** ** Message ends that are consumption ends *)
Lemma exact_exec x : Exact x -> pair_exec (obs_pair x) = conn_exec x.
Proof. destruct x as [ws os me]. unfold Exact. cbn. intros ->. reflexivity. Qed.

Theorem info_lt : InfoLt CExact see1 obs_pair.
Proof.
  split.
  - intros x y (_ & Ex) (_ & Ey) E. unfold see1. rewrite <- (exact_exec x Ex), <- (exact_exec y Ey), E. reflexivity.
  - intros F. exact (proj2 t1_drops_bytes (F _ _ two_chunks_in second_in (proj1 t1_drops_bytes))).
Qed.

Theorem targets_eq q : ObsSufficient conn _ CExact obs_pair (Goal_of q) /\ ObsSufficient conn _ CExact see1 (Goal_of q).
Proof. split; [destruct q; apply split_sufficient|apply t1_suff; intros x H; exact (proj1 H)]. Qed.

Theorem t0_cross : Right CExact Goal_of t0 CROSS.
Proof.
  intros x (R & E). cbn [c_see c_says t0 Goal_of]. rewrite (exact_exec x E), (cross_sd _ (proj2 (proj2 R))).
  destruct (qcross_dec (conn_exec x)); tauto.
Qed.

Theorem t0_not_end : ~ Right CExact Goal_of t0 END.
Proof.
  intros R. pose proof (R half_close half_in) as H. cbn [c_see c_says t0 Goal_of] in H.
  rewrite (exact_exec _ (proj2 half_in)), (cross_sd _ (proj2 (proj2 (proj1 half_in)))) in H.
  assert (Y : QEnd (conn_exec half_close)) by byb. assert (N : ~ QCross (conn_exec half_close)) by byb. tauto.
Qed.
