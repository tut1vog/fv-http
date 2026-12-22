(** * JD19 (file JDSystem): from one execution to a system that can do it

    A unit is the set of executions a system may have.  A historical claim
    says that the violation can happen: [Can Q U].  The abstract system is a set
    [S] of observations.  [MTSystem] treats "every execution satisfies Q";
    here is the existential reading, on D1.

    - [can_lift]: if the observation is sufficient for [Q] on single
      executions, [Can Q U] is a property of the exact image of [U].
      [MTSystem.obs_syssuff] is the same for the universal reading;
      [MTSystem.syssuff_not_obs]: the converse fails.
    - [can_over]: over any [S] that contains the image, an abstract system without
      a violation has none.  Refinement gives exactly this inclusion.
    - [over_spurious]: the other direction fails for both targets, with a
      sufficient (even injective) observation: the abstract system violates,
      the system does not.  [over_right_iff]: the abstract verdict is right
      exactly when a violation in [S] is matched by one in [U];
      [bad_real]: it is enough that the violating observations in [S] occur.
    - [can_listed]: over a listed unit both targets are decided by a
      closed boolean function.  [can_lpo]: over units given by an
      enumeration, deciding either target is as hard as the limited
      principle of omniscience, although each execution is decided.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import MTSufficiency MTSystem MTEffPres JDDomain.
Import ListNotations.

Definition Can {T} (Q U : T -> Prop) : Prop := exists x, U x /\ Q x.

Section Lift.
  Variables (T O : Type) (W : T -> Prop) (alpha : T -> O) (Q : T -> Prop).

  Theorem can_lift : ObsSufficient T O W alpha Q ->
    exists QO, forall U, (forall x, U x -> W x) -> (Can Q U <-> Can QO (image alpha U)).
  Proof.
    intros (QO & H). exists QO. intros U I. split.
    - intros (x & Ux & Qx). exists (alpha x). split; [exists x; auto|apply H; auto].
    - intros (o & (x & Ux & <-) & Qo). exists x. split; [exact Ux|apply H; auto].
  Qed.

  Variables (QO : O -> Prop) (U : T -> Prop) (S : O -> Prop).
  Hypothesis HQ : forall x, W x -> (Q x <-> QO (alpha x)).
  Hypothesis HU : forall x, U x -> W x.
  Hypothesis HS : forall x, U x -> S (alpha x).

  Theorem can_over : Can Q U -> Can QO S.
  Proof. intros (x & Ux & Qx). exists (alpha x). split; [exact (HS x Ux)|apply HQ; auto]. Qed.

  Corollary over_safe : ~ Can QO S -> ~ Can Q U.
  Proof. intros N C. exact (N (can_over C)). Qed.

  Theorem over_right_iff : (Can Q U <-> Can QO S) <-> (Can QO S -> Can Q U).
  Proof. split; [intros H; exact (proj2 H)|intros H; split; [exact can_over|exact H]]. Qed.

  Theorem bad_real : (forall o, S o -> QO o -> image alpha U o) -> (Can Q U <-> Can QO S).
  Proof.
    intros R. apply over_right_iff. intros (o & So & Qo). destruct (R o So Qo) as (x & Ux & <-).
    exists x. split; [exact Ux|apply HQ; auto].
  Qed.
End Lift.

(** The observation is the whole execution, so nothing is lost on one execution. *)
Theorem over_spurious :
  let U := fun e => e = agree in let S := fun e => e = agree \/ e = split4 in
  (forall e, U e -> Legal e) /\ (forall e, S e -> Legal e) /\ (forall e, U e -> S e) /\
  (~ Can QCross U /\ Can QCross S) /\ (~ Can QEnd U /\ Can QEnd S).
Proof.
  intros U S. destruct ex_legal as (La & _ & Ls & _). destruct agree_free as (Nc & Ne). destruct split_both as (Yc & Ye).
  split; [intros e ->; exact La|]. split; [intros e [->| ->]; assumption|]. split; [left; assumption|].
  split; (split; [intros (e & -> & X); contradiction|exists split4; split; [right; reflexivity|assumption]]).
Qed.

Theorem can_listed (l : list exec) :
  (existsb qcrossb l = true <-> Can QCross (fun e => In e l)) /\ (existsb qendb l = true <-> Can QEnd (fun e => In e l)).
Proof.
  split; rewrite existsb_exists; (split; intros (e & I & H); exists e; (split; [exact I|])).
  - apply qcrossb_spec, H.
  - apply qcrossb_spec, H.
  - apply qendb_spec, H.
  - apply qendb_spec, H.
Qed.

Theorem can_lpo (Q : exec -> Prop) : Q = QCross \/ Q = QEnd ->
  (forall U : nat -> exec, (forall n, Legal (U n)) -> (exists n, Q (U n)) \/ ~ (exists n, Q (U n))) -> LPO.
Proof.
  intros HQ D g. destruct ex_legal as (La & _ & Ls & _).
  assert (E : forall n, Q (if g n then split4 else agree) <-> g n = true).
  { intros n. destruct HQ as [-> | ->]; destruct (g n); split; intros H; try reflexivity; try discriminate;
      first [exact (proj1 split_both)|exact (proj2 split_both)|destruct (proj1 agree_free H)|destruct (proj2 agree_free H)]. }
  destruct (D (fun n => if g n then split4 else agree)) as [(n & H)|N].
  - intros n. destruct (g n); assumption.
  - left. exists n. apply E, H.
  - right. intros (n & G). apply N. exists n. apply E, G.
Qed.
