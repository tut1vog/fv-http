(** * JDC23, JDC27, JDC28 (file JCReady): what a description must agree on, and bounds from evidence

    JDC23, representation faithfulness.  A real reader is any function
    [real] from input to a record of D1 ([RealOk]); a description [r] stands
    for it.  [MarksFaithful r real]: on every input the description gives
    the same starts and message ends.
    - [faithful_enough]: then T1's verdicts on the description are the
      verdicts on the real reader, for every writer and both targets.
    - [faithful_needed]: if the verdicts on [QEnd] agree for every writer,
      the starts and message ends agree on every input where no message
      ends at the last byte.
    So agreement on starts and message ends is sufficient, and necessary
    on inputs where neither record has a message ending at the last byte;
    an unconditional characterisation on all of D1 is open.

    JDC27, JDC28, bounds from evidence.  Evidence admits a set [Poss] of
    systems and does not say which one is real.
    - [epist_fits]: the lower bound is what every admitted system shows, the
      upper bound what some admitted system shows; then every admitted system
      fits ([epist_sound]: T2 is sound whichever is real).
    - [union_lo_unsound]: taking as lower bound what some admitted system
      shows lets T2 say "can happen" when the real system cannot.
    - [epist_gap]: the original [Says] can lose answers: every admitted
      system violates, through different observations, and it is open
      ([gap_ne_yes]: [judge_ne] answers yes there).
    - [family_finer]: the bounds themselves lose information: a family
      where every member violates has bounds that also fit a nonempty
      system that does not, so no rule sound on the bounds says yes.

    No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes MTSystem JDDomain JDProfile JDSystem JCLocal JCBound JCComp.
Import ListNotations.

Definition Real : Type := bytes -> list (nat * nat * nat).
Definition RealOk (real : Real) : Prop := forall s, RChain 0 (real s) /\ Upto (length s) (real s).
Definition realsys (w : list bytes) (real : Real) : exec := Ex (wmsgs 0 w) (real (concat w)).
Definition MarksFaithful (r : rdesc) (real : Real) : Prop := forall s, rmarks r s = marks (real s).

Theorem faithful_enough r real : MarksFaithful r real -> forall w,
  (QCross (sys w r) <-> QCross (realsys w real)) /\ (QEnd (sys w r) <-> QEnd (realsys w real)).
Proof.
  intros F w. assert (E : t1_obs (sys w r) = t1_obs (realsys w real)) by (rewrite t1_derived; unfold t1_obs, realsys; cbn [wr rd]; rewrite F; reflexivity).
  split.
  - rewrite <- (proj1 (t1_exact (sys w r))), <- (proj1 (t1_exact (realsys w real))), E. reflexivity.
  - rewrite <- (proj2 (t1_exact (sys w r))), <- (proj2 (t1_exact (realsys w real))), E. reflexivity.
Qed.

Theorem faithful_needed r real : Valid r -> RealOk real ->
  (forall w, WOk w -> (QEnd (sys w r) <-> QEnd (realsys w real))) ->
  forall s, Short (length s) (run r s) -> Short (length s) (real s) -> rmarks r s = marks (real s).
Proof.
  intros V R H s Sh Sh'. unfold rmarks. destruct (list_eq_dec two_dec (marks (run r s)) (marks (real s))) as [X|N]; [exact X|exfalso].
  destruct (run_chain r s V) as (C & U). destruct (R s) as (C' & U').
  destruct (readers_apart_le _ _ 0 0 0 (length s) (le_n _) (le_n _) C C' U U' Sh Sh' N) as (w & W & L & D).
  destruct (sys_chunk s w r W L) as (X & F). destruct (chunk_spec s w 0 W L) as (Cc & M & _).
  pose proof (H _ F) as K. rewrite X in K. unfold realsys in K. rewrite Cc, M in K. cbn [skipn] in K.
  unfold QEnd in K. cbn [wr rd] in K. unfold Off in D. tauto.
Qed.

Section Epist.
  Context {T O : Type} (W : T -> Prop) (alpha : T -> O) (Q : T -> Prop) (QO : O -> Prop).
  Hypothesis HQ : forall x, W x -> (Q x <-> QO (alpha x)).
  Variable Poss : (T -> Prop) -> Prop.

  Definition lo_of : O -> Prop := fun o => forall U, Poss U -> image alpha U o.
  Definition hi_of : O -> Prop := fun o => exists U, Poss U /\ image alpha U o.

  Theorem epist_fits U : Poss U -> (forall x, U x -> W x) -> Fits W alpha lo_of hi_of U.
  Proof. intros P S. split; [exact S|]. split; [intros o L; exact (L U P)|intros o I; exists U; split; assumption]. Qed.

  Theorem epist_sound U v : Poss U -> (forall x, U x -> W x) -> Says QO lo_of hi_of v -> True_of Q v U.
  Proof. intros P S. apply (t2_sound W alpha Q QO HQ). exact (epist_fits U P S). Qed.
End Epist.

Definition two_sys : (nat -> Prop) -> Prop := fun U => U = (fun t => t = 0) \/ U = (fun t => t = 1).

Theorem union_lo_unsound :
  Says (fun o => o = 0) (hi_of (fun x : nat => x) two_sys) (hi_of (fun x => x) two_sys) Yes /\
  two_sys (fun t => t = 1) /\ ~ Can (fun x => x = 0) (fun t => t = 1).
Proof.
  split; [|split; [right; reflexivity|intros (x & -> & X); discriminate X]].
  exists 0. split; [|reflexivity]. exists (fun t => t = 0). split; [left; reflexivity|exists 0; split; reflexivity].
Qed.

Theorem epist_gap :
  (forall U, two_sys U -> Can (fun _ : nat => True) U) /\
  Says (fun _ => True) (lo_of (fun x : nat => x) two_sys) (hi_of (fun x => x) two_sys) Open.
Proof.
  split.
  - intros U [->| ->]; [exists 0|exists 1]; split; [reflexivity|exact I|reflexivity|exact I].
  - split.
    + intros (o & L & _). destruct (L _ (or_introl eq_refl)) as (a & -> & <-). destruct (L _ (or_intror eq_refl)) as (b & Hb & E).
      cbn in E. congruence.
    + exists 0. split; [|exact I]. exists (fun t => t = 0). split; [left; reflexivity|exists 0; split; reflexivity].
Qed.

(** ** JDC-F05: the gap above is the original [Says]; [judge_ne] closes it,
    but bounds still lose what the family knows

    [gap_ne_yes]: on the example of [epist_gap] (lower bound empty, every
    upper observation violates), [judge_ne] answers [Yes].
    [family_finer]: three systems' worth of observations {0, 1, 2}, target
    "not 2".  The family {0, 2}, {1, 2}: every member violates.  Its
    bounds (lower {2}, upper {0, 1, 2}) also fit the nonempty system {2},
    which does not violate.  So no verdict other than [Open] is right on
    all nonempty systems within the bounds ([RightIn Nonempty]), and
    [judge_ne] answers [Open]: the loss is in passing from the family to
    its bounds, not in the rule. *)
Theorem gap_ne_yes : judge_ne (fun _ : nat => true) [] [0; 1] = Yes.
Proof. reflexivity. Qed.

Definition fam : (nat -> Prop) -> Prop := fun U => U = (fun t => t = 0 \/ t = 2) \/ U = (fun t => t = 1 \/ t = 2).
Definition not2 (x : nat) : Prop := x <> 2.

Theorem family_finer :
  (forall U, fam U -> Can not2 U) /\
  (forall o, lo_of (fun x => x) fam o <-> o = 2) /\
  (forall o, hi_of (fun x => x) fam o <-> o = 0 \/ o = 1 \/ o = 2) /\
  ~ RightIn (fun _ => True) (fun x => x) not2 Nonempty (lo_of (fun x => x) fam) (hi_of (fun x => x) fam) Yes /\
  ~ RightIn (fun _ => True) (fun x => x) not2 Nonempty (lo_of (fun x => x) fam) (hi_of (fun x => x) fam) No /\
  judge_ne (fun x => negb (x =? 2)) [2] [0; 1; 2] = Open.
Proof.
  assert (Lo : forall o, lo_of (fun x => x) fam o <-> o = 2).
  { intros o. split.
    - intros L. destruct (L _ (or_introl eq_refl)) as (a & Ha & <-). destruct (L _ (or_intror eq_refl)) as (b & Hb & E).
      cbn in E. subst b. destruct Ha as [->| ->], Hb as [X|X]; try discriminate X; reflexivity.
    - intros ->. intros U [->| ->]; exists 2; split; [right; reflexivity|reflexivity|right; reflexivity|reflexivity]. }
  assert (Hi : forall o, hi_of (fun x => x) fam o <-> o = 0 \/ o = 1 \/ o = 2).
  { intros o. split.
    - intros (U & [->| ->] & a & Ha & <-); cbn; destruct Ha as [->| ->]; auto.
    - intros [->|[->| ->]].
      + exists (fun t => t = 0 \/ t = 2). split; [left; reflexivity|exists 0; split; [left; reflexivity|reflexivity]].
      + exists (fun t => t = 1 \/ t = 2). split; [right; reflexivity|exists 1; split; [left; reflexivity|reflexivity]].
      + exists (fun t => t = 0 \/ t = 2). split; [left; reflexivity|exists 2; split; [right; reflexivity|reflexivity]]. }
  assert (F : Fits (fun _ => True) (fun x => x) (lo_of (fun x => x) fam) (hi_of (fun x => x) fam) (fun t => t = 2)).
  { split; [intros; exact I|]. split.
    - intros o L. apply Lo in L. subst o. exists 2. split; reflexivity.
    - intros o (t & -> & <-). apply Hi. auto. }
  split; [|split; [exact Lo|split; [exact Hi|split; [|split]]]].
  - intros U [->| ->]; [exists 0|exists 1]; (split; [left; reflexivity|discriminate]).
  - intros R. destruct (R _ (ex_intro _ 2 eq_refl) F) as (x & -> & N). exact (N eq_refl).
  - intros R. apply (R (fun t => t = 0 \/ t = 2)).
    + exists 0. left. reflexivity.
    + split; [intros; exact I|]. split.
      * intros o L. apply Lo in L. subst o. exists 2. split; [right; reflexivity|reflexivity].
      * intros o (t & Ht & <-). apply Hi. destruct Ht as [->| ->]; auto.
    + exists 0. split; [left; reflexivity|discriminate].
  - reflexivity.
Qed.
