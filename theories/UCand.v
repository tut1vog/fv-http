(** * SD-II-V-4: candidates V-C2 and V-C6 (next version only; v0.1 unchanged)

    ** V-C2 (U-I-D1): a boundary conflict that a partial record already settles

    v0.1 judges a take that starts where a recorded write starts and ends
    elsewhere a conflict only when the writer's record is marked complete
    ([UHist1.same_start_viol]).  Writes are sequential, so the recorded write
    is the only one that can start there ([UHist1.seq_same_start]): every
    complete history that keeps the records is a violation
    ([UHist1F.early_ext_all] for [UHist1.o_early]).  The candidate adds that
    clause without asking for a complete record.  It adds Viol verdicts
    only, and each one it adds is forced:

    - [samestart_ext]: every well-formed extension that keeps the records
      and completes the writer's list is a v0.1 violation;
    - [safe_not_samestart]: no v0.1 Safe observation has it, so every Safe
      verdict stays;
    - [early_violD]: [UHist1.o_early] (Gap for v0.1) becomes Viol.

    ** V-C6 (O-RT-4): a request the proxy received whole and gave up

    v0.1 asks of every request the proxy read on hop A that it was
    forwarded or answered locally ([XTwo.TComplete]).  After a stream reset
    the proxy may lawfully do neither.  The candidate adds a third way, and
    the negative control asked for: the exchange's record on hop A says it
    was aborted (by either side), and nothing was done with it, no
    forwarding recorded (the forwarding list being complete) and no
    response written for it on hop A.  A declared abandonment cannot hide a
    forwarding or a response that happened.  Conflicts are unchanged.

    - [tsafe_tsafeR], [tviol_not_safeR]: every v0.1 Safe stays, no Viol
      becomes Safe;
    - [abandonedR_control]: an exchange that was forwarded, or answered,
      cannot use the new way. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import XOne XOneH1B XTwo UHist1 UHist1F.
Import ListNotations.

(** ** V-C2 *)
Definition SameStartD (o : hobs) : Prop :=
  exists y x, In y (bw (hq o)) /\ In x (br (hq o)) /\ fst (bsp x) = fst (bsp y) /\ snd (bsp x) <> snd (bsp y).

Definition HViolD (o : hobs) : Prop := HWF o /\ (HConflict o \/ SameStartD o).
Definition HSafeD (o : hobs) : Prop := HWF o /\ ~ HConflict o /\ ~ SameStartD o /\ HComplete o.

Theorem viol_violD o : HViol o -> HViolD o.
Proof. intros (W & C). exact (conj W (or_introl C)). Qed.

Theorem samestart_ext o o' : SameStartD o -> Ext o o' -> HWF o' -> HViol o'.
Proof.
  intros (y & x & Y & X & F & D) (R & _ & I & C & _) W. apply (same_start_viol o' x y W C (I y Y)); [|exact F|exact D].
  rewrite R. exact X.
Qed.

Theorem safe_not_samestart o : HSafe o -> ~ SameStartD o.
Proof.
  intros S (y & x & Y & X & F & D). destruct S as (W & N & (E & _)). destruct E as (_ & (C & _) & _).
  destruct (same_start_viol o x y W C Y X F D) as (_ & V). exact (N V).
Qed.

Theorem safe_safeD o : HSafe o <-> HSafeD o.
Proof.
  split; [intros S; pose proof (safe_not_samestart o S) as Q; destruct S as (W & N & C); exact (conj W (conj N (conj Q C)))|].
  intros (W & N & _ & C). exact (conj W (conj N C)).
Qed.

Theorem early_violD : HGap o_early /\ HViolD o_early.
Proof.
  destruct early_gap as (G & (y & x & Y & X & F & L)). split; [exact G|]. destruct G as (W & _).
  split; [exact W|right]. exists y, x. split; [exact Y|split; [exact X|split; [exact F|lia]]].
Qed.

(** ** V-C6 *)
Section Abandon.
  Context {HA HB VA VB : Type} (J : judge HA HB VA VB).
  Local Notation two := (two HA HB).

  Definition AbandonedReq (t : two) (kA : nat) : Prop :=
    (lookup (sq (oa J t)) kA = Some Aborted \/ lookup (cq (oa J t)) kA = Some Aborted) /\
    fqc t = true /\ (forall kB, ~ In (kA, kB) (fq t)) /\
    (forall y, In y (w (rsp (oa J t))) -> wk y <> Some kA).

  Definition TCompleteR (t : two) : Prop :=
    pcomp (PA J) (ta t) /\ pcomp (PB J) (tb t) /\ fqc t = true /\ frc t = true /\
    (forall y, In y (w (rsp (oa J t))) -> exists s, In (wi y, s) (fr t)) /\
    (forall kA, In kA (rkeys (rqs (oa J t))) ->
       (exists kB, In (kA, kB) (fq t)) \/
       (exists y, In y (w (rsp (oa J t))) /\ wk y = Some kA /\ In (wi y, Local) (fr t) /\ finalA J (wv y) = true) \/
       AbandonedReq t kA) /\
    ~ ExpectOpen J t /\
    (forall x, In x (r (rsp (ob J t))) -> finalB J (rv x) = true -> Disposed J t x).

  Definition TSafeR (t : two) : Prop := TWF J t /\ ~ TConflict J t /\ TCompleteR t.

  Theorem tsafe_tsafeR t : TSafe J t -> TSafeR t.
  Proof.
    intros (W & N & (A & B & C & D & E & F & G & H)). split; [exact W|split; [exact N|]].
    refine (conj A (conj B (conj C (conj D (conj E (conj _ (conj G H))))))).
    intros kA K. destruct (F kA K) as [X|X]; [left; exact X|right; left; exact X].
  Qed.

  Theorem tviol_not_safeR t : TViol J t -> ~ TSafeR t.
  Proof. intros (_ & C) (_ & N & _). exact (N C). Qed.

  Theorem abandonedR_control t kA :
    ((exists kB, In (kA, kB) (fq t)) \/ (exists y, In y (w (rsp (oa J t))) /\ wk y = Some kA)) -> ~ AbandonedReq t kA.
  Proof.
    intros [(kB & I)|(y & Y & K)] (_ & _ & N & M); [exact (N kB I)|exact (M y Y K)].
  Qed.

End Abandon.
