(** * MT20 (file MTRepresentation): the representation theorem

    [representation]: let [S] be a set of domain implementations that
    meets every [ICE] class.  A Profile space is expressive exactly when
    some security relation covers [S]; the relation need not mention any
    implementation outside [S].  Together with MT14 a total security
    relation separates classes ([class_separation], [class_bound]); it
    induces a well-defined injective map of quotients [I/ICE → P/PCE]
    only when it is also onto the profile domain
    ([MTCharacterization.quot_corr]; without Onto,
    [MTCharacterization.eqpres_needs_onto]).  Expressiveness is a
    class-separating, context-exact relation, checkable on
    representatives; it is a quotient embedding under Onto.  The limits are proved in MTCharacterization and
    MTMinimal: pointwise equivalence is not enough ([pointwise_not_global]),
    nor is the class count ([count_not_sufficient]).

    Toy applications:
    - [toy_buf_ice]: in [toyU] the buffer size is invisible to contexts,
      each [ICE] class has a buffer-0 member; [toy_reps_expressive]
      obtains expressiveness from a relation defined on buffer-0
      implementations only;
    - MT19 [fine_not_expressive]: once the observation keeps the buffer
      ([toy_fine]), the bare-pick profiles are expressive for no
      observation map; [toy_coarse_obs]: the observation of [toyU] is the
      fine observation with buffers forgotten. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import MTUniverse MTSemantics MTContext MTExpressiveness MTEquivalence
  MTCharacterization MTToy.
Import ListNotations.

Section Representation.
  Variables (U : Universe) (PS : ProfileSpace U).

  Theorem secrel_sub (R R' : Corr U PS) : (forall i p, R' i p -> R i p) -> SecRel R -> SecRel R'.
  Proof.
    intros H (DP & X). split; [intros i p Rp; exact (DP i p (H i p Rp))|].
    intros C cs ps e L F. apply (X C cs ps e L). eapply Forall2_impl; [exact H|exact F].
  Qed.

  Theorem representation (S : Impl U -> Prop) :
    (forall i, InDom U i -> exists s, S s /\ ICE i s) -> (forall s, S s -> InDom U s) ->
    (Expressive (PS := PS) <-> exists R : Corr U PS, SecRel R /\ forall s, S s -> exists p, R s p).
  Proof.
    intros Rep SD. split.
    - intros (R & T & Sr). exists R. split; [exact Sr|]. intros s Ss. exact (T s (SD s Ss)).
    - intros (R & Sr & TS). exact (expressive_from_reps U PS S R Rep Sr TS).
  Qed.

  (** The relation can be taken to live on [S] alone. *)
  Theorem representation_on (S : Impl U -> Prop) :
    (forall i, InDom U i -> exists s, S s /\ ICE i s) -> (forall s, S s -> InDom U s) ->
    Expressive (PS := PS) -> exists R : Corr U PS, SecRel R /\ (forall s, S s -> exists p, R s p) /\
      (forall i p, R i p -> S i).
  Proof.
    intros Rep SD E. destruct (proj1 (representation S Rep SD) E) as (R & Sr & TS).
    exists (fun i p => S i /\ R i p). split; [|split].
    - apply (secrel_sub R); [intros i p (_ & H); exact H|exact Sr].
    - intros s Ss. destruct (TS s Ss) as (p & Rp). exists p. auto.
    - intros i p (H & _). exact H.
  Qed.
End Representation.

(** ** Toy: buffers are invisible to contexts *)
Theorem toy_buf_ice b k : ICE (U := toyU) (TI b k) (TI b 0).
Proof.
  split; [exact Logic.I|split; [exact Logic.I|]]. intros C l r e _ o.
  split; intros (t & T & <-); cbn in T; subst t.
  - exists (itable (l ++ TI b 0 :: r) e). split; [reflexivity|]. rewrite !obs_table. f_equal. rewrite !map_app. reflexivity.
  - exists (itable (l ++ TI b k :: r) e). split; [reflexivity|]. rewrite !obs_table. f_equal. rewrite !map_app. reflexivity.
Qed.

Theorem toy_reps_expressive : Expressive (PS := toyP).
Proof.
  apply (representation toyU toyP (fun i => buf i = 0)).
  - intros [b k] _. exists (TI b 0). split; [reflexivity|apply toy_buf_ice].
  - intros; exact Logic.I.
  - exists (fun i p => buf i = 0 /\ p = pick i). split.
    + apply (secrel_sub toyU toyP (fun i p => p = pick i)); [intros i p (_ & H); exact H|exact toy_secrel].
    + intros s Ss. exists (pick s). auto.
Qed.

(** ** MT19: observing the buffer *)
Definition toy_fine : Universe := {|
  Impl := timpl; InDom := fun _ => True;
  Env := list bool; EnvOK := fun _ => True;
  Ctx := nat; arity := fun n => n; LegalCtx := fun _ => True;
  ITr := list (list (bool * nat)); IExec := fun _ cs e t => t = itable cs e;
  Ob := list (list (bool * nat)); obsI := fun t => t;
  Crit := fun o => toy_crit (map (map fst) o)
|}.

Definition tfine (ob : list (list bool) -> list (list (bool * nat))) : ProfileSpace toy_fine :=
  Build_ProfileSpace toy_fine bool (fun _ => True) (list (list bool)) (fun _ ps e t => t = ptable ps e) ob.

Theorem toy_coarse_obs t : obsI toyU t = map (map fst) (obsI toy_fine t).
Proof. reflexivity. Qed.

Theorem fine_not_expressive ob : ~ Expressive (PS := tfine ob).
Proof.
  intros (R & T & _ & X).
  assert (Key : forall k, exists p, ob [[true]] = [[(true, k)]] /\ R (TI true k) p).
  { intros k. destruct (T (TI true k) Logic.I) as (p & Rp). exists p. split; [|exact Rp].
    assert (L : @LegalI toy_fine 1 [TI true k] [false]).
    { refine (conj Logic.I (conj (le_n _) (conj eq_refl (conj _ Logic.I)))). repeat constructor. }
    assert (I : IObs (U := toy_fine) 1 [TI true k] [false] [[(true, k)]]) by (exists [[(true, k)]]; split; reflexivity).
    destruct (proj1 (X 1 [TI true k] [p] [false] L (Forall2_cons _ _ Rp (Forall2_nil _)) _) I) as (u & U & E).
    cbn in U. subst u. unfold ptable in E. cbn in E. exact E. }
  destruct (Key 0) as (_ & E0 & _). destruct (Key 1) as (_ & E1 & _). rewrite E0 in E1. discriminate E1.
Qed.

Theorem refinement_tradeoff :
  Expressive (PS := toyP) /\ (forall ob, ~ Expressive (PS := tfine ob)).
Proof. split; [exact toy_expressive|exact fine_not_expressive]. Qed.
