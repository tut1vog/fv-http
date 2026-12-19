(** * ES42-ES47 (file ESRetry): logical requests, attempts, commits, and retry authorization

    An abstract model, without connections, pools or scheduling: what is
    modelled is identity and policy.

    ES42, three identities:
    - a logical request is a position [l] in the front's commit list
      [rc] (the content [nth l rc] is data, not identity: two logical
      requests may carry the same content);
    - an attempt is a position [i] in the attempt table [ra]; its record
      says which logical request it forwards ([a_lid]), whether it is the
      first forwarding or a retry ([a_kind]), its completion state
      ([a_st], the [rstat] of ES34), and whether the back end of its
      connection has stopped reading ([a_rcl]);
    - a back-end commit is a position [c] in [rk]; its record names the
      attempt it was read from and the content read.
    The provenance chain is commit -> attempt -> logical request.

    ES43, [RetryPolicy]: [rp_allow tab l] -- may a further attempt of [l]
    be started, given the attempt table [tab].  The first attempt of a
    request needs no authorization (it is the forwarding itself); every
    later attempt is a retry.  The model's steps do not consult a policy:
    a run records, for every retry, the table it was taken in, and
    [Authorized P h] says that every retry of the history [h] was allowed
    by [P] when it was taken.  Authorization is thus explicit, and never
    inferred from the presence of several attempts.

    ES44 [es_r_inv]: on every run, every attempt has a source (a
    committed logical request; a retry has an earlier first attempt of
    the same request), there is at most one first attempt per request,
    every commit has an attempt in the committed state and every
    committed attempt has a commit.

    ES45: [es_attempt_amo] -- every attempt is committed at most once, on
    every run, with or without retries.  [es_safe_logical_amo] -- every
    logical request is committed at most once on every run whose retries
    were all authorized by [SafeRetry] (retry only when every earlier
    attempt is dead: aborted, cancelled, or on a connection whose back
    end no longer reads).  Logical at-most-once is not an axiom and does
    not hold in general ([ESRetryWitness]).

    ES46 [es_att_step], [es_att_star]: an attempt keeps its identity
    (logical request, kind), its state only moves forward in the order
    of ES35 ([ESClose.adv]), its read side stays closed once closed, and
    dead attempts stay dead.

    ES47 [lstat]: the state of a logical request, from its attempts and
    commits: not attempted, in flight, dead (every attempt dead, none
    committed), committed once, committed more than once;
    [es_lstat_spec]; the number of commits of a request never decreases
    ([es_ncom_mono]); [LMulti] is exactly a violation of logical
    at-most-once ([es_lmulti_iff]).  [lstat] is not monotone: a dead
    request becomes in flight again by a retry ([ESRetryWitness]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import ESClose.
Import ListNotations.

Inductive akind := AFirst | ARetry.

Record att := At { a_lid : nat; a_kind : akind; a_st : rstat; a_rcl : bool }.

(** An attempt that can never be committed: aborted, cancelled, or not
    committed on a connection whose back end has stopped reading. *)
Definition deadb (a : att) : bool :=
  match a_st a with
  | SAborted _ | SCancelled => true
  | SCommitted => false
  | _ => a_rcl a
  end.

Definition liveb (a : att) : bool :=
  match a_st a with SCommitted => false | _ => negb (deadb a) end.

Record RetryPolicy := RP { rp_allow : list att -> nat -> Prop }.

(** No retry at all. *)
Definition NoRetry : RetryPolicy := RP (fun _ _ => False).
(** Any retry. *)
Definition AnyRetry : RetryPolicy := RP (fun _ _ => True).
(** Retry only when every earlier attempt of the request is dead. *)
Definition SafeRetry : RetryPolicy := RP (fun tab l => forall a, In a tab -> a_lid a = l -> deadb a = true).

Definition upd {A} (l : list A) (i : nat) (x : A) : list A := firstn i l ++ x :: skipn (S i) l.

Lemma upd_length {A} (l : list A) i x : i < length l -> length (upd l i x) = length l.
Proof. intros L. unfold upd. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.

Lemma nth_upd {A} (l : list A) i x j : i < length l ->
  nth_error (upd l i x) j = if Nat.eqb j i then Some x else nth_error l j.
Proof.
  intros L. unfold upd. destruct (Nat.ltb_spec j i).
  - rewrite nth_error_app1 by (rewrite length_firstn; lia).
    destruct (Nat.eqb_spec j i); [lia|]. rewrite nth_error_firstn. destruct (Nat.ltb_spec j i); [reflexivity|lia].
  - rewrite nth_error_app2 by (rewrite length_firstn; lia). rewrite length_firstn. replace (Init.Nat.min i (length l)) with i by lia.
    destruct (Nat.eqb_spec j i).
    + subst. rewrite Nat.sub_diag. reflexivity.
    + replace (j - i) with (S (j - S i)) by lia. cbn [nth_error]. rewrite nth_error_skipn. f_equal. lia.
Qed.

Section Retry.
  Variables (Q Q' : Type).

  Record rs := RS { rc : list Q; ra : list att; rk : list (nat * Q') }.
  Definition rinit : rs := RS [] [] [].

  Inductive rev := RFront (q : Q) | RFirst (l : nat) | RRetry (l : nat) | RAdv (i : nat) (s : rstat) | RClose (i : nat)
                 | RBack (i : nat) (q : Q').

  Inductive RStep : rs -> rev -> rs -> Prop :=
  | SFront c a k q : RStep (RS c a k) (RFront q) (RS (c ++ [q]) a k)
  | SFirst c a k l : l < length c -> (forall x, In x a -> a_lid x <> l) ->
      RStep (RS c a k) (RFirst l) (RS c (a ++ [At l AFirst SQueued false]) k)
  | SRetry c a k l : (exists x, In x a /\ a_lid x = l) ->
      RStep (RS c a k) (RRetry l) (RS c (a ++ [At l ARetry SQueued false]) k)
  | SAdv c a k i x s : nth_error a i = Some x -> adv (a_st x) s -> s <> SCommitted ->
      RStep (RS c a k) (RAdv i s) (RS c (upd a i (At (a_lid x) (a_kind x) s (a_rcl x))) k)
  | SClose c a k i x : nth_error a i = Some x ->
      RStep (RS c a k) (RClose i) (RS c (upd a i (At (a_lid x) (a_kind x) (a_st x) true)) k)
  | SBack c a k i x q : nth_error a i = Some x -> a_st x = SDelivered -> a_rcl x = false ->
      RStep (RS c a k) (RBack i q) (RS c (upd a i (At (a_lid x) (a_kind x) SCommitted false)) (k ++ [(i, q)])).

  Inductive RRun : rs -> list (rs * rev) -> Prop :=
  | RR0 : RRun rinit []
  | RRS s s' h e : RRun s h -> RStep s e s' -> RRun s' (h ++ [(s, e)]).

  Inductive RStar : rs -> rs -> Prop :=
  | RSt0 s : RStar s s
  | RStS s s' s'' e : RStar s s' -> RStep s' e s'' -> RStar s s''.

  Lemma rrun_star s h : RRun s h -> RStar rinit s.
  Proof. induction 1; [constructor|econstructor; eauto]. Qed.

  Definition Authorized (P : RetryPolicy) (h : list (rs * rev)) : Prop :=
    forall s l, In (s, RRetry l) h -> rp_allow P (ra s) l.

  (** ** ES44: provenance and identity *)
  Definition AttemptSourced (s : rs) : Prop :=
    forall i x, nth_error (ra s) i = Some x -> a_lid x < length (rc s) /\
      (a_kind x = ARetry -> exists i' x', i' < i /\ nth_error (ra s) i' = Some x' /\ a_lid x' = a_lid x /\ a_kind x' = AFirst).

  Definition FirstUnique (s : rs) : Prop :=
    forall i i' x x', nth_error (ra s) i = Some x -> nth_error (ra s) i' = Some x' -> a_lid x = a_lid x' ->
      a_kind x = AFirst -> a_kind x' = AFirst -> i = i'.

  Definition CommitSourced (s : rs) : Prop :=
    forall c i q, nth_error (rk s) c = Some (i, q) -> exists x, nth_error (ra s) i = Some x /\ a_st x = SCommitted.

  Definition CommitComplete (s : rs) : Prop :=
    forall i x, nth_error (ra s) i = Some x -> a_st x = SCommitted -> exists c q, nth_error (rk s) c = Some (i, q).

  (** ** ES45: two at-most-once properties *)
  Definition AttemptAMO (s : rs) : Prop := NoDup (map fst (rk s)).

  Definition LogicalAMO (s : rs) : Prop :=
    forall c c' i i' q q' x x', nth_error (rk s) c = Some (i, q) -> nth_error (rk s) c' = Some (i', q') ->
      nth_error (ra s) i = Some x -> nth_error (ra s) i' = Some x' -> a_lid x = a_lid x' -> c = c'.

  (** Abstract boundary consistency: what the back end read is, under [R], the logical request's content.
      Content only: SD's boundary integrity (anchors, byte footprints, exclusivity) is not expressed here;
      see [ESRetryConc.SDBoundary] and ES58. *)
  Definition BoundaryOK (R : Q' -> Q -> Prop) (s : rs) : Prop :=
    forall c i q x, nth_error (rk s) c = Some (i, q) -> nth_error (ra s) i = Some x ->
      exists p, nth_error (rc s) (a_lid x) = Some p /\ R q p.

  Definition RInv (s : rs) : Prop := AttemptSourced s /\ FirstUnique s /\ CommitSourced s /\ CommitComplete s /\ AttemptAMO s.

  Lemma nth_snoc {A} (l : list A) y j :
    nth_error (l ++ [y]) j = if Nat.eqb j (length l) then Some y else nth_error l j.
  Proof.
    destruct (Nat.ltb_spec j (length l)).
    - rewrite nth_error_app1 by exact H. destruct (Nat.eqb_spec j (length l)); [lia|reflexivity].
    - rewrite nth_error_app2 by exact H. destruct (Nat.eqb_spec j (length l)).
      + subst. rewrite Nat.sub_diag. reflexivity.
      + replace (j - length l) with (S (j - S (length l))) by lia. cbn [nth_error]. destruct (j - S (length l)); symmetry; apply nth_error_None; lia.
  Qed.

  Lemma nth_some_lt {A} (l : list A) j y : nth_error l j = Some y -> j < length l.
  Proof. intros E. apply nth_error_Some. congruence. Qed.

  Lemma rinv_step s e s' : RInv s -> RStep s e s' -> RInv s'.
  Proof.
    intros (AS & FU & CS & CC & AM) St. destruct St as [c a k q|c a k l Ll Nl|c a k l (x0 & Ix & El0)|c a k i x s Ex Ad Nc|c a k i x Ex|c a k i x q Ex Dx Rx];
      unfold RInv, AttemptSourced, FirstUnique, CommitSourced, CommitComplete, AttemptAMO in *; cbn [rc ra rk] in *.
    - split; [|split; [exact FU|split; [exact CS|split; [exact CC|exact AM]]]].
      intros i x E. destruct (AS i x E) as (L & R). rewrite length_app. cbn. split; [lia|exact R].
    - split; [|split; [|split; [|split; [|exact AM]]]].
      + intros i x E. rewrite nth_snoc in E. destruct (Nat.eqb_spec i (length a)).
        * injection E as <-. cbn. split; [exact Ll|discriminate].
        * destruct (AS i x E) as (L & R). split; [exact L|]. intros K. destruct (R K) as (i' & x' & Li & E' & El & Ek).
          exists i', x'. rewrite nth_snoc. destruct (Nat.eqb_spec i' (length a)); [pose proof (nth_some_lt _ _ _ E); lia|]. auto.
      + intros i i' x x' E E' El K K'. rewrite nth_snoc in E, E'.
        destruct (Nat.eqb_spec i (length a)), (Nat.eqb_spec i' (length a)); try congruence.
        * injection E as <-. exfalso. apply (Nl x' (nth_error_In _ _ E')). cbn in El. congruence.
        * injection E' as <-. exfalso. apply (Nl x (nth_error_In _ _ E)). cbn in El. congruence.
        * exact (FU i i' x x' E E' El K K').
      + intros c0 i q E. destruct (CS c0 i q E) as (x & Ex & Sx). exists x. rewrite nth_snoc.
        destruct (Nat.eqb_spec i (length a)); [pose proof (nth_some_lt _ _ _ Ex); lia|]. auto.
      + intros i x E Sx. rewrite nth_snoc in E. destruct (Nat.eqb_spec i (length a)).
        * injection E as <-. discriminate Sx.
        * exact (CC i x E Sx).
    - split; [|split; [|split; [|split; [|exact AM]]]].
      + intros i x E. rewrite nth_snoc in E. destruct (Nat.eqb_spec i (length a)).
        * injection E as <-. cbn. apply In_nth_error in Ix as (i0 & E0). destruct (AS i0 x0 E0) as (L & R).
          split; [congruence|]. intros _. destruct (a_kind x0) eqn:K0.
          -- exists i0, x0. pose proof (nth_some_lt _ _ _ E0). rewrite nth_snoc. destruct (Nat.eqb_spec i0 (length a)); [lia|]. split; [lia|auto].
          -- destruct (R eq_refl) as (i' & x' & Li & E' & El & Ek). exists i', x'.
             pose proof (nth_some_lt _ _ _ E0). rewrite nth_snoc. destruct (Nat.eqb_spec i' (length a)); [lia|].
             split; [lia|]. split; [exact E'|]. split; [congruence|exact Ek].
        * destruct (AS i x E) as (L & R). split; [exact L|]. intros K. destruct (R K) as (i' & x' & Li & E' & El & Ek).
          exists i', x'. rewrite nth_snoc. destruct (Nat.eqb_spec i' (length a)); [pose proof (nth_some_lt _ _ _ E); lia|]. auto.
      + intros i i' x x' E E' El K K'. rewrite nth_snoc in E, E'.
        destruct (Nat.eqb_spec i (length a)), (Nat.eqb_spec i' (length a)); try congruence.
        * injection E as <-. discriminate K.
        * injection E' as <-. discriminate K'.
        * exact (FU i i' x x' E E' El K K').
      + intros c0 i q E. destruct (CS c0 i q E) as (x & Ex & Sx). exists x. rewrite nth_snoc.
        destruct (Nat.eqb_spec i (length a)); [pose proof (nth_some_lt _ _ _ Ex); lia|]. auto.
      + intros i x E Sx. rewrite nth_snoc in E. destruct (Nat.eqb_spec i (length a)).
        * injection E as <-. discriminate Sx.
        * exact (CC i x E Sx).
    - pose proof (nth_some_lt _ _ _ Ex) as Li.
      assert (Ncx : a_st x <> SCommitted).
      { intros Cx. rewrite Cx in Ad. destruct Ad as [E0|Ad]; [apply Nc; symmetry; exact E0|destruct s; exact Ad]. }
      split; [|split; [|split; [|split; [|exact AM]]]].
      + intros j y E. rewrite nth_upd in E by exact Li. destruct (Nat.eqb_spec j i).
        * injection E as <-. subst j. cbn. destruct (AS i x Ex) as (L & R). split; [exact L|].
          intros K. destruct (R K) as (i' & x' & Lj & E' & El & Ek). exists i', x'. rewrite nth_upd by exact Li.
          destruct (Nat.eqb_spec i' i); [lia|]. auto.
        * destruct (AS j y E) as (L & R). split; [exact L|]. intros K. destruct (R K) as (i' & x' & Lj & E' & El & Ek).
          destruct (Nat.eqb_spec i' i).
          -- subst i'. rewrite Ex in E'. injection E' as <-. exists i, (At (a_lid x) (a_kind x) s (a_rcl x)). rewrite nth_upd by exact Li. rewrite Nat.eqb_refl. cbn. auto.
          -- exists i', x'. rewrite nth_upd by exact Li. destruct (Nat.eqb_spec i' i); [lia|]. auto.
      + intros j j' y y' E E' El K K'. rewrite nth_upd in E, E' by exact Li.
        destruct (Nat.eqb_spec j i), (Nat.eqb_spec j' i); subst; try reflexivity.
        * injection E as <-. cbn in *. exact (FU i j' x y' Ex E' El K K').
        * injection E' as <-. cbn in *. exact (FU j i y x E Ex El K K').
        * exact (FU j j' y y' E E' El K K').
      + intros c0 j q E. destruct (CS c0 j q E) as (y & Ey & Sy). rewrite nth_upd by exact Li.
        destruct (Nat.eqb_spec j i); [subst; congruence|]. eauto.
      + intros j y E Sy. rewrite nth_upd in E by exact Li. destruct (Nat.eqb_spec j i).
        * injection E as <-. cbn in Sy. congruence.
        * exact (CC j y E Sy).
    - pose proof (nth_some_lt _ _ _ Ex) as Li.
      split; [|split; [|split; [|split; [|exact AM]]]].
      + intros j y E. rewrite nth_upd in E by exact Li. destruct (Nat.eqb_spec j i).
        * injection E as <-. subst j. cbn. destruct (AS i x Ex) as (L & R). split; [exact L|].
          intros K. destruct (R K) as (i' & x' & Lj & E' & El & Ek). exists i', x'. rewrite nth_upd by exact Li.
          destruct (Nat.eqb_spec i' i); [lia|]. auto.
        * destruct (AS j y E) as (L & R). split; [exact L|]. intros K. destruct (R K) as (i' & x' & Lj & E' & El & Ek).
          destruct (Nat.eqb_spec i' i).
          -- subst i'. rewrite Ex in E'. injection E' as <-. exists i, (At (a_lid x) (a_kind x) (a_st x) true). rewrite nth_upd by exact Li. rewrite Nat.eqb_refl. cbn. auto.
          -- exists i', x'. rewrite nth_upd by exact Li. destruct (Nat.eqb_spec i' i); [lia|]. auto.
      + intros j j' y y' E E' El K K'. rewrite nth_upd in E, E' by exact Li.
        destruct (Nat.eqb_spec j i), (Nat.eqb_spec j' i); subst; try reflexivity.
        * injection E as <-. cbn in *. exact (FU i j' x y' Ex E' El K K').
        * injection E' as <-. cbn in *. exact (FU j i y x E Ex El K K').
        * exact (FU j j' y y' E E' El K K').
      + intros c0 j q E. destruct (CS c0 j q E) as (y & Ey & Sy). rewrite nth_upd by exact Li.
        destruct (Nat.eqb_spec j i); [|eauto]. subst j. rewrite Ex in Ey. injection Ey as <-.
        eexists. split; [reflexivity|exact Sy].
      + intros j y E Sy. rewrite nth_upd in E by exact Li. destruct (Nat.eqb_spec j i).
        * injection E as <-. subst j. cbn in Sy. exact (CC i x Ex Sy).
        * exact (CC j y E Sy).
    - pose proof (nth_some_lt _ _ _ Ex) as Li.
      assert (Ni : ~ In i (map fst k)).
      { intros Hin. apply in_map_iff in Hin as ((i0 & q0) & <- & Hin). apply In_nth_error in Hin as (c0 & E0).
        destruct (CS c0 _ q0 E0) as (y & Ey & Sy). cbn in *. rewrite Ex in Ey. injection Ey as <-. congruence. }
      split; [|split; [|split; [|split]]].
      + intros j y E. rewrite nth_upd in E by exact Li. destruct (Nat.eqb_spec j i).
        * injection E as <-. subst j. cbn. destruct (AS i x Ex) as (L & R). split; [exact L|].
          intros K. destruct (R K) as (i' & x' & Lj & E' & El & Ek). exists i', x'. rewrite nth_upd by exact Li.
          destruct (Nat.eqb_spec i' i); [lia|]. auto.
        * destruct (AS j y E) as (L & R). split; [exact L|]. intros K. destruct (R K) as (i' & x' & Lj & E' & El & Ek).
          destruct (Nat.eqb_spec i' i).
          -- subst i'. rewrite Ex in E'. injection E' as <-. exists i, (At (a_lid x) (a_kind x) SCommitted false). rewrite nth_upd by exact Li. rewrite Nat.eqb_refl. cbn. auto.
          -- exists i', x'. rewrite nth_upd by exact Li. destruct (Nat.eqb_spec i' i); [lia|]. auto.
      + intros j j' y y' E E' El K K'. rewrite nth_upd in E, E' by exact Li.
        destruct (Nat.eqb_spec j i), (Nat.eqb_spec j' i); subst; try reflexivity.
        * injection E as <-. cbn in *. exact (FU i j' x y' Ex E' El K K').
        * injection E' as <-. cbn in *. exact (FU j i y x E Ex El K K').
        * exact (FU j j' y y' E E' El K K').
      + intros c0 j q0 E. rewrite nth_snoc in E. rewrite nth_upd by exact Li. destruct (Nat.eqb_spec c0 (length k)).
        * injection E as <- <-. rewrite Nat.eqb_refl. eexists. split; reflexivity.
        * destruct (CS c0 j q0 E) as (y & Ey & Sy). destruct (Nat.eqb_spec j i); [|eauto].
          eexists. split; reflexivity.
      + intros j y E Sy. rewrite nth_upd in E by exact Li. destruct (Nat.eqb_spec j i).
        * subst j. exists (length k), q. rewrite nth_snoc, Nat.eqb_refl. reflexivity.
        * destruct (CC j y E Sy) as (c0 & q0 & E0). exists c0, q0. rewrite nth_error_app1 by exact (nth_some_lt _ _ _ E0). exact E0.
      + rewrite map_app. cbn. apply NoDup_app; [exact AM|constructor; [intros []|constructor]|].
        intros y Hy [<-|[]]. exact (Ni Hy).
  Qed.

  Lemma rinv_init : RInv rinit.
  Proof.
    unfold RInv, AttemptSourced, FirstUnique, CommitSourced, CommitComplete, AttemptAMO, rinit; cbn.
    repeat split; try constructor; intros;
      match goal with H : nth_error [] ?n = Some _ |- _ => destruct n; discriminate H end.
  Qed.

  Lemma rinv_star s s' : RInv s -> RStar s s' -> RInv s'.
  Proof. intros I St. induction St; [exact I|]. exact (rinv_step _ _ _ (IHSt I) H). Qed.

  (** ES44, ES45 (first part). *)
  Theorem es_r_inv s h : RRun s h -> RInv s.
  Proof. intros H. exact (rinv_star _ _ rinv_init (rrun_star _ _ H)). Qed.

  Corollary es_attempt_amo s h : RRun s h -> AttemptAMO s.
  Proof. intros H. exact (proj2 (proj2 (proj2 (proj2 (es_r_inv s h H))))). Qed.
  (** ** ES46: the lifecycle of an attempt *)
  Lemma adv_from_terminal s s' : adv s s' -> match s with SAborted _ | SCancelled | SCommitted => s' = s | _ => True end.
  Proof. intros [<-|A]; destruct s; try exact I; try reflexivity; destruct s'; cbn in A; tauto. Qed.

  Theorem es_att_step s e s' i x : RStep s e s' -> nth_error (ra s) i = Some x ->
    exists x', nth_error (ra s') i = Some x' /\ a_lid x' = a_lid x /\ a_kind x' = a_kind x /\ adv (a_st x) (a_st x') /\
      (a_rcl x = true -> a_rcl x' = true) /\ (deadb x = true -> deadb x' = true).
  Proof.
    intros St E. pose proof (nth_some_lt _ _ _ E) as Li.
    assert (Same : forall y, nth_error (ra s') i = Some y -> y = x ->
              exists x', nth_error (ra s') i = Some x' /\ a_lid x' = a_lid x /\ a_kind x' = a_kind x /\ adv (a_st x) (a_st x') /\
                (a_rcl x = true -> a_rcl x' = true) /\ (deadb x = true -> deadb x' = true)).
    { intros y Ey ->. exists x. repeat split; auto using adv_refl. }
    destruct St as [c a k q|c a k l Ll Nl|c a k l _|c a k j y s0 Ey Ad Nc|c a k j y Ey|c a k j y q Ey Dy Ry]; cbn [ra] in *.
    - apply (Same x E eq_refl).
    - apply (Same x); [rewrite nth_error_app1 by exact Li; exact E|reflexivity].
    - apply (Same x); [rewrite nth_error_app1 by exact Li; exact E|reflexivity].
    - pose proof (nth_some_lt _ _ _ Ey) as Lj. destruct (Nat.eqb_spec i j) as [<-|Nij];
        [|exists x; rewrite nth_upd by exact Lj; apply Nat.eqb_neq in Nij; rewrite Nij; repeat split; auto using adv_refl].
      rewrite E in Ey. injection Ey as <-. eexists. rewrite nth_upd by exact Lj. rewrite Nat.eqb_refl. split; [reflexivity|]. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Ad|]. split; [auto|].
      unfold deadb. cbn. pose proof (adv_from_terminal _ _ Ad) as T. destruct (a_st x); subst; auto; destruct s0; auto; congruence.
    - pose proof (nth_some_lt _ _ _ Ey) as Lj. destruct (Nat.eqb_spec i j) as [<-|Nij];
        [|exists x; rewrite nth_upd by exact Lj; apply Nat.eqb_neq in Nij; rewrite Nij; repeat split; auto using adv_refl].
      rewrite E in Ey. injection Ey as <-. eexists. rewrite nth_upd by exact Lj. rewrite Nat.eqb_refl. split; [reflexivity|]. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [apply adv_refl|]. split; [auto|].
      unfold deadb. cbn. destruct (a_st x); auto.
    - pose proof (nth_some_lt _ _ _ Ey) as Lj. destruct (Nat.eqb_spec i j) as [<-|Nij];
        [|exists x; rewrite nth_upd by exact Lj; apply Nat.eqb_neq in Nij; rewrite Nij; repeat split; auto using adv_refl].
      rewrite E in Ey. injection Ey as <-. eexists. rewrite nth_upd by exact Lj. rewrite Nat.eqb_refl. split; [reflexivity|]. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [rewrite Dy; right; exact Logic.I|]. split; [congruence|].
      unfold deadb. rewrite Dy, Ry. discriminate.
  Qed.

  Lemma rstep_grow s e s' : RStep s e s' ->
    (exists d, rc s' = rc s ++ d) /\ (exists d, ra s' = ra s ++ d \/ (d = [] /\ length (ra s') = length (ra s))) /\
    (exists d, rk s' = rk s ++ d).
  Proof.
    intros St. destruct St as [c a k q|c a k l _ _|c a k l _|c a k j y s0 Ey _ _|c a k j y Ey|c a k j y q Ey _ _]; cbn [rc ra rk].
    - split; [exists [q]; reflexivity|]. split; [exists []; left; rewrite app_nil_r; reflexivity|exists []; rewrite app_nil_r; reflexivity].
    - split; [exists []; rewrite app_nil_r; reflexivity|]. split; [eexists; left; reflexivity|exists []; rewrite app_nil_r; reflexivity].
    - split; [exists []; rewrite app_nil_r; reflexivity|]. split; [eexists; left; reflexivity|exists []; rewrite app_nil_r; reflexivity].
    - split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exists []; right; split; [reflexivity|apply upd_length; exact (nth_some_lt _ _ _ Ey)]|].
      exists []; rewrite app_nil_r; reflexivity.
    - split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exists []; right; split; [reflexivity|apply upd_length; exact (nth_some_lt _ _ _ Ey)]|].
      exists []; rewrite app_nil_r; reflexivity.
    - split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exists []; right; split; [reflexivity|apply upd_length; exact (nth_some_lt _ _ _ Ey)]|].
      eexists; reflexivity.
  Qed.

  Theorem es_att_star s s' i x : RStar s s' -> nth_error (ra s) i = Some x ->
    exists x', nth_error (ra s') i = Some x' /\ a_lid x' = a_lid x /\ a_kind x' = a_kind x /\ adv (a_st x) (a_st x') /\
      (a_rcl x = true -> a_rcl x' = true) /\ (deadb x = true -> deadb x' = true).
  Proof.
    intros St E. induction St as [s|s s' s'' e St IH St'].
    - exists x. repeat split; auto using adv_refl.
    - destruct (IH E) as (y & Ey & L1 & K1 & A1 & R1 & D1).
      destruct (es_att_step _ _ _ _ _ St' Ey) as (z & Ez & L2 & K2 & A2 & R2 & D2).
      exists z. split; [exact Ez|]. split; [congruence|]. split; [congruence|]. split; [exact (adv_trans _ _ _ A1 A2)|]. auto.
  Qed.

  (** ** ES45: logical at-most-once under [SafeRetry] *)
  Lemma authorized_snoc P h s e : Authorized P (h ++ [(s, e)]) -> Authorized P h /\ forall l, e = RRetry l -> rp_allow P (ra s) l.
  Proof.
    intros A. split.
    - intros s0 l I. apply A. apply in_or_app. left. exact I.
    - intros l ->. apply A. apply in_or_app. right. left. reflexivity.
  Qed.

  Definition SafeInv (s : rs) : Prop :=
    forall i i' x x', i < i' -> nth_error (ra s) i = Some x -> nth_error (ra s) i' = Some x' -> a_lid x = a_lid x' -> deadb x = true.

  Lemma safeinv_step s e s' : SafeInv s -> (forall l, e = RRetry l -> rp_allow SafeRetry (ra s) l) -> RStep s e s' -> SafeInv s'.
  Proof.
    intros SI Al St i i' x x' Lt E E' El.
    assert (Old : forall j y, j < length (ra s) -> nth_error (ra s') j = Some y ->
                   exists y0, nth_error (ra s) j = Some y0 /\ a_lid y = a_lid y0 /\ (deadb y0 = true -> deadb y = true)).
    { intros j y Lj Ey. destruct (nth_error (ra s) j) as [y0|] eqn:E0; [|apply nth_error_None in E0; lia].
      destruct (es_att_step _ _ _ _ _ St E0) as (y1 & E1 & L1 & _ & _ & _ & D1). rewrite Ey in E1. injection E1 as <-.
      exists y0. auto. }
    assert (Both : i' < length (ra s) -> deadb x = true).
    { intros L'. destruct (Old i x ltac:(lia) E) as (y0 & E0 & L0 & D0). destruct (Old i' x' L' E') as (y1 & E1 & L1 & _).
      apply D0. exact (SI i i' y0 y1 Lt E0 E1 ltac:(congruence)). }
    destruct (Nat.ltb_spec i' (length (ra s))) as [L'|L']; [exact (Both L')|].
    pose proof (nth_some_lt _ _ _ E') as LE'.
    destruct St as [c a k q|c a k l Ll Nl|c a k l _|c a k j y s0 Ey Ad Nc|c a k j y Ey|c a k j y q Ey Dy Ry]; cbn [ra] in *.
    - lia.
    - rewrite length_app in LE'. cbn in LE'. destruct (Old i x ltac:(cbn; lia) E) as (y0 & E0 & L0 & D0). apply D0.
      rewrite nth_error_app2 in E' by lia. destruct (i' - length a) as [|n]; cbn in E'; [|destruct n; discriminate E'].
      injection E' as <-. cbn in El. exfalso. apply (Nl y0 (nth_error_In _ _ E0)). congruence.
    - rewrite length_app in LE'. cbn in LE'. destruct (Old i x ltac:(cbn; lia) E) as (y0 & E0 & L0 & D0). apply D0.
      rewrite nth_error_app2 in E' by lia. destruct (i' - length a) as [|n]; cbn in E'; [|destruct n; discriminate E'].
      injection E' as <-. cbn in El. apply (Al l eq_refl y0 (nth_error_In _ _ E0)). congruence.
    - rewrite upd_length in LE' by exact (nth_some_lt _ _ _ Ey). lia.
    - rewrite upd_length in LE' by exact (nth_some_lt _ _ _ Ey). lia.
    - rewrite upd_length in LE' by exact (nth_some_lt _ _ _ Ey). lia.
  Qed.

  Lemma safeinv_run s h : RRun s h -> Authorized SafeRetry h -> SafeInv s.
  Proof.
    induction 1 as [|s s' h e H IH St]; intros A.
    - intros i i' x x' _ E. destruct i; discriminate E.
    - destruct (authorized_snoc _ _ _ _ A) as (A0 & Al). exact (safeinv_step _ _ _ (IH A0) Al St).
  Qed.

  Lemma attempt_amo_eq s c c' i q q' : AttemptAMO s -> nth_error (rk s) c = Some (i, q) -> nth_error (rk s) c' = Some (i, q') -> c = c'.
  Proof.
    intros N E E'. unfold AttemptAMO in N. rewrite NoDup_nth_error in N. apply N.
    - rewrite length_map. exact (nth_some_lt _ _ _ E).
    - rewrite !nth_error_map, E, E'. reflexivity.
  Qed.

  Theorem es_safe_logical_amo s h : RRun s h -> Authorized SafeRetry h -> LogicalAMO s.
  Proof.
    intros H A c c' i i' q q' x x' E E' Ex Ex' El.
    destruct (es_r_inv s h H) as (_ & _ & CS & _ & AM). pose proof (safeinv_run s h H A) as SI.
    destruct (CS c i q E) as (y & Ey & Sy). destruct (CS c' i' q' E') as (y' & Ey' & Sy').
    rewrite Ex in Ey. injection Ey as <-. rewrite Ex' in Ey'. injection Ey' as <-.
    destruct (Nat.lt_trichotomy i i') as [Lt|[<-|Lt]].
    - pose proof (SI i i' x x' Lt Ex Ex' El) as D. unfold deadb in D. rewrite Sy in D. discriminate D.
    - exact (attempt_amo_eq s c c' i q q' AM E E').
    - pose proof (SI i' i x' x Lt Ex' Ex (eq_sym El)) as D. unfold deadb in D. rewrite Sy' in D. discriminate D.
  Qed.

  (** ** ES47: the state of a logical request *)
  Definition latt (s : rs) (l : nat) : list att := filter (fun x => Nat.eqb (a_lid x) l) (ra s).
  Definition cof (s : rs) (l : nat) (p : nat * Q') : bool :=
    match nth_error (ra s) (fst p) with Some x => Nat.eqb (a_lid x) l | None => false end.
  Definition ncom (s : rs) (l : nat) : nat := length (filter (cof s l) (rk s)).

  Inductive lstat := LNone | LLive | LDead | LOnce | LMulti.

  Definition lstat_of (s : rs) (l : nat) : lstat :=
    match ncom s l with
    | 0 => match latt s l with [] => LNone | _ => if existsb liveb (latt s l) then LLive else LDead end
    | 1 => LOnce
    | _ => LMulti
    end.

  Lemma ncom0_nocommit s h l x : RRun s h -> ncom s l = 0 -> In x (latt s l) -> a_st x <> SCommitted.
  Proof.
    intros H N I Sx. destruct (es_r_inv s h H) as (_ & _ & _ & CC & _).
    unfold latt in I. apply filter_In in I as (I & El). apply Nat.eqb_eq in El. apply In_nth_error in I as (i & Ei).
    destruct (CC i x Ei Sx) as (c & q & Ec). unfold ncom in N. apply length_zero_iff_nil in N.
    assert (In (i, q) (filter (cof s l) (rk s))) by (apply filter_In; split; [exact (nth_error_In _ _ Ec)|unfold cof; cbn; rewrite Ei; apply Nat.eqb_eq; exact El]).
    rewrite N in H0. exact H0.
  Qed.

  Theorem es_lstat_spec s h l : RRun s h ->
    (lstat_of s l = LNone <-> ncom s l = 0 /\ forall x, In x (ra s) -> a_lid x <> l) /\
    (lstat_of s l = LLive <-> ncom s l = 0 /\ exists x, In x (ra s) /\ a_lid x = l /\ deadb x = false) /\
    (lstat_of s l = LDead <-> ncom s l = 0 /\ (exists x, In x (ra s) /\ a_lid x = l) /\ forall x, In x (ra s) -> a_lid x = l -> deadb x = true) /\
    (lstat_of s l = LOnce <-> ncom s l = 1) /\
    (lstat_of s l = LMulti <-> 2 <= ncom s l).
  Proof.
    intros H. unfold lstat_of.
    assert (InL : forall x, In x (latt s l) <-> In x (ra s) /\ a_lid x = l).
    { intros x. unfold latt. rewrite filter_In, Nat.eqb_eq. reflexivity. }
    destruct (ncom s l) as [|[|n]] eqn:N.
    - assert (NC := fun x => ncom0_nocommit s h l x H N).
      assert (Lv : forall x, In x (latt s l) -> liveb x = negb (deadb x)).
      { intros x I. unfold liveb. pose proof (NC x I). destruct (a_st x); congruence || reflexivity. }
      destruct (latt s l) as [|x0 t] eqn:EL.
      + split; [split; [intros _; split; [reflexivity|]; intros x I Ex; destruct (proj2 (InL x) (conj I Ex))|intros _; reflexivity]|].
        split; [split; [discriminate|intros (_ & x & I & Ex & _); destruct (proj2 (InL x) (conj I Ex))]|].
        split; [split; [discriminate|intros (_ & (x & I & Ex) & _); destruct (proj2 (InL x) (conj I Ex))]|].
        split; split; (discriminate || lia).
      + destruct (existsb liveb (x0 :: t)) eqn:B.
        * apply existsb_exists in B as (x & I & Lx). rewrite (Lv x I) in Lx. apply negb_true_iff in Lx.
          split; [split; [discriminate|intros (_ & A); exfalso; apply (A x0); apply InL; left; reflexivity]|].
          split; [split; [intros _; split; [reflexivity|]; exists x; apply InL in I as (I & Ex); auto|reflexivity]|].
          split; [split; [discriminate|intros (_ & _ & A); apply InL in I as (I' & Ex); rewrite (A x I' Ex) in Lx; discriminate]|].
          split; split; (discriminate || lia).
        * assert (AD : forall x, In x (x0 :: t) -> deadb x = true).
          { intros x I. destruct (deadb x) eqn:D; [reflexivity|]. exfalso.
            assert (existsb liveb (x0 :: t) = true) by (apply existsb_exists; exists x; split; [exact I|rewrite (Lv x I), D; reflexivity]).
            congruence. }
          split; [split; [discriminate|intros (_ & A); exfalso; apply (A x0); apply InL; left; reflexivity]|].
          split; [split; [discriminate|intros (_ & x & I & Ex & D); rewrite (AD x (proj2 (InL x) (conj I Ex))) in D; discriminate]|].
          split; [split; [intros _; split; [reflexivity|]; split; [exists x0; apply InL; left; reflexivity|]; intros x I Ex; apply AD, InL; auto|reflexivity]|].
          split; split; (discriminate || lia).
    - repeat split; intros; (discriminate || lia || reflexivity || (destruct H0 as (Hn & _); discriminate Hn) || idtac).
      all: try (destruct H0 as (Hn & _); discriminate Hn).
    - repeat split; intros; (discriminate || lia || reflexivity || idtac).
      all: try (destruct H0 as (Hn & _); discriminate Hn).
  Qed.

  Lemma filter_two {A} (f : A -> bool) (l : list A) :
    2 <= length (filter f l) <-> exists c c' y y', c < c' /\ nth_error l c = Some y /\ nth_error l c' = Some y' /\ f y = true /\ f y' = true.
  Proof.
    induction l as [|z l IH]; cbn.
    - split; [lia|]. intros (c & _ & y & _ & _ & E & _). destruct c; discriminate E.
    - destruct (f z) eqn:Fz; cbn.
      + split.
        * intros L. assert (1 <= length (filter f l)) as L1 by lia.
          destruct (filter f l) as [|w t] eqn:Ef; cbn in L1; [lia|].
          assert (In w (filter f l)) as Iw by (rewrite Ef; left; reflexivity). apply filter_In in Iw as (Iw & Fw).
          apply In_nth_error in Iw as (c' & Ec'). exists 0, (S c'), z, w. repeat split; auto. lia.
        * intros (c & c' & y & y' & Lt & E & E' & F & F'). destruct c' as [|c']; [lia|]. cbn in E'.
          assert (In y' (filter f l)) as I by (apply filter_In; split; [exact (nth_error_In _ _ E')|exact F']).
          destruct (filter f l); [destruct I|]. cbn. lia.
      + rewrite IH. split.
        * intros (c & c' & y & y' & Lt & E & E' & F & F'). exists (S c), (S c'), y, y'. repeat split; auto. lia.
        * intros (c & c' & y & y' & Lt & E & E' & F & F'). destruct c as [|c]; [cbn in E; injection E as <-; congruence|].
          destruct c' as [|c']; [lia|]. exists c, c', y, y'. repeat split; auto. lia.
  Qed.

  Theorem es_lmulti_iff s : (forall l, lstat_of s l <> LMulti) <-> LogicalAMO s.
  Proof.
    assert (M : forall l, lstat_of s l = LMulti <-> 2 <= ncom s l).
    { intros l. unfold lstat_of. destruct (ncom s l) as [|[|n]]; [destruct (latt s l); [|destruct existsb]|..];
        split; (discriminate || lia || reflexivity). }
    split.
    - intros NM c c' i i' q q' x x' E E' Ex Ex' El.
      destruct (Nat.lt_trichotomy c c') as [Lt|[Eq|Lt]]; [exfalso|exact Eq|exfalso].
      + apply (NM (a_lid x)). apply M. unfold ncom. apply filter_two. exists c, c', (i, q), (i', q').
        repeat split; auto; unfold cof; cbn; [rewrite Ex|rewrite Ex', El]; apply Nat.eqb_refl.
      + apply (NM (a_lid x)). apply M. unfold ncom. apply filter_two. exists c', c, (i', q'), (i, q).
        repeat split; auto; unfold cof; cbn; [rewrite Ex', El|rewrite Ex]; apply Nat.eqb_refl.
    - intros AMO l Ml. apply M in Ml. unfold ncom in Ml. apply filter_two in Ml as (c & c' & (i & q) & (i' & q') & Lt & E & E' & F & F').
      unfold cof in F, F'. cbn in F, F'.
      destruct (nth_error (ra s) i) as [x|] eqn:Ex; [|discriminate F]. destruct (nth_error (ra s) i') as [x'|] eqn:Ex'; [|discriminate F'].
      apply Nat.eqb_eq in F, F'. pose proof (AMO c c' i i' q q' x x' E E' Ex Ex' ltac:(congruence)). lia.
  Qed.

  Theorem es_ncom_mono s e s' l : RStep s e s' -> ncom s l <= ncom s' l.
  Proof.
    intros St. destruct (rstep_grow _ _ _ St) as (_ & _ & (d & Ek)).
    unfold ncom. rewrite Ek, filter_app, length_app.
    enough (length (filter (cof s l) (rk s)) <= length (filter (cof s' l) (rk s))) by lia.
    clear Ek. generalize (rk s) as k. intros k. induction k as [|p t IH]; [cbn; lia|]. cbn [filter].
    destruct (cof s l p) eqn:F.
    - assert (F' : cof s' l p = true).
      { unfold cof in *. destruct (nth_error (ra s) (fst p)) as [x|] eqn:Ex; [|discriminate F].
        destruct (es_att_step _ _ _ _ _ St Ex) as (x' & Ex' & L & _). rewrite Ex', L. exact F. }
      rewrite F'. cbn [length]. lia.
    - destruct (cof s' l p); cbn [length]; lia.
  Qed.

  (** ** ES48: without retries *)
  Lemma noretry_run s h : RRun s h -> Authorized NoRetry h -> forall i x, nth_error (ra s) i = Some x -> a_kind x = AFirst.
  Proof.
    induction 1 as [|s s' h e H IH St]; intros A i x E.
    - destruct i; discriminate E.
    - destruct (authorized_snoc _ _ _ _ A) as (A0 & Al).
      destruct (Nat.ltb_spec i (length (ra s))).
      + destruct (nth_error (ra s) i) as [y|] eqn:Ey; [|apply nth_error_None in Ey; lia].
        destruct (es_att_step _ _ _ _ _ St Ey) as (y' & Ey' & _ & K & _). rewrite E in Ey'. injection Ey' as <-.
        rewrite K. exact (IH A0 i y Ey).
      + destruct St as [c a k q|c a k l Ll Nl|c a k l _|c a k j y s0 Ey Ad Nc|c a k j y Ey|c a k j y q Ey Dy Ry]; cbn [ra] in *.
        * apply nth_some_lt in E. lia.
        * rewrite nth_error_app2 in E by lia. destruct (i - length a) as [|n]; cbn in E; [|destruct n; discriminate E].
          injection E as <-. reflexivity.
        * destruct (Al l eq_refl).
        * apply nth_some_lt in E. rewrite upd_length in E by exact (nth_some_lt _ _ _ Ey). lia.
        * apply nth_some_lt in E. rewrite upd_length in E by exact (nth_some_lt _ _ _ Ey). lia.
        * apply nth_some_lt in E. rewrite upd_length in E by exact (nth_some_lt _ _ _ Ey). lia.
  Qed.

  Theorem es_noretry s h : RRun s h -> Authorized NoRetry h ->
    (forall i x, nth_error (ra s) i = Some x -> a_kind x = AFirst) /\
    (forall i i' x x', nth_error (ra s) i = Some x -> nth_error (ra s) i' = Some x' -> a_lid x = a_lid x' -> i = i') /\
    LogicalAMO s /\ (forall l, lstat_of s l <> LMulti) /\ (forall l, length (latt s l) <= 1).
  Proof.
    intros H A. pose proof (noretry_run s h H A) as K. destruct (es_r_inv s h H) as (_ & FU & CS & _ & AM).
    assert (Inj : forall i i' x x', nth_error (ra s) i = Some x -> nth_error (ra s) i' = Some x' -> a_lid x = a_lid x' -> i = i')
      by (intros i i' x x' E E' El; exact (FU i i' x x' E E' El (K i x E) (K i' x' E'))).
    assert (AMO : LogicalAMO s).
    { intros c c' i i' q q' x x' E E' Ex Ex' El. pose proof (Inj i i' x x' Ex Ex' El) as <-. exact (attempt_amo_eq s c c' i q q' AM E E'). }
    split; [exact K|]. split; [exact Inj|]. split; [exact AMO|]. split; [exact (proj2 (es_lmulti_iff s) AMO)|].
    intros l. destruct (Nat.le_gt_cases (length (latt s l)) 1) as [Le|Gt]; [exact Le|exfalso].
    unfold latt in Gt. assert (G2 : 2 <= length (filter (fun x => Nat.eqb (a_lid x) l) (ra s))) by lia.
    apply filter_two in G2 as (i & i' & x & x' & Lt & E & E' & F & F'). apply Nat.eqb_eq in F, F'.
    pose proof (Inj i i' x x' E E' ltac:(congruence)). lia.
  Qed.
End Retry.

Arguments rinit {Q Q'}.
