(** * SD131-SD133 (file SDTransStrong): commit events, once and all of them

    SD-R52, SD-R53.  [SDTransMulti.GlobalCoherence] says what each event
    names (its owner, its source).  It says nothing about how many
    events there are.

    SD131, two contracts on a global trace, each about the trace and
    the hops alone:
    - [CommitOnce] (v15): a commit identity [(k, p)] occurs at most once;
    - [CommitCover H tr n]: every commit of the structural model, on
      every hop [0 .. S n], has a commit event.  The trace is the trace
      of the execution prefix that produced the hops: the hops and the
      trace are read off the same state.

    SD132, neither follows from what v15 asked:
    - [coherence_not_cover]: the empty trace meets [GlobalCoherence],
      every local [LifeSafe] and [CommitOnce] on the toy chain, whose
      hops have commits;
    - [coherence_not_once]: the toy trace with hop 2's commit repeated
      meets [GlobalCoherence], every local [LifeSafe] and
      [CommitCover], and not [CommitOnce].  [trF]: the toy trace of v15
      with hop 2's second commit added, so that it covers the structure.

    SD133, [chain_e2e_strong]: with the two contracts added to the
    premises of [SDTransMulti.chain_e2e] (whose definitions do not
    change), every structural commit on every hop has exactly one
    event, owned as the structure says ([commit_exact]); every reader
    message of the last hop has its event, a path to its source, the
    chain of starts and commits ([Back]), and the source's commit event
    is the only one.  [toy_strong]: [trF] meets every premise.
    [onceb]: a check of [CommitOnce] by computation ([onceb_sound]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDTransChain SDTransMulti.
Import ListNotations.

(** ** SD131 *)
Definition CommitCover {U : nat -> Type} (H : forall k, hop (U k)) (tr : list gev) (n : nat) : Prop :=
  forall k p, k <= S n -> p < length (hr (H k)) -> exists t j, nth_error tr t = Some (GCommit k p j).

Definition cid (g : gev) : option (nat * nat) := match g with GCommit k p _ => Some (k, p) | _ => None end.

Definition cid_eqb (x : nat * nat) (g : gev) : bool :=
  match cid g with Some (k, p) => Nat.eqb k (fst x) && Nat.eqb p (snd x) | None => false end.

Fixpoint onceb (tr : list gev) : bool :=
  match tr with
  | [] => true
  | g :: r => match cid g with Some x => negb (existsb (cid_eqb x) r) | None => true end && onceb r
  end.

Theorem onceb_sound tr : onceb tr = true -> CommitOnce tr.
Proof.
  induction tr as [|g r IH]; intros B t t' k p j j' E E'; [destruct t; discriminate E|].
  cbn [onceb] in B. apply andb_prop in B as [B1 B2].
  assert (N : forall t1 j1, nth_error r t1 = Some (GCommit k p j1) -> cid g <> Some (k, p)).
  { intros t1 j1 E1 C. rewrite C in B1. apply Bool.negb_true_iff in B1.
    assert (existsb (cid_eqb (k, p)) r = true) as X; [|congruence].
    apply existsb_exists. exists (GCommit k p j1). split; [exact (nth_error_In _ _ E1)|]. cbn. rewrite !Nat.eqb_refl. reflexivity. }
  destruct t as [|t], t' as [|t']; cbn in E, E'.
  - reflexivity.
  - injection E as ->. exfalso. exact (N t' j' E' eq_refl).
  - injection E' as ->. exfalso. exact (N t j E eq_refl).
  - f_equal. exact (IH B2 t t' k p j j' E E').
Qed.

(** ** SD132 *)
Lemma life_nil : LifeSafe [].
Proof. intros p j E. destruct p; discriminate E. Qed.

Theorem coherence_not_cover :
  GlobalCoherence Ht srcT [] /\ LifeSafe (local 0 []) /\ LifeSafe (local 1 []) /\ CommitOnce [] /\ ~ CommitCover Ht [] 1.
Proof.
  split; [split; intros t; destruct t; discriminate|]. split; [exact life_nil|]. split; [exact life_nil|].
  split; [intros t; destruct t; discriminate|].
  intros C. destruct (C 0 0 ltac:(lia) ltac:(cbn; lia)) as (t & j & E). destruct t; discriminate E.
Qed.

(** The toy trace of v15 commits only hop 2's first message; [trF]
    adds the second, so that it covers the toy chain's structure. *)
Definition trF : list gev := trT ++ [GStart 2 1 1; GFin 2 1; GCommit 2 1 1].
Definition trD : list gev := trF ++ [GCommit 2 0 0].

Lemma life_snoc tr j : LifeSafe tr -> (exists i q q', At tr q (BStart j i) /\ At tr q' (ACommit i)) ->
  LifeSafe (tr ++ [BCommit j]).
Proof.
  intros L (i & q & q' & A & A') p j' E. unfold At in E. destruct (Nat.lt_ge_cases p (length tr)) as [Lp|Lp].
  - rewrite nth_error_app1 in E by exact Lp. destruct (L p j' E) as (i' & r & r' & B & Lr & B' & Lr').
    exists i', r, r'. split; [apply at_app1, B|]. split; [exact Lr|]. split; [apply at_app1, B'|exact Lr'].
  - rewrite nth_error_app2 in E by exact Lp. destruct (p - length tr) as [|d] eqn:Ed; [|destruct d; discriminate E].
    injection E as <-. exists i, q, q'. split; [apply at_app1, A|]. split; [pose proof (at_lt _ _ _ A); lia|].
    split; [apply at_app1, A'|pose proof (at_lt _ _ _ A'); lia].
Qed.

Lemma localF0 : local 0 trF = local 0 trT.
Proof. reflexivity. Qed.

Lemma localF1 : local 1 trF = (local 1 trT ++ [BStart 1 1; BFin 1]) ++ [BCommit 1].
Proof. reflexivity. Qed.

Lemma lifeF1 : LifeSafe (local 1 trF).
Proof.
  rewrite localF1. apply life_snoc.
  - intros p j E. unfold At in E. destruct (Nat.lt_ge_cases p 5) as [Lp|Lp].
    + rewrite nth_error_app1 in E by (rewrite local1_T; cbn; lia). destruct (life1_T p j E) as (i & q & q' & A & Lq & A' & Lq').
      exists i, q, q'. split; [apply at_app1, A|]. split; [exact Lq|]. split; [apply at_app1, A'|exact Lq'].
    + rewrite nth_error_app2 in E by (rewrite local1_T; cbn; lia). rewrite local1_T in E. cbn [length] in E.
      destruct (p - 5) as [|[|d]]; [discriminate E|discriminate E|destruct d; discriminate E].
  - exists 1, 5, 1. unfold At. rewrite local1_T. split; reflexivity.
Qed.

Lemma coherenceF : GlobalCoherence Ht srcT trF.
Proof.
  destruct coherence_T as [CO SS].
  assert (Pre : forall t g, nth_error trF t = Some g ->
    nth_error trT t = Some g \/ (t = 11 /\ g = GStart 2 1 1) \/ (t = 12 /\ g = GFin 2 1) \/ (t = 13 /\ g = GCommit 2 1 1)).
  { intros t g E. unfold trF in E. destruct (Nat.lt_ge_cases t 11) as [L|L].
    - left. rewrite nth_error_app1 in E by (cbn; lia). exact E.
    - right. rewrite nth_error_app2 in E by (cbn; lia). cbn [length trT] in E.
      destruct (t - 11) as [|[|[|d]]] eqn:Ed; cbn in E; [| | |destruct d; discriminate E]; injection E as <-;
        [left|right; left|right; right]; split; (reflexivity || lia). }
  split.
  - intros t k p j E. destruct (Pre t _ E) as [E'|[(_ & Eg)|[(_ & Eg)|(_ & Eg)]]]; [exact (CO t k p j E')|discriminate Eg|discriminate Eg|].
    injection Eg as -> -> ->. cbn [Ht]. own_tac.
  - intros t k j i E. destruct (Pre t _ E) as [E'|[(_ & Eg)|[(_ & Eg)|(_ & Eg)]]]; [exact (SS t k j i E')| |discriminate Eg|discriminate Eg].
    injection Eg as Ek -> ->. reflexivity.
Qed.

Lemma coverF : CommitCover Ht trF 1.
Proof.
  intros [|[|[|k]]] p Lk Lp; try lia; cbn in Lp; (destruct p as [|[|p]]; [| |lia]).
  - exists 0, 0. reflexivity.
  - exists 1, 1. reflexivity.
  - exists 6, 1. reflexivity.
  - exists 7, 0. reflexivity.
  - exists 10, 0. reflexivity.
  - exists 13, 1. reflexivity.
Qed.

Theorem coherence_not_once :
  GlobalCoherence Ht srcT trD /\ LifeSafe (local 0 trD) /\ LifeSafe (local 1 trD) /\ CommitCover Ht trD 1 /\ ~ CommitOnce trD.
Proof.
  destruct coherenceF as [CO SS].
  assert (Pre : forall t g, nth_error trD t = Some g -> nth_error trF t = Some g \/ g = GCommit 2 0 0).
  { intros t g E. unfold trD in E. destruct (Nat.lt_ge_cases t 14) as [L|L].
    - left. rewrite nth_error_app1 in E by (cbn; lia). exact E.
    - right. rewrite nth_error_app2 in E by (cbn; lia). cbn [length trF trT app] in E.
      destruct (t - 14) as [|d]; [|destruct d; discriminate E]. injection E as <-. reflexivity. }
  split; [split|].
  - intros t k p j E. destruct (Pre t _ E) as [E'|Eg]; [exact (CO t k p j E')|]. injection Eg as -> -> ->.
    exact (CO 10 2 0 0 eq_refl).
  - intros t k j i E. destruct (Pre t _ E) as [E'|Eg]; [exact (SS t k j i E')|discriminate Eg].
  - split; [change (local 0 trD) with (local 0 trT); exact life0_T|]. split.
    + change (local 1 trD) with (local 1 trF ++ [BCommit 0]). apply life_snoc; [exact lifeF1|].
      exists 0, 2, 0. unfold At. rewrite localF1. split; reflexivity.
    + split.
      * intros k p Lk Lp. destruct (coverF k p Lk Lp) as (t & j & E). exists t, j. unfold trD.
        rewrite nth_error_app1; [exact E|apply nth_error_Some; congruence].
      * intros O. specialize (O 10 14 2 0 0 0 eq_refl eq_refl). discriminate O.
Qed.

(** ** SD133 *)
Section Strong.
  Variable U : nat -> Type.
  Variable H : forall k, hop (U k).
  Variables (src owner : nat -> nat -> option nat).
  Variables (CR CW : nat -> Type) (cr : forall k, nat -> option (CR k)) (cw : forall k, nat -> option (CW k)).
  Variables (Rel : forall k, CR k -> CW (S k) -> Prop) (Mid : forall k, CW k -> CR k -> Prop).

  Theorem commit_exact tr n : GlobalCoherence H src tr -> CommitOnce tr -> CommitCover H tr n ->
    forall k p, k <= S n -> p < length (hr (H k)) ->
      exists t j, nth_error tr t = Some (GCommit k p j) /\ Own (H k) p j /\
        forall t' j', nth_error tr t' = Some (GCommit k p j') -> t' = t /\ j' = j.
  Proof.
    intros [CO _] O C k p Lk Lp. destruct (C k p Lk Lp) as (t & j & E). exists t, j.
    split; [exact E|]. split; [exact (CO t k p j E)|]. intros t' j' E'.
    pose proof (O t' t k p j' j E' E) as ->. rewrite E in E'. injection E' as ->. auto.
  Qed.

  Theorem chain_e2e_strong n tr :
    Segs H src n -> Bridges H n -> OwnerFaithful H owner n ->
    HopSI (H 0) -> HopSI (H (S n)) -> Exclusive (hr (H (S n))) ->
    SemSegs H src cr cw Rel n -> (forall k, 1 <= k <= n -> MidSafe H cr cw Mid k) ->
    (forall k, k <= n -> LifeSafe (local k tr)) -> GlobalCoherence H src tr -> CommitOnce tr -> CommitCover H tr n ->
    let s := srcN src owner n in
    E2EOrigin (H 0) (H (S n)) s /\ E2EExclusive (H (S n)) s /\
    SemFull _ _ _ (H (S n)) s (cr 0) (cw (S n)) (RelN Rel Mid n) /\
    (forall k p, k <= S n -> p < length (hr (H k)) ->
       exists t j, nth_error tr t = Some (GCommit k p j) /\ Own (H k) p j /\
         forall t' j', nth_error tr t' = Some (GCommit k p j') -> t' = t /\ j' = j) /\
    forall p, p < length (hr (H (S n))) ->
      exists t j i t0 j0, nth_error tr t = Some (GCommit (S n) p j) /\ s j = Some i /\
        t0 < t /\ nth_error tr t0 = Some (GCommit 0 i j0) /\ Back tr n j t i /\
        forall t1 j1, nth_error tr t1 = Some (GCommit 0 i j1) -> t1 = t0.
  Proof.
    intros Sg B OF S0 Sn Xn SS MS L GC O C s.
    destruct (chain_e2e U H src owner CR CW cr cw Rel Mid n tr Sg B OF S0 Sn Xn SS MS L GC) as (EO & EX & SF & LC).
    split; [exact EO|]. split; [exact EX|]. split; [exact SF|].
    split; [exact (commit_exact tr n GC O C)|].
    intros p Lp. destruct (C (S n) p (le_n _) Lp) as (t & j & E).
    destruct (LC t p j E) as (i & t0 & j0 & Ei & Lt & E0 & Bk).
    exists t, j, i, t0, j0. split; [exact E|]. split; [exact Ei|]. split; [exact Lt|]. split; [exact E0|].
    split; [exact Bk|]. intros t1 j1 E1. exact (O t1 t0 0 i j1 j0 E1 E0).
  Qed.
End Strong.

(** The full toy trace meets every premise of [chain_e2e_strong]. *)
Theorem toy_strong : LifeSafe (local 0 trF) /\ LifeSafe (local 1 trF) /\ GlobalCoherence Ht srcT trF /\
  CommitOnce trF /\ CommitCover Ht trF 1.
Proof.
  split; [rewrite localF0; exact life0_T|]. split; [exact lifeF1|]. split; [exact coherenceF|].
  split; [apply onceb_sound; reflexivity|exact coverF].
Qed.
