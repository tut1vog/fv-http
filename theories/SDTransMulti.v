(** * SD123-SD130 (file SDTransMulti): finite chains of strict one-to-one translations

    Hops [H 0], ..., [H (S n)], each on its own carrier [U k]; segment
    [k] reads on hop [k] and writes on hop [S k]; [src k] maps a writer
    id of hop [S k] to a commit position of hop [k].

    SD123 (SD-R49), the owner bridge.  On an intermediate hop a commit
    position and a writer id are different identities: [src k] returns
    a commit of hop [k], [src (k-1)] expects a writer of hop [k].
    [Own H p j]: commit [p] of hop [H] is a reader message owned by the
    writer message with id [j].  [own_exists] (from [HopSI]),
    [own_unique] (from [SDGeneric.WellAnchored]), [own_excl] (one writer
    message, one commit, from [Exclusive]).  [owner_fn]: the partial
    function, found by anchor; [owner_fn_faithful]: it is [Own] when the
    hop has integrity and distinct anchors.  [BridgeSafe]: the three
    conditions on the hop alone.

    SD124, sources.  [Path n j i]: the relational composite
    [src 0 ∘ Own ∘ src 1 ∘ ... ∘ Own ∘ src n].  [path_source] (every
    final write has a source; [TransSource] of each segment and
    [HopSI] of each bridge), [path_fun] (at most one;
    [WellAnchored]), [path_inj] (no source is carried twice; [TransInj]
    of each segment and [Exclusive] of each bridge).  [srcN]: the same
    through owner functions; [srcN_path]: it is [Path] when the owner
    functions are faithful.  [naive_source_wrong]: composing [src]
    directly, a commit position read as a writer id, names the wrong
    source; [bridge_needs_exclusive]: without [Exclusive] on the bridge
    one source reaches two final writes although each segment is
    injective.

    SD125-SD126, meaning.  Commit contents [cr k], write contents
    [cw k], segment relations [Rel k : CR k -> CW (S k)], hop relations
    [Mid k : CW k -> CR k] (what a writer wrote against what the reader
    of the same hop took).  [RelN n]: [Rel 0 ; Mid 1 ; Rel 1 ; ... ;
    Rel n].  [MidSafe k]: every commit of hop [k] with a recorded
    write content has a read content related by [Mid k].
    [path_sem]: [SemFull] of each segment and [MidSafe] of each bridge
    give, along every path, a related pair.  [chain_semfull]: the
    composite [srcN n] has [SemFull] for [RelN n].

    SD127-SD128, lifecycle.  One global trace of [gev]; a commit event
    [GCommit k p j] carries both identities of R49 (commit [p] of hop
    [k], owned by writer [j]).  [local k tr]: segment [k]'s trace, an
    order-preserving projection ([local_at_of], [local_at_to],
    [cnt_mono]); a commit of hop [S k] is [BCommit j] for segment [k]
    and [ACommit p] for segment [S k], one global event seen twice
    ([shared_once]).  [GlobalCoherence]: every commit event names an
    owner ([CommitOwned]) and every start event a source
    ([StartSourced]); both are per event.  [chain_life]: [LifeSafe] of
    each local trace and coherence give, for every final commit, a
    path to its source and a chain of starts and commits, each before
    the next ([Back]); [back_origin]: the source commit on hop [0]
    precedes the final commit.

    SD129-SD130.  [chain_e2e]: for every [n], the local conditions
    (segments, bridges, end hops, local lifecycles, coherence) give
    [E2EOrigin] and [E2EExclusive] (the frozen v13 definitions, for
    the composite [srcN n]), [SemFull] for [RelN n] and the lifecycle
    chain.  [chain3_e2e]: three hops.  [chain_e2e_0]: for [n = 0]
    the composite is [src 0] itself.  [toy_chain3]: every premise of
    [chain3_e2e] holds on a three-hop model whose middle hop numbers
    its writers against the order of its commits. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDTransChain.
Import ListNotations.

(** ** SD123: the owner bridge *)
Section Owner.
  Variables (U : Type) (H : hop U).

  Definition Own (p j : nat) : Prop :=
    exists m w, nth_error (hr H) p = Some m /\ In w (hw H) /\ w_id _ w = j /\ Owns m w.

  Definition BridgeSafe : Prop := HopSI H /\ Exclusive (hr H) /\ WellAnchored _ (hw H).

  Theorem own_exists : HopSI H -> forall p, p < length (hr H) -> exists j, Own p j.
  Proof.
    intros SI p L. destruct (nth_error (hr H) p) as [m|] eqn:E; [|apply nth_error_None in E; lia].
    destruct (SI m (nth_error_In _ _ E)) as (w & Iw & Ow). exists (w_id _ w), m, w. auto.
  Qed.

  Theorem own_unique : WellAnchored _ (hw H) -> forall p j j', Own p j -> Own p j' -> j = j'.
  Proof.
    intros WA p j j' (m & w & E & Iw & <- & Ow) (m' & w' & E' & Iw' & <- & Ow').
    rewrite E in E'. injection E' as <-. exact (proj2 (owner_unique _ _ m w w' WA Iw Iw' Ow Ow')).
  Qed.

  Theorem own_excl : Exclusive (hr H) -> forall p p' m m' w,
    nth_error (hr H) p = Some m -> nth_error (hr H) p' = Some m' -> Owns m w -> Owns m' w -> p = p'.
  Proof. intros X p p' m m' w E E' [A _] [A' _]. apply (X p p' m m' E E'). congruence. Qed.

  Variable eqb : U -> U -> bool.
  Hypothesis eqb_spec : forall a b, eqb a b = true <-> a = b.

  Definition owner_fn (p : nat) : option nat :=
    match nth_error (hr H) p with
    | Some m => option_map (w_id _) (find (fun w => eqb (w_anchor _ w) (r_anchor _ m)) (hw H))
    | None => None
    end.

  Theorem owner_fn_faithful : HopSI H -> WellAnchored _ (hw H) -> forall p j, owner_fn p = Some j <-> Own p j.
  Proof.
    intros SI WA p j. unfold owner_fn. split.
    - destruct (nth_error (hr H) p) as [m|] eqn:E; [|discriminate].
      destruct (find _ (hw H)) as [w|] eqn:F; [|discriminate]. intros Ej. injection Ej as <-.
      apply find_some in F as (Iw & Ew). apply eqb_spec in Ew.
      destruct (SI m (nth_error_In _ _ E)) as (w0 & Iw0 & Ow0).
      assert (w = w0) as <- by (apply WA; [exact Iw|exact Iw0|]; destruct Ow0 as [A _]; congruence).
      exists m, w. auto.
    - intros (m & w & E & Iw & <- & Ow). rewrite E.
      destruct (find (fun w => eqb (w_anchor _ w) (r_anchor _ m)) (hw H)) as [w'|] eqn:F.
      + apply find_some in F as (Iw' & Ew'). apply eqb_spec in Ew'.
        assert (w' = w) as -> by (apply WA; [exact Iw'|exact Iw|]; destruct Ow as [A _]; congruence). reflexivity.
      + pose proof (find_none _ _ F w Iw) as N. cbn in N. destruct Ow as [A _].
        assert (eqb (w_anchor _ w) (r_anchor _ m) = true) by (apply eqb_spec; congruence). congruence.
  Qed.
End Owner.

Arguments Own {U}. Arguments BridgeSafe {U}. Arguments owner_fn {U}.

(** ** SD124-SD130 *)
Section Multi.
  Variable U : nat -> Type.
  Variable H : forall k, hop (U k).
  Variable src : nat -> nat -> option nat.

  (** *** SD124: sources, as a relation *)
  Fixpoint Path (n j i : nat) : Prop :=
    match n with
    | 0 => src 0 j = Some i
    | S n' => exists p j', src n j = Some p /\ Own (H n) p j' /\ Path n' j' i
    end.

  Theorem path_source n : (forall k, k <= n -> TransSource (H k) (H (S k)) (src k)) ->
    (forall k, 1 <= k <= n -> HopSI (H k)) ->
    forall w, In w (hw (H (S n))) -> exists i, Path n (w_id _ w) i /\ i < length (hr (H 0)).
  Proof.
    induction n as [|n IH]; intros TS SI w Iw.
    - exact (TS 0 (le_n 0) w Iw).
    - destruct (TS (S n) (le_n _) w Iw) as (p & Ep & Lp).
      destruct (own_exists _ _ (SI (S n) ltac:(lia)) p Lp) as (j' & O).
      pose proof O as (m & u & _ & Iu & Eu & _).
      destruct (IH (fun k L => TS k ltac:(lia)) (fun k L => SI k ltac:(lia)) u Iu) as (i & P & Li).
      exists i. split; [|exact Li]. exists p, j'. rewrite <- Eu in O |- *. auto.
  Qed.

  Theorem path_fun n : (forall k, 1 <= k <= n -> WellAnchored _ (hw (H k))) ->
    forall j i i', Path n j i -> Path n j i' -> i = i'.
  Proof.
    induction n as [|n IH]; intros WA j i i' P P'; [cbn in P, P'; congruence|].
    destruct P as (p & j1 & E & O & P). destruct P' as (p' & j1' & E' & O' & P').
    rewrite E in E'. injection E' as <-.
    pose proof (own_unique _ _ (WA (S n) ltac:(lia)) p j1 j1' O O') as <-.
    exact (IH (fun k L => WA k ltac:(lia)) j1 i i' P P').
  Qed.

  Theorem path_inj n : (forall k, k <= n -> TransInj (H (S k)) (src k)) ->
    (forall k, 1 <= k <= n -> Exclusive (hr (H k))) ->
    forall w w' i, In w (hw (H (S n))) -> In w' (hw (H (S n))) -> Path n (w_id _ w) i -> Path n (w_id _ w') i -> w = w'.
  Proof.
    induction n as [|n IH]; intros TI X w w' i Iw Iw' P P'; [exact (TI 0 (le_n 0) w w' i Iw Iw' P P')|].
    destruct P as (p & j1 & E & (m & u & Em & Iu & <- & Ou) & P).
    destruct P' as (p' & j1' & E' & (m' & u' & Em' & Iu' & <- & Ou') & P').
    pose proof (IH (fun k L => TI k ltac:(lia)) (fun k L => X k ltac:(lia)) u u' i Iu Iu' P P') as <-.
    pose proof (own_excl _ _ (X (S n) ltac:(lia)) p p' m m' u Em Em' Ou Ou') as <-.
    exact (TI (S n) (le_n _) w w' p Iw Iw' E E').
  Qed.

  (** The relational end-to-end statements. *)
  Definition E2EOriginR (n : nat) : Prop :=
    forall m, In m (hr (H (S n))) -> exists w i ma wa, In w (hw (H (S n))) /\ Owns m w /\ Path n (w_id _ w) i /\
      nth_error (hr (H 0)) i = Some ma /\ In wa (hw (H 0)) /\ Owns ma wa.

  Definition E2EExclusiveR (n : nat) : Prop :=
    forall k k' m m' w w' i, nth_error (hr (H (S n))) k = Some m -> nth_error (hr (H (S n))) k' = Some m' ->
      In w (hw (H (S n))) -> In w' (hw (H (S n))) -> Owns m w -> Owns m' w' ->
      Path n (w_id _ w) i -> Path n (w_id _ w') i -> k = k'.

  Theorem chain_origin_r n : (forall k, k <= n -> TransSource (H k) (H (S k)) (src k)) ->
    (forall k, 1 <= k <= n -> HopSI (H k)) -> HopSI (H 0) -> HopSI (H (S n)) -> E2EOriginR n.
  Proof.
    intros TS SI S0 Sn m Im. destruct (Sn m Im) as (w & Iw & Ow).
    destruct (path_source n TS SI w Iw) as (i & P & Li).
    destruct (nth_error (hr (H 0)) i) as [ma|] eqn:Ea; [|apply nth_error_None in Ea; lia].
    destruct (S0 ma (nth_error_In _ _ Ea)) as (wa & Iwa & Owa). exists w, i, ma, wa. repeat (split; [assumption|]); assumption.
  Qed.

  Theorem chain_exclusive_r n : (forall k, k <= n -> TransInj (H (S k)) (src k)) ->
    (forall k, 1 <= k <= n -> Exclusive (hr (H k))) -> Exclusive (hr (H (S n))) -> E2EExclusiveR n.
  Proof.
    intros TI X Xn k k' m m' w w' i Ek Ek' Iw Iw' Ow Ow' P P'.
    pose proof (path_inj n TI X w w' i Iw Iw' P P') as <-. exact (own_excl _ _ Xn k k' m m' w Ek Ek' Ow Ow').
  Qed.

  (** *** SD124: sources, as a function *)
  Variable owner : nat -> nat -> option nat.

  Fixpoint srcN (n j : nat) : option nat :=
    match n with
    | 0 => src 0 j
    | S n' => match src n j with
              | Some p => match owner n p with Some j' => srcN n' j' | None => None end
              | None => None
              end
    end.

  Definition OwnerFaithful (n : nat) : Prop := forall k, 1 <= k <= n -> forall p j, owner k p = Some j <-> Own (H k) p j.

  Theorem srcN_path n : OwnerFaithful n -> forall j i, srcN n j = Some i <-> Path n j i.
  Proof.
    induction n as [|n IH]; intros OF j i; [reflexivity|].
    assert (OF' : OwnerFaithful n) by (intros k L; apply OF; lia).
    cbn [srcN Path]. split.
    - destruct (src (S n) j) as [p|] eqn:E; [|discriminate]. destruct (owner (S n) p) as [j'|] eqn:O; [|discriminate].
      intros Es. exists p, j'. split; [reflexivity|]. split; [apply (OF (S n) ltac:(lia)); exact O|]. apply IH; assumption.
    - intros (p & j' & E & O & P). rewrite E. apply (OF (S n) ltac:(lia)) in O. rewrite O. apply IH; assumption.
  Qed.

  Definition Segs (n : nat) : Prop :=
    forall k, k <= n -> TransSource (H k) (H (S k)) (src k) /\ TransInj (H (S k)) (src k).
  Definition Bridges (n : nat) : Prop := forall k, 1 <= k <= n -> BridgeSafe (H k).

  Theorem chain_struct n : Segs n -> Bridges n -> OwnerFaithful n ->
    TransSource (H 0) (H (S n)) (srcN n) /\ TransInj (H (S n)) (srcN n).
  Proof.
    intros Sg B OF. split.
    - intros w Iw. destruct (path_source n (fun k L => proj1 (Sg k L)) (fun k L => proj1 (B k L)) w Iw) as (i & P & Li).
      exists i. split; [apply srcN_path; assumption|exact Li].
    - intros w w' i Iw Iw' E E'. apply srcN_path in E, E'; try assumption.
      exact (path_inj n (fun k L => proj2 (Sg k L)) (fun k L => proj1 (proj2 (B k L))) w w' i Iw Iw' E E').
  Qed.

  (** *** SD125-SD126: meaning *)
  Variables (CR CW : nat -> Type) (cr : forall k, nat -> option (CR k)) (cw : forall k, nat -> option (CW k)).
  Variable Rel : forall k, CR k -> CW (S k) -> Prop.
  Variable Mid : forall k, CW k -> CR k -> Prop.

  Fixpoint RelN (n : nat) : CR 0 -> CW (S n) -> Prop :=
    match n return CR 0 -> CW (S n) -> Prop with
    | 0 => Rel 0
    | S n' => fun a c => exists b b', RelN n' a b /\ Mid (S n') b b' /\ Rel (S n') b' c
    end.

  Definition MidSafe (k : nat) : Prop :=
    forall p j b, Own (H k) p j -> cw k j = Some b -> exists b', cr k p = Some b' /\ Mid k b b'.

  Definition SemSegs (n : nat) : Prop := forall k, k <= n -> SemFull _ _ _ (H (S k)) (src k) (cr k) (cw (S k)) (Rel k).

  Theorem path_sem n : SemSegs n -> (forall k, 1 <= k <= n -> MidSafe k) ->
    forall w i, In w (hw (H (S n))) -> Path n (w_id _ w) i ->
      exists a c, cr 0 i = Some a /\ cw (S n) (w_id _ w) = Some c /\ RelN n a c.
  Proof.
    induction n as [|n IH]; intros SS MS w i Iw P.
    - destruct (SS 0 (le_n 0)) as (_ & Ot & Sp). destruct (Ot w Iw) as (c & Ec).
      destruct (Sp w i c Iw P Ec) as (a & Ea & R). exists a, c. auto.
    - destruct P as (p & j1 & E & O & P). pose proof O as (m & u & _ & Iu & Eu & _). subst j1.
      destruct (IH (fun k L => SS k ltac:(lia)) (fun k L => MS k ltac:(lia)) u i Iu P) as (a & b & Ea & Eb & Rab).
      destruct (MS (S n) ltac:(lia) p _ b O Eb) as (b' & Eb' & M).
      destruct (SS (S n) (le_n _)) as (_ & Ot & Sp). destruct (Ot w Iw) as (c & Ec).
      destruct (Sp w p c Iw E Ec) as (a' & Ea' & R). rewrite Eb' in Ea'. injection Ea' as <-.
      exists a, c. split; [exact Ea|]. split; [exact Ec|]. exists b, b'. auto.
  Qed.

  Theorem chain_semfull n : OwnerFaithful n -> SemSegs n -> (forall k, 1 <= k <= n -> MidSafe k) ->
    SemFull _ _ _ (H (S n)) (srcN n) (cr 0) (cw (S n)) (RelN n).
  Proof.
    intros OF SS MS. split; [|split].
    - intros w i Iw E. apply srcN_path in E; [|exact OF]. destruct (path_sem n SS MS w i Iw E) as (a & _ & Ea & _). eauto.
    - destruct n as [|n]; [exact (proj1 (proj2 (SS 0 (le_n 0))))|exact (proj1 (proj2 (SS (S n) (le_n _))))].
    - intros w i c Iw E Ec. apply srcN_path in E; [|exact OF].
      destruct (path_sem n SS MS w i Iw E) as (a & c' & Ea & Ec' & R). rewrite Ec in Ec'. injection Ec' as <-. eauto.
  Qed.
End Multi.

Arguments Path {U}. Arguments E2EOriginR {U}. Arguments E2EExclusiveR {U}.
Arguments OwnerFaithful {U}. Arguments Segs {U}. Arguments Bridges {U}.
Arguments RelN {CR CW}. Arguments MidSafe {U} H {CR CW}. Arguments SemSegs {U} H src {CR CW}.

(** ** SD127: one global trace, local projections *)
Inductive gev := GCommit (k p j : nat) | GCancel (k p : nat) | GStart (k j i : nat) | GFin (k j : nat) | GAbort (k j : nat).

Definition proj (k : nat) (g : gev) : option tev :=
  match g with
  | GCommit k' p j => if Nat.eqb k' k then Some (ACommit p) else if Nat.eqb k' (S k) then Some (BCommit j) else None
  | GCancel k' p => if Nat.eqb k' k then Some (ACancel p) else None
  | GStart k' j i => if Nat.eqb k' (S k) then Some (BStart j i) else None
  | GFin k' j => if Nat.eqb k' (S k) then Some (BFin j) else None
  | GAbort k' j => if Nat.eqb k' (S k) then Some (BAbort j) else None
  end.

Definition olist {T} (o : option T) : list T := match o with Some x => [x] | None => [] end.
Definition local (k : nat) (tr : list gev) : list tev := flat_map (fun g => olist (proj k g)) tr.
Definition cnt (k : nat) (tr : list gev) (t : nat) : nat := length (local k (firstn t tr)).

Lemma local_cons k g tr : local k (g :: tr) = olist (proj k g) ++ local k tr.
Proof. reflexivity. Qed.

Lemma cnt_S k g tr t : cnt k (g :: tr) (S t) = length (olist (proj k g)) + cnt k tr t.
Proof. unfold cnt. cbn [firstn]. rewrite local_cons, length_app. reflexivity. Qed.

Lemma local_at_of k tr t g e : nth_error tr t = Some g -> proj k g = Some e -> At (local k tr) (cnt k tr t) e.
Proof.
  revert t. induction tr as [|g0 tr IH]; intros t E P; [destruct t; discriminate|].
  destruct t as [|t].
  - injection E as ->. unfold At, cnt. cbn [firstn local flat_map length]. rewrite P. reflexivity.
  - cbn in E. unfold At. rewrite cnt_S, local_cons. rewrite nth_error_app2 by lia.
    replace (length (olist (proj k g0)) + cnt k tr t - length (olist (proj k g0))) with (cnt k tr t) by lia.
    exact (IH t E P).
Qed.

Lemma local_at_to k tr q e : At (local k tr) q e -> exists t g, nth_error tr t = Some g /\ proj k g = Some e /\ cnt k tr t = q.
Proof.
  revert q. induction tr as [|g0 tr IH]; intros q A; [destruct q; discriminate|].
  unfold At in A. rewrite local_cons in A. destruct (proj k g0) as [e0|] eqn:P.
  - destruct q as [|q].
    + cbn in A. injection A as <-. exists 0, g0. split; [reflexivity|]. split; [exact P|]. reflexivity.
    + cbn in A. destruct (IH q A) as (t & g & E & Pg & C). exists (S t), g. split; [exact E|]. split; [exact Pg|].
      rewrite cnt_S, P. cbn. lia.
  - cbn in A. destruct (IH q A) as (t & g & E & Pg & C). exists (S t), g. split; [exact E|]. split; [exact Pg|].
    rewrite cnt_S, P. cbn. lia.
Qed.

Lemma cnt_mono k tr t1 t2 : t1 <= t2 -> cnt k tr t1 <= cnt k tr t2.
Proof.
  revert t1 t2. induction tr as [|g tr IH]; intros t1 t2 L.
  - unfold cnt. rewrite !firstn_nil. lia.
  - destruct t1 as [|t1]; [unfold cnt; cbn; lia|]. destruct t2 as [|t2]; [lia|]. rewrite !cnt_S. specialize (IH t1 t2 ltac:(lia)). lia.
Qed.

Lemma cnt_lt k tr t1 t2 : cnt k tr t1 < cnt k tr t2 -> t1 < t2.
Proof. intros L. destruct (Nat.lt_ge_cases t1 t2) as [|G]; [assumption|]. pose proof (cnt_mono k tr t2 t1 G). lia. Qed.

Lemma proj_b k p j : proj k (GCommit (S k) p j) = Some (BCommit j).
Proof. unfold proj. destruct (Nat.eqb_spec (S k) k) as [E|_]; [lia|]. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma proj_a k p j : proj k (GCommit k p j) = Some (ACommit p).
Proof. unfold proj. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma proj_acommit k g p : proj k g = Some (ACommit p) -> exists j, g = GCommit k p j.
Proof.
  destruct g as [k' p' j|k' p'|k' j i|k' j|k' j]; cbn;
    repeat match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b) end; intros E; try discriminate E.
  all: injection E as ->; subst; eauto.
Qed.

Lemma proj_bstart k g j i : proj k g = Some (BStart j i) -> g = GStart (S k) j i.
Proof.
  destruct g as [k' p' j'|k' p'|k' j' i'|k' j'|k' j']; cbn;
    repeat match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b) end; intros E; try discriminate E.
  injection E as -> ->. subst. reflexivity.
Qed.

(** A commit of hop [S k] is one global event, seen by two segments. *)
Definition CommitOnce (tr : list gev) : Prop :=
  forall t t' k p j j', nth_error tr t = Some (GCommit k p j) -> nth_error tr t' = Some (GCommit k p j') -> t = t'.

Theorem shared_once k tr t p j : nth_error tr t = Some (GCommit (S k) p j) ->
  At (local k tr) (cnt k tr t) (BCommit j) /\ At (local (S k) tr) (cnt (S k) tr t) (ACommit p) /\
  (CommitOnce tr -> forall t' j', nth_error tr t' = Some (GCommit (S k) p j') -> t' = t).
Proof.
  intros E. split; [exact (local_at_of k tr t _ _ E (proj_b k p j))|].
  split; [exact (local_at_of (S k) tr t _ _ E (proj_a (S k) p j))|].
  intros C t' j' E'. exact (C t' t (S k) p j' j E' E).
Qed.

(** ** SD128: lifecycle along the chain *)
Section Life.
  Variable U : nat -> Type.
  Variable H : forall k, hop (U k).
  Variable src : nat -> nat -> option nat.
  Variable tr : list gev.

  Definition CommitOwned : Prop := forall t k p j, nth_error tr t = Some (GCommit k p j) -> Own (H k) p j.
  Definition StartSourced : Prop := forall t k j i, nth_error tr t = Some (GStart (S k) j i) -> src k j = Some i.
  Definition GlobalCoherence : Prop := CommitOwned /\ StartSourced.

  Fixpoint Back (n j t i : nat) : Prop :=
    match n with
    | 0 => exists ts tc j0, ts < t /\ nth_error tr ts = Some (GStart 1 j i) /\ tc < t /\ nth_error tr tc = Some (GCommit 0 i j0)
    | S n' => exists p ts tc j', ts < t /\ nth_error tr ts = Some (GStart (S n) j p) /\ tc < t /\
                nth_error tr tc = Some (GCommit n p j') /\ Back n' j' tc i
    end.

  Theorem chain_life n : (forall k, k <= n -> LifeSafe (local k tr)) -> GlobalCoherence ->
    forall t p j, nth_error tr t = Some (GCommit (S n) p j) -> exists i, Path H src n j i /\ Back n j t i.
  Proof.
    intros L [CO SS]. induction n as [|n IH]; intros t p j E;
      (destruct (L _ (le_n _) _ j (local_at_of _ tr t _ _ E (proj_b _ p j))) as (i' & q & q' & Aq & Lq & Aq' & Lq');
       destruct (local_at_to _ tr q _ Aq) as (ts & g & Eg & Pg & Cg); apply proj_bstart in Pg; subst g;
       destruct (local_at_to _ tr q' _ Aq') as (tc & g' & Eg' & Pg' & Cg'); apply proj_acommit in Pg' as (j'' & ->);
       pose proof (SS ts _ j i' Eg) as Es;
       subst q q'; pose proof (cnt_lt _ _ _ _ Lq) as Lts; pose proof (cnt_lt _ _ _ _ Lq') as Ltc).
    - exists i'. split; [exact Es|]. exists ts, tc, j''. auto.
    - destruct (IH (fun k Lk => L k ltac:(lia)) tc i' j'' Eg') as (i & P & B).
      exists i. split; [exists i', j''; split; [exact Es|]; split; [exact (CO tc _ i' j'' Eg')|exact P]|].
      exists i', ts, tc, j''. auto.
  Qed.

  Theorem back_origin n j t i : Back n j t i -> exists t0 j0, t0 < t /\ nth_error tr t0 = Some (GCommit 0 i j0).
  Proof.
    revert j t. induction n as [|n IH]; intros j t B.
    - destruct B as (ts & tc & j0 & _ & _ & L & E). eauto.
    - destruct B as (p & ts & tc & j' & _ & _ & L & _ & B). destruct (IH j' tc B) as (t0 & j0 & L0 & E0).
      exists t0, j0. split; [lia|exact E0].
  Qed.
End Life.

Arguments CommitOwned {U}. Arguments GlobalCoherence {U}.

(** ** SD129-SD130: the chain theorem *)
Section Chain.
  Variable U : nat -> Type.
  Variable H : forall k, hop (U k).
  Variables (src owner : nat -> nat -> option nat).
  Variables (CR CW : nat -> Type) (cr : forall k, nat -> option (CR k)) (cw : forall k, nat -> option (CW k)).
  Variables (Rel : forall k, CR k -> CW (S k) -> Prop) (Mid : forall k, CW k -> CR k -> Prop).

  Theorem chain_e2e n tr :
    Segs H src n -> Bridges H n -> OwnerFaithful H owner n ->
    HopSI (H 0) -> HopSI (H (S n)) -> Exclusive (hr (H (S n))) ->
    SemSegs H src cr cw Rel n -> (forall k, 1 <= k <= n -> MidSafe H cr cw Mid k) ->
    (forall k, k <= n -> LifeSafe (local k tr)) -> GlobalCoherence H src tr ->
    let s := srcN src owner n in
    E2EOrigin (H 0) (H (S n)) s /\ E2EExclusive (H (S n)) s /\
    SemFull _ _ _ (H (S n)) s (cr 0) (cw (S n)) (RelN Rel Mid n) /\
    forall t p j, nth_error tr t = Some (GCommit (S n) p j) ->
      exists i t0 j0, s j = Some i /\ t0 < t /\ nth_error tr t0 = Some (GCommit 0 i j0) /\ Back tr n j t i.
  Proof.
    intros Sg B OF S0 Sn Xn SS MS L GC s. destruct (chain_struct U H src owner n Sg B OF) as (TS & TI).
    split; [exact (e2e_origin _ _ _ _ _ S0 Sn TS)|]. split; [exact (e2e_exclusive _ _ _ TI Xn)|].
    split; [exact (chain_semfull U H src owner CR CW cr cw Rel Mid n OF SS MS)|].
    intros t p j E. destruct (chain_life U H src tr n L GC t p j E) as (i & P & Bk).
    destruct (back_origin tr n j t i Bk) as (t0 & j0 & Lt & E0).
    exists i, t0, j0. split; [apply (srcN_path U H src owner n OF); exact P|]. auto.
  Qed.

  (** For one segment the composite source is the segment's own. *)
  Theorem chain_e2e_0 : srcN src owner 0 = src 0 /\ (forall j i, Path H src 0 j i <-> src 0 j = Some i).
  Proof. split; reflexivity. Qed.
End Chain.

Lemma le1 (P : nat -> Prop) : P 0 -> P 1 -> forall k, k <= 1 -> P k.
Proof. intros P0 P1 [|[|k]] L; [exact P0|exact P1|lia]. Qed.

Lemma eq1 (P : nat -> Prop) : P 1 -> forall k, 1 <= k <= 1 -> P k.
Proof. intros P1 k L. replace k with 1 by lia. exact P1. Qed.

(** Three hops, two segments, one bridge. *)
Theorem chain3_e2e (U : nat -> Type) (H : forall k, hop (U k)) (src owner : nat -> nat -> option nat)
  (CR CW : nat -> Type) (cr : forall k, nat -> option (CR k)) (cw : forall k, nat -> option (CW k))
  (Rel : forall k, CR k -> CW (S k) -> Prop) (Mid : forall k, CW k -> CR k -> Prop) tr :
  TransSource (H 0) (H 1) (src 0) -> TransInj (H 1) (src 0) -> TransSource (H 1) (H 2) (src 1) -> TransInj (H 2) (src 1) ->
  BridgeSafe (H 1) -> (forall p j, owner 1 p = Some j <-> Own (H 1) p j) ->
  HopSI (H 0) -> HopSI (H 2) -> Exclusive (hr (H 2)) ->
  SemFull _ _ _ (H 1) (src 0) (cr 0) (cw 1) (Rel 0) -> SemFull _ _ _ (H 2) (src 1) (cr 1) (cw 2) (Rel 1) ->
  MidSafe H cr cw Mid 1 ->
  LifeSafe (local 0 tr) -> LifeSafe (local 1 tr) -> GlobalCoherence H src tr ->
  let s := srcN src owner 1 in
  E2EOrigin (H 0) (H 2) s /\ E2EExclusive (H 2) s /\ SemFull _ _ _ (H 2) s (cr 0) (cw 2) (RelN Rel Mid 1) /\
  forall t p j, nth_error tr t = Some (GCommit 2 p j) ->
    exists i t0 j0, s j = Some i /\ t0 < t /\ nth_error tr t0 = Some (GCommit 0 i j0) /\ Back tr 1 j t i.
Proof.
  intros TS0 TI0 TS1 TI1 B OF S0 S2 X2 SF0 SF1 MS L0 L1 GC.
  apply (chain_e2e U H src owner CR CW cr cw Rel Mid 1 tr); try assumption;
    intros [|[|k]] Lk; try lia; cbv beta; first [assumption | split; assumption].
Qed.

(** ** Witnesses.  Carriers are byte offsets; the middle hop numbers its
    writers against the order of its commits: commit 0 is written by
    writer 1, commit 1 by writer 0. *)
Definition hopM : hop nat := Hop [WM 1 0 (iv 0 4); WM 0 4 (iv 4 9)] [RM 0 (iv 0 4); RM 4 (iv 4 9)].
Definition UT (_ : nat) : Type := nat.
Definition Ht (k : nat) : hop (UT k) := match k with 1 => hopM | _ => hopB end.
Definition srcT (_ : nat) : nat -> option nat := srcB.
Definition ownT (k : nat) : nat -> option nat := owner_fn (Ht k) Nat.eqb.

Ltac own_tac := eexists; eexists; split; [reflexivity|];
  split; [cbn; (left; reflexivity) + (right; left; reflexivity)|]; split; [reflexivity|apply owns_refl].

Lemma hopB_bridge : BridgeSafe hopB.
Proof.
  destruct trans_nonvacuous as (_ & SB & _ & _ & _ & XB & _). split; [exact SB|]. split; [exact XB|].
  intros w w' [<-|[<-|[]]] [<-|[<-|[]]]; cbn; congruence.
Qed.

Lemma hopM_bridge : BridgeSafe hopM.
Proof.
  split; [|split].
  - intros m [<-|[<-|[]]]; [exists (WM 1 0 (iv 0 4))|exists (WM 0 4 (iv 4 9))]; (split; [cbn; auto|apply owns_refl]).
  - intros [|[|j]] [|[|k]] a b Ea Eb E; cbn in Ea, Eb; try discriminate;
      try (destruct j; discriminate); try (destruct k; discriminate); injection Ea as <-; injection Eb as <-;
      cbn in E; congruence.
  - intros w w' [<-|[<-|[]]] [<-|[<-|[]]]; cbn; congruence.
Qed.

Lemma hopM_own p j : Own hopM p j <-> (p = 0 /\ j = 1) \/ (p = 1 /\ j = 0).
Proof.
  split.
  - intros (m & w & E & Iw & <- & [A _]). destruct p as [|[|p]]; cbn in E; [| |destruct p; discriminate E];
      injection E as <-; destruct Iw as [<-|[<-|[]]]; cbn in A |- *; try discriminate A; auto.
  - intros [[-> ->]|[-> ->]]; own_tac.
Qed.

Lemma ownT_faithful : OwnerFaithful Ht ownT 1.
Proof.
  intros k L p j. replace k with 1 by lia. unfold ownT. cbn [Ht].
  destruct hopM_bridge as (S & _ & W). exact (owner_fn_faithful nat hopM Nat.eqb Nat.eqb_eq S W p j).
Qed.

Lemma segs_T : Segs Ht srcT 1.
Proof.
  intros [|[|k]] L; [| |lia]; cbn [Ht srcT].
  - split.
    + intros w [<-|[<-|[]]]; cbn; eexists; (split; [reflexivity|lia]).
    + intros w w' i [<-|[<-|[]]] [<-|[<-|[]]]; cbn; congruence.
  - split.
    + intros w [<-|[<-|[]]]; cbn; eexists; (split; [reflexivity|lia]).
    + intros w w' i [<-|[<-|[]]] [<-|[<-|[]]]; cbn; congruence.
Qed.

(** SD-R49: the composite through the owner bridge names commit 1 of
    hop 0; composing [src] directly names commit 0. *)
Definition naiveT (j : nat) : option nat := match srcB j with Some p => srcB p | None => None end.

Theorem naive_source_wrong :
  srcN srcT ownT 1 0 = Some 1 /\ Path Ht srcT 1 0 1 /\ ~ Path Ht srcT 1 0 0 /\ naiveT 0 = Some 0.
Proof.
  assert (P : Path Ht srcT 1 0 1) by (exists 0, 1; split; [reflexivity|]; split; [apply hopM_own; auto|reflexivity]).
  split; [reflexivity|]. split; [exact P|]. split; [|reflexivity].
  intros P0. pose proof (path_fun UT Ht srcT 1 (fun k L => ltac:(replace k with 1 by lia; exact (proj2 (proj2 hopM_bridge))))
    0 1 0 P P0). discriminate.
Qed.

(** Without [Exclusive] on the bridge: one write of hop 1 read twice. *)
Definition hop0X : hop nat := Hop [WM 0 0 (iv 0 4)] [RM 0 (iv 0 4)].
Definition HX (k : nat) : hop (UT k) := match k with 0 => hop0X | 1 => hopB2 | _ => hopB end.

Theorem bridge_needs_exclusive :
  TransInj (HX 1) (srcT 0) /\ TransInj (HX 2) (srcT 1) /\ HopSI (HX 1) /\ WellAnchored _ (hw (HX 1)) /\
  ~ Exclusive (hr (HX 1)) /\ Path HX srcT 1 0 0 /\ Path HX srcT 1 1 0 /\
  exists w w', In w (hw (HX 2)) /\ In w' (hw (HX 2)) /\ w <> w' /\ Path HX srcT 1 (w_id _ w) 0 /\ Path HX srcT 1 (w_id _ w') 0.
Proof.
  destruct e2e_needs_exclusive as (S2 & TI2 & _). destruct trans_nonvacuous as (_ & _ & _ & TIB & _).
  assert (O : forall p, p < 2 -> Own hopB2 p 0).
  { intros [|[|p]] L; [| |lia]; eexists; exists (WM 0 0 (iv 0 4)); (split; [reflexivity|]); (split; [cbn; auto|]);
      (split; [reflexivity|]); [apply owns_refl|split; [reflexivity|unfold iv; intros u Hu; cbn in *; lia]]. }
  assert (P0 : Path HX srcT 1 0 0) by (exists 0, 0; split; [reflexivity|]; split; [apply O; lia|reflexivity]).
  assert (P1 : Path HX srcT 1 1 0) by (exists 1, 0; split; [reflexivity|]; split; [apply O; lia|reflexivity]).
  split; [exact TI2|]. split; [exact TIB|]. split; [exact S2|].
  split; [intros w w' [<-|[]] [<-|[]] _; reflexivity|].
  split; [intros X; specialize (X 0 1 _ _ eq_refl eq_refl eq_refl); discriminate X|].
  split; [exact P0|]. split; [exact P1|].
  exists (WM 0 0 (iv 0 4)), (WM 1 4 (iv 4 9)). split; [cbn; auto|]. split; [cbn; auto|]. split; [discriminate|]. auto.
Qed.

(** Meaning on the toy chain: commit contents of hop 0 are 10, 20; a
    writer carries the content of its source; a reader takes its owner's. *)
Definition crT (k : nat) : nat -> option (UT k) := match k with 0 => fun p => nth_error [10; 20] p | _ => fun p => nth_error [20; 10] p end.
Definition cwT (k : nat) : nat -> option (UT k) := match k with 1 => fun j => nth_error [10; 20] j | _ => fun j => nth_error [20; 10] j end.
Definition RelT (k : nat) (a : UT k) (b : UT (S k)) : Prop := a = b.
Definition MidT (k : nat) (b : UT k) (b' : UT k) : Prop := b = b'.

Lemma semsegs_T : SemSegs Ht srcT crT cwT RelT 1.
Proof.
  intros [|[|k]] L; [| |lia]; (split; [|split]); cbn [Ht].
  all: try (intros w i [<-|[<-|[]]] Ei; cbn in Ei; injection Ei as <-; eexists; exact eq_refl).
  all: try (intros w [<-|[<-|[]]]; eexists; exact eq_refl).
  all: intros w i b [<-|[<-|[]]] Ei Eb; cbn in Ei, Eb; injection Ei as <-; injection Eb as <-; eexists; split; exact eq_refl.
Qed.

Lemma midsafe_T : MidSafe Ht crT cwT MidT 1.
Proof.
  intros p j b O E. cbn [Ht] in O. apply hopM_own in O as [[-> ->]|[-> ->]]; cbn in E; injection E as <-; eexists; split; exact eq_refl.
Qed.

(** The direct composite breaks meaning: hop 2's write 0 carries 20,
    the commit it names on hop 0 holds 10. *)
Theorem naive_not_sem : ~ SemPres hopB naiveT (crT 0) (cwT 2) (fun a b : nat => a = b).
Proof.
  intros Sp. destruct (Sp (WM 0 0 (iv 0 4)) 0 20 ltac:(cbn; auto) eq_refl eq_refl) as (a & Ea & R).
  cbn in Ea. injection Ea as <-. discriminate R.
Qed.

(** Lifecycle on the toy chain: hop 0 commits both, segment 0 writes
    both onto hop 1, hop 1 commits them (commit 0 is writer 1's),
    segment 1 forwards commit 0, hop 2 commits it. *)
Definition trT : list gev :=
  [GCommit 0 0 0; GCommit 0 1 1; GStart 1 0 0; GFin 1 0; GStart 1 1 1; GFin 1 1; GCommit 1 0 1; GCommit 1 1 0;
   GStart 2 0 0; GFin 2 0; GCommit 2 0 0].

Lemma local0_T : local 0 trT = [ACommit 0; ACommit 1; BStart 0 0; BFin 0; BStart 1 1; BFin 1; BCommit 1; BCommit 0].
Proof. reflexivity. Qed.

Lemma local1_T : local 1 trT = [ACommit 0; ACommit 1; BStart 0 0; BFin 0; BCommit 0].
Proof. reflexivity. Qed.

Lemma life0_T : LifeSafe (local 0 trT).
Proof.
  intros p j E. unfold At in *. rewrite local0_T in *.
  destruct (Nat.lt_ge_cases p 8) as [Lp|Lp]; [|rewrite (proj2 (nth_error_None _ _)) in E by (cbn; lia); discriminate E].
  destruct p as [|[|[|[|[|[|[|[|p]]]]]]]]; try lia; cbn in E; try discriminate E; injection E as <-.
  - exists 1, 4, 1. repeat split; (reflexivity || lia).
  - exists 0, 2, 0. repeat split; (reflexivity || lia).
Qed.

Lemma life1_T : LifeSafe (local 1 trT).
Proof.
  intros p j E. unfold At in *. rewrite local1_T in *.
  destruct (Nat.lt_ge_cases p 5) as [Lp|Lp]; [|rewrite (proj2 (nth_error_None _ _)) in E by (cbn; lia); discriminate E].
  destruct p as [|[|[|[|[|p]]]]]; try lia; cbn in E; try discriminate E; injection E as <-.
  exists 0, 2, 0. repeat split; (reflexivity || lia).
Qed.

Lemma coherence_T : GlobalCoherence Ht srcT trT.
Proof.
  split.
  - intros t k p j E. destruct (Nat.lt_ge_cases t 11) as [Lt|Lt]; [|rewrite (proj2 (nth_error_None _ _)) in E by (cbn; lia); discriminate E].
    destruct t as [|[|[|[|[|[|[|[|[|[|[|t]]]]]]]]]]]; try lia; cbn in E; try discriminate E;
      injection E as <- <- <-; cbn [Ht]; try (apply hopM_own; auto); own_tac.
  - intros t k j i E. destruct (Nat.lt_ge_cases t 11) as [Lt|Lt]; [|rewrite (proj2 (nth_error_None _ _)) in E by (cbn; lia); discriminate E].
    destruct t as [|[|[|[|[|[|[|[|[|[|[|t]]]]]]]]]]]; try lia; cbn in E; try discriminate E;
      injection E as <- <- <-; reflexivity.
Qed.

(** SD129 is not vacuous: every premise of [chain3_e2e] holds on the toy
    chain, and its conclusion names commit 1 of hop 0 as the source of
    hop 2's commit, committed at position 1 of the global trace. *)
Theorem toy_chain3 :
  let s := srcN srcT ownT 1 in
  E2EOrigin (Ht 0) (Ht 2) s /\ E2EExclusive (Ht 2) s /\ SemFull _ _ _ (Ht 2) s (crT 0) (cwT 2) (RelN RelT MidT 1) /\
  s 0 = Some 1 /\ (exists t0 j0, t0 < 10 /\ nth_error trT t0 = Some (GCommit 0 1 j0)) /\ Back trT 1 0 10 1.
Proof.
  destruct (segs_T 0 ltac:(lia)) as (TS0 & TI0). destruct (segs_T 1 ltac:(lia)) as (TS1 & TI1).
  destruct hopB_bridge as (SB & XB & _).
  destruct (chain3_e2e UT Ht srcT ownT UT UT crT cwT RelT MidT trT TS0 TI0 TS1 TI1 hopM_bridge
              (ownT_faithful 1 ltac:(lia)) SB SB XB (semsegs_T 0 ltac:(lia)) (semsegs_T 1 ltac:(lia)) midsafe_T
              life0_T life1_T coherence_T) as (EO & EX & SF & L).
  destruct (L 10 0 0 eq_refl) as (i & t0 & j0 & Ei & Lt & E0 & B).
  assert (i = 1) as -> by (cbn in Ei; congruence).
  split; [exact EO|]. split; [exact EX|]. split; [exact SF|]. split; [reflexivity|]. split; [eauto|exact B].
Qed.
