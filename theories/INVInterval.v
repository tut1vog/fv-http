(** * INV41-INV48 (file INVInterval): ordered event chains and interval sources

    INV-V.  On top of [INVCore], [INVEvent], [INVChain], and [SDGeneric]
    (the protocol-independent part of SD, which uses only [Stdlib]).
    Nothing here mentions HTTP.

    INV41 (audit, in [docs/inv-v5.md]): [INVChain] relates events but not
    positions; [SDGeneric] has footprints ([Owns], [StructIntegrity],
    [Exclusive]) as predicates on a carrier, without order; DA histories
    are lists of messages.  This file adds positions and half-open
    intervals and connects them to both.
    INV42 [InIv], [IvAt], [Tiling]: half-open intervals, the interval at an
    index, intervals laid end to end; [segs]: the intervals of the pieces
    of a concatenation.
    INV43 [tiling_unique], [tiling_cover], [tiling_order], [tiling_owned]:
    in a tiling every position in range has exactly one interval, and
    intervals keep the order of their indices; [overlap_not_unique],
    [disjoint_not_cover], [cover_not_tiling]: non-overlap, coverage and
    order are separate.  [tiling_si]: read intervals that are written
    intervals give SD's [StructIntegrity] and [Exclusive], and the writer
    is unique ([tiling_anchored]).
    INV44 [causal_comp]: [INVChain.Causal] composes when the intermediate
    events carry one clock; [causal_two_clocks]: with two clocks it does
    not.
    INV45 [amo_chain]: at-most-once through a chain of any finite length.
    INV46 [amo_filter], [amo_chain_terminal]: in every layer, keep only
    terminal events; at-most-once on terminal events then holds through
    the chain, even when a layer is one-to-many.
    INV47 [tiling_app], [tiling_prefix], [tiling_shift], [segs_app]: tilings
    are stable under extension, prefixes and shifts; [segs_at]: a
    position of a concatenation is inside the interval of the piece that
    contains it; [merge_not_reflect]: a coarser projection loses which
    piece a position came from.
    INV48 [obsfwdsim_compose]: observation-keeping simulations compose;
    [trace_transfer2]: an observation-trace property moves across two
    layers. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import INVCore INVEvent INVChain SDGeneric.
Import ListNotations.

Lemma nth_lt {T} (l : list T) i x : nth_error l i = Some x -> i < length l.
Proof. intros E. apply nth_error_Some. rewrite E. discriminate. Qed.

(** ** INV42: positions and intervals *)
Definition Iv := (nat * nat)%type.
Definition InIv (p : nat) (iv : Iv) : Prop := fst iv <= p < snd iv.
Definition IvAt (ivs : list Iv) (i p : nat) : Prop := exists iv, nth_error ivs i = Some iv /\ InIv p iv.

(** Non-empty intervals laid end to end from [s]. *)
Fixpoint Tiling (s : nat) (ivs : list Iv) : Prop :=
  match ivs with
  | [] => True
  | iv :: t => fst iv = s /\ fst iv < snd iv /\ Tiling (snd iv) t
  end.
Fixpoint tend (s : nat) (ivs : list Iv) : nat :=
  match ivs with [] => s | iv :: t => tend (snd iv) t end.

(** The intervals of the pieces of a concatenation, from [s]. *)
Fixpoint segs {B} (s : nat) (ls : list (list B)) : list Iv :=
  match ls with [] => [] | l :: t => (s, s + length l) :: segs (s + length l) t end.

Lemma tiling_bounds s ivs : Tiling s ivs -> s <= tend s ivs /\ forall i iv, nth_error ivs i = Some iv -> s <= fst iv /\ snd iv <= tend s ivs.
Proof.
  revert s. induction ivs as [|[a b] t IH]; intros s H; cbn in *.
  - split; [lia|intros [|i] iv E; discriminate E].
  - destruct H as (-> & Lt & Ht). destruct (IH b Ht) as (L & Hi). split; [lia|].
    intros [|i] iv E; cbn in E; [injection E as <-; cbn; lia|]. destruct (Hi i iv E). lia.
Qed.

(** ** INV43 *)
Theorem tiling_order s ivs i j a b : Tiling s ivs -> nth_error ivs i = Some a -> nth_error ivs j = Some b -> i < j -> snd a <= fst b.
Proof.
  revert s i j. induction ivs as [|[x y] t IH]; intros s i j H Ei Ej Lt; [destruct i; discriminate Ei|].
  destruct H as (_ & _ & Ht). destruct j as [|j]; [lia|]. cbn in Ej.
  destruct i as [|i]; cbn in Ei.
  - injection Ei as <-. destruct (tiling_bounds y t Ht) as (_ & Hb). destruct (Hb j b Ej). cbn. lia.
  - exact (IH y i j Ht Ei Ej ltac:(lia)).
Qed.

Theorem tiling_unique s ivs i j p : Tiling s ivs -> IvAt ivs i p -> IvAt ivs j p -> i = j.
Proof.
  intros H (a & Ea & Ia) (b & Eb & Ib). unfold InIv in *.
  destruct (Nat.lt_trichotomy i j) as [Lt|[E|Lt]]; [|exact E|].
  - pose proof (tiling_order s ivs i j a b H Ea Eb Lt). lia.
  - pose proof (tiling_order s ivs j i b a H Eb Ea Lt). lia.
Qed.

Theorem tiling_cover s ivs p : Tiling s ivs -> s <= p < tend s ivs -> exists i, IvAt ivs i p.
Proof.
  revert s. induction ivs as [|[a b] t IH]; intros s H L; cbn in *; [lia|].
  destruct H as (-> & Lt & Ht). destruct (Nat.lt_ge_cases p b) as [Lp|Lp].
  - exists 0. exists (s, b). split; [reflexivity|unfold InIv; cbn; lia].
  - destruct (IH b Ht ltac:(lia)) as (i & iv & E & I). exists (S i), iv. auto.
Qed.

Theorem tiling_owned s ivs p : Tiling s ivs -> s <= p < tend s ivs ->
  Owned nat nat (fun i q => IvAt ivs i q) (seq 0 (length ivs)) p.
Proof.
  intros H L. destruct (tiling_cover s ivs p H L) as (i & Hi). exists i.
  destruct Hi as (iv & E & I). split; [apply in_seq; split; [lia|apply nth_error_Some; rewrite E; discriminate]|].
  split; [exists iv; auto|]. intros j _ Hj. exact (tiling_unique s ivs j i p H Hj (ex_intro _ iv (conj E I))).
Qed.

(** Earlier positions belong to intervals with no larger index. *)
Theorem tiling_mono s ivs i j p q : Tiling s ivs -> IvAt ivs i p -> IvAt ivs j q -> p < q -> i <= j.
Proof.
  intros H (a & Ea & Ia) (b & Eb & Ib) Lpq. unfold InIv in *. destruct (Nat.lt_ge_cases j i) as [Lt|]; [|lia].
  pose proof (tiling_order s ivs j i b a H Eb Ea Lt). lia.
Qed.

Theorem overlap_not_unique : IvAt [(0, 2); (1, 3)] 0 1 /\ IvAt [(0, 2); (1, 3)] 1 1.
Proof. split; [exists (0, 2)|exists (1, 3)]; split; try reflexivity; unfold InIv; cbn; lia. Qed.

Theorem disjoint_not_cover : (forall i j p, IvAt [(0, 1); (2, 3)] i p -> IvAt [(0, 1); (2, 3)] j p -> i = j) /\
  ~ exists i, IvAt [(0, 1); (2, 3)] i 1.
Proof.
  split.
  - intros [|[|[]]] [|[|[]]] p (a & Ea & Ia) (b & Eb & Ib); cbn in Ea, Eb; try discriminate; try reflexivity;
      injection Ea as <-; injection Eb as <-; unfold InIv in *; cbn in *; lia.
  - intros (i & iv & E & I). destruct i as [|[|[]]]; cbn in E; try discriminate; injection E as <-; unfold InIv in I; cbn in I; lia.
Qed.

Theorem cover_not_tiling : (forall p, p < 2 -> exists i, IvAt [(1, 2); (0, 1)] i p) /\ ~ Tiling 0 [(1, 2); (0, 1)].
Proof.
  split.
  - intros p L. destruct p as [|[|p]]; [exists 1, (0, 1)|exists 0, (1, 2)|lia]; split; try reflexivity; unfold InIv; cbn; lia.
  - intros (E & _). discriminate E.
Qed.

(** *** Adapter to [SDGeneric] on the position carrier *)
Definition iv_w (i : nat) (iv : Iv) : wmsg nat := WM i (fst iv) (fun u => InIv u iv).
Definition iv_r (iv : Iv) : rmsg nat := RM (fst iv) (fun u => InIv u iv).
Fixpoint iv_ws (i : nat) (ivs : list Iv) : list (wmsg nat) :=
  match ivs with [] => [] | iv :: t => iv_w i iv :: iv_ws (S i) t end.

Lemma iv_ws_in i ivs w : In w (iv_ws i ivs) -> exists k iv, nth_error ivs k = Some iv /\ w = iv_w (i + k) iv.
Proof.
  revert i. induction ivs as [|iv t IH]; intros i I; [destruct I|].
  destruct I as [<-|I]; [exists 0, iv; split; [reflexivity|f_equal; lia]|].
  destruct (IH (S i) I) as (k & iv' & E & ->). exists (S k), iv'. split; [exact E|f_equal; lia].
Qed.

Lemma iv_ws_nth i ivs k iv : nth_error ivs k = Some iv -> In (iv_w (i + k) iv) (iv_ws i ivs).
Proof.
  revert i k. induction ivs as [|a t IH]; intros i k E; [destruct k; discriminate E|].
  destruct k as [|k]; cbn in E; [injection E as <-; left; f_equal; lia|].
  right. replace (i + S k) with (S i + k) by lia. exact (IH (S i) k E).
Qed.

Lemma tiling_nonempty s ivs k a : Tiling s ivs -> nth_error ivs k = Some a -> fst a < snd a.
Proof.
  revert s k. induction ivs as [|[x y] t IH]; intros s k H E; [destruct k; discriminate E|].
  destruct H as (_ & L & Ht). destruct k as [|k]; cbn in E; [injection E as <-; exact L|exact (IH y k Ht E)].
Qed.

(** Writers of a tiling have distinct anchors. *)
Theorem tiling_anchored s ivs : Tiling s ivs -> WellAnchored nat (iv_ws 0 ivs).
Proof.
  intros H w w' I I' E. apply iv_ws_in in I as (k & a & Ek & ->). apply iv_ws_in in I' as (k' & b & Ek' & ->).
  cbn in E. pose proof (tiling_nonempty s ivs k a H Ek). pose proof (tiling_nonempty s ivs k' b H Ek').
  assert (k = k').
  { destruct (Nat.lt_trichotomy k k') as [Lt|[E0|Lt]]; [|exact E0|].
    - pose proof (tiling_order s _ k k' _ _ H Ek Ek' Lt). lia.
    - pose proof (tiling_order s _ k' k _ _ H Ek' Ek Lt). lia. }
  subst k'. rewrite Ek in Ek'. injection Ek' as ->. reflexivity.
Qed.

(** Readers that cut exactly the written intervals: SD's structural
    integrity and exclusivity, and each read message has one writer. *)
Theorem tiling_si s ivs rivs : Tiling s ivs -> (forall r, In r rivs -> In r ivs) -> NoDup rivs ->
  StructIntegrity (iv_ws 0 ivs) (map iv_r rivs) /\ Exclusive (map iv_r rivs) /\
  forall r, In r rivs -> Owned (wmsg nat) (rmsg nat) (fun w m => Owns m w) (iv_ws 0 ivs) (iv_r r).
Proof.
  intros H Inc Nd. assert (Own : forall r, In r rivs -> exists k, nth_error ivs k = Some r /\ In (iv_w k r) (iv_ws 0 ivs) /\ Owns (iv_r r) (iv_w k r)).
  { intros r Ir. destruct (In_nth_error _ _ (Inc r Ir)) as (k & Ek). exists k. split; [exact Ek|split; [exact (iv_ws_nth 0 ivs k r Ek)|]].
    split; [reflexivity|intros u U; exact U]. }
  split; [|split].
  - intros m Im. apply in_map_iff in Im as (r & <- & Ir). destruct (Own r Ir) as (k & _ & I & O). exists (iv_w k r). auto.
  - intros j k a b Ej Ek E. rewrite nth_error_map in Ej, Ek.
    destruct (nth_error rivs j) as [ra|] eqn:Ea; [|discriminate]. destruct (nth_error rivs k) as [rb|] eqn:Eb; [|discriminate].
    injection Ej as <-. injection Ek as <-. cbn in E.
    pose proof (Inc ra (nth_error_In _ _ Ea)) as Ia. pose proof (Inc rb (nth_error_In _ _ Eb)) as Ib.
    apply In_nth_error in Ia as (ka & Eka). apply In_nth_error in Ib as (kb & Ekb).
    pose proof (tiling_anchored s ivs H (iv_w ka ra) (iv_w kb rb) (iv_ws_nth 0 ivs ka ra Eka) (iv_ws_nth 0 ivs kb rb Ekb) E) as Ew.
    assert (ra = rb).
    { unfold iv_w in Ew. injection Ew as Ek0 _ _. subst kb. rewrite Eka in Ekb. injection Ekb as ->. reflexivity. }
    subst rb. exact (proj1 (NoDup_nth_error rivs) Nd j k (nth_lt _ _ _ Ea) (eq_trans Ea (eq_sym Eb))).
  - intros r Ir. destruct (Own r Ir) as (k & _ & I & O). exists (iv_w k r). split; [exact I|split; [exact O|]].
    intros w' I' O'. exact (proj1 (owner_unique nat _ (iv_r r) w' (iv_w k r) (tiling_anchored s ivs H) I' I O' O)).
Qed.

(** ** INV44: causal precedence through a common clock *)
Theorem causal_comp (A B C : Type) (r1 : A -> B -> Prop) (r2 : B -> C -> Prop) (pa : A -> nat) (pb : B -> nat) (pc : C -> nat) bs cs :
  Causal A B r1 pa pb bs -> Causal B C r2 pb pc cs -> Causal A C (Comp A B C r1 r2 bs) pa pc cs.
Proof. intros C1 C2 a c Ic (b & Ib & R1 & R2). pose proof (C1 a b Ib R1). pose proof (C2 b c Ic R2). lia. Qed.

(** Each stage is causal for its own clock on the intermediate events,
    the composition is not. *)
Theorem causal_two_clocks :
  Causal nat nat eq (fun _ => 0) (fun _ => 1) [0] /\ Causal nat nat eq (fun _ => 0) (fun _ => 1) [0] /\
  ~ Causal nat nat (Comp nat nat nat eq eq [0]) (fun _ => 0) (fun _ => 0) [0].
Proof.
  split; [intros x y _ _; lia|split; [intros x y _ _; lia|]].
  intros H. specialize (H 0 0 (or_introl eq_refl) (ex_intro _ 0 (conj (or_introl eq_refl) (conj eq_refl eq_refl)))). lia.
Qed.

(** ** INV45: at-most-once through chains of any length *)
Section ChainAMO.
  Variable E : Type.

  Fixpoint LayersAMO (L : list (list E * (E -> E -> Prop))) : Prop :=
    match L with [] => True | (bs, r) :: t => AtMostOnce E E r bs /\ LayersAMO t end.

  Lemma amo_same (r : E -> E -> Prop) bs a b b' : AtMostOnce E E r bs -> In b bs -> In b' bs -> r a b -> r a b' -> b = b'.
  Proof.
    intros A1 Ib Ib' R R'. apply In_nth_error in Ib as (k & Ek). apply In_nth_error in Ib' as (k' & Ek').
    pose proof (A1 k k' a b b' Ek Ek' R R'). subst k'. rewrite Ek in Ek'. injection Ek' as ->. reflexivity.
  Qed.

  Theorem amo_chain t : forall bs r, LayersAMO ((bs, r) :: t) -> AtMostOnce E E (CReach E ((bs, r) :: t)) (Last E bs t).
  Proof.
    induction t as [|[cs r2] t IH]; intros bs r (A1 & At).
    - intros i j a c c' Ei Ej (b & Ib & R & ->) (b' & Ib' & R' & ->). exact (A1 i j a c c' Ei Ej R R').
    - intros i j a c c' Ei Ej (b & Ib & R & Hc) (b' & Ib' & R' & Hc').
      pose proof (amo_same r bs a b b' A1 Ib Ib' R R'). subst b'.
      exact (IH cs r2 At i j b c c' Ei Ej Hc Hc').
  Qed.
End ChainAMO.

(** ** INV46: terminal events in every layer *)
Theorem amo_filter (X Y : Type) (r : X -> Y -> Prop) (term : Y -> bool) bs :
  AtMostOnce X Y (fun x y => r x y /\ term y = true) bs -> AtMostOnce X Y r (filter term bs).
Proof.
  induction bs as [|b t IH]; intros H; [intros i j x y y' E; destruct i; discriminate E|].
  assert (Ht : AtMostOnce X Y (fun x y => r x y /\ term y = true) t).
  { intros i j x y y' Ei Ej R R'. assert (S i = S j) by exact (H (S i) (S j) x y y' Ei Ej R R'). lia. }
  cbn. destruct (term b) eqn:Tb; [|exact (IH Ht)].
  assert (Fr : forall x j y, nth_error (filter term t) j = Some y -> r x b -> r x y -> False).
  { intros x j y Ej Rb Ry. pose proof (nth_error_In _ _ Ej) as Iy. apply filter_In in Iy as (Iy & Ty).
    apply In_nth_error in Iy as (k & Ek). assert (E0 : 0 = S k) by exact (H 0 (S k) x b y eq_refl Ek (conj Rb Tb) (conj Ry Ty)). discriminate E0. }
  intros [|i] [|j] x y y' Ei Ej R R'; cbn in Ei, Ej; [reflexivity| | |].
  - injection Ei as <-. exfalso. exact (Fr x j y' Ej R R').
  - injection Ej as <-. exfalso. exact (Fr x i y Ei R' R).
  - f_equal. exact (IH Ht i j x y y' Ei Ej R R').
Qed.

Section ChainTerm.
  Variables (E : Type) (term : E -> bool).

  Definition filt (L : list (list E * (E -> E -> Prop))) : list (list E * (E -> E -> Prop)) :=
    map (fun l => (filter term (fst l), snd l)) L.
  Fixpoint LayersTermAMO (L : list (list E * (E -> E -> Prop))) : Prop :=
    match L with [] => True | (bs, r) :: t => AtMostOnce E E (fun a b => r a b /\ term b = true) bs /\ LayersTermAMO t end.

  Lemma layers_filt L : LayersTermAMO L -> LayersAMO E (filt L).
  Proof. induction L as [|[bs r] t IH]; [exact (fun _ => Logic.I)|]. intros (A1 & At). split; [exact (amo_filter E E r term bs A1)|exact (IH At)]. Qed.

  (** A layer may be one-to-many (an interim and a final event per
      source); restricted to terminal events, at-most-once holds through
      the chain. *)
  Theorem amo_chain_terminal bs r t : LayersTermAMO ((bs, r) :: t) ->
    AtMostOnce E E (CReach E ((filter term bs, r) :: filt t)) (Last E (filter term bs) (filt t)).
  Proof. intros H. exact (amo_chain E (filt t) (filter term bs) r (layers_filt ((bs, r) :: t) H)). Qed.
End ChainTerm.

(** ** INV47: extension, prefixes, shifts, projections *)
Theorem tiling_app s a b : Tiling s a -> Tiling (tend s a) b -> Tiling s (a ++ b).
Proof. revert s. induction a as [|iv t IH]; intros s Ha Hb; cbn in *; [exact Hb|]. destruct Ha as (E & L & Ht). split; [exact E|split; [exact L|exact (IH _ Ht Hb)]]. Qed.

Theorem tiling_prefix s a b : Tiling s (a ++ b) -> Tiling s a.
Proof. revert s. induction a as [|iv t IH]; intros s H; cbn in *; [exact Logic.I|]. destruct H as (E & L & Ht). split; [exact E|split; [exact L|exact (IH _ Ht)]]. Qed.

Definition shift (d : nat) (iv : Iv) : Iv := (d + fst iv, d + snd iv).

Theorem tiling_shift d s ivs : Tiling s ivs -> Tiling (d + s) (map (shift d) ivs).
Proof. revert s. induction ivs as [|iv t IH]; intros s H; cbn in *; [exact Logic.I|]. destruct H as (E & L & Ht). split; [lia|split; [lia|exact (IH _ Ht)]]. Qed.

Theorem ivat_shift d ivs i p : IvAt ivs i p <-> IvAt (map (shift d) ivs) i (d + p).
Proof.
  split.
  - intros (iv & E & I). exists (shift d iv). rewrite nth_error_map, E. split; [reflexivity|unfold InIv, shift in *; cbn; lia].
  - intros (iv & E & I). rewrite nth_error_map in E. destruct (nth_error ivs i) as [iv0|] eqn:E0; [|discriminate].
    injection E as <-. exists iv0. split; [exact E0|unfold InIv, shift in *; cbn in *; lia].
Qed.

Lemma segs_tend {B} s (ls : list (list B)) : tend s (segs s ls) = s + length (concat ls).
Proof. revert s. induction ls as [|l t IH]; intros s; cbn; [lia|]. rewrite IH, length_app. lia. Qed.

Theorem segs_tiling {B} s (ls : list (list B)) : Forall (fun l => l <> []) ls -> Tiling s (segs s ls).
Proof.
  revert s. induction ls as [|l t IH]; intros s H; cbn; [exact Logic.I|]. inversion H as [|? ? Hl Ht]; subst.
  split; [reflexivity|split; [destruct l; [contradiction|cbn; lia]|exact (IH _ Ht)]].
Qed.

Theorem segs_app {B} s (a b : list (list B)) : segs s (a ++ b) = segs s a ++ segs (s + length (concat a)) b.
Proof. revert s. induction a as [|l t IH]; intros s; cbn; [rewrite Nat.add_0_r; reflexivity|]. rewrite IH, length_app, Nat.add_assoc. reflexivity. Qed.

Lemma segs_nth {B} s (ls : list (list B)) i l : nth_error ls i = Some l ->
  nth_error (segs s ls) i = Some (s + length (concat (firstn i ls)), s + length (concat (firstn i ls)) + length l).
Proof.
  revert s i. induction ls as [|l0 t IH]; intros s i E; [destruct i; discriminate E|].
  destruct i as [|i]; cbn in E |- *; [injection E as ->; rewrite Nat.add_0_r; reflexivity|].
  rewrite (IH _ i E), length_app. f_equal. f_equal; lia.
Qed.

(** A position of a concatenation belongs to the piece that holds it. *)
Theorem segs_at {B} s (ls : list (list B)) i l q b : nth_error ls i = Some l -> nth_error l q = Some b ->
  IvAt (segs s ls) i (s + length (concat (firstn i ls)) + q) /\
  nth_error (concat ls) (length (concat (firstn i ls)) + q) = Some b.
Proof.
  intros El Eb. split.
  - exists (s + length (concat (firstn i ls)), s + length (concat (firstn i ls)) + length l).
    split; [exact (segs_nth s ls i l El)|]. pose proof (nth_lt _ _ _ Eb). unfold InIv; cbn; lia.
  - assert (Hs : skipn i ls = l :: skipn (S i) ls).
    { revert i El. clear. induction ls as [|a t IH]; intros [|i] E; cbn in E; try discriminate; [injection E as ->; reflexivity|exact (IH i E)]. }
    set (n := length (concat (firstn i ls))). rewrite <- (firstn_skipn i ls) at 1. rewrite concat_app. subst n.
    rewrite nth_error_app2 by lia.
    replace (length (concat (firstn i ls)) + q - length (concat (firstn i ls))) with q by lia.
    rewrite Hs. cbn. rewrite nth_error_app1 by exact (nth_lt _ _ _ Eb). exact Eb.
Qed.

(** The three relations [tiling_si] keeps apart.  (1) An interval of the
    reader's list is an element of the writer's list ([In r ivs], the
    premise).  (2) The reader's byte footprint is a subset of a writer's
    ([forall u, InIv u r -> InIv u w]).  (3) SD's [Owns]: same anchor and
    (2).  (1) gives (3) with the writer's own interval ([member_owns]);
    (3) gives (2) by definition; (2) does not give (3) ([foot_not_owns]:
    a reader interval inside a writer interval, with another start), and
    (3) does not give (1) ([owns_not_member]: a shorter reader interval
    with the same start). *)
Theorem member_owns ivs r : In r ivs -> exists i, In (iv_w i r) (iv_ws 0 ivs) /\ Owns (iv_r r) (iv_w i r).
Proof.
  intros I. apply In_nth_error in I as (k & Ek). exists k. split; [exact (iv_ws_nth 0 ivs k r Ek)|].
  split; [reflexivity|intros u H; exact H].
Qed.

Theorem foot_not_owns : (forall u, InIv u (1, 2) -> InIv u (0, 3)) /\ ~ Owns (iv_r (1, 2)) (iv_w 0 (0, 3)).
Proof. split; [intros u H; cbn in *; unfold InIv in *; cbn in *; lia|intros (E & _); discriminate E]. Qed.

Theorem owns_not_member : Owns (iv_r (0, 1)) (iv_w 0 (0, 3)) /\ ~ In (0, 1) [(0, 3)].
Proof. split; [split; [reflexivity|intros u H; cbn in *; unfold InIv in *; cbn in *; lia]|intros [E|[]]; discriminate E]. Qed.

(** Merging two pieces into one interval forgets which one a position
    came from. *)
Theorem merge_not_reflect : IvAt [(0, 2)] 0 0 /\ IvAt [(0, 2)] 0 1 /\ IvAt (segs 0 [[tt]; [tt]]) 0 0 /\ IvAt (segs 0 [[tt]; [tt]]) 1 1.
Proof. repeat split; [exists (0, 2)|exists (0, 2)|exists (0, 1)|exists (1, 2)]; split; try reflexivity; unfold InIv; cbn; lia. Qed.

(** ** INV48: composing observation-keeping simulations *)
Section ObsCompose.
  Variables (SA EA SB EB SC EC O : Type).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (InitB : SB -> Prop) (StepB : SB -> EB -> SB -> Prop).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop).
  Variables (oA : EA -> option O) (oB : EB -> option O) (oC : EC -> option O).
  Variables (R1 : SC -> SB -> Prop) (R2 : SB -> SA -> Prop).

  Definition RC (c : SC) (a : SA) : Prop := exists b, Reach SB EB InitB StepB b /\ R1 c b /\ R2 b a.

  Lemma start_app a es a' es' a'' : StarT SA EA StepA a es a' -> StarT SA EA StepA a' es' a'' -> StarT SA EA StepA a (es ++ es') a''.
  Proof. induction 1 as [a|a e a1 es a2 S1 _ IH]; intros H; [exact H|exact (STStep _ _ _ a e a1 _ a'' S1 (IH H))]. Qed.

  Lemma start_reach a es a' : Reach SA EA InitA StepA a -> StarT SA EA StepA a es a' -> Reach SA EA InitA StepA a'.
  Proof. intros H St. revert H. induction St as [a|a e a1 es a2 S1 _ IH]; intros H; [exact H|exact (IH (RNext _ _ _ _ a e a1 H S1))]. Qed.

  Lemma startb_reach b es b' : Reach SB EB InitB StepB b -> StarT SB EB StepB b es b' -> Reach SB EB InitB StepB b'.
  Proof. intros H St. revert H. induction St as [b|b e b1 es b2 S1 _ IH]; intros H; [exact H|exact (IH (RNext _ _ _ _ b e b1 H S1))]. Qed.

  Lemma lift_star : ObsFwdSim SA EA SB EB O InitA StepA InitB StepB oA oB R2 ->
    forall b es b', StarT SB EB StepB b es b' -> forall a, Reach SB EB InitB StepB b -> Reach SA EA InitA StepA a -> R2 b a ->
      exists es' a', StarT SA EA StepA a es' a' /\ R2 b' a' /\ proj O oA es' = proj O oB es.
  Proof.
    intros (_ & Hs) b es b' St. induction St as [b|b e b1 es b2 S1 _ IH]; intros a Hb Ha Rb.
    - exists [], a. split; [apply STRefl|split; [exact Rb|reflexivity]].
    - destruct (Hs b a e b1 Ha Rb S1) as (es1 & a1 & Sa1 & R1' & E1).
      destruct (IH a1 (RNext _ _ _ _ b e b1 Hb S1) (start_reach a es1 a1 Ha Sa1) R1') as (es2 & a2 & Sa2 & R2' & E2).
      exists (es1 ++ es2), a2. split; [exact (start_app _ _ _ _ _ Sa1 Sa2)|split; [exact R2'|]].
      rewrite proj_app, E1, E2. change (e :: es) with ([e] ++ es). rewrite proj_app. reflexivity.
  Qed.

  Theorem obsfwdsim_compose : ObsFwdSim SB EB SC EC O InitB StepB InitC StepC oB oC R1 ->
    ObsFwdSim SA EA SB EB O InitA StepA InitB StepB oA oB R2 ->
    ObsFwdSim SA EA SC EC O InitA StepA InitC StepC oA oC RC.
  Proof.
    intros S1 S2. split.
    - intros c Ic. destruct (proj1 S1 c Ic) as (b & Ib & Rb). destruct (proj1 S2 b Ib) as (a & Ia & Ra).
      exists a. split; [exact Ia|exists b; split; [exact (RInit _ _ _ _ b Ib)|auto]].
    - intros c a e c' Ha (b & Hb & Rcb & Rba) St.
      destruct (proj2 S1 c b e c' Hb Rcb St) as (es & b' & Sb & Rcb' & Eb).
      destruct (lift_star S2 b es b' Sb a Hb Ha Rba) as (es' & a' & Sa & Rba' & Ea).
      exists es', a'. split; [exact Sa|split; [exists b'; split; [exact (startb_reach b es b' Hb Sb)|auto]|]]. rewrite Ea. exact Eb.
  Qed.

  Theorem trace_transfer2 (Phi : list O -> Prop) :
    ObsFwdSim SB EB SC EC O InitB StepB InitC StepC oB oC R1 -> ObsFwdSim SA EA SB EB O InitA StepA InitB StepB oA oB R2 ->
    (forall h a, HReach SA EA InitA StepA h a -> Phi (proj O oA (evs h))) ->
    forall h c, HReach SC EC InitC StepC h c -> Phi (proj O oC (evs h)).
  Proof. intros S1 S2. exact (trace_transfer SA EA SC EC O InitA StepA InitC StepC oA oC RC Phi (obsfwdsim_compose S1 S2)). Qed.
End ObsCompose.
