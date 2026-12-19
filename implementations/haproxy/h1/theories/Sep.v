(** * Memory as a list of separate regions

    A region [mb p b o l] is the byte range [o, o + length l) of block [b],
    with contents [l] and permission [p]; [seps l] is the separating
    conjunction of a list of regions (CompCert's [Separation]).  Loads,
    stores, allocations and frees act on one region of the list, given by
    its position, and leave the others as they are. *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Separation.
From FvH1 Require Import Lib.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Program Definition mb (p : permission) (b : block) (o : Z) (l : list memval) : massert := {|
  m_pred := fun m => 0 <= o /\ o + Z.of_nat (length l) < Ptrofs.modulus /\ rgp p m b o l;
  m_footprint := fun b' o' => b' = b /\ o <= o' < o + Z.of_nat (length l)
|}.
Next Obligation.
  rename H into Ho, H1 into Hhi, H2 into Hr. destruct Hr as [Hl Hp].
  split; [exact Ho|split; [exact Hhi|split]].
  - eapply Mem.loadbytes_unchanged_on; [exact H0| |exact Hl]. intros i Hi. simpl. split; [reflexivity|lia].
  - intros i Hi. eapply Mem.perm_unchanged_on; [exact H0| |apply Hp; exact Hi]. simpl. split; [reflexivity|lia].
Qed.
Next Obligation.
  match goal with H : rgp _ _ _ _ _ |- _ => destruct H as [_ Hp] end.
  apply Mem.perm_valid_block with ofs Cur p. apply Hp. lia.
Qed.

Fixpoint seps (l : list massert) : massert :=
  match l with
  | [] => pure True
  | X :: l' => X ** seps l'
  end.

Fixpoint rm_nth {A} (i : nat) (l : list A) : list A :=
  match i, l with
  | _, [] => []
  | O, _ :: l' => l'
  | S i', x :: l' => x :: rm_nth i' l'
  end.

Fixpoint set_nth {A} (i : nat) (y : A) (l : list A) : list A :=
  match i, l with
  | _, [] => []
  | O, _ :: l' => y :: l'
  | S i', x :: l' => x :: set_nth i' y l'
  end.

Lemma seps_nth m l i X : m |= seps l -> nth_error l i = Some X -> m |= X.
Proof.
  revert i. induction l as [|Y l IH]; intros [|i] Hm Hn; simpl in *; try discriminate.
  - inversion Hn; subst. exact (sep_proj1 _ _ _ Hm).
  - apply (IH i); [exact (sep_proj2 _ _ _ Hm)|exact Hn].
Qed.

Lemma seps_nth_fp l i X b o : nth_error l i = Some X -> m_footprint X b o -> m_footprint (seps l) b o.
Proof.
  revert i. induction l as [|Y l IH]; intros [|i] Hn Hf; simpl in *; try discriminate.
  - inversion Hn; subst. left. exact Hf.
  - right. eapply IH; eassumption.
Qed.

Lemma seps_focus_eqv l i X : nth_error l i = Some X -> massert_eqv (seps l) (X ** seps (rm_nth i l)).
Proof.
  revert i. induction l as [|Y l IH]; intros [|i] Hn; simpl in *; try discriminate.
  - inversion Hn; subst. reflexivity.
  - rewrite (IH i Hn). apply sep_swap.
Qed.

Lemma seps_set_eqv l i X Y : nth_error l i = Some Y -> massert_eqv (seps (set_nth i X l)) (X ** seps (rm_nth i l)).
Proof.
  revert i. induction l as [|Z l IH]; intros [|i] Hn; simpl in *; try discriminate.
  - reflexivity.
  - rewrite (IH i Hn). apply sep_swap.
Qed.

Lemma seps_focus m l i X : nth_error l i = Some X -> m |= seps l -> m |= X ** seps (rm_nth i l).
Proof. intros Hn Hm. rewrite <- (seps_focus_eqv l i X Hn). exact Hm. Qed.

Lemma seps_unfocus m l i X Y : nth_error l i = Some Y -> m |= X ** seps (rm_nth i l) -> m |= seps (set_nth i X l).
Proof. intros Hn Hm. rewrite (seps_set_eqv l i X Y Hn). exact Hm. Qed.

Lemma seps_app_eqv l1 l2 : massert_eqv (seps (l1 ++ l2)) (seps l1 ** seps l2).
Proof.
  induction l1 as [|X l1 IH]; simpl.
  - split; split; simpl.
    + intros m H. split; [exact I|split; [exact H|intros b o F _; exact F]].
    + intros b o [F|H]; [destruct F|exact H].
    + intros m H. apply H.
    + intros b o H. right. exact H.
  - rewrite IH. symmetry. apply sep_assoc.
Qed.

Lemma seps_app m l1 l2 : m |= seps (l1 ++ l2) <-> m |= seps l1 ** seps l2.
Proof. rewrite seps_app_eqv. reflexivity. Qed.

(** ** Disjointness from a region *)

Lemma sep_disj m X P b i : m |= X ** P -> m_footprint X b i -> ~ m_footprint P b i.
Proof. intros (_ & _ & D) Hx Hp. exact (D b i Hx Hp). Qed.

(** ** Loads and stores *)

Lemma mb_rgp m p b o l : m |= mb p b o l -> rgp p m b o l.
Proof. intros (_ & _ & H). exact H. Qed.

Lemma mb_bounds m p b o l : m |= mb p b o l -> 0 <= o /\ o + Z.of_nat (length l) < Ptrofs.modulus.
Proof. intros (H1 & H2 & _). split; assumption. Qed.

Lemma seps_store m l i p b o cs k ch v pre mid post ofs :
  m |= seps l -> nth_error l i = Some (mb p b o (cmv cs)) -> perm_order p Writable ->
  csplit cs k (size_chunk_nat ch) = Some (pre, mid, post) ->
  ofs = o + Z.of_nat k -> (align_chunk ch | ofs) ->
  exists m', Mem.store ch m b ofs v = Some m' /\
    m' |= seps (set_nth i (mb p b o (cmv (pre ++ (ch, v) :: post))) l).
Proof.
  intros Hm Hn Hp Hs Ho Hal.
  pose proof (seps_focus _ _ _ _ Hn Hm) as Hf.
  pose proof (csplit_ok _ _ _ _ _ _ Hs) as (E & Hk & Hmid).
  destruct (sep_proj1 _ _ _ Hf) as (Hlo & Hhi & Hr).
  destruct (rgp_store_at _ _ _ _ _ _ _ v _ _ _ _ Hr Hp Hs Ho Hal) as [m' [Hst Hr']].
  exists m'. split; [exact Hst|].
  eapply seps_unfocus; [exact Hn|].
  assert (Hlen : length (cmv (pre ++ (ch, v) :: post)) = length (cmv cs)).
  { rewrite E, !cmv_app, !length_app, cmv_cons, length_app, encode_val_length. simpl fst.
    rewrite Hmid. reflexivity. }
  assert (Hin : forall i0, ofs <= i0 < ofs + size_chunk ch -> m_footprint (mb p b o (cmv cs)) b i0).
  { intros i0 Hi0. simpl. split; [reflexivity|].
    assert (length (cmv cs) = (length (cmv pre) + length (cmv mid) + length (cmv post))%nat)
      by (rewrite E, !cmv_app, !length_app; lia).
    assert (size_chunk ch = Z.of_nat (size_chunk_nat ch)) by (destruct ch; reflexivity). lia. }
  split; [|split].
  - split; [exact Hlo|split; [rewrite Hlen; exact Hhi|exact Hr']].
  - apply (m_invar _ m); [exact (sep_proj2 _ _ _ Hf)|].
    eapply Mem.store_unchanged_on; [exact Hst|]. intros i0 Hi0. eapply sep_disj; [exact Hf|apply Hin; exact Hi0].
  - intros b0 o0 H1 H2. simpl in H1. rewrite Hlen in H1.
    apply (sep_disj _ _ _ b0 o0 Hf); [exact H1|exact H2].
Qed.

Lemma seps_storebytes m l i p b o cs k nw pre mid post ofs :
  m |= seps l -> nth_error l i = Some (mb p b o (cmv cs)) -> perm_order p Writable ->
  csplit cs k (length (cmv nw)) = Some (pre, mid, post) ->
  ofs = o + Z.of_nat k ->
  exists m', Mem.storebytes m b ofs (cmv nw) = Some m' /\
    m' |= seps (set_nth i (mb p b o (cmv (pre ++ nw ++ post))) l).
Proof.
  intros Hm Hn Hp Hs Ho.
  pose proof (seps_focus _ _ _ _ Hn Hm) as Hf.
  pose proof (csplit_ok _ _ _ _ _ _ Hs) as (E & Hk & Hmid).
  destruct (sep_proj1 _ _ _ Hf) as (Hlo & Hhi & Hr).
  destruct (rgp_storebytes_at _ _ _ _ _ _ _ _ _ _ _ Hr Hp Hs Ho) as [m' [Hst Hr']].
  exists m'. split; [exact Hst|].
  eapply seps_unfocus; [exact Hn|].
  assert (Hlen : length (cmv (pre ++ nw ++ post)) = length (cmv cs)).
  { rewrite E, !cmv_app, !length_app. rewrite Hmid. reflexivity. }
  assert (Hin : forall i0, ofs <= i0 < ofs + Z.of_nat (length (cmv nw)) -> m_footprint (mb p b o (cmv cs)) b i0).
  { intros i0 Hi0. simpl. split; [reflexivity|].
    assert (length (cmv cs) = (length (cmv pre) + length (cmv mid) + length (cmv post))%nat)
      by (rewrite E, !cmv_app, !length_app; lia). lia. }
  split; [|split].
  - split; [exact Hlo|split; [rewrite Hlen; exact Hhi|exact Hr']].
  - apply (m_invar _ m); [exact (sep_proj2 _ _ _ Hf)|].
    eapply Mem.storebytes_unchanged_on; [exact Hst|]. intros i0 Hi0. eapply sep_disj; [exact Hf|apply Hin; exact Hi0].
  - intros b0 o0 H1 H2. simpl in H1. rewrite Hlen in H1.
    apply (sep_disj _ _ _ b0 o0 Hf); [exact H1|exact H2].
Qed.

(** A store into a region given as raw bytes. *)
Lemma seps_storebytes_raw m l i p b o L ofs x :
  m |= seps l -> nth_error l i = Some (mb p b o L) -> perm_order p Writable ->
  o <= ofs -> ofs + Z.of_nat (length x) <= o + Z.of_nat (length L) ->
  exists m', Mem.storebytes m b ofs x = Some m' /\
    m' |= seps (set_nth i (mb p b o (splice L (Z.to_nat (ofs - o)) x)) l).
Proof.
  intros Hm Hn Hp H1 H2.
  pose proof (seps_focus _ _ _ _ Hn Hm) as Hf.
  destruct (sep_proj1 _ _ _ Hf) as (Hlo & Hhi & Hr).
  destruct (rgp_storebytes _ _ _ _ _ _ _ Hr Hp H1 H2) as [m' [Hst Hr']].
  exists m'. split; [exact Hst|].
  eapply seps_unfocus; [exact Hn|].
  assert (Hlen : length (splice L (Z.to_nat (ofs - o)) x) = length L) by (apply splice_length; lia).
  split; [|split].
  - split; [exact Hlo|split; [rewrite Hlen; exact Hhi|exact Hr']].
  - apply (m_invar _ m); [exact (sep_proj2 _ _ _ Hf)|].
    eapply Mem.storebytes_unchanged_on; [exact Hst|]. intros i0 Hi0. eapply sep_disj; [exact Hf|].
    simpl. split; [reflexivity|lia].
  - intros b0 o0 G1 G2. simpl in G1. rewrite Hlen in G1.
    apply (sep_disj _ _ _ b0 o0 Hf); [exact G1|exact G2].
Qed.

(** ** Allocation and free *)

Lemma seps_alloc m l sz m' b :
  Mem.alloc m 0 sz = (m', b) -> 0 <= sz < Ptrofs.modulus -> m |= seps l ->
  m' |= seps (mb Freeable b 0 (repeat Undef (Z.to_nat sz)) :: l).
Proof.
  intros Ha Hsz Hm. simpl. split; [|split].
  - split; [lia|split; [rewrite repeat_length; lia|]].
    pose proof (rgp_alloc _ _ _ _ _ Ha) as H. rewrite Z.sub_0_r in H. apply H. lia.
  - apply (m_invar _ m); [exact Hm|]. eapply Mem.alloc_unchanged_on. exact Ha.
  - intros b0 o0 [-> _] H2. eapply Mem.fresh_block_alloc; [exact Ha|]. eapply (m_valid (seps l)); eauto.
Qed.

Lemma seps_free m l i b L :
  m |= seps l -> nth_error l i = Some (mb Freeable b 0 L) ->
  exists m', Mem.free m b 0 (Z.of_nat (length L)) = Some m' /\ m' |= seps (rm_nth i l).
Proof.
  intros Hm Hn.
  pose proof (seps_focus _ _ _ _ Hn Hm) as Hf.
  destruct (sep_proj1 _ _ _ Hf) as (Hlo & Hhi & [Hl Hp]).
  destruct (Mem.range_perm_free m b 0 (Z.of_nat (length L))) as [m' Hfr]; [exact Hp|].
  exists m'. split; [exact Hfr|].
  apply (m_invar _ m); [exact (sep_proj2 _ _ _ Hf)|].
  eapply Mem.free_unchanged_on; [exact Hfr|]. intros i0 Hi0. eapply sep_disj; [exact Hf|].
  simpl. split; [reflexivity|lia].
Qed.

(** ** Loads *)

Lemma seps_load m l i p b o cs k ch v pre post ofs :
  m |= seps l -> nth_error l i = Some (mb p b o (cmv cs)) ->
  csplit cs k (size_chunk_nat ch) = Some (pre, [(ch, v)], post) ->
  ofs = o + Z.of_nat k -> (align_chunk ch | ofs) ->
  Mem.load ch m b ofs = Some (Val.load_result ch v).
Proof.
  intros Hm Hn Hs Ho Hal. eapply rgp_load_at; [|exact Hs|exact Ho|exact Hal].
  apply mb_rgp with (p := p). eapply seps_nth; eassumption.
Qed.

Lemma seps_loadbytes m l i p b o cs k n pre mid post ofs :
  m |= seps l -> nth_error l i = Some (mb p b o (cmv cs)) ->
  csplit cs k n = Some (pre, mid, post) -> ofs = o + Z.of_nat k ->
  Mem.loadbytes m b ofs (Z.of_nat n) = Some (cmv mid).
Proof.
  intros Hm Hn Hs Ho. eapply rgp_loadbytes_at; [|exact Hs|exact Ho].
  apply mb_rgp with (p := p). eapply seps_nth; eassumption.
Qed.

Lemma seps_load_byte m l i p b o L j x ch :
  m |= seps l -> nth_error l i = Some (mb p b o L) ->
  nth_error L (Z.to_nat j) = Some (Byte x) -> 0 <= j ->
  ch = Mint8signed \/ ch = Mint8unsigned ->
  Mem.load ch m b (o + j) = Some (decode_val ch [Byte x]).
Proof.
  intros Hm Hn Hx Hj Hch. eapply rgp_load_byte; [|exact Hx|exact Hj|exact Hch].
  apply mb_rgp with (p := p). eapply seps_nth; eassumption.
Qed.

Lemma seps_weak_valid m l i p b o L ofs :
  m |= seps l -> nth_error l i = Some (mb p b o L) -> perm_order p Nonempty ->
  o <= ofs <= o + Z.of_nat (length L) -> (0 < length L)%nat ->
  Mem.weak_valid_pointer m b ofs = true.
Proof.
  intros Hm Hn Hp Hr Hl. eapply rgp_weak_valid; [|exact Hp|exact Hr|exact Hl].
  apply mb_rgp with (p := p). eapply seps_nth; eassumption.
Qed.

Lemma seps_bounds m l i p b o L :
  m |= seps l -> nth_error l i = Some (mb p b o L) -> 0 <= o /\ o + Z.of_nat (length L) < Ptrofs.modulus.
Proof. intros Hm Hn. apply mb_bounds with (m := m) (p := p) (b := b). eapply seps_nth; eassumption. Qed.

(** ** The memory of a running function

    [m0]: the memory at the call; [fpw]: the caller's locations the
    function may write.  Everything else of [m0] is unchanged, and [L]
    describes the regions the function owns now: its locals and the
    regions in [fpw]. *)

Definition minv (m0 : mem) (fpw : block -> Z -> Prop) (L : list massert) (m : mem) : Prop :=
  m |= seps L /\ Mem.unchanged_on (fun b o => Mem.valid_block m0 b /\ ~ fpw b o) m0 m.

Lemma minv_init m0 fpw L : m0 |= seps L -> minv m0 fpw L m0.
Proof. intros H. split; [exact H|apply Mem.unchanged_on_refl]. Qed.

Lemma minv_seps m0 fpw L m : minv m0 fpw L m -> m |= seps L.
Proof. intros [H _]. exact H. Qed.

(** A fact about the caller's memory that the function does not write. *)
Lemma minv_transport m0 fpw L m X :
  minv m0 fpw L m -> m0 |= X -> (forall b o, m_footprint X b o -> ~ fpw b o) -> m |= X.
Proof.
  intros [_ Hu] HX Hd. apply (m_invar X m0); [exact HX|].
  eapply Mem.unchanged_on_implies; [exact Hu|]. intros b o Hf _. split.
  - eapply (m_valid X); eassumption.
  - apply Hd. exact Hf.
Qed.

Lemma minv_valid m0 fpw L m b : minv m0 fpw L m -> Mem.valid_block m0 b -> Mem.valid_block m b.
Proof. intros [_ Hu] H. eapply Mem.valid_block_unchanged_on; eassumption. Qed.

Definition wr_ok (m0 : mem) (fpw : block -> Z -> Prop) (b : block) (lo hi : Z) : Prop :=
  ~ Mem.valid_block m0 b \/ (forall o, lo <= o < hi -> fpw b o).

Lemma wr_ok_unch m0 fpw b lo hi m m' :
  wr_ok m0 fpw b lo hi ->
  (forall P, (forall i, lo <= i < hi -> ~ P b i) -> Mem.unchanged_on P m m') ->
  Mem.unchanged_on (fun b o => Mem.valid_block m0 b /\ ~ fpw b o) m m'.
Proof.
  intros Hw H. apply H. intros i Hi [Hv Hn]. destruct Hw as [Hw|Hw]; [exact (Hw Hv)|exact (Hn (Hw i Hi))].
Qed.

Lemma minv_store m0 fpw L m i p b o cs k ch v pre mid post ofs :
  minv m0 fpw L m -> nth_error L i = Some (mb p b o (cmv cs)) -> perm_order p Writable ->
  csplit cs k (size_chunk_nat ch) = Some (pre, mid, post) ->
  ofs = o + Z.of_nat k -> (align_chunk ch | ofs) ->
  wr_ok m0 fpw b ofs (ofs + size_chunk ch) ->
  exists m', Mem.store ch m b ofs v = Some m' /\
    minv m0 fpw (set_nth i (mb p b o (cmv (pre ++ (ch, v) :: post))) L) m'.
Proof.
  intros [Hm Hu] Hn Hp Hs Ho Hal Hw.
  destruct (seps_store _ _ _ _ _ _ _ _ _ v _ _ _ _ Hm Hn Hp Hs Ho Hal) as [m' [Hst Hm']].
  exists m'. split; [exact Hst|]. split; [exact Hm'|].
  eapply Mem.unchanged_on_trans; [exact Hu|].
  eapply wr_ok_unch; [exact Hw|]. intros P HP. eapply Mem.store_unchanged_on; [exact Hst|exact HP].
Qed.

Lemma minv_storebytes m0 fpw L m i p b o cs k nw pre mid post ofs :
  minv m0 fpw L m -> nth_error L i = Some (mb p b o (cmv cs)) -> perm_order p Writable ->
  csplit cs k (length (cmv nw)) = Some (pre, mid, post) ->
  ofs = o + Z.of_nat k ->
  wr_ok m0 fpw b ofs (ofs + Z.of_nat (length (cmv nw))) ->
  exists m', Mem.storebytes m b ofs (cmv nw) = Some m' /\
    minv m0 fpw (set_nth i (mb p b o (cmv (pre ++ nw ++ post))) L) m'.
Proof.
  intros [Hm Hu] Hn Hp Hs Ho Hw.
  destruct (seps_storebytes _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hn Hp Hs Ho) as [m' [Hst Hm']].
  exists m'. split; [exact Hst|]. split; [exact Hm'|].
  eapply Mem.unchanged_on_trans; [exact Hu|].
  eapply wr_ok_unch; [exact Hw|]. intros P HP. eapply Mem.storebytes_unchanged_on; [exact Hst|exact HP].
Qed.

Lemma minv_storebytes_raw m0 fpw L m i p b o Lb ofs x :
  minv m0 fpw L m -> nth_error L i = Some (mb p b o Lb) -> perm_order p Writable ->
  o <= ofs -> ofs + Z.of_nat (length x) <= o + Z.of_nat (length Lb) ->
  wr_ok m0 fpw b ofs (ofs + Z.of_nat (length x)) ->
  exists m', Mem.storebytes m b ofs x = Some m' /\
    minv m0 fpw (set_nth i (mb p b o (splice Lb (Z.to_nat (ofs - o)) x)) L) m'.
Proof.
  intros [Hm Hu] Hn Hp H1 H2 Hw.
  destruct (seps_storebytes_raw _ _ _ _ _ _ _ _ _ Hm Hn Hp H1 H2) as [m' [Hst Hm']].
  exists m'. split; [exact Hst|]. split; [exact Hm'|].
  eapply Mem.unchanged_on_trans; [exact Hu|].
  eapply wr_ok_unch; [exact Hw|]. intros P HP. eapply Mem.storebytes_unchanged_on; [exact Hst|exact HP].
Qed.

Lemma minv_alloc m0 fpw L m sz m' b :
  minv m0 fpw L m -> Mem.alloc m 0 sz = (m', b) -> 0 <= sz < Ptrofs.modulus ->
  minv m0 fpw (mb Freeable b 0 (repeat Undef (Z.to_nat sz)) :: L) m' /\ ~ Mem.valid_block m0 b.
Proof.
  intros [Hm Hu] Ha Hsz. split; [split|].
  - eapply seps_alloc; eassumption.
  - eapply Mem.unchanged_on_trans; [exact Hu|]. eapply Mem.alloc_unchanged_on. exact Ha.
  - intros Hv. eapply Mem.fresh_block_alloc; [exact Ha|]. eapply Mem.valid_block_unchanged_on; eassumption.
Qed.

Lemma minv_free m0 fpw L m i b Lb :
  minv m0 fpw L m -> nth_error L i = Some (mb Freeable b 0 Lb) -> ~ Mem.valid_block m0 b ->
  exists m', Mem.free m b 0 (Z.of_nat (length Lb)) = Some m' /\ minv m0 fpw (rm_nth i L) m'.
Proof.
  intros [Hm Hu] Hn Hv.
  destruct (seps_free _ _ _ _ _ Hm Hn) as [m' [Hfr Hm']].
  exists m'. split; [exact Hfr|]. split; [exact Hm'|].
  eapply Mem.unchanged_on_trans; [exact Hu|].
  eapply Mem.free_unchanged_on; [exact Hfr|]. intros i0 _ [Hv' _]. exact (Hv Hv').
Qed.

(** At the return: what the caller sees. *)
Lemma minv_exit m0 fpw L m :
  minv m0 fpw L m -> m |= seps L /\ Mem.unchanged_on (fun b o => ~ fpw b o) m0 m.
Proof.
  intros [Hm Hu]. split; [exact Hm|]. eapply Mem.unchanged_on_implies; [exact Hu|].
  intros b o H1 H2. split; assumption.
Qed.

(** After a call that wrote [fpc] only. *)
Lemma minv_call m0 fpw L m L' m' fpc :
  minv m0 fpw L m -> m' |= seps L' -> Mem.unchanged_on (fun b o => ~ fpc b o) m m' ->
  (forall b o, fpc b o -> Mem.valid_block m0 b -> fpw b o) ->
  minv m0 fpw L' m'.
Proof.
  intros [Hm Hu] Hm' Hc Hw. split; [exact Hm'|].
  eapply Mem.unchanged_on_trans; [exact Hu|].
  eapply Mem.unchanged_on_implies; [exact Hc|]. intros b o [Hv Hn] _ Hf. exact (Hn (Hw b o Hf Hv)).
Qed.

Lemma seps_perm_eqv L L' : Permutation L L' -> massert_eqv (seps L) (seps L').
Proof.
  induction 1 as [|X L L' _ IH|X Y L|L1 L2 L3 _ IH1 _ IH2]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
  - apply sep_swap.
  - rewrite IH1. exact IH2.
Qed.

Lemma perm_pull {A} (L : list A) i X : nth_error L i = Some X -> Permutation L (X :: rm_nth i L).
Proof.
  revert i. induction L as [|Y L IH]; intros [|i] Hn; simpl in *; try discriminate.
  - inversion Hn; subst. reflexivity.
  - eapply perm_trans; [apply perm_skip, IH, Hn|]. apply perm_swap.
Qed.

Lemma minv_perm m0 fpw L L' m : Permutation L L' -> minv m0 fpw L m -> minv m0 fpw L' m.
Proof. intros HP [Hm Hu]. split; [|exact Hu]. rewrite <- (seps_perm_eqv _ _ HP). exact Hm. Qed.

(** ** Calls

    A callee is given the regions [W] it writes; it returns with [W']
    over the same footprint, and the rest of memory unchanged. *)

Definition fp_eqv (W W' : list massert) : Prop :=
  forall b o, m_footprint (seps W') b o <-> m_footprint (seps W) b o.

Lemma fp_eqv_cons X X' W W' :
  (forall b o, m_footprint X' b o <-> m_footprint X b o) -> fp_eqv W W' -> fp_eqv (X :: W) (X' :: W').
Proof. intros H1 H2 b o. simpl. specialize (H1 b o). specialize (H2 b o). tauto. Qed.

Lemma fp_eqv_nil : fp_eqv [] [].
Proof. intros b o. reflexivity. Qed.

Lemma fp_mb p b o l l' : length l' = length l ->
  forall b' o', m_footprint (mb p b o l') b' o' <-> m_footprint (mb p b o l) b' o'.
Proof. intros H b' o'. simpl. rewrite H. reflexivity. Qed.

Lemma seps_call m m' W W' F :
  m |= seps (W ++ F) -> m' |= seps W' -> fp_eqv W W' ->
  Mem.unchanged_on (fun b o => ~ m_footprint (seps W) b o) m m' ->
  m' |= seps (W' ++ F).
Proof.
  intros Hm Hm' Hfp Hu. apply seps_app in Hm. apply seps_app.
  destruct Hm as (HW & HF & D).
  split; [exact Hm'|split].
  - apply (m_invar _ m); [exact HF|].
    eapply Mem.unchanged_on_implies; [exact Hu|]. intros b o Hf _ Hw. exact (D b o Hw Hf).
  - intros b o H1 H2. apply Hfp in H1. exact (D b o H1 H2).
Qed.

(** The caller's view after a call that wrote the regions [W] of [L]. *)
Lemma minv_after_call m0 fpw L m m' W W' F :
  minv m0 fpw L m -> Permutation L (W ++ F) ->
  m' |= seps W' -> fp_eqv W W' ->
  Mem.unchanged_on (fun b o => ~ m_footprint (seps W) b o) m m' ->
  (forall b o, m_footprint (seps W) b o -> Mem.valid_block m0 b -> fpw b o) ->
  minv m0 fpw (W' ++ F) m'.
Proof.
  intros Hm HP Hm' Hfp Hu Hw.
  pose proof (minv_perm _ _ _ _ _ HP Hm) as Hm2.
  eapply minv_call; [exact Hm2| |exact Hu|exact Hw].
  eapply seps_call; [exact (minv_seps _ _ _ _ Hm2)|exact Hm'|exact Hfp|exact Hu].
Qed.

(** ** Read-only calls, sub-regions, weaker permissions *)

Lemma minv_ro m0 fpw L m m' :
  minv m0 fpw L m -> Mem.unchanged_on (fun _ _ => True) m m' -> minv m0 fpw L m'.
Proof.
  intros [Hs Hu] Hu'. split.
  - apply (m_invar _ m); [exact Hs|]. eapply Mem.unchanged_on_implies; [exact Hu'|]. intros; exact I.
  - eapply Mem.unchanged_on_trans; [exact Hu|]. eapply Mem.unchanged_on_implies; [exact Hu'|]. intros; exact I.
Qed.

Lemma mb_weaken m p p' b o l : m |= mb p b o l -> perm_order p p' -> m |= mb p' b o l.
Proof.
  intros (H1 & H2 & H3) Hp. split; [exact H1|split; [exact H2|]]. eapply rgp_weaken; eassumption.
Qed.

Lemma app_eq_app_len {A} (a b c d : list A) :
  a ++ b = c ++ d -> length a = length c -> a = c /\ b = d.
Proof.
  revert c. induction a as [|x a IH]; intros [|y c] E L; simpl in *; try discriminate; [split; auto|].
  inversion E; subst. destruct (IH c H1 ltac:(lia)) as [-> ->]. split; reflexivity.
Qed.

Lemma mb_sub m p b o l1 l2 l3 :
  m |= mb p b o (l1 ++ l2 ++ l3) -> m |= mb p b (o + Z.of_nat (length l1)) l2.
Proof.
  intros (H1 & H2 & [Hl Hp]). rewrite !length_app in H2, Hl, Hp.
  split; [lia|split; [lia|split]].
  - rewrite !Nat2Z.inj_add in Hl.
    apply Mem.loadbytes_split in Hl; try lia. destruct Hl as (a & r & La & Lr & E).
    apply Mem.loadbytes_split in Lr; try lia. destruct Lr as (c & d & Lc & Ld & E2). subst r.
    pose proof (Mem.loadbytes_length _ _ _ _ _ La) as Ha. pose proof (Mem.loadbytes_length _ _ _ _ _ Lc) as Hc.
    rewrite !Nat2Z.id in Ha, Hc.
    assert (a = l1 /\ c ++ d = l2 ++ l3) as [-> E3].
    { apply app_eq_app_len; [symmetry; exact E|exact Ha]. }
    assert (c = l2) as ->.
    { apply (app_eq_app_len c d l2 l3); [exact E3|exact Hc]. }
    exact Lc.
  - intros i Hi. apply Hp. rewrite !Nat2Z.inj_add. lia.
Qed.

Lemma perm_set {A} (L : list A) i X Y : nth_error L i = Some Y -> Permutation (X :: rm_nth i L) (set_nth i X L).
Proof.
  revert i. induction L as [|Z L IH]; intros [|i] Hn; simpl in *; try discriminate.
  - reflexivity.
  - eapply perm_trans; [apply perm_swap|]. apply perm_skip, (IH i Hn).
Qed.

(** A call that rewrote exactly region [i] of the caller's list. *)
Lemma minv_call_nth m0 fpw L m m' i Y Y' :
  minv m0 fpw L m -> nth_error L i = Some Y ->
  m' |= seps [Y'] -> (forall b o, m_footprint Y' b o <-> m_footprint Y b o) ->
  Mem.unchanged_on (fun b o => ~ m_footprint (seps [Y]) b o) m m' ->
  (forall b o, m_footprint Y b o -> Mem.valid_block m0 b -> fpw b o) ->
  minv m0 fpw (set_nth i Y' L) m'.
Proof.
  intros Hm Hn HY' Hfp Hu Hw.
  apply (minv_perm _ _ (Y' :: rm_nth i L)); [exact (perm_set _ _ _ _ Hn)|].
  apply (minv_after_call m0 fpw L m m' [Y] [Y'] (rm_nth i L)); try assumption.
  - exact (perm_pull _ _ _ Hn).
  - apply fp_eqv_cons; [exact Hfp | exact fp_eqv_nil].
  - intros b o H Hv. apply Hw; [|exact Hv]. destruct H as [H|H]; [exact H|destruct H].
Qed.
