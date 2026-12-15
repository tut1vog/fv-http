(** * Reasoning about Clight executions of the HAProxy parser

    Everything here is about CompCert's own Clight semantics ([step2]: the
    semantics clightgen -normalize targets).  There is no program logic
    in between: the theorems say that the Clight program clightgen produced
    from the verbatim C code runs, step by step, to a return state.

    - [reaches S P]: some run of [step2] from [S], with no observable event,
      gets to a state in [P].  Determinism ([Determ.v]) makes this the run.
    - [rg m b o l]: the bytes of block [b] from [o] are [l] in [m], and the
      range is writable (so loads and stores there succeed). *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight.
From FvH1.Clight Require Import hap_h1.
Import ListNotations.
Local Open Scope Z_scope.

Definition ge : genv := Clight.globalenv prog.

(** ** Runs *)

Definition reaches (S : state) (P : state -> Prop) : Prop :=
  exists S', star step2 ge S E0 S' /\ P S'.

Lemma reaches_now S (P : state -> Prop) : P S -> reaches S P.
Proof. intros H. exists S. split; [apply star_refl|exact H]. Qed.

Lemma reaches_step S S1 P : step2 ge S E0 S1 -> reaches S1 P -> reaches S P.
Proof.
  intros H [S' [H1 H2]]. exists S'. split; [|exact H2].
  eapply star_left; [exact H|exact H1|reflexivity].
Qed.

Lemma reaches_trans S P Q : reaches S P -> (forall S', P S' -> reaches S' Q) -> reaches S Q.
Proof.
  intros [S1 [H1 H2]] H. destruct (H S1 H2) as [S2 [H3 H4]].
  exists S2. split; [|exact H4]. eapply star_trans; [exact H1|exact H3|reflexivity].
Qed.

Lemma reaches_mono S (P Q : state -> Prop) : reaches S P -> (forall S', P S' -> Q S') -> reaches S Q.
Proof. intros [S1 [H1 H2]] H. exists S1. auto. Qed.

(** ** Memory regions *)

(** [rgp p m b o l]: from offset [o] of block [b], memory [m] holds [l], and
    every byte of the range has permission [p]. *)
Definition rgp (p : permission) (m : mem) (b : block) (o : Z) (l : list memval) : Prop :=
  Mem.loadbytes m b o (Z.of_nat (length l)) = Some l /\
  Mem.range_perm m b o (o + Z.of_nat (length l)) Cur p.

Definition splice (l : list memval) (k : nat) (x : list memval) : list memval :=
  firstn k l ++ x ++ skipn (k + length x) l.

Lemma splice_length l k x : (k + length x <= length l)%nat -> length (splice l k x) = length l.
Proof.
  intros H. unfold splice. rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Lemma rgp_weaken p p' m b o l : rgp p m b o l -> perm_order p p' -> rgp p' m b o l.
Proof.
  intros [H1 H2] Hp. split; [exact H1|].
  intros i Hi. eapply Mem.perm_implies; [apply H2; exact Hi|exact Hp].
Qed.

Lemma loadbytes_prefix m b o (l : list memval) a :
  (a <= length l)%nat ->
  Mem.loadbytes m b o (Z.of_nat (length l)) = Some l ->
  Mem.loadbytes m b o (Z.of_nat a) = Some (firstn a l) /\
  Mem.loadbytes m b (o + Z.of_nat a) (Z.of_nat (length l - a)) = Some (skipn a l).
Proof.
  intros Ha H.
  assert (E : Z.of_nat (length l) = Z.of_nat a + Z.of_nat (length l - a)) by lia.
  rewrite E in H. clear E.
  apply Mem.loadbytes_split in H; try lia.
  destruct H as [l1 [l2 [H1 [H2 He]]]].
  assert (L1 : length l1 = a) by (apply Mem.loadbytes_length in H1; rewrite H1; lia).
  assert (F : firstn a l = l1) by (rewrite He, <- L1, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
  assert (S : skipn a l = l2) by (rewrite He, <- L1, skipn_app, Nat.sub_diag, skipn_O, skipn_all; reflexivity).
  rewrite F, S. split; assumption.
Qed.

Lemma loadbytes_sub m b o (l : list memval) a n :
  (a + n <= length l)%nat ->
  Mem.loadbytes m b o (Z.of_nat (length l)) = Some l ->
  Mem.loadbytes m b (o + Z.of_nat a) (Z.of_nat n) = Some (firstn n (skipn a l)).
Proof.
  intros Ha H.
  destruct (loadbytes_prefix m b o l a) as [_ H2]; [lia|exact H|].
  replace (length l - a)%nat with (length (skipn a l)) in H2 by (rewrite length_skipn; reflexivity).
  destruct (loadbytes_prefix m b (o + Z.of_nat a) (skipn a l) n) as [H3 _]; [rewrite length_skipn; lia|exact H2|].
  exact H3.
Qed.

Lemma rgp_loadbytes p m b o l ofs n :
  rgp p m b o l -> o <= ofs -> 0 <= n -> ofs + n <= o + Z.of_nat (length l) ->
  Mem.loadbytes m b ofs n = Some (firstn (Z.to_nat n) (skipn (Z.to_nat (ofs - o)) l)).
Proof.
  intros [H1 _] Hlo Hn Hhi.
  pose proof (loadbytes_sub m b o l (Z.to_nat (ofs - o)) (Z.to_nat n)) as H.
  rewrite !Z2Nat.id in H by lia. replace (o + (ofs - o)) with ofs in H by lia.
  apply H; [lia|exact H1].
Qed.

Lemma rgp_load p m b o l ch ofs :
  rgp p m b o l -> o <= ofs -> ofs + size_chunk ch <= o + Z.of_nat (length l) ->
  (align_chunk ch | ofs) ->
  Mem.load ch m b ofs = Some (decode_val ch (firstn (size_chunk_nat ch) (skipn (Z.to_nat (ofs - o)) l))).
Proof.
  intros H Hlo Hhi Hal. apply Mem.loadbytes_load; [|exact Hal].
  rewrite (rgp_loadbytes p m b o l ofs (size_chunk ch) H Hlo); [reflexivity| |exact Hhi].
  destruct ch; simpl; lia.
Qed.

(** A load of exactly an encoded cell. *)
Lemma rgp_load_cell p m b o pre ch v post ofs :
  rgp p m b o (pre ++ encode_val ch v ++ post) -> ofs = o + Z.of_nat (length pre) ->
  (align_chunk ch | ofs) ->
  Mem.load ch m b ofs = Some (Val.load_result ch v).
Proof.
  intros H -> Hal.
  assert (Hs : size_chunk ch = Z.of_nat (size_chunk_nat ch)) by (destruct ch; reflexivity).
  assert (Hl : length (encode_val ch v) = size_chunk_nat ch) by apply encode_val_length.
  rewrite (rgp_load p m b o _ ch _ H); [| lia | rewrite !length_app; lia | exact Hal].
  replace (Z.to_nat (o + Z.of_nat (length pre) - o)) with (length pre) by lia.
  rewrite skipn_app, Nat.sub_diag, skipn_all, skipn_O, app_nil_l.
  rewrite firstn_app, <- Hl, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  f_equal. eapply decode_encode_val_similar; [reflexivity|reflexivity|apply decode_encode_val_general].
Qed.

(** A byte of a byte string. *)
Lemma rgp_load_byte p m b o l i x ch :
  rgp p m b o l -> nth_error l (Z.to_nat i) = Some (Byte x) -> 0 <= i ->
  ch = Mint8signed \/ ch = Mint8unsigned ->
  Mem.load ch m b (o + i) = Some (decode_val ch [Byte x]).
Proof.
  intros H Hn Hi Hch.
  assert (Hlt : (Z.to_nat i < length l)%nat) by (apply nth_error_Some; congruence).
  rewrite (rgp_load p m b o l ch (o + i) H); [| lia | destruct Hch as [->| ->]; simpl; lia
                                              | destruct Hch as [->| ->]; simpl; apply Z.divide_1_l].
  f_equal. replace (o + i - o) with i by lia.
  replace (size_chunk_nat ch) with 1%nat by (destruct Hch as [->| ->]; reflexivity).
  revert Hn. generalize (Z.to_nat i). clear. induction l as [|a l IH]; intros [|n] Hn; simpl in *; try discriminate.
  - inversion Hn. reflexivity.
  - apply IH. exact Hn.
Qed.

Lemma rgp_store p m b o l ch ofs v :
  rgp p m b o l -> perm_order p Writable -> o <= ofs -> ofs + size_chunk ch <= o + Z.of_nat (length l) ->
  (align_chunk ch | ofs) ->
  exists m', Mem.store ch m b ofs v = Some m' /\
    rgp p m' b o (splice l (Z.to_nat (ofs - o)) (encode_val ch v)).
Proof.
  intros [Hl Hp] Hpo Hlo Hhi Hal.
  assert (Hsc : size_chunk ch = Z.of_nat (size_chunk_nat ch)) by (destruct ch; reflexivity).
  assert (Hva : Mem.valid_access m ch b ofs Writable).
  { split; [|exact Hal]. intros i Hi. eapply Mem.perm_implies; [apply Hp; lia|exact Hpo]. }
  destruct (Mem.valid_access_store m ch b ofs v Hva) as [m' Hst].
  exists m'. split; [exact Hst|].
  set (a := Z.to_nat (ofs - o)). set (n := size_chunk_nat ch).
  assert (Hsz : length (encode_val ch v) = n) by apply encode_val_length.
  assert (Hle : (a + n <= length l)%nat) by (subst a n; lia).
  assert (Hlen : length (splice l a (encode_val ch v)) = length l) by (apply splice_length; lia).
  split.
  - rewrite Hlen. unfold splice. rewrite Hsz.
    assert (Ho : ofs = o + Z.of_nat a) by (subst a; lia).
    destruct (loadbytes_prefix m b o l a) as [HA _]; [lia|exact Hl|].
    pose proof (loadbytes_sub m b o l (a + n) (length l - (a + n))) as HC.
    rewrite firstn_all2 in HC by (rewrite length_skipn; lia).
    replace (Z.of_nat (length l)) with (Z.of_nat a + (Z.of_nat n + Z.of_nat (length l - (a + n)))) by lia.
    rewrite <- (firstn_length_le l (n:=a)) at 1 by lia.
    apply Mem.loadbytes_concat; try lia.
    + rewrite firstn_length_le by lia.
      rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst); [exact HA|right; right; left; lia].
    + rewrite firstn_length_le by lia. rewrite <- Ho.
      rewrite <- Hsz at 1. apply Mem.loadbytes_concat; try lia.
      * rewrite Hsz. pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ Hst) as Hss.
        rewrite Hsc in Hss. exact Hss.
      * rewrite Hsz. rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst); [|right; right; right; lia].
        replace (ofs + Z.of_nat n) with (o + Z.of_nat (a + n)) by lia.
        apply HC; [lia|exact Hl].
  - rewrite Hlen. intros i Hi. eapply Mem.perm_store_1; [exact Hst|]. apply Hp. exact Hi.
Qed.

Lemma rgp_store_other p m m' b o l ch b' ofs v :
  Mem.store ch m b' ofs v = Some m' -> rgp p m b o l ->
  (b <> b' \/ o + Z.of_nat (length l) <= ofs \/ ofs + size_chunk ch <= o) ->
  rgp p m' b o l.
Proof.
  intros Hst [Hl Hp] Hd. split.
  - rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst); [exact Hl|].
    destruct Hd as [H|[H|H]]; [left; exact H|right; right; left; lia|right; right; right; lia].
  - intros i Hi. eapply Mem.perm_store_1; [exact Hst|]. apply Hp. exact Hi.
Qed.

Lemma rgp_storebytes p m b o l ofs x :
  rgp p m b o l -> perm_order p Writable -> o <= ofs -> ofs + Z.of_nat (length x) <= o + Z.of_nat (length l) ->
  exists m', Mem.storebytes m b ofs x = Some m' /\
    rgp p m' b o (splice l (Z.to_nat (ofs - o)) x).
Proof.
  intros [Hl Hp] Hpo Hlo Hhi.
  assert (Hrp : Mem.range_perm m b ofs (ofs + Z.of_nat (length x)) Cur Writable).
  { intros i Hi. eapply Mem.perm_implies; [apply Hp; lia|exact Hpo]. }
  destruct (Mem.range_perm_storebytes m b ofs x Hrp) as [m' Hst].
  exists m'. split; [exact Hst|].
  set (a := Z.to_nat (ofs - o)). set (n := length x).
  assert (Hle : (a + n <= length l)%nat) by (subst a n; lia).
  assert (Hlen : length (splice l a x) = length l) by (apply splice_length; lia).
  split.
  - rewrite Hlen. unfold splice.
    assert (Ho : ofs = o + Z.of_nat a) by (subst a; lia).
    destruct (loadbytes_prefix m b o l a) as [HA _]; [lia|exact Hl|].
    pose proof (loadbytes_sub m b o l (a + n) (length l - (a + n))) as HC.
    rewrite firstn_all2 in HC by (rewrite length_skipn; lia).
    replace (Z.of_nat (length l)) with (Z.of_nat a + (Z.of_nat n + Z.of_nat (length l - (a + n)))) by lia.
    rewrite <- (firstn_length_le l (n:=a)) at 1 by lia.
    apply Mem.loadbytes_concat; try lia.
    + rewrite firstn_length_le by lia.
      rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst); [exact HA|lia|right; left; lia].
    + rewrite firstn_length_le by lia. rewrite <- Ho.
      apply Mem.loadbytes_concat; try lia.
      * exact (Mem.loadbytes_storebytes_same _ _ _ _ _ Hst).
      * rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst); [|lia|right; right; lia].
        replace (ofs + Z.of_nat n) with (o + Z.of_nat (a + n)) by lia.
        apply HC; [lia|exact Hl].
  - rewrite Hlen. intros i Hi. eapply Mem.perm_storebytes_1; [exact Hst|]. apply Hp. exact Hi.
Qed.

Lemma rgp_storebytes_other p m m' b o l b' ofs x :
  Mem.storebytes m b' ofs x = Some m' -> rgp p m b o l ->
  (b <> b' \/ o + Z.of_nat (length l) <= ofs \/ ofs + Z.of_nat (length x) <= o) ->
  rgp p m' b o l.
Proof.
  intros Hst [Hl Hp] Hd. split.
  - rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst); [exact Hl|lia|].
    destruct Hd as [H|[H|H]]; [left; exact H|right; left; lia|right; right; lia].
  - intros i Hi. eapply Mem.perm_storebytes_1; [exact Hst|]. apply Hp. exact Hi.
Qed.

Lemma rgp_alloc m lo hi m' b :
  Mem.alloc m lo hi = (m', b) -> lo <= hi ->
  rgp Freeable m' b lo (repeat Undef (Z.to_nat (hi - lo))).
Proof.
  intros Ha Hle.
  assert (Hrp : Mem.range_perm m' b lo hi Cur Freeable) by (intros i Hi; eapply Mem.perm_alloc_2; eauto).
  unfold rgp. rewrite repeat_length, Z2Nat.id by lia. replace (lo + (hi - lo)) with hi by lia.
  split; [|exact Hrp].
  destruct (Mem.range_perm_loadbytes m' b lo (hi - lo)) as [bytes Hb].
  { intros i Hi. eapply Mem.perm_implies; [apply Hrp; lia|constructor]. }
  rewrite Hb. f_equal.
  assert (Hu : forall x, In x bytes -> x = Undef) by (intros x Hx; eapply Mem.loadbytes_alloc_same; eauto).
  apply Mem.loadbytes_length in Hb.
  revert Hb Hu. generalize (Z.to_nat (hi - lo)). clear.
  induction bytes as [|x bytes IH]; intros [|n] Hb Hu; simpl in *; try discriminate; [reflexivity|].
  f_equal; [apply Hu; left; reflexivity|]. apply IH; [congruence|]. intros y Hy. apply Hu. right. exact Hy.
Qed.

Lemma rgp_nil p m b o : rgp p m b o [].
Proof.
  split.
  - apply Mem.loadbytes_empty. simpl. lia.
  - intros i Hi. simpl in Hi. lia.
Qed.

Lemma rgp_alloc_other p m lo hi m' b' b o l :
  Mem.alloc m lo hi = (m', b') -> rgp p m b o l -> rgp p m' b o l.
Proof.
  intros Ha [Hl Hp]. destruct l as [|x l']; [apply rgp_nil|].
  assert (Hv : Mem.valid_block m b) by (eapply Mem.perm_valid_block; apply (Hp o); simpl; lia).
  split.
  - rewrite (Mem.loadbytes_alloc_unchanged _ _ _ _ _ Ha _ _ _ Hv). exact Hl.
  - intros i Hi. eapply Mem.perm_alloc_1; eauto.
Qed.

Lemma rgp_alloc_fresh p m lo hi m' b' b o l :
  Mem.alloc m lo hi = (m', b') -> rgp p m b o l -> (0 < length l)%nat -> b <> b'.
Proof.
  intros Ha [_ Hp] Hn E. subst b.
  eapply Mem.fresh_block_alloc; [exact Ha|]. eapply Mem.perm_valid_block. apply (Hp o). lia.
Qed.

Lemma rgp_free_other p m b0 lo hi m' b o l :
  Mem.free m b0 lo hi = Some m' -> rgp p m b o l -> (b <> b0 \/ o + Z.of_nat (length l) <= lo \/ hi <= o) ->
  rgp p m' b o l.
Proof.
  intros Hf [Hl Hp] Hd. split.
  - rewrite (Mem.loadbytes_free _ _ _ _ _ Hf); [exact Hl|].
    destruct Hd as [H|[H|H]]; [left; exact H|right; right; left; lia|right; right; right; lia].
  - intros i Hi. eapply Mem.perm_free_1; [exact Hf| |apply Hp; exact Hi].
    destruct Hd as [H|[H|H]]; [left; exact H|right; left; lia|right; right; lia].
Qed.

Lemma rgp_weak_valid p m b o l ofs :
  rgp p m b o l -> perm_order p Nonempty -> o <= ofs <= o + Z.of_nat (length l) -> (0 < length l)%nat ->
  Mem.weak_valid_pointer m b ofs = true.
Proof.
  intros [_ Hp] Hpo Hr Hn. apply Mem.weak_valid_pointer_spec.
  destruct (Z.eq_dec ofs (o + Z.of_nat (length l))) as [E|E].
  - right. apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies; [apply Hp; lia|exact Hpo].
  - left. apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies; [apply Hp; lia|exact Hpo].
Qed.

(** ** Structured contents: cells *)

Definition cell := (memory_chunk * val)%type.
Definition cmv (cs : list cell) : list memval := concat (map (fun c => encode_val (fst c) (snd c)) cs).

Lemma cmv_app a b : cmv (a ++ b) = cmv a ++ cmv b.
Proof. unfold cmv. rewrite map_app, concat_app. reflexivity. Qed.

Lemma cmv_cons c cs : cmv (c :: cs) = encode_val (fst c) (snd c) ++ cmv cs.
Proof. reflexivity. Qed.

Lemma cmv_length cs : length (cmv cs) = fold_right (fun c n => (size_chunk_nat (fst c) + n)%nat) 0%nat cs.
Proof.
  induction cs as [|c cs IH]; [reflexivity|].
  rewrite cmv_cons, length_app, encode_val_length, IH. reflexivity.
Qed.

Lemma splice_mid (a b c x : list memval) : length b = length x -> splice (a ++ b ++ c) (length a) x = a ++ x ++ c.
Proof.
  intros H. unfold splice.
  rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
  rewrite skipn_app, skipn_all2 by lia. rewrite app_nil_l.
  replace (length a + length x - length a)%nat with (length b) by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity.
Qed.

(** Load the cell at position [length pre]. *)
Lemma rgp_load_cells p m b o pre ch v post ofs :
  rgp p m b o (cmv (pre ++ (ch, v) :: post)) -> ofs = o + Z.of_nat (length (cmv pre)) ->
  (align_chunk ch | ofs) ->
  Mem.load ch m b ofs = Some (Val.load_result ch v).
Proof.
  intros H Ho Hal. rewrite cmv_app, cmv_cons in H. simpl in H.
  eapply rgp_load_cell; eauto.
Qed.

(** Store over the cells [mid] (whose sizes add up to the chunk's). *)
Lemma rgp_store_cells p m b o pre mid post ch v ofs :
  rgp p m b o (cmv (pre ++ mid ++ post)) -> perm_order p Writable ->
  ofs = o + Z.of_nat (length (cmv pre)) -> length (cmv mid) = size_chunk_nat ch ->
  (align_chunk ch | ofs) ->
  exists m', Mem.store ch m b ofs v = Some m' /\ rgp p m' b o (cmv (pre ++ (ch, v) :: post)).
Proof.
  intros H Hp Ho Hm Hal.
  assert (Hsc : size_chunk ch = Z.of_nat (size_chunk_nat ch)) by (destruct ch; reflexivity).
  destruct (rgp_store p m b o _ ch ofs v H Hp) as [m' [Hst Hr]].
  { lia. }
  { rewrite !cmv_app, !length_app. lia. }
  { exact Hal. }
  exists m'. split; [exact Hst|].
  replace (Z.to_nat (ofs - o)) with (length (cmv pre)) in Hr by lia.
  rewrite !cmv_app, splice_mid in Hr by (rewrite encode_val_length; lia).
  rewrite cmv_app, cmv_cons. exact Hr.
Qed.

(** Store bytes over the cells [mid]: the bytes are those of cells [new]. *)
Lemma rgp_storebytes_cells p m b o pre mid post nw ofs :
  rgp p m b o (cmv (pre ++ mid ++ post)) -> perm_order p Writable ->
  ofs = o + Z.of_nat (length (cmv pre)) -> length (cmv mid) = length (cmv nw) ->
  exists m', Mem.storebytes m b ofs (cmv nw) = Some m' /\ rgp p m' b o (cmv (pre ++ nw ++ post)).
Proof.
  intros H Hp Ho Hm.
  destruct (rgp_storebytes p m b o _ ofs (cmv nw) H Hp) as [m' [Hst Hr]].
  { lia. }
  { rewrite !cmv_app, !length_app. lia. }
  exists m'. split; [exact Hst|].
  replace (Z.to_nat (ofs - o)) with (length (cmv pre)) in Hr by lia.
  rewrite !cmv_app, splice_mid in Hr by lia.
  rewrite !cmv_app. exact Hr.
Qed.

(** Load the bytes of the cells [mid]. *)
Lemma rgp_loadbytes_cells p m b o pre mid post ofs n :
  rgp p m b o (cmv (pre ++ mid ++ post)) ->
  ofs = o + Z.of_nat (length (cmv pre)) -> n = Z.of_nat (length (cmv mid)) ->
  Mem.loadbytes m b ofs n = Some (cmv mid).
Proof.
  intros H Ho Hn. subst ofs n.
  rewrite (rgp_loadbytes p m b o _ _ _ H); [| lia | lia | rewrite !cmv_app, !length_app; lia].
  f_equal. replace (Z.to_nat (o + Z.of_nat (length (cmv pre)) - o)) with (length (cmv pre)) by lia.
  rewrite Nat2Z.id, !cmv_app, skipn_app, Nat.sub_diag, skipn_all, skipn_O, app_nil_l.
  rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
Qed.

(** Undefined contents as cells. *)
Lemma cmv_undef cs : Forall (fun c => snd c = Vundef /\ fst c <> Many32 /\ fst c <> Many64) cs ->
  cmv cs = repeat Undef (length (cmv cs)).
Proof.
  induction 1 as [|[ch v] cs [Hv [H1 H2]] _ IH]; [reflexivity|].
  simpl in Hv, H1, H2. subst v. rewrite cmv_cons, length_app, repeat_app, <- IH. simpl.
  f_equal. destruct ch; try reflexivity; congruence.
Qed.

(** Splitting cells at a byte offset, by chunk sizes only. *)
Fixpoint ctake (cs : list cell) (sz : nat) : option (list cell * list cell) :=
  match sz with
  | O => Some ([], cs)
  | S _ =>
      match cs with
      | [] => None
      | c :: cs' =>
          if (size_chunk_nat (fst c) <=? sz)%nat then
            match ctake cs' (sz - size_chunk_nat (fst c)) with
            | Some (mid, post) => Some (c :: mid, post)
            | None => None
            end
          else None
      end
  end.

Fixpoint csplit (cs : list cell) (k sz : nat) : option (list cell * list cell * list cell) :=
  match k with
  | O => match ctake cs sz with Some (mid, post) => Some ([], mid, post) | None => None end
  | S _ =>
      match cs with
      | [] => None
      | c :: cs' =>
          if (size_chunk_nat (fst c) <=? k)%nat then
            match csplit cs' (k - size_chunk_nat (fst c)) sz with
            | Some (pre, mid, post) => Some (c :: pre, mid, post)
            | None => None
            end
          else None
      end
  end.

Lemma size_chunk_nat_pos ch : (0 < size_chunk_nat ch)%nat.
Proof. destruct ch; unfold size_chunk_nat; simpl; lia. Qed.

Lemma ctake_whole cs : ctake cs (length (cmv cs)) = Some (cs, []).
Proof.
  induction cs as [|c cs IH]; [reflexivity|].
  rewrite cmv_cons, length_app, encode_val_length.
  pose proof (size_chunk_nat_pos (fst c)) as Hp.
  destruct (size_chunk_nat (fst c) + length (cmv cs))%nat as [|n] eqn:E; [lia|].
  cbn [ctake]. replace (size_chunk_nat (fst c) <=? S n)%nat with true by (symmetry; apply Nat.leb_le; lia).
  replace (S n - size_chunk_nat (fst c))%nat with (length (cmv cs)) by lia.
  rewrite IH. reflexivity.
Qed.

Lemma csplit_whole cs n : length (cmv cs) = n -> csplit cs 0 n = Some ([], cs, []).
Proof. intros <-. generalize (ctake_whole cs). generalize (length (cmv cs)). intros n H. destruct cs; cbn [csplit]; rewrite H; reflexivity. Qed.

Lemma ctake_ok cs sz mid post :
  ctake cs sz = Some (mid, post) -> cs = mid ++ post /\ length (cmv mid) = sz.
Proof.
  revert sz mid post. induction cs as [|c cs IH]; intros [|sz] mid post H; cbn [ctake] in H.
  - inversion H; subst. split; reflexivity.
  - discriminate H.
  - inversion H; subst. split; reflexivity.
  - destruct (size_chunk_nat (fst c) <=? S sz)%nat eqn:Hle; [|discriminate H].
    apply Nat.leb_le in Hle.
    destruct (ctake cs (S sz - size_chunk_nat (fst c))) as [[mid' post']|] eqn:E; rewrite ?E in H; [|discriminate H].
    inversion H; subst. apply IH in E. destruct E as [-> E].
    split; [reflexivity|]. rewrite cmv_cons, length_app, encode_val_length, E. lia.
Qed.

Lemma csplit_ok cs k sz pre mid post :
  csplit cs k sz = Some (pre, mid, post) ->
  cs = pre ++ mid ++ post /\ length (cmv pre) = k /\ length (cmv mid) = sz.
Proof.
  revert k sz pre mid post. induction cs as [|c cs IH]; intros [|k] sz pre mid post H; cbn [csplit] in H.
  - destruct (ctake [] sz) as [[mid' post']|] eqn:E; rewrite ?E in H; [|discriminate H]. inversion H; subst.
    apply ctake_ok in E. destruct E as [E1 E2]. rewrite <- E1. split; [reflexivity|split; [reflexivity|exact E2]].
  - discriminate.
  - destruct (ctake (c :: cs) sz) as [[mid' post']|] eqn:E; rewrite ?E in H; [|discriminate H]. inversion H; subst.
    apply ctake_ok in E. destruct E as [E1 E2]. rewrite <- E1. split; [reflexivity|split; [reflexivity|exact E2]].
  - destruct (size_chunk_nat (fst c) <=? S k)%nat eqn:Hle; [|discriminate H].
    apply Nat.leb_le in Hle.
    destruct (csplit cs (S k - size_chunk_nat (fst c)) sz) as [[[pre' mid'] post']|] eqn:E; rewrite ?E in H; [|discriminate H].
    inversion H; subst. apply IH in E. destruct E as [-> [E1 E2]].
    split; [reflexivity|split; [|exact E2]]. rewrite cmv_cons, length_app, encode_val_length, E1. lia.
Qed.

Lemma rgp_load_at p m b o cs k ch v pre post ofs :
  rgp p m b o (cmv cs) -> csplit cs k (size_chunk_nat ch) = Some (pre, [(ch, v)], post) ->
  ofs = o + Z.of_nat k -> (align_chunk ch | ofs) ->
  Mem.load ch m b ofs = Some (Val.load_result ch v).
Proof.
  intros H Hs Ho Hal. apply csplit_ok in Hs. destruct Hs as [-> [Hk _]].
  eapply rgp_load_cells; [exact H| |exact Hal]. rewrite Hk. exact Ho.
Qed.

Lemma rgp_store_at p m b o cs k ch v pre mid post ofs :
  rgp p m b o (cmv cs) -> perm_order p Writable ->
  csplit cs k (size_chunk_nat ch) = Some (pre, mid, post) ->
  ofs = o + Z.of_nat k -> (align_chunk ch | ofs) ->
  exists m', Mem.store ch m b ofs v = Some m' /\ rgp p m' b o (cmv (pre ++ (ch, v) :: post)).
Proof.
  intros H Hp Hs Ho Hal. apply csplit_ok in Hs. destruct Hs as [-> [Hk Hm]].
  eapply rgp_store_cells; eauto. rewrite Hk. exact Ho.
Qed.

Lemma rgp_loadbytes_at p m b o cs k n pre mid post ofs :
  rgp p m b o (cmv cs) -> csplit cs k n = Some (pre, mid, post) ->
  ofs = o + Z.of_nat k ->
  Mem.loadbytes m b ofs (Z.of_nat n) = Some (cmv mid).
Proof.
  intros H Hs Ho. apply csplit_ok in Hs. destruct Hs as [-> [Hk Hm]].
  eapply rgp_loadbytes_cells; [exact H|rewrite Hk; exact Ho|rewrite Hm; reflexivity].
Qed.

Lemma rgp_storebytes_at p m b o cs k nw pre mid post ofs :
  rgp p m b o (cmv cs) -> perm_order p Writable ->
  csplit cs k (length (cmv nw)) = Some (pre, mid, post) ->
  ofs = o + Z.of_nat k ->
  exists m', Mem.storebytes m b ofs (cmv nw) = Some m' /\ rgp p m' b o (cmv (pre ++ nw ++ post)).
Proof.
  intros H Hp Hs Ho. apply csplit_ok in Hs. destruct Hs as [-> [Hk Hm]].
  eapply rgp_storebytes_cells; eauto. rewrite Hk. exact Ho.
Qed.
