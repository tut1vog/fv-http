(** * IV112: the accessors of [struct buffer], and [h1_skip_chunk_crlf] *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs FvHap.Verif.Ring FvHap.Verif.BufSpecs FvHap.Verif.Lib FvHap.Verif.ExtLemmas FvHap.Verif.Tac.
Require HapFV.HapOct HapFV.HapChunk.
Definition Gbuf : funspecs := [b_orig_spec; b_wrap_spec; b_data_spec; __b_peek_ofs_spec; __b_peek_spec; b_peek_ofs_spec; b_peek_spec].

Lemma body_b_orig : semax_body Vprog Gbuf f_b_orig b_orig_spec.
Proof. start_function. unfold bufst. forward. forward; try (unfold bufst; entailer!). Qed.
Lemma body_b_data : semax_body Vprog Gbuf f_b_data b_data_spec.
Proof. start_function. unfold bufst. forward. forward; try (unfold bufst; entailer!). Qed.
Lemma body_b_wrap : semax_body Vprog Gbuf f_b_wrap b_wrap_spec.
Proof. start_function. unfold bufst. forward. forward. forward; try (unfold bufst; entailer!). Qed.
Lemma body___b_peek_ofs : semax_body Vprog Gbuf f___b_peek_ofs __b_peek_ofs_spec.
Proof. start_function. unfold bufst. forward. forward; try (unfold bufst; entailer!). Qed.
Lemma body___b_peek : semax_body Vprog Gbuf f___b_peek __b_peek_spec.
Proof. start_function. forward_call. forward_call. forward; try entailer!. Qed.
Lemma body_b_peek_ofs : semax_body Vprog Gbuf f_b_peek_ofs b_peek_ofs_spec.
Proof.
  start_function. forward_call.
  forward_if (temp _t'2 (Vint (Int.repr 1))).
  { forward. entailer!. }
  { exfalso. match goal with H : Int.repr 0 <> Int.zero |- _ => apply H; reflexivity end. }
  forward_if (temp _ret (Vlong (Int64.repr (rpos size head ofs)))).
  { unfold bufst. forward. forward_if (temp _ret (Vlong (Int64.repr (rpos size head ofs)))).
    - forward. forward. entailer!. unfold rpos. rewrite zlt_false; [reflexivity|]. unfold rpos in *; rep_lia.
    - forward. entailer!. unfold rpos. rewrite zlt_true; [reflexivity|]. unfold rpos in *; rep_lia.
    - unfold bufst. entailer!. }
  { discriminate. }
  forward.
Qed.
Lemma body_b_peek : semax_body Vprog Gbuf f_b_peek b_peek_spec.
Proof. start_function. forward_call. forward_call. forward; try entailer!. Qed.

(** ** [h1_skip_chunk_crlf] *)
Definition Gcrlf : funspecs := h1_skip_chunk_crlf_spec :: Gbuf.

Lemma ptr_same area p q : isptr area -> sameblock (offset_val p area) (offset_val q area) = true.
Proof. destruct area; try contradiction. intros _. simpl. unfold eq_block. destruct (peq b b); [reflexivity|congruence]. Qed.

(** The difference of two positions, as an [int]. *)
Lemma ptr_diff64 area p q : isptr area -> Int64.min_signed <= p - q <= Int64.max_signed ->
  force_val (sem_sub_pp tschar (offset_val p area) (offset_val q area)) = Vlong (Int64.repr (p - q)).
Proof.
  destruct area; try contradiction. intros _ Hr. simpl. unfold sem_sub_pp. simpl. unfold eq_block. destruct (peq b b); [|congruence]. simpl.
  rewrite Ptrofs.sub_add_opp. rewrite Ptrofs.neg_add_distr. rewrite (Ptrofs.add_commut (Ptrofs.neg i)), <- Ptrofs.add_assoc.
  rewrite (Ptrofs.add_assoc i), (Ptrofs.add_commut i), Ptrofs.add_assoc, Ptrofs.add_neg_zero, Ptrofs.add_zero.
  rewrite <- Ptrofs.sub_add_opp. rewrite ptrofs_sub_repr. unfold Vptrofs. simpl.
  change Int64.min_signed with Ptrofs.min_signed in Hr. change Int64.max_signed with Ptrofs.max_signed in Hr.
  unfold Ptrofs.divs. rewrite !Ptrofs.signed_repr by rep_lia. rewrite Z.quot_1_r. f_equal. 
  unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with Int64.modulus. rewrite <- Int64.unsigned_repr_eq. apply Int64.repr_unsigned.
Qed.

(** [rewrite], when the goal has the same [Znth] at a convertible type. *)
Ltac rwz N := match type of N with ?a = _ => match a with @Znth _ _ ?i ?c =>
  match goal with |- context [@Znth ?T ?I i c] => change (@Znth T I i c) with a end end end; rewrite N.

Lemma loword_repr z : Int64.loword (Int64.repr z) = Int.repr z.
Proof.
  unfold Int64.loword. apply Int.eqm_samerepr. rewrite Int64.unsigned_repr_eq. exists (- (z / Int64.modulus) * Int.modulus).
  pose proof (Z.div_mod z Int64.modulus ltac:(rep_lia)). change Int64.modulus with (Int.modulus * Int.modulus) in *. lia.
Qed.

Lemma rpos_next size head i : 0 <= head < size -> 0 <= i < size ->
  (if zlt (rpos size head i + 1) size then rpos size head i + 1 else 0) = rpos size head (i + 1).
Proof. intros. unfold rpos. destruct (zlt (head + i) size), (zlt (head + (i + 1)) size); destruct (zlt _ size); lia. Qed.

Lemma W_eq l j : W l j = tobs (sublist j (Zlength l) l).
Proof. reflexivity. Qed.

Lemma W_end' l j : Zlength l <= j -> W l j = nil.
Proof. intros H. unfold W. rewrite sublist_nil_gen by lia. reflexivity. Qed.

Lemma next_ptr area p : isptr area -> sem_add_ptr_int tschar Signed (offset_val p area) (Vint (Int.repr 1)) = Some (offset_val (p + 1) area).
Proof. destruct area; try contradiction. intros _. simpl. unfold sem_add_ptr_int, Cop.sem_add_ptr_int. simpl.
  rewrite Ptrofs.add_assoc. do 3 f_equal. rewrite <- ptrofs_add_repr. reflexivity. Qed.

Lemma ring_order cs F area size cv p q : 0 < size -> 0 <= p <= size -> 0 <= q <= size -> isptr area ->
  F * @data_at cs Ews (tarray tschar size) cv area |-- denote_tc_test_order (offset_val p area) (offset_val q area).
Proof.
  intros Hz Hp Hq Pa. eapply derives_trans; [apply sepcon_derives; [apply derives_refl|apply data_at_memory_block]|].
  replace (sizeof (tarray tschar size)) with size by (simpl; rewrite Z.max_r by lia; lia).
  assert (X : forall i, 0 <= i <= size -> F * memory_block Ews size area |-- weak_valid_pointer (offset_val i area)).
  { intros i Hi. apply sepcon_weak_valid_pointer2. apply memory_block_weak_valid_pointer; auto; lia. }
  pose proof (X p Hp) as Xp. pose proof (X q Hq) as Xq. destruct area; try contradiction.
  unfold denote_tc_test_order. simpl offset_val in *. unfold test_order_ptrs, sameblock. destruct (peq b b); [|congruence]. simpl. apply andp_right; assumption.
Qed.

Lemma ptr_ge area size p q cs : @field_compatible cs (tarray tschar size) [] area -> 0 <= p <= size -> 0 <= q <= size ->
  sem_cmp_pp Cge (offset_val p area) (offset_val q area) = Some (Vint (if zle q p then Int.one else Int.zero)).
Proof.
  intros (Hp & _ & Hs & _) H1 H2. destruct area; try contradiction. simpl in Hs. rewrite Z.max_r in Hs by lia.
  unfold sem_cmp_pp. simpl. unfold eq_block. rewrite peq_true. simpl. unfold Ptrofs.ltu.
  pose proof (Ptrofs.unsigned_range i).
  rewrite !Ptrofs.add_unsigned, !(Ptrofs.unsigned_repr p), !(Ptrofs.unsigned_repr q) by rep_lia.
  rewrite !Ptrofs.unsigned_repr by rep_lia.
  destruct (zlt _ _), (zle q p); try lia; reflexivity.
Qed.

Lemma body_crlf : semax_body Vprog Gcrlf f_h1_skip_chunk_crlf h1_skip_chunk_crlf_spec.
Proof.
  start_function. unfold ringat. Intros. rename H0 into HR. pose proof HR as (Hc & Hh & Hl & Hn).
  assert_PROP (isptr area) as Pa by entailer!.
  forward_call (b, size, area, Zlength l, head, s).
  forward.
  forward_if.
  { forward. Exists 0. unfold ringat. entailer!.
    replace (Zlength l) with s by lia. rewrite sublist_nil. cbn. lia. }
  assert (Hs : s < Zlength l) by lia.
  pose proof (rpos_range size head s Hh ltac:(lia)) as Hp.
  pose proof (Hn s ltac:(lia)) as N0.
  pose proof (rpos_next size head s Hh ltac:(lia)) as Nx.
  assert_PROP (field_compatible (tarray tschar size) [] area) as FC by entailer!.
  assert_PROP (offset_val (rpos size head s) area = field_address (tarray tschar size) (SUB (rpos size head s)) area) as A0.
  { entailer!. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
  forward.
  { rwz N0. entailer!. }
  rwz N0.
  pose proof (W_cons l s ltac:(lia)) as W0.
  assert (Kerr : forall k, 0 <= k <= 1 -> s + k < Zlength l ->
    rpos size head (s + k) - (head + Zlength l) = crlf_err size head s (Zlength l) k).
  { intros k K K'. unfold rpos, crlf_err. rewrite Z.add_assoc. if_tac; lia. }
  assert (Krng : forall k, 0 <= k <= 1 -> s + k < Zlength l -> - (2 * size) <= crlf_err size head s (Zlength l) k < 0).
  { intros k K K'. unfold crlf_err. if_tac; lia. }
  forward_if.
  { forward_call (b, size, area, Zlength l, head, Zlength l).
    forward.
    - entailer!. rewrite ptr_same by auto. exact I.
    - Exists (crlf_err (Zlength cv) head s (Zlength l) 0).
      specialize (Kerr 0 ltac:(lia) ltac:(lia)). specialize (Krng 0 ltac:(lia) ltac:(lia)). rewrite Z.add_0_r in Kerr.
      unfold ringat. entailer!.
      assert (T : HapFV.HapOct.oct_eqb (tob (Znth s l)) HapFV.HapOct.oCR = false) by (apply tob_isnt; [assumption|cbn; lia]).
      fold (W l s). rewrite W0. split; [|split].
      + unfold HapFV.HapChunk.CrlfRet, HapFV.HapChunk.crlf_scan. rewrite T. lia.
      + intros _. unfold crlf_bad. rewrite T. reflexivity.
      + rewrite ptr_diff64 by (auto; rep_lia). rewrite Kerr. simpl. f_equal. apply loword_repr. }
  forward. forward.
  forward_call (b, size, area, Zlength l, head).
  forward_if (PROP () LOCAL (temp _ptr (offset_val (rpos size head (s + 1)) area); temp _bytes (Vint (Int.repr 2)); temp _buf b;
    temp _start (Vint (Int.repr s)); temp _stop (Vint (Int.repr (Zlength l))))
    SEP (bufst b size area (Zlength l) head; data_at Ews (tarray tschar size) cv area)).
  { entailer!. change (sizeof tschar) with 1. apply ring_order; auto; lia. }
  { assert (G : rpos size head s + 1 >= size).
    { match goal with X : typed_true _ _ |- _ => rewrite next_ptr in X by auto; unfold force_val in X; rewrite (ptr_ge area size (rpos size head s + 1) size _ FC ltac:(lia) ltac:(lia)) in X;
        destruct (zle size (rpos size head s + 1)); [lia|discriminate X] end. }
    forward_call (b, size, area, Zlength l, head). forward. entailer!. rewrite <- Nx. rewrite zlt_false by lia.
    rewrite isptr_offset_val_zero by auto. reflexivity. }
  { assert (G : rpos size head s + 1 < size).
    { match goal with X : typed_false _ _ |- _ => rewrite next_ptr in X by auto; unfold force_val in X; rewrite (ptr_ge area size (rpos size head s + 1) size _ FC ltac:(lia) ltac:(lia)) in X;
        destruct (zle size (rpos size head s + 1)); [discriminate X|lia] end. }
    forward. entailer!. rewrite <- Nx. rewrite zlt_true by lia. reflexivity. }
  forward_if.
  { forward. Exists 0. unfold ringat. entailer!. rewrite <- W_eq, W0. rewrite (W_end' l (s + 1)) by lia.
    unfold HapFV.HapChunk.CrlfRet, HapFV.HapChunk.crlf_scan. destruct (HapFV.HapOct.oct_eqb _ _) eqn:T; [split; lia|].
    exfalso. rewrite (tob_is (Znth s l) HapFV.HapOct.oCR) in T by (try assumption; cbn; lia). discriminate T. }
  assert (Hs1 : s + 1 < Zlength l) by lia.
  pose proof (rpos_range size head (s + 1) Hh ltac:(lia)) as Hp1.
  pose proof (Hn (s + 1) ltac:(lia)) as N1.
  pose proof (W_cons l (s + 1) ltac:(lia)) as W1.
  assert (T0 : HapFV.HapOct.oct_eqb (tob (Znth s l)) HapFV.HapOct.oCR = true).
  { rewrite (tob_is (Znth s l) HapFV.HapOct.oCR) by (try assumption; cbn; lia). reflexivity. }
  assert_PROP (offset_val (rpos size head (s + 1)) area = field_address (tarray tschar size) (SUB (rpos size head (s + 1))) area) as A1.
  { entailer!. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
  forward.
  { rwz N1. entailer!. }
  rwz N1.
  forward_if.
  { forward_call (b, size, area, Zlength l, head, Zlength l).
    forward.
    - entailer!. rewrite ptr_same by auto. exact I.
    - Exists (crlf_err (Zlength cv) head s (Zlength l) 1).
      specialize (Kerr 1 ltac:(lia) ltac:(lia)). specialize (Krng 1 ltac:(lia) ltac:(lia)).
      unfold ringat. entailer!.
      assert (T : HapFV.HapOct.oct_eqb (tob (Znth (s + 1) l)) HapFV.HapOct.oLF = false) by (apply tob_isnt; [assumption|cbn; lia]).
      fold (W l s). rewrite W0, W1. split; [|split].
      + unfold HapFV.HapChunk.CrlfRet, HapFV.HapChunk.crlf_scan. rewrite T0, T. lia.
      + intros _. unfold crlf_bad. rewrite T0. reflexivity.
      + rewrite ptr_diff64 by (auto; rep_lia). rewrite Kerr. simpl. f_equal. apply loword_repr. }
  forward. Exists 2. unfold ringat. entailer!.
  fold (W l s). rewrite W0, W1. unfold HapFV.HapChunk.CrlfRet, HapFV.HapChunk.crlf_scan. rewrite T0.
  rewrite (tob_is (Znth (s + 1) l) HapFV.HapOct.oLF) by (try assumption; cbn; lia). cbn. reflexivity.
Qed.
