(** Lemmas and tactics shared by the proofs of [h1_parse_chunk_ext] and
    [h1_chunk_size_line]. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs.
Require Import FvHap.Verif.Classes.
Require Import FvHap.Verif.Lib.
Require Import FvHap.Verif.ExtLemmas.
Require HapFV.HapOct HapFV.HapChunk FvHap.Model.ExtFlow.
Import HapFV.HapChunk FvHap.Model.ExtFlow.

Lemma i64_add1 a : Int64.add (Int64.repr a) (Int64.repr (Int.signed (Int.repr 1))) = Int64.repr (a + 1).
Proof. rewrite Int.signed_repr by rep_lia. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr. Qed.

Lemma incr_zero j n : 0 <= j < n -> n <= Ptrofs.max_signed ->
  Int64.repr (j - n + 1) = Int64.zero -> j + 1 = n.
Proof.
  intros Hj Hn E. change Ptrofs.max_signed with Int64.max_signed in Hn.
  assert (Int64.signed (Int64.repr (j - n + 1)) = 0) by (rewrite E; reflexivity).
  rewrite Int64.signed_repr in H by rep_lia. lia.
Qed.

Lemma incr_nz j n : 0 <= j < n -> n <= Ptrofs.max_signed ->
  Int64.repr (j - n + 1) <> Int64.zero -> j + 1 < n.
Proof. intros Hj Hn E. destruct (Z.eq_dec (j + 1) n); [|lia]. subst. exfalso. apply E. replace (j - (j + 1) + 1) with 0 by lia. reflexivity. Qed.




Ltac incr_ridx :=
  forward; forward; rewrite ?i64_add1; forward_if;
  [ forward; Exists 0; entailer!;
    match goal with Hz : Int64.repr (?k - Zlength ?l + 1) = Int64.zero,
                    HR : xscan (XTop false) (W ?l ?i) = xscan ?st (W ?l (?k + 1)) |- _ =>
      apply incr_zero in Hz; [|lia|lia];
      change (tobs (sublist i (Zlength l) l)) with (W l i);
      rewrite HR, Hz, W_end; simpl; lia
    end
  | match goal with Hz : Int64.repr (?k - Zlength ?l + 1) <> Int64.zero |- _ =>
      apply incr_nz in Hz; [|lia|lia];
      replace (k - Zlength l + 1) with ((k + 1) - Zlength l) by lia
    end ].


Lemma cls_idx (c : byte) : Int.signed (Int.zero_ext 8 (Int.repr (Byte.signed c))) = Byte.unsigned c.
Proof. rewrite zext_byte, Int.signed_repr; [reflexivity|]. pose proof (ub_range c). unfold ub in *. rep_lia. Qed.

Lemma spht_q_ok b : HapFV.HapOct.hc_spht b = true -> xq_ok b = true.
Proof. intros H. unfold xq_ok. rewrite H, orb_true_r. reflexivity. Qed.

Ltac bytes_in :=
  repeat match goal with
  | H : Byte.signed ?c = ?k |- _ =>
      lazymatch k with
              | 59 => assert (tob c = Corelib.Init.Byte.x3b) by (apply tob_is; [exact H|]; simpl; lia)
              | 61 => assert (tob c = Corelib.Init.Byte.x3d) by (apply tob_is; [exact H|]; simpl; lia)
              | 34 => assert (tob c = Corelib.Init.Byte.x22) by (apply tob_is; [exact H|]; simpl; lia)
              | 92 => assert (tob c = Corelib.Init.Byte.x5c) by (apply tob_is; [exact H|]; simpl; lia)
              | 13 => assert (tob c = Corelib.Init.Byte.x0d) by (apply tob_is; [exact H|]; simpl; lia)
              end; clear H
  | H : Byte.signed ?c <> ?k |- _ =>
      lazymatch k with
      | 59 => apply tob_isnt with (b := Corelib.Init.Byte.x3b) in H; [|simpl; lia]
      | 61 => apply tob_isnt with (b := Corelib.Init.Byte.x3d) in H; [|simpl; lia]
      | 34 => apply tob_isnt with (b := Corelib.Init.Byte.x22) in H; [|simpl; lia]
      | 92 => apply tob_isnt with (b := Corelib.Init.Byte.x5c) in H; [|simpl; lia]
      | 13 => apply tob_isnt with (b := Corelib.Init.Byte.x0d) in H; [|simpl; lia]
      end
  end.

Ltac split_ands := repeat match goal with H : _ /\ _ |- _ => destruct H end.

Ltac ifs := rewrite ?Z.eqb_refl in *;
  try change (1 =? 0)%Z with false in *; try change (0 =? 1)%Z with false in *;
  cbv beta iota in *; split_ands; try discriminate.
Ltac zo' x := match goal with H : x = 0 \/ x = 1 |- _ => destruct H; subst x end; ifs.

Ltac err_R lem :=
  match goal with |- ext_ret (xscan (XTop false) (W ?l ?i)) _ =>
    match goal with H : xscan (XTop false) (W l i) = xscan _ (W l ?m) |- _ =>
      rewrite H, (W_cons l m) by lia; rewrite lem by (unfold tok, spht, ctl in *; assumption); simpl; lia
    end
  end.

Ltac step_R lem :=
  match goal with
  | |- xscan (XTop false) (W ?l ?i) = xscan _ (W ?l (?m + 1)) =>
    match goal with H : xscan (XTop false) (W l i) = xscan _ (W l m) |- _ =>
      rewrite H, (W_cons l m) by lia; rewrite lem by (unfold tok, spht, ctl in *; assumption); reflexivity
    end
  end.

Ltac cont_R lem :=
  match goal with |- xscan (XTop false) (W ?l ?i) = xscan _ (W ?l ?m) =>
    match goal with H : xscan (XTop false) (W l i) = xscan _ (W l m) |- _ =>
      rewrite H, (W_cons l m) by lia; apply lem; unfold tok, spht, ctl in *; assumption
    end
  end.

Ltac step_c :=
  match goal with |- xscan (XTop false) (W ?l ?i) = xscan _ (W ?l (?m + 1)) =>
    match goal with H : xscan (XTop false) (W l i) = xscan _ (W l m) |- _ =>
      rewrite H, (W_cons l m) by lia;
      match goal with Ht : tob (Znth m l) = _ |- _ => rewrite Ht end; reflexivity
    end
  end.

Lemma qok_not_ctl c : ctl c = false -> xq_ok (tob c) = true.
Proof. unfold ctl, xq_ok. intros H; rewrite H; reflexivity. Qed.
Lemma qok_ctl c : ctl c = true -> xq_ok (tob c) = spht c.
Proof. unfold ctl, xq_ok, spht. intros H; rewrite H; reflexivity. Qed.
Lemma land8 c : Int.eq (Int.repr (Z.land (Znth (Byte.unsigned c) cls) 8)) Int.zero = negb (spht c).
Proof.
  rewrite <- cls_spht_c. f_equal. unfold Int.and.
  pose proof (Znth_cls_range (Byte.unsigned c) (ub_range c)).
  rewrite !Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Ltac bflag :=
  repeat match goal with
  | H : Int.repr (if ?b then 1 else 0) = Int.zero |- _ =>
      let E := fresh "Eb" in destruct b eqn:E; [exfalso; apply Int.one_not_zero; exact H | clear H]
  | H : Int.repr (if ?b then 1 else 0) <> Int.zero |- _ =>
      let E := fresh "Eb" in destruct b eqn:E; [clear H | exfalso; apply H; reflexivity]
  end.

Ltac quo_bad :=
  match goal with H : xscan (XTop false) (W ?l ?i) = xscan (XQuo _) (W ?l ?m) |- xscan (XTop false) (W ?l ?i) = XErr =>
    rewrite H, (W_cons l m) by lia; apply escan_quo_bad; assumption end.

Ltac load_cls c :=
  unfold classes;
  assert_PROP (0 <= Int.signed (Int.zero_ext 8 (Int.repr (Byte.signed c))) < Zlength (map (fun z => Vint (Int.repr z)) cls))
    by (entailer!; apply cls_index);
  forward; rewrite cls_idx;
  [ try (entailer!; pose proof (Znth_cls_range (Byte.unsigned c) (ub_range c)); simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia) | ];
  match goal with |- context [data_at ?s (tarray tuchar 256) _ (?g _http_char_classes)] => fold (classes s g) end.

Ltac flags :=
  repeat match goal with
  | H : Int.and (Int.repr (Znth (Byte.unsigned ?c) cls)) (Int.repr 8) = Int.zero |- _ =>
      apply (and_flag_false _ _ (cls_spht_c c)) in H
  | H : Int.and (Int.repr (Znth (Byte.unsigned ?c) cls)) (Int.repr 8) <> Int.zero |- _ =>
      apply (and_flag_true _ _ (cls_spht_c c)) in H
  | H : Int.and (Int.repr (Znth (Byte.unsigned ?c) cls)) (Int.repr 32) = Int.zero |- _ =>
      apply (and_flag_false _ _ (cls_tok_c c)) in H
  | H : Int.and (Int.repr (Znth (Byte.unsigned ?c) cls)) (Int.repr 32) <> Int.zero |- _ =>
      apply (and_flag_true _ _ (cls_tok_c c)) in H
  | H : Int.and (Int.repr (Znth (Byte.unsigned ?c) cls)) (Int.repr 1) = Int.zero |- _ =>
      apply (and_flag_false _ _ (cls_ctl_c c)) in H
  | H : Int.and (Int.repr (Znth (Byte.unsigned ?c) cls)) (Int.repr 1) <> Int.zero |- _ =>
      apply (and_flag_true _ _ (cls_ctl_c c)) in H
  end.

