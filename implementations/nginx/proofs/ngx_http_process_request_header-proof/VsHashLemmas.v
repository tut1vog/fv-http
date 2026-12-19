(** * Lemmas for the wildcard-hash proofs: values, valid pointers, arrays,
    loops. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib ngx_http_vserver VsHash.
From NginxFV Require Verif_hash_find.

(** ** Arithmetic of the loops *)

Lemma hstep_repr k c :
  Int64.add (Int64.mul (Int64.repr k) (Int64.repr 31)) (Int64.repr c) =
  Int64.repr (hstep k c).
Proof.
  unfold hstep, Int64.add, Int64.mul.
  apply Int64.eqm_samerepr.
  apply Int64.eqm_add; [|apply Int64.eqm_sym, Int64.eqm_unsigned_repr].
  eapply Int64.eqm_trans; [apply Int64.eqm_sym, Int64.eqm_unsigned_repr|].
  apply Int64.eqm_mult; [apply Int64.eqm_sym, Int64.eqm_unsigned_repr|].
  rewrite Int64.unsigned_repr by rep_lia. apply Int64.eqm_refl.
Qed.

Lemma add64_repr a b : Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma bytes_snoc a s i :
  a <= i < Zlength s -> 0 <= a ->
  bytes (sublist a (i + 1) s) = bytes (sublist a i s) ++ [Byte.unsigned (Znth i s)].
Proof.
  intros. unfold bytes. rewrite (sublist_split a i (i + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite map_app. reflexivity.
Qed.

Lemma key_of_repr s : Int64.repr (key_of s) = Int64.repr (hash (bytes s)).
Proof.
  unfold key_of, ngx_hash_val. apply Int64.eqm_samerepr.
  apply Int64.eqm_sym. unfold Int64.eqm. apply Zbits.eqmod_mod.
  reflexivity.
Qed.

Lemma key_of_range s : 0 <= key_of s <= Int64.max_unsigned.
Proof.
  unfold key_of, ngx_hash_val. pose proof (Z.mod_pos_bound (hash (bytes s)) (2 ^ 64)).
  unfold Int64.max_unsigned, Int64.modulus, Int64.wordsize, Wordsize_64.wordsize.
  simpl in *. lia.
Qed.

Lemma lastdot_from_range s k : 0 <= lastdot_from s k <= Z.of_nat k.
Proof. induction k; simpl; [lia|]. destruct (Byte.eq_dec _ _); lia. Qed.

Lemma lastdot_range s : 0 <= lastdot s <= Zlength s.
Proof. unfold lastdot. rewrite Zlength_correct. apply lastdot_from_range. Qed.

Lemma lastdot_dot s : 0 < lastdot s -> Znth (lastdot s - 1) s = dotb.
Proof.
  unfold lastdot. generalize (length s). induction n; simpl; [lia|].
  destruct (Byte.eq_dec _ _) as [E|]; auto. intros _. rewrite <- E. f_equal. lia.
Qed.

Lemma firstdot_from_range s i k : 0 <= i -> i <= firstdot_from s i k <= i + Z.of_nat k.
Proof.
  revert i. induction k; intros i Hi; simpl; [lia|].
  destruct (Byte.eq_dec _ _); [lia|]. specialize (IHk (i + 1)). lia.
Qed.

Lemma firstdot_range s : 0 <= firstdot s <= Zlength s.
Proof.
  unfold firstdot. rewrite Zlength_correct. pose proof (firstdot_from_range s 0 (length s)). lia.
Qed.

Lemma firstdot_from_dot s i k :
  firstdot_from s i k < i + Z.of_nat k -> Znth (firstdot_from s i k) s = dotb.
Proof.
  revert i. induction k; intros i; simpl; [lia|].
  destruct (Byte.eq_dec _ _) as [E|]; auto. intros. apply IHk. lia.
Qed.

Lemma firstdot_dot s : firstdot s < Zlength s -> Znth (firstdot s) s = dotb.
Proof. unfold firstdot. rewrite Zlength_correct. intros; apply firstdot_from_dot. lia. Qed.

(** ** Values *)

Lemma tagof_range x : 0 <= tagof x < 4.
Proof. destruct x; simpl; try lia. apply Z.mod_pos_bound. lia. Qed.

Lemma untag_tag0 x : tagof x = 0 -> untag x = x.
Proof.
  destruct x; simpl; auto. intros ->. rewrite Z.sub_0_r, Ptrofs.repr_unsigned. auto.
Qed.

Lemma tag_bits x :
  Z.testbit (tagof x) 1 = false -> Z.testbit (tagof x) 0 = false -> tagof x = 0.
Proof.
  pose proof (tagof_range x). destruct (tagof x) as [|[| |]|]; simpl; try lia;
  try discriminate; intros; try reflexivity; try discriminate.
  all: destruct p; simpl in *; try discriminate; try lia.
  all: destruct p; simpl in *; try discriminate; try lia.
Qed.

Lemma tbl_vals_find tbl key s :
  find_val tbl key s = nullval \/ In (find_val tbl key s) (tbl_vals tbl).
Proof.
  unfold find_val, Verif_hash_find.find_val. destruct (hash_find _ _ _ _) as [v|] eqn:E; auto.
  right. unfold hash_find in E.
  destruct (nth_error (to_table tbl) _) as [[es|]|] eqn:N; try discriminate.
  apply find_bucket_In in E. unfold tbl_vals. apply in_map_iff.
  exists (bytes s, v). split; auto. eapply entries_In; eauto.
Qed.

(** ** Valid pointers *)

Lemma bucket_rep_vp sh b o es x :
  In x (map snd es) -> bucket_rep sh b o es |-- valid_pointer x.
Proof.
  revert o. induction es as [|e es IH]; intros o H; [contradiction|].
  simpl in H. simpl bucket_rep. destruct H as [<-|H].
  - apply sepcon_valid_pointer1. unfold head_rep.
    apply sepcon_valid_pointer2. apply derives_refl.
  - apply sepcon_valid_pointer2. apply IH; auto.
Qed.

Lemma iter_sepcon_vp {A} (f : A -> mpred) (l : list A) a x :
  In a l -> (f a |-- valid_pointer x) -> iter_sepcon f l |-- valid_pointer x.
Proof.
  induction l as [|b l IH]; intros H Hf; [contradiction|]. simpl.
  destruct H as [<-|H].
  - apply sepcon_valid_pointer1; auto.
  - apply sepcon_valid_pointer2; auto.
Qed.

Lemma tbl_vals_vp sh tbl x :
  In x (tbl_vals tbl) -> iter_sepcon (bucket_opt sh) tbl |-- valid_pointer x.
Proof.
  unfold tbl_vals. intro H. apply in_map_iff in H as ([n v] & <- & H). simpl.
  apply In_entries in H as (i & es & N & H).
  unfold to_table, Verif_hash_find.to_table in N. rewrite nth_error_map in N.
  destruct (nth_error tbl i) as [[[[b o] es0]|]|] eqn:N0; simpl in N; inversion N; subst.
  apply (iter_sepcon_vp _ _ (Some (b, o, es0))). { eapply nth_error_In; eauto. }
  simpl. apply bucket_rep_vp.
  unfold Verif_hash_find.conv in H. apply in_map_iff in H as (e & E & H).
  inversion E; subst. apply in_map_iff. exists e; auto.
Qed.

Lemma find_val_vp sh tbl key s :
  find_val tbl key s <> nullval ->
  iter_sepcon (bucket_opt sh) tbl |-- valid_pointer (find_val tbl key s).
Proof.
  intro N. destruct (tbl_vals_find tbl key s) as [E|E]; [contradiction|].
  apply tbl_vals_vp; auto.
Qed.

Lemma fold_sepcon_vp (f : wtree -> mpred) (l : list wtree) a x :
  In a l -> (f a |-- valid_pointer x) -> fold_right sepcon emp (map f l) |-- valid_pointer x.
Proof.
  induction l as [|b l IH]; intros H Hf; [contradiction|]. simpl.
  destruct H as [<-|H].
  - apply sepcon_valid_pointer1; auto.
  - apply sepcon_valid_pointer2; auto.
Qed.

Lemma wt_rep_vp sh t v :
  In v (wt_vals t) -> v <> nullval -> wt_rep sh t |-- valid_pointer v.
Proof.
  revert v. induction t as [p bp tbl w kids IH] using wtree_ind'. intros v H N.
  simpl in H. simpl wt_rep. destruct H as [E|H].
  - subst w. do 2 apply sepcon_valid_pointer1. apply sepcon_valid_pointer2.
    unfold vp_opt. destruct (Val.eq v nullval); [contradiction|apply derives_refl].
  - apply in_app_or in H as [H|H].
    + apply sepcon_valid_pointer1. apply sepcon_valid_pointer2.
      apply in_map_iff in H as (x & <- & H). apply (iter_sepcon_vp _ _ x); auto; apply derives_refl.
    + apply sepcon_valid_pointer2.
      apply in_concat in H as (l & Hv & Hl). apply in_map_iff in Hl as (k & <- & Hk).
      apply (fold_sepcon_vp _ _ k); auto.
      rewrite Forall_forall in IH. apply IH; auto.
Qed.

(** ** The child lookup *)

Lemma pick_cases (kids : list wtree) a (f : wtree -> val) :
  fold_right (fun k acc => if Val.eq (wt_addr k) a then f k else acc) nullval kids = nullval \/
  exists k, In k kids /\
    fold_right (fun k acc => if Val.eq (wt_addr k) a then f k else acc) nullval kids = f k.
Proof.
  induction kids as [|k kids IH]; simpl; auto.
  destruct (Val.eq (wt_addr k) a).
  - right. exists k. auto.
  - destruct IH as [IH|(k' & H & E)]; auto. right. exists k'. auto.
Qed.

Lemma pick_P (kids : list wtree) a (f : wtree -> val) (P : val -> Prop) :
  P nullval -> (forall k, In k kids -> P (f k)) ->
  P (fold_right (fun k acc => if Val.eq (wt_addr k) a then f k else acc) nullval kids).
Proof.
  intros H0 H1. induction kids as [|k kids IH]; simpl; auto.
  destruct (Val.eq (wt_addr k) a); auto with datatypes.
Qed.

Ltac pick_tac :=
  match goal with |- context [fold_right ?F nullval ?kids] =>
    pattern (fold_right F nullval kids); apply pick_P end.

(** The first child at [a]. *)
Lemma pick_first (kids : list wtree) a :
  In a (map wt_addr kids) ->
  exists j, 0 <= j < Zlength kids /\ wt_addr (Znth j kids) = a /\
    forall f : wtree -> val,
      fold_right (fun k acc => if Val.eq (wt_addr k) a then f k else acc) nullval kids =
      f (Znth j kids).
Proof.
  induction kids as [|k kids IH]; simpl; [contradiction|]. intro H.
  destruct (Val.eq (wt_addr k) a) as [E|E].
  - exists 0. rewrite Znth_0_cons. split; [rewrite Zlength_cons; list_solve|]. auto.
  - destruct H as [H|H]; [contradiction|]. destruct (IH H) as (j & Hj & Ha & Hf).
    exists (j + 1). rewrite Zlength_cons, Znth_pos_cons by lia.
    replace (j + 1 - 1) with j by lia. split; [lia|]. auto.
Qed.

Lemma frs_eq (l : list mpred) : fold_right_sepcon l = fold_right sepcon emp l.
Proof. induction l; simpl; congruence. Qed.

Lemma fold_sepcon_split (f : wtree -> mpred) (l : list wtree) j :
  0 <= j < Zlength l ->
  fold_right sepcon emp (map f l) =
  (fold_right sepcon emp (map f (sublist 0 j l)) * f (Znth j l) *
   fold_right sepcon emp (map f (sublist (j + 1) (Zlength l) l)))%logic.
Proof.
  intro. rewrite <- (sublist_same 0 (Zlength l) l) at 1 by lia.
  rewrite (sublist_split 0 j (Zlength l)) by lia.
  rewrite (sublist_split j (j + 1) (Zlength l)) by lia.
  rewrite sublist_len_1 by lia. rewrite !map_app.
  rewrite <- !frs_eq, !fold_right_sepcon_app. simpl. rewrite sepcon_emp.
  rewrite sepcon_assoc. reflexivity.
Qed.

Lemma wt_ok_kids p bp tbl v kids k :
  wt_ok (WT p bp tbl v kids) -> In k kids -> wt_ok k.
Proof.
  simpl. intros (_ & _ & _ & _ & H) I. induction kids as [|k' kids IHk]; [contradiction|].
  simpl in H. destruct H as [H1 H2]. destruct I as [<-|I]; auto.
Qed.

Lemma wt_vals_kid p bp tbl v kids k x :
  In k kids -> In x (wt_vals k) -> In x (wt_vals (WT p bp tbl v kids)).
Proof.
  intros Hk Hx. simpl. right. apply in_or_app. right. apply in_concat.
  exists (wt_vals k). split; auto. apply in_map; auto.
Qed.

Lemma wt_val_in t : In (wt_val t) (wt_vals t).
Proof. destruct t; simpl; auto. Qed.

(** ** Arrays of bytes *)

Lemma arr_split sh n k (s : list byte) p :
  0 <= k <= n -> Zlength s = n ->
  data_at sh (tarray tuchar n) (map Vubyte s) p =
  (data_at sh (tarray tuchar k) (map Vubyte (sublist 0 k s)) p *
   data_at sh (tarray tuchar (n - k)) (map Vubyte (sublist k n s))
     (field_address0 (tarray tuchar n) (SUB k) p))%logic.
Proof.
  intros. rewrite (split2_data_at_Tarray_tuchar sh n k) by (rewrite ?Zlength_map; lia).
  rewrite !sublist_map. reflexivity.
Qed.

(** ** One node *)

Definition wt_rest (sh : share) (t : wtree) : mpred :=
  match t with
  | WT p bp tbl v kids =>
      (data_at sh thash (bp, vl (Zlength tbl)) (field_address thwc (DOT _hash) p) *
       data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp *
       iter_sepcon (bucket_opt sh) tbl *
       vp_opt v * iter_sepcon (fun x => valid_pointer (untag x)) (data_vals tbl) *
       fold_right sepcon emp (map (wt_rep sh) kids))%logic
  end.

Lemma wt_rep_val sh t :
  wt_rep sh t = (field_at sh thwc (DOT _value) (wt_val t) (wt_addr t) * wt_rest sh t)%logic.
Proof. destruct t; simpl. apply pred_ext; cancel. Qed.

Lemma wt_rep_valid_val sh t :
  wt_val t <> nullval -> wt_rep sh t |-- valid_pointer (wt_val t).
Proof. intro. apply wt_rep_vp; auto. apply wt_val_in. Qed.

(** ** Bits *)

Lemma and_bit1 t : 0 <= t < 4 ->
  Int64.and (Int64.repr t) (Int64.repr 2) =
  if Z.testbit t 1 then Int64.repr 2 else Int64.zero.
Proof.
  intro. assert (Ht : t = 0 \/ t = 1 \/ t = 2 \/ t = 3) by lia.
  destruct Ht as [ -> | [ -> | [ -> | -> ]]]; reflexivity.
Qed.

Lemma and_bit0 t : 0 <= t < 4 ->
  Int64.and (Int64.repr t) (Int64.repr 1) =
  if Z.testbit t 0 then Int64.repr 1 else Int64.zero.
Proof.
  intro. assert (Ht : t = 0 \/ t = 1 \/ t = 2 \/ t = 3) by lia.
  destruct Ht as [ -> | [ -> | [ -> | -> ]]]; reflexivity.
Qed.

Lemma byte_dot b : Int.repr (Byte.unsigned b) = Int.repr 46 <-> b = dotb.
Proof.
  split; intro H.
  - apply (f_equal Int.unsigned) in H. rewrite !Int.unsigned_repr in H by rep_lia.
    unfold dotb. rewrite <- H, Byte.repr_unsigned. auto.
  - subst. reflexivity.
Qed.

Lemma wc_head_m_eq p bp tbl v kids s :
  wc_head_m (WT p bp tbl v kids) s =
  let n := lastdot s in
  let lab := sublist n (Zlength s) s in
  let x := find_val tbl (key_of lab) lab in
  if Val.eq x nullval then v else
  if Z.testbit (tagof x) 1 then
    (if Z.eqb n 0 then
       (if Z.testbit (tagof x) 0 then nullval
        else fold_right (fun k acc => if Val.eq (wt_addr k) (untag x) then wt_val k else acc)
               nullval kids)
     else
       fold_right (fun k acc =>
         if Val.eq (wt_addr k) (untag x) then
           (let y := wc_head_m k (sublist 0 (n - 1) s) in
            if Val.eq y nullval then wt_val k else y)
         else acc) nullval kids)
  else if Z.testbit (tagof x) 0 then (if Z.eqb n 0 then nullval else untag x)
  else x.
Proof. reflexivity. Qed.

Lemma wc_tail_m_eq p bp tbl v kids s :
  wc_tail_m (WT p bp tbl v kids) s =
  let i := firstdot s in
  if Z.eqb i (Zlength s) then nullval else
  let lab := sublist 0 i s in
  let x := find_val tbl (key_of lab) lab in
  if Val.eq x nullval then v else
  if Z.testbit (tagof x) 1 then
    fold_right (fun k acc =>
      if Val.eq (wt_addr k) (untag x) then
        (let y := wc_tail_m k (sublist (i + 1) (Zlength s) s) in
         if Val.eq y nullval then wt_val k else y)
      else acc) nullval kids
  else x.
Proof. reflexivity. Qed.

Lemma wc_head_m_vals t s : wc_head_m t s = nullval \/ In (wc_head_m t s) (wt_vals t).
Proof.
  revert s. induction t as [p bp tbl v kids IH] using wtree_ind'. intro s.
  rewrite wc_head_m_eq. cbv zeta.
  set (lab := sublist (lastdot s) (Zlength s) s).
  set (x := find_val tbl (key_of lab) lab).
  destruct (Val.eq x nullval). { right. left. auto. }
  destruct (Z.testbit (tagof x) 1) eqn:B1.
  - destruct (lastdot s =? 0).
    + destruct (Z.testbit (tagof x) 0); auto.
      pick_tac; auto. intros k Hk. right. eapply wt_vals_kid; eauto. apply wt_val_in.
    + pick_tac; auto. intros k Hk. rewrite Forall_forall in IH.
      destruct (Val.eq (wc_head_m k (sublist 0 (lastdot s - 1) s)) nullval).
      * right. eapply wt_vals_kid; eauto. apply wt_val_in.
      * destruct (IH k Hk (sublist 0 (lastdot s - 1) s)) as [E'|E']; [contradiction|].
        right. eapply wt_vals_kid; eauto.
  - assert (Hin : In x (tbl_vals tbl)) by (destruct (tbl_vals_find tbl (key_of lab) lab); auto; contradiction).
    destruct (Z.testbit (tagof x) 0) eqn:B0.
    + destruct (lastdot s =? 0); auto. right. right. apply in_or_app. left.
      apply in_map. unfold data_vals. apply filter_In. rewrite B1. auto.
    + right. right. apply in_or_app. left.
      rewrite <- (untag_tag0 x) at 1 by (apply tag_bits; auto).
      apply in_map. unfold data_vals. apply filter_In. rewrite B1. auto.
Qed.

Lemma tail_tags_kid p bp tbl v kids k :
  tail_tags (WT p bp tbl v kids) -> In k kids -> tail_tags k.
Proof.
  simpl. intros (_ & H) I. induction kids as [|k' kids IHk]; [contradiction|].
  simpl in H. destruct H as [H1 H2]. destruct I as [<-|I]; auto.
Qed.

Lemma wc_tail_m_vals t s :
  tail_tags t -> wc_tail_m t s = nullval \/ In (wc_tail_m t s) (wt_vals t).
Proof.
  revert s. induction t as [p bp tbl v kids IH] using wtree_ind'. intros s TT.
  rewrite wc_tail_m_eq. cbv zeta.
  destruct (firstdot s =? Zlength s); auto.
  set (lab := sublist 0 (firstdot s) s).
  set (x := find_val tbl (key_of lab) lab).
  destruct (Val.eq x nullval). { right. left. auto. }
  destruct (Z.testbit (tagof x) 1) eqn:B1.
  - pick_tac; auto. intros k Hk. rewrite Forall_forall in IH.
    destruct (Val.eq (wc_tail_m k (sublist (firstdot s + 1) (Zlength s) s)) nullval).
    + right. eapply wt_vals_kid; eauto. apply wt_val_in.
    + destruct (IH k Hk (sublist (firstdot s + 1) (Zlength s) s)) as [E'|E'];
        [eapply tail_tags_kid; eauto|contradiction|].
      right. eapply wt_vals_kid; eauto.
  - assert (Hin : In x (tbl_vals tbl)) by (destruct (tbl_vals_find tbl (key_of lab) lab); auto; contradiction).
    right. right. apply in_or_app. left.
    simpl in TT. destruct TT as [TT _]. rewrite Forall_forall in TT.
    rewrite <- (untag_tag0 x) at 1 by auto.
    apply in_map. unfold data_vals. apply filter_In. rewrite B1. auto.
Qed.

(** [forward_if] whose join point is the current state with [C] added. *)
Ltac forward_if_add C :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx (C :: P) (LOCALx Q (SEPx R))) end.

Lemma repr64_zero n : 0 <= n <= Int64.max_unsigned -> Int64.repr n = Int64.zero -> n = 0.
Proof.
  intros R E. apply (f_equal Int64.unsigned) in E.
  rewrite Int64.unsigned_repr in E by lia. rewrite E. reflexivity.
Qed.

Lemma repr64_eq a b : 0 <= a <= Int64.max_unsigned -> 0 <= b <= Int64.max_unsigned ->
  Int64.repr a = Int64.repr b -> a = b.
Proof.
  intros Ra Rb E. apply (f_equal Int64.unsigned) in E.
  rewrite !Int64.unsigned_repr in E by lia. auto.
Qed.

Lemma arr_split' sh n k (s : list byte) p :
  field_compatible (tarray tuchar n) [] p ->
  0 <= k <= n -> Zlength s = n ->
  data_at sh (tarray tuchar n) (map Vubyte s) p =
  (data_at sh (tarray tuchar k) (map Vubyte (sublist 0 k s)) p *
   data_at sh (tarray tuchar (n - k)) (map Vubyte (sublist k n s)) (offset_val k p))%logic.
Proof.
  intros FC K L. rewrite (arr_split sh n k s p K L). f_equal.
  rewrite field_address0_offset.
  - simpl. f_equal. f_equal. lia.
  - auto with field_compatible.
Qed.

Lemma hwc_hash_addr p :
  field_compatible thwc (DOT _value) p -> field_address thwc (DOT _hash) p = offset_val 0 p.
Proof.
  intro FC. rewrite field_address_offset; [reflexivity|].
  destruct FC as (A & B & C & D & E). repeat split; auto.
  simpl. left. reflexivity.
Qed.

Lemma vp_frame (P Q R : mpred) x :
  (Q |-- valid_pointer x) -> (P |-- Q * R) -> P |-- valid_pointer x.
Proof. intros H1 H2. eapply derives_trans; [apply H2|]. apply sepcon_valid_pointer1; auto. Qed.

(** [P |-- denote_tc_test_eq x nullval] from the conjunct [Q] of [P]. *)
Ltac tc_null_from Q :=
  apply denote_tc_test_eq_split; [|apply valid_pointer_null];
  eapply (vp_frame _ Q TT); [|cancel].

(** Turn the test [tag & 2] (or [tag & 1]) of a branch into the bit, named [B]. *)
Ltac tagbit_gen k j B :=
  repeat match goal with
         | H : Z.land _ _ <> 0 |- _ => clear H
         | H : Z.land _ _ = 0 |- _ => clear H
         end;
  match goal with H : context [Int64.and (Int64.repr ?t) (Int64.repr k)] |- _ =>
    first [rewrite (and_bit1 t) in H by auto | rewrite (and_bit0 t) in H by auto];
    destruct (Z.testbit t j) eqn:B;
    try (exfalso; apply H; reflexivity);
    try (exfalso; apply (f_equal Int64.unsigned) in H; vm_compute in H; discriminate)
  end.
Ltac tagbit1 B := tagbit_gen 2 1 B.
Ltac tagbit0 B := tagbit_gen 1 0 B.

Ltac rw_bits :=
  repeat match goal with H : Z.testbit ?a ?b = ?c |- context [Z.testbit ?a ?b] => rewrite H end.

Lemma wt_ok_val t : wt_ok t -> is_pointer_or_null (wt_val t).
Proof. destruct t; simpl; tauto. Qed.

(** [forward_if] whose join is the current state with the temp [i] set to [v]. *)
Ltac forward_if_tmp i v :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx (temp i v :: Q) (SEPx R))) end.

(** Close a branch whose condition is a false disequation. *)
Ltac absurd_neq := exfalso; match goal with H : ?a <> ?b |- _ => apply H; reflexivity end.

Ltac absurd_br := first [ absurd_neq
  | exfalso; match goal with H : @eq int _ _ |- _ =>
      apply (f_equal Int.unsigned) in H; vm_compute in H; discriminate H end
  | exfalso; match goal with H : @eq int64 _ _ |- _ =>
      apply (f_equal Int64.unsigned) in H; vm_compute in H; discriminate H end ].

(** In a branch on [rc == k], with [rc] one of a few constants, find [rc]. *)
Ltac rc_absurd := exfalso; first
  [ match goal with H : @eq int64 _ _ |- _ =>
      apply (f_equal Int64.unsigned) in H; vm_compute in H; discriminate H end
  | match goal with H : @eq int _ _ |- _ =>
      apply (f_equal Int.unsigned) in H; vm_compute in H; discriminate H end
  | match goal with H : ~ @eq int64 _ _ |- _ =>
      apply H; apply Int64.same_if_eq; vm_compute; reflexivity end
  | match goal with H : Int64.eq _ _ = _ |- _ => vm_compute in H; discriminate H end ].
Ltac rc_case RC := destruct RC as [RC|[RC|RC]]; subst; try solve [rc_absurd].

Ltac ptr_from_fc := first [ assumption
  | apply isptr_is_pointer_or_null; assumption
  | apply isptr_is_pointer_or_null; match goal with H : field_compatible _ _ ?p |- isptr ?p =>
      exact (proj1 H) end
  | match goal with H : field_compatible _ _ ?p |- is_pointer_or_null ?p =>
      destruct p; try contradiction (proj1 H); simpl; auto end ].
Ltac fwd_ln n := forward;
  try solve [entailer!!; rewrite Znth_map by lia; fold n; simpl; ptr_from_fc];
  try (rewrite Znth_map by lia; fold n; simpl).

(** [Int64.eq (repr rc) (repr k) = true] for an [int] [rc] and constant [k]: [rc = k]. *)
Lemma repr64s_eq a b : Int64.min_signed <= a <= Int64.max_signed ->
  Int64.min_signed <= b <= Int64.max_signed -> Int64.repr a = Int64.repr b -> a = b.
Proof.
  intros Ra Rb E. apply (f_equal Int64.signed) in E.
  rewrite !Int64.signed_repr in E by lia. auto.
Qed.
Ltac rc_val H :=
  apply Int64.same_if_eq in H; apply repr64s_eq in H; [|rep_lia|rep_lia]; vm_compute in H.
