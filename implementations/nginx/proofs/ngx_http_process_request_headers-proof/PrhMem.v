(** * ngx_http_process_request_headers: pointers into the header buffer *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_process_request_headers PrhCross.
Local Open Scope logic.

Lemma arr_wvp sh n (l : list val) p k :
  readable_share sh -> 0 < n -> 0 <= k <= n ->
  dat sh (tarray tuchar n) l p |-- weak_valid_pointer (offset_val k p).
Proof.
  intros. eapply derives_trans; [apply data_at_memory_block|].
  replace (sizeof (tarray tuchar n)) with n by (simpl; lia).
  apply memory_block_weak_valid_pointer; try lia. apply readable_nonidentity; auto.
Qed.

Lemma arr_wvp_TT sh n (l : list val) p k :
  readable_share sh -> 0 < n -> 0 <= k <= n ->
  dat sh (tarray tuchar n) l p * TT |-- weak_valid_pointer (offset_val k p).
Proof. intros. apply sepcon_weak_valid_pointer1. apply arr_wvp; auto. Qed.

(** [.. |-- weak_valid_pointer (offset_val k p)] from the byte array at [p]. *)
Ltac wvp :=
  match goal with |- _ |-- weak_valid_pointer (offset_val ?k ?p) =>
    match goal with |- context [@data_at CompSpecs ?sh (tarray tuchar ?n) ?l p] =>
      eapply derives_trans; [| apply (arr_wvp_TT sh n l p k); [auto | lia | lia]]; cancel
    end
  end.

Transparent denote_tc_test_eq.
Lemma test_eq_null P p e :
  isptr p ->
  P |-- weak_valid_pointer (offset_val e p) ->
  P |-- denote_tc_test_eq (offset_val e p) nullval.
Proof.
  intros Hp H. destruct p; try contradiction.
  unfold denote_tc_test_eq, nullval. simpl.
  apply andp_right; [apply prop_right; reflexivity | exact H].
Qed.

Lemma test_eq_offsets P p k1 k2 :
  isptr p ->
  P |-- weak_valid_pointer (offset_val k1 p) ->
  P |-- weak_valid_pointer (offset_val k2 p) ->
  P |-- denote_tc_test_eq (offset_val k1 p) (offset_val k2 p).
Proof.
  intros Hp H1 H2. destruct p; try contradiction.
  unfold denote_tc_test_eq, test_eq_ptrs. simpl.
  unfold sameblock. simpl. destruct (peq b b) as [E|C]; [|congruence]. simpl.
  apply andp_right; auto.
Qed.
Opaque denote_tc_test_eq.

Lemma offset_not_null p e : isptr p -> offset_val e p <> nullval.
Proof. intros Hp E. destruct p; try contradiction. discriminate E. Qed.

Lemma sameblock_offsets p a b : isptr p -> is_true (sameblock (offset_val a p) (offset_val b p)).
Proof.
  intro. destruct p; try contradiction. simpl. unfold sameblock.
  destruct (peq b0 b0); [reflexivity|contradiction].
Qed.

(** Two offsets in one array are equal pointers only if equal. *)
Lemma offset_inj n p i j :
  field_compatible (tarray tuchar n) [] p -> 0 <= i <= n -> 0 <= j <= n ->
  offset_val i p = offset_val j p -> i = j.
Proof.
  intros (Hp & _ & Hsz & _) Hi Hj E. destruct p; try contradiction.
  simpl in Hsz. rewrite Z.mul_1_l, Z.max_r in Hsz by lia. pose proof (Ptrofs.unsigned_range i0).
  unfold offset_val in E. injection E as E.
  rewrite (Ptrofs.unsigned_repr i), (Ptrofs.unsigned_repr j) in E by rep_lia.
  rewrite !Ptrofs.Z_mod_modulus_eq in E.
  rewrite !Z.mod_small in E by rep_lia. lia.
Qed.

Lemma sub_buf n buf k h :
  field_compatible (tarray tuchar n) [] buf -> 0 <= h <= k -> k <= n ->
  sem_sub_pp tuchar (offset_val k buf) (offset_val h buf) = Some (Vlong (Int64.repr (k - h))).
Proof.
  intros (Hp & _ & Hsz & _) ? ?. destruct buf; try contradiction.
  simpl in Hsz. rewrite Z.mul_1_l, Z.max_r in Hsz by lia. pose proof (Ptrofs.unsigned_range i).
  unfold sem_sub_pp. simpl. rewrite dec_eq_true. simpl.
  f_equal. unfold Vptrofs. simpl. f_equal.
  change (Ptrofs.repr 1) with Ptrofs.one.
  rewrite Ptrofs.divs_one by (unfold Ptrofs.zwordsize, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize; simpl; lia).
  unfold Ptrofs.sub. rewrite !Ptrofs.add_unsigned.
  rewrite (Ptrofs.unsigned_repr k), (Ptrofs.unsigned_repr h) by rep_lia.
  rewrite !Ptrofs.unsigned_repr by rep_lia.
  unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. f_equal. lia.
Qed.

Lemma add64_repr a b : Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.
