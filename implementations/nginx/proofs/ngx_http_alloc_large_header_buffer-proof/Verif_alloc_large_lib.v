(** * VST proof of ngx_http_alloc_large_header_buffer (nginx-1.31.10), part 2:
    what the block lemmas share.

    The body is cut into blocks along its top-level sequence ([cut], [tail]).
    Each block has one lemma, in its own file, in continuation style:
      [semax Delta (S_after ..) MORE RETA -> semax Delta (S_before ..) (block; MORE) RETA]
    where [RETA] is the function's postcondition, so a block may return.
    [body_alloc_large] (Verif_alloc_large.v) chains them.  The states between
    blocks are [S0] .. [S4]; the contract's WITH variables are packed in the
    record [W]. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs.

(** ** Values *)

Lemma repr64_eq0 z : 0 <= z <= Int64.max_unsigned -> (Int64.repr z = Int64.zero <-> z = 0).
Proof.
  intros R. split; [|intros ->; reflexivity].
  intro E. apply (f_equal Int64.unsigned) in E. rewrite Int64.unsigned_repr in E by lia.
  exact E.
Qed.

Lemma cmpu_eq0 z : 0 <= z <= Int64.max_unsigned ->
  bool2val (Int64.cmpu Ceq (Int64.repr z) (Int64.repr 0)) = Val.of_bool (z =? 0).
Proof.
  intros R. simpl. destruct (Z.eqb_spec z 0) as [->|N]; [reflexivity|].
  rewrite Int64.eq_false; [reflexivity|]. intro E. apply N. apply repr64_eq0; auto.
Qed.

Lemma sub_off {cs : compspecs} (p : val) a b : isptr p ->
  eval_binop Osub (tptr tuchar) (tptr tuchar) (offset_val a p) (offset_val b p) =
  Vlong (Int64.repr (a - b)).
Proof.
  intros. destruct p; try contradiction. simpl.
  unfold eval_binop, sem_binary_operation'. simpl.
  unfold sem_sub_pp. rewrite if_true by auto. simpl.
  unfold Vptrofs. simpl. f_equal.
  rewrite (Ptrofs.add_commut i), (Ptrofs.add_commut i), Ptrofs.sub_shifted.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.divs_one by reflexivity.
  rewrite ptrofs_sub_repr. apply ptrofs_to_int64_repr. reflexivity.
Qed.
Lemma cmpu_ge {cs : compspecs} x y : 0 <= x <= Int64.max_unsigned -> 0 <= y <= Int64.max_unsigned ->
  force_val (sem_cast tint tbool (eval_binop Oge tulong tulong
     (eval_cast tlong tulong (Vlong (Int64.repr x))) (Vlong (Int64.repr y)))) =
  Val.of_bool (y <=? x).
Proof.
  intros. simpl. unfold eval_binop, sem_binary_operation'. simpl.
  unfold Int64.ltu. rewrite !Int64.unsigned_repr by lia.
  destruct (zlt x y), (Z.leb_spec y x); try lia; reflexivity.
Qed.
Lemma cmps_gt {cs : compspecs} x y : Int64.min_signed <= x <= Int64.max_signed -> Int64.min_signed <= y <= Int64.max_signed ->
  eval_binop Ogt tlong tlong (Vlong (Int64.repr x)) (Vlong (Int64.repr y)) =
  Val.of_bool (y <? x).
Proof.
  intros. unfold eval_binop, sem_binary_operation'. simpl.
  unfold Int64.lt. rewrite !Int64.signed_repr by lia.
  destruct (zlt y x), (Z.ltb_spec y x); try lia; reflexivity.
Qed.

Lemma sub_pp_off (p : val) a b : isptr p ->
  force_val (sem_sub_pp tuchar (offset_val a p) (offset_val b p)) = Vlong (Int64.repr (a - b)).
Proof.
  intros. destruct p; try contradiction. simpl.
  unfold sem_sub_pp. rewrite if_true by auto. simpl.
  unfold Vptrofs. simpl. f_equal.
  rewrite (Ptrofs.add_commut i), (Ptrofs.add_commut i), Ptrofs.sub_shifted.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.divs_one by reflexivity.
  rewrite ptrofs_sub_repr. apply ptrofs_to_int64_repr. reflexivity.
Qed.

Lemma sameblock_off p a b : isptr p -> is_true (sameblock (offset_val a p) (offset_val b p)).
Proof. intros. destruct p; try contradiction. simpl. unfold sameblock. destruct (peq b0 b0); [exact I|congruence]. Qed.

Lemma Znth_def_irrel {A} (d1 d2 : Inhabitant A) (l : list A) i :
  0 <= i < Zlength l -> @Znth A d1 i l = @Znth A d2 i l.
Proof.
  intros. unfold Znth. destruct (Z_lt_dec i 0); [lia|]. apply nth_indep.
  rewrite Zlength_correct in H. lia.
Qed.

Lemma free_at_ptr x : free_at x |-- !! is_pointer_or_null (fr_cl x).
Proof.
  unfold free_at, free_buf. if_tac.
  - rewrite H. entailer!.
  - entailer!.
Qed.

Lemma free_at_valid x : free_at x |-- valid_pointer (fr_cl x).
Proof.
  unfold free_at, free_buf. if_tac.
  - rewrite H. apply valid_pointer_null.
  - auto with valid_pointer.
Qed.
#[local] Hint Resolve free_at_valid : valid_pointer.

Lemma lt64 a b : Int64.min_signed <= a <= Int64.max_signed -> Int64.min_signed <= b <= Int64.max_signed ->
  Int64.lt (Int64.repr a) (Int64.repr b) = true -> a < b.
Proof.
  intros A B. unfold Int64.lt. rewrite !Int64.signed_repr by lia.
  destruct (zlt a b); [auto|discriminate].
Qed.

Lemma nlt64 a b : Int64.min_signed <= a <= Int64.max_signed -> Int64.min_signed <= b <= Int64.max_signed ->
  Int64.lt (Int64.repr a) (Int64.repr b) = false -> b <= a.
Proof.
  intros A B. unfold Int64.lt. rewrite !Int64.signed_repr by lia.
  destruct (zlt a b); [discriminate|lia].
Qed.

Lemma add_long_off p n : isptr p ->
  force_val (sem_add_ptr_long tuchar p (Vlong (Int64.repr n))) = offset_val n p.
Proof.
  intros. destruct p; try contradiction. unfold sem_add_ptr_long. simpl. f_equal.
  rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  f_equal. unfold Ptrofs.of_int64. apply Ptrofs.eqm_samerepr.
  rewrite Int64.unsigned_repr_eq. apply Ptrofs.eqm_sym.
  unfold Ptrofs.eqm. replace Ptrofs.modulus with Int64.modulus by reflexivity.
  apply Zbits.eqmod_mod. reflexivity.
Qed.


Lemma hdr_split sh n k (v : list val) p : 0 <= k <= n -> Zlength v = n -> field_compatible (tarray tuchar n) [] p ->
  data_at sh (tarray tuchar n) v p =
  (data_at sh (tarray tuchar k) (sublist 0 k v) p *
   data_at sh (tarray tuchar (n - k)) (sublist k n v) (offset_val k p))%logic.
Proof.
  intros. unfold tarray. rewrite (split2_data_at_Tarray_tuchar sh n k) by auto.
  rewrite field_address0_offset.
  - simpl. replace (0 + 1 * k) with k by lia. reflexivity.
  - destruct H1 as (A & B & C & D & _). repeat split; auto. simpl. lia. simpl; lia.
Qed.

Lemma reloc_val hs nb z O : isptr hs -> isptr nb ->
  force_val (sem_add_ptr_long tuchar nb (force_val (sem_sub_pp tuchar (offset_val z hs) (offset_val O hs)))) =
  offset_val (z - O) nb.
Proof. intros. rewrite sub_pp_off by auto. apply add_long_off; auto. Qed.

Lemma hdr_join sh n k (v : list val) p : 0 <= k <= n -> Zlength v = n -> field_compatible (tarray tuchar n) [] p ->
  data_at sh (tarray tuchar k) (sublist 0 k v) p *
  data_at sh (tarray tuchar (n - k)) (sublist k n v) (offset_val k p) |--
  data_at sh (tarray tuchar n) v p.
Proof. intros. rewrite (hdr_split sh n k v p) by auto. apply derives_refl. Qed.

Lemma hdr_weak sh n (v : list val) p z : readable_share sh -> 0 <= z <= n -> 0 < n ->
  data_at sh (tarray tuchar n) v p |-- weak_valid_pointer (offset_val z p).
Proof.
  intros. eapply derives_trans; [apply data_at_memory_block|].
  simpl sizeof. rewrite Z.mul_1_l, Z.max_r by lia.
  apply memory_block_weak_valid_pointer; auto.
Qed.

Lemma sub_pp_off0 (p : val) a : isptr p ->
  force_val (sem_sub_pp tuchar (offset_val a p) p) = Vlong (Int64.repr a).
Proof.
  intros. destruct p; try contradiction. unfold sem_sub_pp. simpl. rewrite if_true by auto. simpl.
  unfold Vptrofs. simpl. f_equal.
  rewrite Ptrofs.add_commut, Ptrofs.sub_add_l, Ptrofs.sub_add_opp, Ptrofs.add_assoc,
    (Ptrofs.add_commut (Ptrofs.neg i)), Ptrofs.add_neg_zero, Ptrofs.add_zero.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.divs_one by reflexivity.
  apply ptrofs_to_int64_repr. reflexivity.
Qed.

Lemma sameblock_off0 p a : isptr p -> is_true (sameblock (offset_val a p) p).
Proof. intros. destruct p; try contradiction. simpl. unfold sameblock. destruct (peq b b); [exact I|congruence]. Qed.

Lemma tc_pval sh n (v : list val) hs o (L : mpred) :
  readable_share sh -> 0 < n -> isptr hs ->
  (forall z, o = Some z -> 0 <= z <= n) ->
  (L |-- data_at sh (tarray tuchar n) v hs * TT) ->
  L |-- denote_tc_test_eq (pval hs o) (Vlong Int64.zero).
Proof.
  intros SH N P Z H. destruct o as [z|]; simpl.
  - specialize (Z z eq_refl). destruct hs; try contradiction.
    Transparent denote_tc_test_eq. unfold denote_tc_test_eq. simpl.
    apply andp_right; [apply prop_right; reflexivity|].
    eapply derives_trans; [exact H|]. apply sepcon_weak_valid_pointer1.
    apply (hdr_weak sh n v (Vptr b i) z); auto.
  - unfold denote_tc_test_eq. simpl. apply andp_right; apply prop_right; reflexivity.
Qed.
Opaque denote_tc_test_eq.

Ltac sb := first [apply sameblock_off; auto | apply sameblock_off0; auto].

Ltac solve_tc := first [assumption | auto |
  match goal with H : Znth (c_idx _) (c_confs _) = _ |- _ =>
    rewrite H; apply isptr_is_pointer_or_null; auto end].

Ltac repr0 := match goal with H : Int64.repr ?z = Int64.zero |- _ =>
  apply repr64_eq0 in H; [subst z|lia] end.

Ltac typed_bool := match goal with
  | H : typed_true _ (Val.of_bool ?b) |- _ =>
      let E := fresh "Eb" in
      assert (E : b = true) by (destruct b; [reflexivity | inv H]); clear H
  | H : typed_false _ (Val.of_bool ?b) |- _ =>
      let E := fresh "Eb" in
      assert (E : b = false) by (destruct b; [inv H | reflexivity]); clear H
  | H : typed_true _ (if ?b then _ else _) |- _ =>
      let E := fresh "Eb" in
      assert (E : b = true) by (destruct b; [reflexivity | inv H]); clear H
  | H : typed_false _ (if ?b then _ else _) |- _ =>
      let E := fresh "Eb" in
      assert (E : b = false) by (destruct b; [inv H | reflexivity]); clear H
  | H : typed_true _ (bool2val ?b) |- _ =>
      let E := fresh "Eb" in
      assert (E : b = true) by (destruct b; [reflexivity | inv H]); clear H
  | H : typed_false _ (bool2val ?b) |- _ =>
      let E := fresh "Eb" in
      assert (E : b = false) by (destruct b; [inv H | reflexivity]); clear H
  | H : typed_true _ (Vint (if ?b then _ else _)) |- _ =>
      let E := fresh "Eb" in
      assert (E : b = true) by (destruct b; [reflexivity | inv H]); clear H
  | H : typed_false _ (Vint (if ?b then _ else _)) |- _ =>
      let E := fresh "Eb" in
      assert (E : b = false) by (destruct b; [inv H | reflexivity]); clear H
  end.

Ltac fwd := forward; try (match goal with
  |- ENTAIL _, _ |-- local (liftx (tc_val _ _)) => entailer!; solve_tc end).

(** ** The fields as the code relocates them *)

(** Request line ([rl <> 0]): request_start becomes [nb]; fields 0, 5-8,
    10-12 and 14 are relocated; schema_end (13) only when schema_start (12)
    is set, and host_end (15) only when host_start (14) is set (the code
    tests them inside [if (r->schema_start)] and [if (r->host_start)]); the
    header fields keep their value.  Header line ([rl = 0]):
    header_name_start becomes [nb], fields 2-4 are relocated, the others
    keep their value.  No nesting is assumed here. *)
Definition reloc_code (rl O : Z) (nb hs : val) (f : list (option Z)) (ov : list val)
    (i : Z) : val :=
  if rl =? 0 then
    (if i =? 1 then nb
     else if andb (2 <=? i) (i <=? 4) then reloc O nb (Znth i f) else Znth i ov)
  else
    (if i =? 9 then nb
     else if i =? 13 then
       (match Znth 12 f with Some _ => reloc O nb (Znth 13 f) | None => pval hs (Znth 13 f) end)
     else if i =? 15 then
       (match Znth 14 f with Some _ => reloc O nb (Znth 15 f) | None => pval hs (Znth 15 f) end)
     else if orb (i =? 0) (andb (5 <=? i) (i <=? 14)) then reloc O nb (Znth i f)
     else Znth i ov).

(** Under the contract's precondition that is post-relocate. *)
Lemma reloc_code_fields rl O nb hs f ov :
  isptr nb -> Znth (old_ix rl) f = Some O -> (rl <> 0 -> nest_ok f) ->
  forall i, reloc_code rl O nb hs f ov i = reloc_fields rl O nb hs f ov i.
Proof.
  intros Pnb Eo N i. unfold reloc_code, reloc_fields, mine, old_ix in *.
  assert (E0 : offset_val (O - O) nb = nb).
  { rewrite Z.sub_diag. destruct nb; try contradiction. simpl.
    rewrite Ptrofs.add_zero. reflexivity. }
  destruct (Z.eqb_spec rl 0) as [->|Nrl].
  - destruct (Z.eqb_spec i 1) as [->|N1]; simpl.
    + rewrite Eo. simpl. auto.
    + destruct (Z.leb_spec 2 i), (Z.leb_spec 1 i), (Z.leb_spec i 4); simpl; auto; lia.
  - destruct (N Nrl) as [N13 N15].
    destruct (Z.eqb_spec i 9) as [->|N9]; simpl.
    { rewrite Eo. simpl. auto. }
    destruct (Z.eqb_spec i 13) as [->|Ni13]; simpl.
    { destruct (Znth 12 f) eqn:E12; auto. unfold pval.
      destruct (Znth 13 f) eqn:E13; [exfalso; apply N13; congruence | reflexivity]. }
    destruct (Z.eqb_spec i 15) as [->|Ni15]; simpl.
    { destruct (Znth 14 f) eqn:E14; auto. unfold pval.
      destruct (Znth 15 f) eqn:E15; [exfalso; apply N15; congruence | reflexivity]. }
    destruct (Z.eqb_spec i 0); simpl; auto.
    destruct (Z.leb_spec 5 i), (Z.leb_spec i 14), (Z.leb_spec i 15); simpl; auto; lia.
Qed.

(** The fields when those of the parser that was run are as [f] says
    ([fields_at]): what the relocation block starts from. *)
Definition inbuf (rl : Z) (hs : val) (f : list (option Z)) (ov : list val) (i : Z) : val :=
  if mine rl i then pval hs (Znth i f) else Znth i ov.

Lemma fields_at_inbuf rl hs f ov :
  fields_at rl hs f ov -> forall i, orig ov i = inbuf rl hs f ov i.
Proof.
  intros H i. unfold orig, inbuf. destruct (mine rl i) eqn:M; [apply H; exact M | reflexivity].
Qed.

(** The start of the line is a field of the parser that was run. *)
Lemma mine_old rl : mine rl (old_ix rl) = true.
Proof. unfold mine, old_ix. destruct (rl =? 0); reflexivity. Qed.

Lemma orig_old ov rl : orig ov (old_ix rl) = Znth (old_ix rl) ov.
Proof. reflexivity. Qed.

(** A field that is [hs + O] is described by [Some O]. *)
Lemma pval_off hs P O o :
  isptr hs -> 0 <= O <= P -> P <= Int64.max_signed ->
  match o with Some z => 0 <= z <= P | None => True end ->
  offset_val O hs = pval hs o -> o = Some O.
Proof.
  intros Phs HO HP Hz E. destruct hs; try contradiction.
  destruct o as [z|]; [|unfold pval, nullval in E; simpl in E; discriminate].
  assert (E1 : Ptrofs.add i (Ptrofs.repr O) = Ptrofs.add i (Ptrofs.repr z))
    by (unfold pval, offset_val in E; congruence).
  f_equal.
  assert (X : forall a, Ptrofs.sub (Ptrofs.add i a) i = a).
  { intro a. rewrite Ptrofs.sub_add_l, Ptrofs.sub_idem, Ptrofs.add_zero_l. reflexivity. }
  apply (f_equal (fun x => Ptrofs.unsigned (Ptrofs.sub x i))) in E1.
  rewrite !X in E1. rewrite !Ptrofs.unsigned_repr in E1 by rep_lia. lia.
Qed.

Lemma req_at_ext c hplen hcp hin st F G :
  (forall i, F i = G i) -> req_at c hplen hcp hin st F = req_at c hplen hcp hin st G.
Proof. intros E. unfold req_at. rewrite !E. reflexivity. Qed.

(** The addresses [f] names are in the header buffer. *)
Lemma fields_ok_bound P f :
  fields_ok P f -> forall i z, Znth i f = Some z -> 0 <= z <= P.
Proof.
  intros [Hf16 Hf] i z E.
  destruct (zlt i 0). { rewrite Znth_underflow in E by lia. discriminate. }
  destruct (zlt i (Zlength f)); [|rewrite Znth_overflow in E by lia; discriminate].
  pose proof (proj1 (Forall_Znth _ _) Hf i ltac:(lia)) as X. simpl in X.
  rewrite E in X. exact X.
Qed.

(** The start of the line, [hs + O], is [Some O] in [f]. *)
Lemma line_start rl hs P O f ov :
  isptr hs -> 0 <= O <= P -> P <= Int64.max_signed ->
  fields_ok P f -> fields_at rl hs f ov -> Znth (old_ix rl) ov = offset_val O hs ->
  Znth (old_ix rl) f = Some O.
Proof.
  intros Phs HO HP Hfo Hat Eo.
  pose proof (Hat _ (mine_old rl)) as E. rewrite Eo in E.
  apply (pval_off hs P O); auto.
  destruct (Znth (old_ix rl) f) as [z|] eqn:Ez; [exact (fields_ok_bound P f Hfo _ _ Ez) | exact I].
Qed.

(** ** The structs, field by field

    [forward] on a 21-field struct takes seconds per statement; the blocks
    work on single [field_at]s instead.  These lemmas split a [data_at] of
    [ngx_http_request_t] and of [ngx_buf_t] into its fields ([unfold_data_at]
    takes two minutes on them). *)

Lemma withspacer_same sh be ed P p : ed - be = 0 -> withspacer sh be ed P p = P p.
Proof. intros. unfold withspacer. rewrite if_true by auto. reflexivity. Qed.

Ltac struct_fields t id v p :=
  unfold data_at;
  rewrite (@field_at_Tstruct CompSpecs _ t nil id noattr v v p eq_refl (JMeq_refl _));
  let m := eval compute in (co_members (get_co id)) in
  change (co_members (get_co id)) with m;
  cbv [nested_sfieldlist_at VST.floyd.aggregate_pred.aggregate_pred.struct_pred
       VST.floyd.aggregate_pred.struct_pred list_rect fst snd];
  rewrite ?withspacer_same by (compute; reflexivity).

Lemma treq_fields sh (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 : val) r :
  data_at sh treq
    (v0, (v1, (v2, ((v3, v4), (v5, (v6, (v7, (v8, (v9, (v10, (v11, (v12, (v13, (v14, (v15, (v16, (v17, (v18, (v19, (v20, v21)))))))))))))))))))) r =
  (field_at sh treq [StructField _connection] v0 r *
  (field_at sh treq [StructField _srv_conf] v1 r *
  (field_at sh treq [StructField _header_in] v2 r *
  ((field_at sh treq [StructField _len; StructField _http_protocol] v3 r *
   field_at sh treq [StructField _data; StructField _http_protocol] v4 r) *
  (field_at sh treq [StructField _http_connection] v5 r *
  (field_at sh treq [StructField _state] v6 r *
  (field_at sh treq [StructField _header_name_start] v7 r *
  (field_at sh treq [StructField _header_name_end] v8 r *
  (field_at sh treq [StructField _header_start] v9 r *
  (field_at sh treq [StructField _header_end] v10 r *
  (field_at sh treq [StructField _uri_start] v11 r *
  (field_at sh treq [StructField _uri_end] v12 r *
  (field_at sh treq [StructField _uri_ext] v13 r *
  (field_at sh treq [StructField _args_start] v14 r *
  (field_at sh treq [StructField _request_start] v15 r *
  (field_at sh treq [StructField _request_end] v16 r *
  (field_at sh treq [StructField _method_end] v17 r *
  (field_at sh treq [StructField _schema_start] v18 r *
  (field_at sh treq [StructField _schema_end] v19 r *
  (field_at sh treq [StructField _host_start] v20 r *
  (field_at sh treq [StructField _host_end] v21 r)))))))))))))))))))))%logic.
Proof.
  struct_fields (Tstruct _ngx_http_request_s noattr) _ngx_http_request_s
    (v0, (v1, (v2, ((v3, v4), (v5, (v6, (v7, (v8, (v9, (v10, (v11, (v12, (v13, (v14, (v15, (v16, (v17, (v18, (v19, (v20, v21)))))))))))))))))))) r.
  match goal with |- context [field_at sh ?t ?g (v3, v4) r] =>
    rewrite (@field_at_Tstruct CompSpecs sh t g _ngx_str_s noattr
               (v3, v4) (v3, v4) r eq_refl (JMeq_refl _)) end.
  let m := eval compute in (co_members (get_co _ngx_str_s)) in
  change (co_members (get_co _ngx_str_s)) with m.
  cbv [nested_sfieldlist_at VST.floyd.aggregate_pred.aggregate_pred.struct_pred
       VST.floyd.aggregate_pred.struct_pred list_rect fst snd].
  rewrite ?withspacer_same by (compute; reflexivity).
  reflexivity.
Qed.

Lemma tbuf_fields sh (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 : val) b :
  data_at sh tbuf
    (u0, (u1, (u2, (u3, (u4, (u5, (u6, (u7, (u8, (u9, (u10, (u11, (u12, (u13, (u14, (u15, (u16, (u17, (u18, (u19, u20)))))))))))))))))))) b =
  (field_at sh tbuf [StructField _pos] u0 b *
  (field_at sh tbuf [StructField _last] u1 b *
  (field_at sh tbuf [StructField _file_pos] u2 b *
  (field_at sh tbuf [StructField _file_last] u3 b *
  (field_at sh tbuf [StructField _start] u4 b *
  (field_at sh tbuf [StructField _end] u5 b *
  (field_at sh tbuf [StructField _tag] u6 b *
  (field_at sh tbuf [StructField _file] u7 b *
  (field_at sh tbuf [StructField _shadow] u8 b *
  (field_at sh tbuf [StructField _temporary] u9 b *
  (field_at sh tbuf [StructField _memory] u10 b *
  (field_at sh tbuf [StructField _mmap] u11 b *
  (field_at sh tbuf [StructField _recycled] u12 b *
  (field_at sh tbuf [StructField _in_file] u13 b *
  (field_at sh tbuf [StructField _flush] u14 b *
  (field_at sh tbuf [StructField _sync] u15 b *
  (field_at sh tbuf [StructField _last_buf] u16 b *
  (field_at sh tbuf [StructField _last_in_chain] u17 b *
  (field_at sh tbuf [StructField _last_shadow] u18 b *
  (field_at sh tbuf [StructField _temp_file] u19 b *
  (field_at sh tbuf [StructField _num] u20 b)))))))))))))))))))))%logic.
Proof.
  struct_fields (Tstruct _ngx_buf_s noattr) _ngx_buf_s
    (u0, (u1, (u2, (u3, (u4, (u5, (u6, (u7, (u8, (u9, (u10, (u11, (u12, (u13, (u14, (u15, (u16, (u17, (u18, (u19, u20)))))))))))))))))))) b.
  reflexivity.
Qed.

(** The sixteen pointer fields of [*r] (numbered as in [req_at]). *)
Definition req_ptrs (r : val) (F : Z -> val) : mpred :=
  (field_at Tsh treq [StructField _data; StructField _http_protocol] (F 0) r *
  field_at Tsh treq [StructField _header_name_start] (F 1) r *
  field_at Tsh treq [StructField _header_name_end] (F 2) r *
  field_at Tsh treq [StructField _header_start] (F 3) r *
  field_at Tsh treq [StructField _header_end] (F 4) r *
  field_at Tsh treq [StructField _uri_start] (F 5) r *
  field_at Tsh treq [StructField _uri_end] (F 6) r *
  field_at Tsh treq [StructField _uri_ext] (F 7) r *
  field_at Tsh treq [StructField _args_start] (F 8) r *
  field_at Tsh treq [StructField _request_start] (F 9) r *
  field_at Tsh treq [StructField _request_end] (F 10) r *
  field_at Tsh treq [StructField _method_end] (F 11) r *
  field_at Tsh treq [StructField _schema_start] (F 12) r *
  field_at Tsh treq [StructField _schema_end] (F 13) r *
  field_at Tsh treq [StructField _host_start] (F 14) r *
  field_at Tsh treq [StructField _host_end] (F 15) r)%logic.

Lemma req_split c hplen hcp hin st F r :
  data_at Tsh treq (req_at c hplen hcp hin st F) r =
  (field_at Tsh treq [StructField _connection] (c_conn c) r *
   field_at Tsh treq [StructField _srv_conf] (c_srv c) r *
   field_at Tsh treq [StructField _header_in] hin r *
   field_at Tsh treq [StructField _len; StructField _http_protocol] hplen r *
   field_at Tsh treq [StructField _http_connection] hcp r *
   field_at Tsh treq [StructField _state] (Vlong (Int64.repr st)) r *
   req_ptrs r F)%logic.
Proof.
  unfold req_at, req_ptrs. rewrite treq_fields. apply pred_ext; cancel.
Qed.

(** The fields of an [ngx_buf_t] this function does not touch. *)
Definition buf_rest (o : bufo) (b : val) : mpred :=
  match o_R o with
  | (x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, (x8, (x9, (x10, (x11, (x12, (x13, x14)))))))))))))) =>
     (field_at Tsh tbuf [StructField _file_pos] (o_fp o) b *
      field_at Tsh tbuf [StructField _file_last] (o_fl o) b *
      field_at Tsh tbuf [StructField _tag] x0 b *
      field_at Tsh tbuf [StructField _file] x1 b *
      field_at Tsh tbuf [StructField _shadow] x2 b *
      field_at Tsh tbuf [StructField _temporary] x3 b *
      field_at Tsh tbuf [StructField _memory] x4 b *
      field_at Tsh tbuf [StructField _mmap] x5 b *
      field_at Tsh tbuf [StructField _recycled] x6 b *
      field_at Tsh tbuf [StructField _in_file] x7 b *
      field_at Tsh tbuf [StructField _flush] x8 b *
      field_at Tsh tbuf [StructField _sync] x9 b *
      field_at Tsh tbuf [StructField _last_buf] x10 b *
      field_at Tsh tbuf [StructField _last_in_chain] x11 b *
      field_at Tsh tbuf [StructField _last_shadow] x12 b *
      field_at Tsh tbuf [StructField _temp_file] x13 b *
      field_at Tsh tbuf [StructField _num] x14 b)%logic
  end.

Lemma buf_split o s e b :
  data_at Tsh tbuf (bufat o s e) b =
  (field_at Tsh tbuf [StructField _pos] (o_pos o) b *
   field_at Tsh tbuf [StructField _last] (o_last o) b *
   field_at Tsh tbuf [StructField _start] s b *
   field_at Tsh tbuf [StructField _end] e b *
   buf_rest o b)%logic.
Proof.
  destruct o as [p l fp fl R]. unfold bufat, buf_rest. cbn [o_pos o_last o_fp o_fl o_R].
  repeat (destruct R as [? R]).
  rewrite tbuf_fields. apply pred_ext; cancel.
Qed.

(** The same, from the fields to the struct. *)
Lemma req_join c hplen hcp hin st F r :
  (field_at Tsh treq [StructField _connection] (c_conn c) r *
   field_at Tsh treq [StructField _srv_conf] (c_srv c) r *
   field_at Tsh treq [StructField _header_in] hin r *
   field_at Tsh treq [StructField _len; StructField _http_protocol] hplen r *
   field_at Tsh treq [StructField _http_connection] hcp r *
   field_at Tsh treq [StructField _state] (Vlong (Int64.repr st)) r *
   req_ptrs r F)%logic
  |-- data_at Tsh treq (req_at c hplen hcp hin st F) r.
Proof. rewrite req_split. apply derives_refl. Qed.

Lemma req_join_all c hplen hcp hin st F r :
  (field_at Tsh treq [StructField _connection] (c_conn c) r *
   field_at Tsh treq [StructField _srv_conf] (c_srv c) r *
   field_at Tsh treq [StructField _header_in] hin r *
   field_at Tsh treq [StructField _len; StructField _http_protocol] hplen r *
   field_at Tsh treq [StructField _http_connection] hcp r *
   field_at Tsh treq [StructField _state] (Vlong (Int64.repr st)) r *
   field_at Tsh treq [StructField _data; StructField _http_protocol] (F 0) r *
   field_at Tsh treq [StructField _header_name_start] (F 1) r *
   field_at Tsh treq [StructField _header_name_end] (F 2) r *
   field_at Tsh treq [StructField _header_start] (F 3) r *
   field_at Tsh treq [StructField _header_end] (F 4) r *
   field_at Tsh treq [StructField _uri_start] (F 5) r *
   field_at Tsh treq [StructField _uri_end] (F 6) r *
   field_at Tsh treq [StructField _uri_ext] (F 7) r *
   field_at Tsh treq [StructField _args_start] (F 8) r *
   field_at Tsh treq [StructField _request_start] (F 9) r *
   field_at Tsh treq [StructField _request_end] (F 10) r *
   field_at Tsh treq [StructField _method_end] (F 11) r *
   field_at Tsh treq [StructField _schema_start] (F 12) r *
   field_at Tsh treq [StructField _schema_end] (F 13) r *
   field_at Tsh treq [StructField _host_start] (F 14) r *
   field_at Tsh treq [StructField _host_end] (F 15) r)%logic
  |-- data_at Tsh treq (req_at c hplen hcp hin st F) r.
Proof. rewrite req_split. unfold req_ptrs. cancel. Qed.

Lemma req_ptrs_fold r F :
  (field_at Tsh treq [StructField _data; StructField _http_protocol] (F 0) r *
   field_at Tsh treq [StructField _header_name_start] (F 1) r *
   field_at Tsh treq [StructField _header_name_end] (F 2) r *
   field_at Tsh treq [StructField _header_start] (F 3) r *
   field_at Tsh treq [StructField _header_end] (F 4) r *
   field_at Tsh treq [StructField _uri_start] (F 5) r *
   field_at Tsh treq [StructField _uri_end] (F 6) r *
   field_at Tsh treq [StructField _uri_ext] (F 7) r *
   field_at Tsh treq [StructField _args_start] (F 8) r *
   field_at Tsh treq [StructField _request_start] (F 9) r *
   field_at Tsh treq [StructField _request_end] (F 10) r *
   field_at Tsh treq [StructField _method_end] (F 11) r *
   field_at Tsh treq [StructField _schema_start] (F 12) r *
   field_at Tsh treq [StructField _schema_end] (F 13) r *
   field_at Tsh treq [StructField _host_start] (F 14) r *
   field_at Tsh treq [StructField _host_end] (F 15) r)%logic
  |-- req_ptrs r F.
Proof. unfold req_ptrs. cancel. Qed.

Lemma buf_join o p l s e b :
  (field_at Tsh tbuf [StructField _pos] p b *
   field_at Tsh tbuf [StructField _last] l b *
   field_at Tsh tbuf [StructField _start] s b *
   field_at Tsh tbuf [StructField _end] e b *
   buf_rest o b)%logic
  |-- data_at Tsh tbuf (bufat (setpl o p l) s e) b.
Proof. rewrite buf_split. apply derives_refl. Qed.

Lemma setpl_same o : setpl o (o_pos o) (o_last o) = o.
Proof. destruct o; reflexivity. Qed.

(** ** The contract's variables, the states between blocks *)

Record W := Wk {
  w_shb : share; w_shc : share; w_gv : globals; w_r : val; w_rl : Z; w_st : Z;
  w_c : cfg; w_hplen : val; w_hcp : val; w_hb : val; w_ho : bufo; w_hs : val;
  w_hend : val; w_P : Z; w_O : Z; w_hbytes : list val; w_f : list (option Z);
  w_ov : list val; w_busy : val; w_nbusy : Z; w_fr : fre; w_g : own.gname; w_l : list bool
}.

Ltac w_simpl := cbn [w_shb w_shc w_gv w_r w_rl w_st w_c w_hplen w_hcp w_hb w_ho w_hs
                     w_hend w_P w_O w_hbytes w_f w_ov w_busy w_nbusy w_fr w_g w_l] in *.

Notation Delta_f :=
  (func_tycontext f_ngx_http_alloc_large_header_buffer Vprog Gprog nil).

Section States.
Variable w : W.
Local Notation shb := (w_shb w).   Local Notation shc := (w_shc w).
Local Notation gv := (w_gv w).     Local Notation r := (w_r w).
Local Notation rl := (w_rl w).     Local Notation st := (w_st w).
Local Notation c := (w_c w).       Local Notation hplen := (w_hplen w).
Local Notation hcp := (w_hcp w).   Local Notation hb := (w_hb w).
Local Notation ho := (w_ho w).     Local Notation hs := (w_hs w).
Local Notation hend := (w_hend w). Local Notation P := (w_P w).
Local Notation O := (w_O w).       Local Notation hbytes := (w_hbytes w).
Local Notation f := (w_f w).       Local Notation ov := (w_ov w).
Local Notation busy := (w_busy w).
Local Notation nbusy := (w_nbusy w). Local Notation fr := (w_fr w).
Local Notation g := (w_g w).       Local Notation l := (w_l w).

(** The PROP of the contract's precondition. *)
Definition pre_ok : Prop :=
  readable_share shb /\ readable_share shc /\
  0 <= rl <= Int64.max_unsigned /\ 0 <= st <= Int64.max_unsigned /\
  0 < P <= Int64.max_signed /\ Zlength hbytes = P /\ o_pos ho = offset_val P hs /\
  0 <= O <= P /\ (st <> 0 -> Znth (old_ix rl) ov = offset_val O hs) /\
  (rl = 0 -> st = 0 -> Znth 1 ov <> Vundef) /\
  (st <> 0 -> P - O < c_size c ->
   (fr_cl fr <> nullval -> P - O <= fr_len fr) ->
   (fr_cl fr = nullval -> nbusy < c_num c) ->
   fields_ok P f /\ fields_at rl hs f ov /\ (rl <> 0 -> nest_ok f)) /\
  cfg_ok c /\ is_pointer_or_null busy /\ Int64.min_signed <= nbusy < Int64.max_signed /\
  fre_ok fr.

(** The contract's postcondition. *)
Definition RETA : ret_assert :=
  frame_ret_assert
    (function_body_ret_assert tlong
       (EX ret : Z, EX la : list bool,
        PROP () RETURN (vl ret)
        SEP (final r rl st P O c hplen hcp hb ho hs hend hbytes f ov busy nbusy fr ret la;
             data_at shb (tarray tuchar P) hbytes hs;
             cfg_at shc gv c;
             ghost_var gsh1 (l ++ la) g))%argsassert)
    (stackframe_of f_ngx_http_alloc_large_header_buffer).

(** At entry. *)
Definition S0 : environ -> mpred :=
  PROP ()
  LOCAL (gvars gv; temp _r r; temp _request_line (vl rl))
  SEP (data_at Tsh treq (req_at c hplen hcp hb st (orig ov)) r;
       data_at Tsh tbuf (bufat ho hs hend) hb;
       data_at shb (tarray tuchar P) hbytes hs;
       data_at Tsh thc (busy, (vl nbusy, fr_cl fr)) hcp;
       free_at fr;
       cfg_at shc gv c;
       ghost_var gsh1 l g).

(** After [old = request_line ? r->request_start : r->header_name_start]. *)
Definition S0o : environ -> mpred :=
  PROP ()
  LOCAL (temp _old (orig ov (old_ix rl)); gvars gv; temp _r r; temp _request_line (vl rl))
  SEP (data_at Tsh treq (req_at c hplen hcp hb st (orig ov)) r;
       data_at Tsh tbuf (bufat ho hs hend) hb;
       data_at shb (tarray tuchar P) hbytes hs;
       data_at Tsh thc (busy, (vl nbusy, fr_cl fr)) hcp;
       free_at fr;
       cfg_at shc gv c;
       ghost_var gsh1 l g).

(** Past the first early return (post-crlf), and past both (post-too-long). *)
Definition crlf_ok : Prop := andb (negb (rl =? 0)) (st =? 0) = false.
Definition head_ok : Prop :=
  crlf_ok /\ andb (negb (st =? 0)) (c_size c <=? P - O) = false.

(** After [hc = r->http_connection]. *)
Definition S1 : environ -> mpred :=
  PROP ()
  LOCAL (temp _hc hcp; temp _cscf (c_cscf c); temp _old (orig ov (old_ix rl));
         gvars gv; temp _r r; temp _request_line (vl rl))
  SEP (data_at Tsh treq (req_at c hplen hcp hb st (orig ov)) r;
       data_at Tsh tbuf (bufat ho hs hend) hb;
       data_at shb (tarray tuchar P) hbytes hs;
       data_at Tsh thc (busy, (vl nbusy, fr_cl fr)) hcp;
       free_at fr;
       cfg_at shc gv c;
       ghost_var gsh1 l g).

(** [hc->free] is empty and [b = ngx_create_temp_buf(...)] returned a
    buffer. *)
Definition S1b (b bs : val) : environ -> mpred :=
  PROP ()
  LOCAL (temp _b b; temp _hc hcp; temp _cscf (c_cscf c); temp _old (orig ov (old_ix rl));
         gvars gv; temp _r r; temp _request_line (vl rl))
  SEP (data_at Tsh treq (req_at c hplen hcp hb st (orig ov)) r;
       data_at Tsh tbuf (bufat ho hs hend) hb;
       data_at shb (tarray tuchar P) hbytes hs;
       data_at Tsh thc (busy, (vl nbusy, nullval)) hcp;
       data_at Tsh tbuf (buf_v bs bs bs (offset_val (c_size c) bs)) b;
       data_at Tsh (tarray tuchar (c_size c)) (Zrepeat Vundef (c_size c)) bs;
       cfg_at shc gv c;
       ghost_var gsh1 (l ++ [true]) g).

(** The buffer taken, as a [fre]: the head of [hc->free] ([tk = fr], nothing
    allocated), or a new buffer and a new link ([la = [true; true]]; the
    link's [next] is not initialised yet). *)
Definition taken (tk : fre) (la : list bool) : Prop :=
  isptr (fr_s tk) /\ 0 <= fr_len tk <= Int64.max_signed /\
  Zlength (fr_bytes tk) = fr_len tk /\
  ((fr_cl fr <> nullval /\ tk = fr /\ la = []) \/
   (fr_cl fr = nullval /\ nbusy < c_num c /\ la = [true; true] /\
    fr_o tk = Bo (fr_s tk) (fr_s tk) (vl 0) (vl 0) R0 /\
    fr_len tk = c_size c /\ fr_bytes tk = Zrepeat Vundef (c_size c))).

(** When the function relocates ([r->state <> 0], the line is not too long,
    and the buffer taken holds it), the precondition describes the fields
    of the parser that was run: they are in the header buffer, the start of
    the line is [Some O], a request line is nested. *)
Lemma live_fields (tk : fre) (la : list bool) :
  pre_ok -> head_ok -> taken tk la -> st <> 0 -> P - O <= fr_len tk -> isptr hs ->
  (forall i z, Znth i f = Some z -> 0 <= z <= P) /\
  Znth (old_ix rl) f = Some O /\ (rl <> 0 -> nest_ok f) /\
  (forall i, orig ov i = inbuf rl hs f ov i).
Proof.
  intros Hw [_ Eb] (_ & _ & _ & Hc) Nst Hfit Phs.
  destruct Hw as (_ & _ & _ & _ & HP & _ & _ & HO & Hold & _ & Hlive & _).
  assert (HL : P - O < c_size c).
  { rewrite (proj2 (Z.eqb_neq st 0) Nst) in Eb. simpl in Eb. apply Z.leb_gt in Eb. exact Eb. }
  assert (Hfr : fr_cl fr <> nullval -> P - O <= fr_len fr).
  { intro N. destruct Hc as [(_ & E & _) | (E & _)]; [subst tk; exact Hfit | contradiction]. }
  assert (Hnew : fr_cl fr = nullval -> nbusy < c_num c).
  { intro E. destruct Hc as [(N & _) | (_ & Hlt & _)]; [contradiction | exact Hlt]. }
  destruct (Hlive Nst HL Hfr Hnew) as (Hfo & Hat & Hnest).
  split; [exact (fields_ok_bound P f Hfo)|].
  split; [|split; [exact Hnest | apply fields_at_inbuf; exact Hat]].
  apply (line_start rl hs P O f ov); auto. lia.
Qed.

(** [hc->free] once the buffer is taken. *)
Definition nfree : val := if eq_dec (fr_cl fr) nullval then nullval else fr_next fr.

(** After the buffer is taken ([cl], [b] set). *)
Definition S2 (tk : fre) (la : list bool) : environ -> mpred :=
  PROP ()
  LOCAL (temp _cl (fr_cl tk); temp _b (fr_b tk); temp _hc hcp; temp _cscf (c_cscf c);
         temp _old (orig ov (old_ix rl)); gvars gv; temp _r r;
         temp _request_line (vl rl))
  SEP (data_at Tsh treq (req_at c hplen hcp hb st (orig ov)) r;
       data_at Tsh tbuf (bufat ho hs hend) hb;
       data_at shb (tarray tuchar P) hbytes hs;
       data_at Tsh thc (busy, (vl nbusy, nfree)) hcp;
       data_at Tsh tchain (fr_b tk, fr_next tk) (fr_cl tk);
       data_at Tsh tbuf (bufat (fr_o tk) (fr_s tk) (offset_val (fr_len tk) (fr_s tk))) (fr_b tk);
       data_at Tsh (tarray tuchar (fr_len tk)) (fr_bytes tk) (fr_s tk);
       cfg_at shc gv c;
       ghost_var gsh1 (l ++ la) g).

(** After the link is put on [hc->busy], with [r->state <> 0]. *)
Definition S3 (tk : fre) (la : list bool) : environ -> mpred :=
  PROP ()
  LOCAL (temp _b (fr_b tk); temp _old (offset_val O hs); gvars gv; temp _r r;
         temp _request_line (vl rl))
  SEP (data_at Tsh treq (req_at c hplen hcp hb st (orig ov)) r;
       data_at Tsh tbuf (bufat ho hs hend) hb;
       data_at shb (tarray tuchar P) hbytes hs;
       data_at Tsh thc (fr_cl tk, (vl (nbusy + 1), nfree)) hcp;
       data_at Tsh tchain (fr_b tk, busy) (fr_cl tk);
       data_at Tsh tbuf (bufat (fr_o tk) (fr_s tk) (offset_val (fr_len tk) (fr_s tk))) (fr_b tk);
       data_at Tsh (tarray tuchar (fr_len tk)) (fr_bytes tk) (fr_s tk);
       cfg_at shc gv c;
       ghost_var gsh1 (l ++ la) g).

(** From [new = b->start] on: the buffer taken holds [o'] and [bytes'], and
    field [i] of [*r] is [F i]. *)
Definition S4 (tk : fre) (la : list bool) (o' : bufo) (bytes' : list val)
    (F : Z -> val) : environ -> mpred :=
  PROP ()
  LOCAL (temp _r r; temp _new (fr_s tk); temp _old (offset_val O hs);
         temp _request_line (vl rl); temp _b (fr_b tk); gvars gv)
  SEP (data_at Tsh treq (req_at c hplen hcp hb st F) r;
       data_at Tsh tbuf (bufat ho hs hend) hb;
       data_at shb (tarray tuchar P) hbytes hs;
       data_at Tsh thc (fr_cl tk, (vl (nbusy + 1), nfree)) hcp;
       data_at Tsh tchain (fr_b tk, busy) (fr_cl tk);
       data_at Tsh tbuf (bufat o' (fr_s tk) (offset_val (fr_len tk) (fr_s tk))) (fr_b tk);
       data_at Tsh (tarray tuchar (fr_len tk)) bytes' (fr_s tk);
       cfg_at shc gv c;
       ghost_var gsh1 (l ++ la) g).

(** The buffer taken after the copy. *)
Definition copied_o (tk : fre) : bufo :=
  setpl (fr_o tk) (offset_val (P - O) (fr_s tk)) (offset_val (P - O) (fr_s tk)).
Definition copied_bytes (tk : fre) : list val :=
  sublist O P hbytes ++ sublist (P - O) (fr_len tk) (fr_bytes tk).

(** *** The contract's cases once a buffer is taken

    The memory of the function then, with [r->header_in = hin], the buffer
    taken holding [o'] and [bytes'], and field [i] of [*r] = [F i]. *)
Definition taken_sep (tk : fre) (hin : val) (o' : bufo) (bytes' : list val)
    (F : Z -> val) : mpred :=
  (data_at Tsh treq (req_at c hplen hcp hin st F) r *
   data_at Tsh tbuf (bufat ho hs hend) hb *
   data_at Tsh thc (fr_cl tk, (vl (nbusy + 1), nfree)) hcp *
   data_at Tsh tchain (fr_b tk, busy) (fr_cl tk) *
   data_at Tsh tbuf (bufat o' (fr_s tk) (offset_val (fr_len tk) (fr_s tk))) (fr_b tk) *
   data_at Tsh (tarray tuchar (fr_len tk)) bytes' (fr_s tk))%logic.

Local Notation FINAL ret la :=
  (final r rl st P O c hplen hcp hb ho hs hend hbytes f ov busy nbusy fr ret la).

(** post-state-zero. *)
Lemma final_zero tk la :
  head_ok -> taken tk la -> st = 0 ->
  taken_sep tk (fr_b tk) (fr_o tk) (fr_bytes tk) (orig ov) |-- FINAL 0 la.
Proof.
  intros [Enc Eb] (Ps & HL & Hb & Hc) Hst. unfold crlf_ok in Enc.
  unfold final, taken_sep, nfree. cbv zeta. rewrite Enc, Eb.
  destruct Hc as [(Nf & -> & ->) | (Ef & Hlt & -> & Eo & El & Ebs)].
  - destruct (eq_dec (fr_cl fr) nullval); [contradiction|]. simpl negb. cbv iota.
    rewrite (proj2 (Z.eqb_eq st 0) Hst). unfold free_buf. entailer!.
  - rewrite Ef. destruct (eq_dec nullval nullval); [|congruence]. simpl negb. cbv iota.
    rewrite (proj2 (Z.leb_gt _ _) Hlt). rewrite (proj2 (Z.eqb_eq st 0) Hst).
    Exists (fr_cl tk) (fr_b tk) (fr_s tk). rewrite Eo, El, Ebs. unfold bufat, R0. simpl.
    entailer!.
Qed.

(** post-memory: the buffer taken is too small for the line. *)
Lemma final_small tk la :
  head_ok -> taken tk la -> st <> 0 -> fr_len tk < P - O ->
  taken_sep tk hb (fr_o tk) (fr_bytes tk) (orig ov) |-- FINAL (-1) la.
Proof.
  intros [Enc Eb] (Ps & HL & Hb & Hc) Hst Hlen. unfold crlf_ok in Enc.
  unfold final, taken_sep, nfree. cbv zeta. rewrite Enc, Eb.
  destruct Hc as [(Nf & -> & ->) | (Ef & Hlt & -> & Eo & El & Ebs)].
  - destruct (eq_dec (fr_cl fr) nullval); [contradiction|]. simpl negb. cbv iota.
    rewrite (proj2 (Z.eqb_neq st 0) Hst). rewrite (proj2 (Z.ltb_lt _ _) Hlen).
    unfold free_buf. entailer!.
  - exfalso. rewrite (proj2 (Z.eqb_neq st 0) Hst) in Eb. simpl in Eb.
    apply Z.leb_gt in Eb. lia.
Qed.

(** post-copy, post-relocate. *)
Lemma final_copy tk la :
  0 <= O <= P -> head_ok -> taken tk la -> st <> 0 -> P - O <= fr_len tk ->
  taken_sep tk (fr_b tk) (copied_o tk) (copied_bytes tk)
            (reloc_fields rl O (fr_s tk) hs f ov)
  |-- FINAL 0 la.
Proof.
  intros HO [Enc Eb] (Ps & HL & Hb & Hc) Hst Hlen. unfold crlf_ok in Enc.
  unfold final, taken_sep, nfree, copied_o, copied_bytes. cbv zeta. rewrite Enc, Eb.
  destruct Hc as [(Nf & -> & ->) | (Ef & Hlt & -> & Eo & El & Ebs)].
  - destruct (eq_dec (fr_cl fr) nullval); [contradiction|]. simpl negb. cbv iota.
    rewrite (proj2 (Z.eqb_neq st 0) Hst). rewrite (proj2 (Z.ltb_ge _ _) Hlen).
    unfold free_buf. entailer!.
  - rewrite Ef. destruct (eq_dec nullval nullval); [|congruence]. simpl negb. cbv iota.
    rewrite (proj2 (Z.leb_gt _ _) Hlt). rewrite (proj2 (Z.eqb_neq st 0) Hst).
    Exists (fr_cl tk) (fr_b tk) (fr_s tk). rewrite Eo, El, Ebs.
    rewrite sublist_Zrepeat by lia. unfold bufat, setpl, R0. simpl.
    entailer!.
Qed.

End States.

(** ** The body, cut along its top-level sequence *)

Definition body : statement := fn_body f_ngx_http_alloc_large_header_buffer.

(** [tail n s]: [s] without its first [n] statements. *)
Fixpoint tail (n : nat) (s : statement) : statement :=
  match n with
  | O => s
  | S n' => match s with Ssequence _ b => tail n' b | _ => Sskip end
  end.

(** [cut n s k]: the first [n] statements of [s], then [k]. *)
Fixpoint cut (n : nat) (s k : statement) : statement :=
  match n with
  | O => k
  | S n' => match s with Ssequence a b => Ssequence a (cut n' b k) | _ => Sskip end
  end.

Definition s_seq1 (s : statement) : statement :=
  match s with Ssequence a _ => a | _ => Sskip end.
Definition s_seq2 (s : statement) : statement :=
  match s with Ssequence _ b => b | _ => Sskip end.
Definition s_then (s : statement) : statement :=
  match s with Sifthenelse _ a _ => a | _ => Sskip end.
Definition s_else (s : statement) : statement :=
  match s with Sifthenelse _ _ b => b | _ => Sskip end.

(** The [else] branch of [if (hc->free)], and in it what follows
    [if (b == NULL) return NGX_ERROR;]. *)
Definition s_new : statement := s_else (s_seq2 (s_seq1 (tail 5 body))).
Definition s_new_link : statement := tail 2 (s_then (tail 2 s_new)).

(** Show the statement of a block lemma, and set up the context as
    [start_function] does. *)
Ltac open_block :=
  match goal with |- semax _ _ ?s _ =>
    let s' := eval cbv [cut tail s_seq1 s_seq2 s_then s_else s_new s_new_link body fn_body
                        f_ngx_http_alloc_large_header_buffer] in s in
    change s with s'
  end;
  simplify_func_tycontext; abbreviate_semax.

(** Name the contract's variables and the facts of its precondition. *)
Ltac open_w w :=
  destruct w as [shb shc gv r rl st c hplen hcp hb ho hs hend P O hbytes f ov busy nbusy
                 fr g l];
  unfold RETA, S0, S0o, S1, S1b, S2, S3, S4, taken_sep, copied_o, copied_bytes, taken, nfree,
    head_ok, crlf_ok, pre_ok in *;
  w_simpl.
Ltac open_pre Hw :=
  destruct Hw as (SH & SH0 & Hrl & Hst0 & HP & Hlen & Hpos & HO & Hold & Hty & Hlive &
                  Hcfg & Hbusy & Hnb & Hfr).
