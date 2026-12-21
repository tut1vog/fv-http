(** * SAT04: from the initial data of a global variable to [data_at]

    The memory of a witness program's static variables, as VST's
    [global_initializers] gives it ([init_data_list2pred]), turned into
    the [field_at]/[data_at] of a contract:
    - [zeros_field], [zeros_take]: a field of a zero-initialised region;
    - [init_list_app]: an initialiser list split in two;
    - [init_array_data_at]: an [Init_int8] / [Init_int32] list is a
      [data_at] of the array of those integers. *)

Require Import VST.floyd.proofauto.
Require VST.veric.mapsto_memory_block.
Local Open Scope logic.

Section L.
Context {cs : compspecs}.

(** A zero-initialised piece of a block that holds a whole field gives that field, as [zero_val]. *)
Lemma zeros_field sh t gfs b :
  readable_share sh ->
  field_compatible t gfs (Vptr b Ptrofs.zero) ->
  fully_nonvolatile (rank_type cenv_cs (nested_field_type t gfs)) (nested_field_type t gfs) = true ->
  mapsto_zeros (sizeof (nested_field_type t gfs)) sh
    (Vptr b (Ptrofs.repr (nested_field_offset t gfs)))
  |-- field_at sh t gfs (zero_val (nested_field_type t gfs)) (Vptr b Ptrofs.zero).
Proof.
  intros Hsh FC NV.
  pose proof FC as FC'. destruct FC' as (_ & CL & SZ & _ & LG).
  pose proof (nested_field_offset_in_range t gfs LG CL) as RG.
  pose proof (sizeof_pos (nested_field_type t gfs)) as SP.
  simpl in SZ. rewrite Ptrofs.unsigned_zero in SZ.
  unfold field_at. rewrite prop_true_andp by exact FC.
  unfold at_offset. simpl offset_val.
  rewrite Ptrofs.add_zero_l.
  apply mapsto_zeros_data_at_rec_zero_val; auto.
  - apply nested_field_type_complete_legal_cosu_type; auto.
  - change (match nested_field_rec t gfs with Some (pos, _) => pos | None => 0 end) with (nested_field_offset t gfs).
    lia.
  - pose proof (field_compatible_nested_field t gfs (Vptr b Ptrofs.zero) FC) as FC2.
    destruct FC2 as (_ & _ & _ & AL2 & _). simpl in AL2.
    rewrite Ptrofs.add_zero_l in AL2.
    try change (match nested_field_rec t gfs with Some (pos, _) => pos | None => 0 end) with (nested_field_offset t gfs) in *.
    rewrite Ptrofs.unsigned_repr in AL2; [exact AL2|].
    unfold Ptrofs.max_unsigned. lia.
Qed.

(** Take [k] bytes at [o] out of a zero region [a, a + n); the bytes before go to [TT]. *)
Lemma zeros_take sh b a n o k :
  0 <= a <= o -> 0 <= k -> o + k <= a + n -> a + n < Ptrofs.modulus ->
  mapsto_zeros n sh (Vptr b (Ptrofs.repr a)) |--
  mapsto_zeros k sh (Vptr b (Ptrofs.repr o)) *
  mapsto_zeros (a + n - (o + k)) sh (Vptr b (Ptrofs.repr (o + k))) * TT.
Proof.
  intros H1 H2 H3 H4.
  replace n with ((o - a) + (k + (a + n - (o + k)))) at 1 by lia.
  rewrite (VST.floyd.aggregate_pred.mapsto_zeros_split sh b a (o - a) (k + (a + n - (o + k)))) by lia.
  replace (a + (o - a)) with o by lia.
  rewrite (VST.floyd.aggregate_pred.mapsto_zeros_split sh b o k (a + n - (o + k))) by lia.
  rewrite sepcon_comm. apply sepcon_derives; [apply derives_refl | apply TT_right].
Qed.
End L.

Section L2.
Context {cs : compspecs}.

Lemma init_list_app gv l1 l2 sh p : isptr p ->
  init_data_list2pred gv (l1 ++ l2) sh p =
  init_data_list2pred gv l1 sh p * init_data_list2pred gv l2 sh (offset_val (init_data_list_size l1) p).
Proof.
  revert p; induction l1; intros p Hp; simpl.
  - rewrite emp_sepcon, isptr_offset_val_zero; auto.
  - rewrite IHl1 by (destruct p; try contradiction; exact I). rewrite sepcon_assoc, offset_offset_val. reflexivity.
Qed.

(** An [Init_int8]/[Init_int32] list is [id2pred_star] for any type context. *)
Lemma init_list_id2pred Delta gv sz (l : list int) sh p :
  sz = I8 \/ sz = I32 ->
  init_data_list2pred gv (map (inttype2init_data sz) l) sh p = id2pred_star Delta gv sh p (map (inttype2init_data sz) l).
Proof.
  intros Hsz. revert p; induction l; intros p; simpl; auto.
  rewrite IHl. f_equal. destruct Hsz; subst; reflexivity.
Qed.

Lemma init_array_data_at gv sz sign (l : list int) sh b :
  sz = I8 \/ sz = I32 ->
  sizeof (Tint sz sign noattr) * Zlength l < Ptrofs.modulus ->
  init_data_list2pred gv (map (inttype2init_data sz) l) sh (Vptr b Ptrofs.zero)
  |-- data_at sh (tarray (Tint sz sign noattr) (Zlength l))
        (map (Basics.compose Vint (Cop.cast_int_int sz sign)) l) (Vptr b Ptrofs.zero).
Proof.
  intros Hsz Hn.
  rewrite (init_list_id2pred (mk_tycontext (Maps.PTree.empty _) (Maps.PTree.empty _) Tvoid (Maps.PTree.empty _) (Maps.PTree.empty _) (Maps.PTree.empty _)) gv sz l sh _ Hsz).
  pose proof (id2pred_star_ZnthV_Tint (mk_tycontext (Maps.PTree.empty _) (Maps.PTree.empty _) Tvoid (Maps.PTree.empty _) (Maps.PTree.empty _) (Maps.PTree.empty _)) gv sh (Zlength l)
                (Vptr b Ptrofs.zero) l sz sign (map (inttype2init_data sz) l)
                ltac:(destruct Hsz; subst; exact I)
                ltac:(rewrite Zlength_map; reflexivity) eq_refl) as H.
  specialize (H (globals_only (mkEnviron (fun _ => None) (Map.empty _) (Map.empty _)))).
  simpl in H. eapply derives_trans; [|exact H].
  apply andp_right; [apply andp_right; [apply andp_right|]|]; try apply derives_refl; apply prop_right.
  - exact I.
  - destruct Hsz; subst; destruct sign; (eapply align_compatible_rec_by_value; [reflexivity|]); rewrite Ptrofs.unsigned_zero; apply Z.divide_0_r.
  - unfold offset_strict_in_range. rewrite Ptrofs.unsigned_zero. pose proof (Zlength_nonneg l).
    simpl in Hn. destruct Hsz; subst; simpl in *; lia.
Qed.
End L2.
