(** * Arithmetic and list lemmas for the proof of ngx_http_proxy_create_request *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec.

Lemma sum_nonneg {A} (f : A -> Z) l : (forall x, 0 <= f x) -> 0 <= S.sum f l.
Proof. intro H. induction l as [|x l IH]; simpl; [lia|]. specialize (H x). lia. Qed.

Lemma ent_len_nonneg vf e : 0 <= S.ent_len vf e.
Proof.
  unfold S.ent_len. destruct (S.vval vf (S.eidx e)); [lia|].
  pose proof (Zlength_nonneg (S.ekey e)). pose proof (Zlength_nonneg (z :: l)). lia.
Qed.

Lemma hdr_len_nonneg hid h : 0 <= S.hdr_len hid h.
Proof.
  unfold S.hdr_len. destruct (S.is_hidden hid (S.hlow h)); [lia|].
  pose proof (Zlength_nonneg (S.hkey h)). pose proof (Zlength_nonneg (S.hval h)). lia.
Qed.

Lemma host_len_nonneg hv : 0 <= S.host_len hv.
Proof.
  unfold S.host_len. destruct hv; [lia|]. pose proof (Zlength_nonneg (z :: hv)). lia.
Qed.

Lemma out_len gv hidden cln ich m t hv es cs :
  Zlength (out_bytes gv hidden cln ich m t hv es cs) =
  Zlength m + 14 + Zlength t + S.host_len hv + S.sum (S.ent_len (gv cln ich)) es +
  S.sum (S.hdr_len hidden) (map hc_h cs).
Proof. unfold out_bytes. rewrite S.request_len. lia. Qed.

Lemma out_len_parts gv hidden cln ich m t hv es cs :
  0 <= Zlength m /\ 0 <= Zlength t /\ 0 <= S.host_len hv /\
  0 <= S.sum (S.ent_len (gv cln ich)) es /\ 0 <= S.sum (S.hdr_len hidden) (map hc_h cs) /\
  Zlength (out_bytes gv hidden cln ich m t hv es cs) =
  Zlength m + 14 + Zlength t + S.host_len hv + S.sum (S.ent_len (gv cln ich)) es +
  S.sum (S.hdr_len hidden) (map hc_h cs).
Proof.
  repeat split; try apply Zlength_nonneg; try apply host_len_nonneg;
    try (apply sum_nonneg; intro; first [apply ent_len_nonneg | apply hdr_len_nonneg]).
  apply out_len.
Qed.

Lemma is_head_z m z :
  Zlength m = 4 -> (z = 0 <-> map lower m = map lower s_HEAD) -> is_head m = (z =? 0).
Proof.
  intros H4 Hz. unfold is_head. rewrite H4. change (4 =? 4) with true. rewrite andb_true_l.
  destruct (Z.eqb_spec z 0) as [E|E].
  - apply S.zl_eqb_eq. apply Hz. exact E.
  - destruct (S.zl_eqb (map lower m) (map lower s_HEAD)) eqn:Eq; [|reflexivity].
    apply S.zl_eqb_eq in Eq. apply Hz in Eq. contradiction.
Qed.

Lemma is_head_len m : Zlength m <> 4 -> is_head m = false.
Proof. intro H. unfold is_head. destruct (Z.eqb_spec (Zlength m) 4); [contradiction|reflexivity]. Qed.

Lemma eq64_true a b :
  0 <= a <= Int64.max_unsigned -> 0 <= b <= Int64.max_unsigned ->
  Int64.eq (Int64.repr a) (Int64.repr b) = true -> a = b.
Proof.
  intros Ha Hb E. apply Int64.same_if_eq in E. apply repr_inj_unsigned64 in E; auto.
Qed.

Lemma eq64_false a b :
  0 <= a <= Int64.max_unsigned -> 0 <= b <= Int64.max_unsigned ->
  Int64.eq (Int64.repr a) (Int64.repr b) = false -> a <> b.
Proof.
  intros Ha Hb E C. subst. rewrite Int64.eq_true in E. discriminate.
Qed.

Lemma bool2val_eq0 z :
  Int64.min_signed <= z <= Int64.max_signed ->
  bool2val (Int64.cmp Ceq (Int64.repr z) (Int64.repr 0)) = Vint (Int.repr (if z =? 0 then 1 else 0)).
Proof.
  intro Hz. unfold bool2val. simpl. destruct (Z.eqb_spec z 0) as [E|E].
  - subst. rewrite Int64.eq_true. reflexivity.
  - rewrite Int64.eq_false; [reflexivity|].
    intro C. apply repr_inj_signed64 in C; [lia| |]; rep_lia.
Qed.

Lemma add64_repr a b : Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma sub64_repr a b : Int64.sub (Int64.repr a) (Int64.repr b) = Int64.repr (a - b).
Proof.
  unfold Int64.sub. apply Int64.eqm_samerepr.
  apply Int64.eqm_sub; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma mul64_repr a b : Int64.mul (Int64.repr a) (Int64.repr b) = Int64.repr (a * b).
Proof.
  unfold Int64.mul. apply Int64.eqm_samerepr.
  apply Int64.eqm_mult; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma to64_repr n : Ptrofs.to_int64 (Ptrofs.repr n) = Int64.repr n.
Proof.
  unfold Ptrofs.to_int64. apply Int64.eqm_samerepr.
  apply Int64.eqm_sym. change Int64.eqm with Ptrofs.eqm. apply Ptrofs.eqm_unsigned_repr.
Qed.

Lemma ofu_repr n : 0 <= n <= Int.max_unsigned -> Int64.repr (Int.unsigned (Int.repr n)) = Int64.repr n.
Proof. intro H. rewrite Int.unsigned_repr by lia. reflexivity. Qed.

(** Collapse a 64-bit sum to one [Int64.repr]. *)
Ltac eq64 :=
  repeat match goal with
  | |- context [Int.signed (Int.repr ?n)] => rewrite (Int.signed_repr n) by rep_lia
  | |- context [Ptrofs.to_int64 (Ptrofs.repr ?n)] => rewrite (to64_repr n)
  | |- context [Int64.add (Int64.repr ?a) (Int64.repr ?b)] => rewrite (add64_repr a b)
  | |- context [Int64.sub (Int64.repr ?a) (Int64.repr ?b)] => rewrite (sub64_repr a b)
  | |- context [Int64.mul (Int64.repr ?a) (Int64.repr ?b)] => rewrite (mul64_repr a b)
  end;
  try (f_equal; f_equal; unfold sizeof; simpl Ctypes.sizeof; lia).

Lemma host_len_ge hv : Zlength hv <= S.host_len hv.
Proof. unfold S.host_len. destruct hv; [reflexivity|]. lia. Qed.

Lemma host_len_nil : S.host_len [] = 0.
Proof. reflexivity. Qed.

Lemma host_len_cons hv : hv <> [] -> S.host_len hv = 6 + Zlength hv + 2.
Proof. intro H. unfold S.host_len. destruct hv; [contradiction|reflexivity]. Qed.

Lemma Zlength_nil_inv {A} (l : list A) : Zlength l = 0 -> l = [].
Proof. intro H. destruct l; [reflexivity|]. rewrite Zlength_cons in H. pose proof (Zlength_nonneg l). lia. Qed.

(** ** Code cells

    (from nginx/ngx_http_script_run-proof, Verif_script_defs.v and
    Verif_script_drv.v) *)

Lemma fc_cell (t1 t2 : type) p :
  access_mode t1 = By_value Mptr -> access_mode t2 = By_value Mptr ->
  complete_legal_cosu_type t2 = true -> sizeof t1 = sizeof t2 ->
  field_compatible t1 [] p -> field_compatible t2 [] p.
Proof.
  intros A1 A2 C S (A & B & Cc & D & E). repeat split; auto.
  - destruct p; try contradiction. unfold size_compatible in *. rewrite <- S. exact Cc.
  - destruct p; try contradiction. unfold align_compatible in *.
    eapply align_compatible_rec_by_value; [exact A2|].
    eapply align_compatible_rec_by_value_inv in D; [|exact A1]. exact D.
Qed.

Lemma cell_eq sh (t1 t2 : type) (v : val) p :
  access_mode t1 = By_value Mptr -> access_mode t2 = By_value Mptr ->
  type_is_volatile t1 = false -> type_is_volatile t2 = false ->
  complete_legal_cosu_type t1 = true -> complete_legal_cosu_type t2 = true ->
  sizeof t1 = sizeof t2 ->
  forall (v1 : reptype t1) (v2 : reptype t2), JMeq v v1 -> JMeq v v2 ->
  mapsto sh t1 p v = mapsto sh t2 p v ->
  data_at sh t1 v1 p = data_at sh t2 v2 p.
Proof.
  intros A1 A2 V1 V2 C1 C2 S v1 v2 J1 J2 M.
  assert (B1 : type_is_by_value t1 = true) by (destruct t1; inv A1; auto).
  assert (B2 : type_is_by_value t2 = true) by (destruct t2; inv A2; auto).
  apply pred_ext.
  - assert_PROP (field_compatible t1 [] p) as F by entailer!.
    rewrite <- (mapsto_data_at' sh t1 v v1 p) by auto.
    rewrite <- (mapsto_data_at' sh t2 v v2 p) by (eauto using fc_cell).
    rewrite M. auto.
  - assert_PROP (field_compatible t2 [] p) as F by entailer!.
    rewrite <- (mapsto_data_at' sh t1 v v1 p) by (eauto using fc_cell).
    rewrite <- (mapsto_data_at' sh t2 v v2 p) by auto.
    rewrite M. auto.
Qed.

Lemma cell_lv sh (v p : val) : data_at sh (tptr tlfun) v p = data_at sh (tptr tvfun) v p.
Proof. apply (cell_eq sh (tptr tlfun) (tptr tvfun) v p); auto. Qed.

Lemma wand_ext (A B C : mpred) : A |-- C * (C -* A) -> A * B |-- C * (C -* A * B).
Proof.
  intro H. sep_apply H. rewrite sepcon_assoc.
  apply sepcon_derives; [apply derives_refl|].
  apply wand_frame_intro'. rewrite <- sepcon_assoc.
  sep_apply (modus_ponens_wand C A). apply derives_refl.
Qed.

(** The first member of the two code structures is the pointer. *)
Lemma copy_cell sh (fp x ip : val) :
  data_at sh tcopy (fp, x) ip |--
  data_at sh (tptr tvfun) fp ip * (data_at sh (tptr tvfun) fp ip -* data_at sh tcopy (fp, x) ip).
Proof.
  assert_PROP (field_compatible tcopy [StructField _code] ip) as FC
    by (entailer!; auto with field_compatible).
  unfold_data_at (data_at _ tcopy _ ip).
  rewrite (field_at_data_at sh tcopy [StructField _code]).
  rewrite (field_address_offset _ _ _ FC).
  change (nested_field_offset tcopy [StructField _code]) with 0.
  change (nested_field_type tcopy [StructField _code]) with (tptr tvfun).
  rewrite isptr_offset_val_zero by (destruct FC; assumption).
  apply sepcon_derives; [apply derives_refl | apply wand_frame_intro].
Qed.

Lemma var_cell sh (fp x ip : val) :
  data_at sh tvarc (fp, x) ip |--
  data_at sh (tptr tvfun) fp ip * (data_at sh (tptr tvfun) fp ip -* data_at sh tvarc (fp, x) ip).
Proof.
  assert_PROP (field_compatible tvarc [StructField _code] ip) as FC
    by (entailer!; auto with field_compatible).
  unfold_data_at (data_at _ tvarc _ ip).
  rewrite (field_at_data_at sh tvarc [StructField _code]).
  rewrite (field_address_offset _ _ _ FC).
  change (nested_field_offset tvarc [StructField _code]) with 0.
  change (nested_field_type tvarc [StructField _code]) with (tptr tvfun).
  rewrite isptr_offset_val_zero by (destruct FC; assumption).
  apply sepcon_derives; [apply derives_refl | apply wand_frame_intro].
Qed.

Lemma copy_lcell sh (fp x ip : val) :
  data_at sh tcopy (fp, x) ip |--
  data_at sh (tptr tlfun) fp ip * (data_at sh (tptr tlfun) fp ip -* data_at sh tcopy (fp, x) ip).
Proof. rewrite cell_lv. apply copy_cell. Qed.

Lemma var_lcell sh (fp x ip : val) :
  data_at sh tvarc (fp, x) ip |--
  data_at sh (tptr tlfun) fp ip * (data_at sh (tptr tlfun) fp ip -* data_at sh tvarc (fp, x) ip).
Proof. rewrite cell_lv. apply var_cell. Qed.

(** ** The length array, split at an entry *)

Fixpoint lents_seg (sh : share) (f : fps) (es : list S.hent) (ip : val) : mpred :=
  match es with
  | [] => emp
  | e :: es' => (lent_rep sh f e ip * lents_seg sh f es' (offset_val 40 ip))%logic
  end.

Lemma lents_split sh f es1 es2 ip :
  isptr ip ->
  lents_rep sh f (es1 ++ es2) ip =
  (lents_seg sh f es1 ip * lents_rep sh f es2 (offset_val (40 * Zlength es1) ip))%logic.
Proof.
  intro Pi. revert ip Pi. induction es1 as [|e es1 IH]; intros ip Pi; simpl.
  - rewrite emp_sepcon, isptr_offset_val_zero by auto. reflexivity.
  - rewrite IH by (destruct ip; try contradiction; exact I).
    rewrite offset_offset_val, Zlength_cons, sepcon_assoc.
    replace (40 * Z.succ (Zlength es1)) with (40 + 40 * Zlength es1) by lia. reflexivity.
Qed.

Lemma lents_seg_snoc sh f es1 e ip :
  isptr ip ->
  lents_seg sh f (es1 ++ [e]) ip =
  (lents_seg sh f es1 ip * lent_rep sh f e (offset_val (40 * Zlength es1) ip))%logic.
Proof.
  intro Pi. revert ip Pi. induction es1 as [|e1 es1 IH]; intros ip Pi; simpl.
  - rewrite emp_sepcon, sepcon_emp, isptr_offset_val_zero by auto. reflexivity.
  - rewrite IH by (destruct ip; try contradiction; exact I).
    rewrite offset_offset_val, Zlength_cons, sepcon_assoc.
    replace (40 * Z.succ (Zlength es1)) with (40 + 40 * Zlength es1) by lia. reflexivity.
Qed.

(** The engine of the length pass. *)
Definition g_len (ip r : val) : engv :=
  {| g_ip := ip; g_pos := nullval; g_end := nullval; g_sp := nullval;
     g_buf := (vl 0, nullval); g_line := (vl 0, nullval); g_args := nullval;
     g_flushed := true; g_skip := false; g_quote := false; g_isargs := false;
     g_log := Vint (Int.repr 0); g_status := 0; g_req := r |}.

Lemma vlen_vval (vf : Z -> option (list Z)) i : vlen (vf i) = Zlength (S.vval vf i).
Proof. unfold S.vval. destruct (vf i); reflexivity. Qed.

Lemma ent_len_eq (vf : Z -> option (list Z)) e :
  S.ent_len vf e = if vlen (vf (S.eidx e)) =? 0 then 0
                   else Zlength (S.ekey e) + 2 + vlen (vf (S.eidx e)) + 2.
Proof.
  rewrite vlen_vval. unfold S.ent_len. destruct (S.vval vf (S.eidx e)) as [|x v]; [reflexivity|].
  rewrite Zlength_cons. pose proof (Zlength_nonneg v).
  destruct (Z.eqb_spec (Z.succ (Zlength v)) 0); [lia|]. reflexivity.
Qed.

Lemma sum_app {A} (f : A -> Z) l1 l2 : S.sum f (l1 ++ l2) = S.sum f l1 + S.sum f l2.
Proof. induction l1 as [|x l1 IH]; simpl; [reflexivity|]. rewrite IH. lia. Qed.

Lemma add_ptr_long p x :
  isptr p -> 0 <= x <= Int64.max_unsigned ->
  force_val (sem_add_ptr_long tuchar p (Vlong (Int64.repr x))) = offset_val x p.
Proof.
  intros Pp Hx. destruct p; try contradiction. unfold sem_add_ptr_long. simpl.
  f_equal. f_equal.
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by lia.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  reflexivity.
Qed.

Lemma ctx_vars_fold sh c ibl ich :
  (field_at sh tctx (DOT _internal_body_length) (vl ibl) c *
   field_at sh tctx (DOT _internal_chunked) (bv ich) c)%logic |-- ctx_vars sh c ibl ich.
Proof. unfold ctx_vars. apply derives_refl. Qed.

(** ** Client header parts, split at a part *)

Definition next_or (ps : list (val * val * list hc)) (nx : val) : val :=
  match ps with [] => nx | _ => next_part ps end.

Fixpoint parts_seg (sh : share) (ps : list (val * val * list hc)) (nx : val) : mpred :=
  match ps with
  | [] => emp
  | (pp, es, cs) :: ps' =>
      (data_at sh tpart (es, (vl (Zlength cs), next_or ps' nx)) pp * elts_rep sh cs es *
       parts_seg sh ps' nx)%logic
  end.

Lemma parts_split sh ps1 ps2 :
  parts_rep sh (ps1 ++ ps2) = (parts_seg sh ps1 (next_part ps2) * parts_rep sh ps2)%logic.
Proof.
  induction ps1 as [|[[pp es] cs] ps1 IH]; simpl.
  - rewrite emp_sepcon. reflexivity.
  - rewrite IH, !sepcon_assoc. f_equal.
    destruct ps1 as [|[[pp' es'] cs'] ps1]; reflexivity.
Qed.

Lemma parts_seg_snoc sh ps1 pp es cs nx :
  parts_seg sh (ps1 ++ [(pp, es, cs)]) nx =
  (parts_seg sh ps1 pp * data_at sh tpart (es, (vl (Zlength cs), nx)) pp * elts_rep sh cs es)%logic.
Proof.
  induction ps1 as [|[[pp1 es1] cs1] ps1 IH]; simpl.
  - rewrite emp_sepcon, sepcon_emp. reflexivity.
  - rewrite IH. destruct ps1 as [|[[pp' es'] cs'] ps1]; simpl; rewrite !sepcon_assoc; reflexivity.
Qed.

#[export] Instance Inhabitant_hc : Inhabitant hc :=
  HC (S.Hdr [] [] []) 0 nullval nullval nullval nullval.

Lemma hcs_app sh a b : hcs_bytes sh (a ++ b) = (hcs_bytes sh a * hcs_bytes sh b)%logic.
Proof.
  induction a as [|x a IH]; simpl; [rewrite emp_sepcon; reflexivity|].
  rewrite IH, sepcon_assoc. reflexivity.
Qed.

Lemma hcs_at sh cs i :
  0 <= i < Zlength cs ->
  hcs_bytes sh cs =
  (hcs_bytes sh (sublist 0 i cs) * hc_bytes sh (Znth i cs) *
   hcs_bytes sh (sublist (i + 1) (Zlength cs) cs))%logic.
Proof.
  intro Hi.
  rewrite <- (sublist_same 0 (Zlength cs) cs) at 1 by auto.
  rewrite (sublist_split 0 i (Zlength cs)) by lia.
  rewrite (sublist_split i (i + 1) (Zlength cs)) by lia.
  rewrite sublist_len_1 by lia.
  rewrite !hcs_app. simpl. rewrite sepcon_emp, sepcon_assoc. reflexivity.
Qed.

Definition lines_of (ps : list (val * val * list hc)) : list hc := concat (map snd ps).

Lemma lines_of_app a b : lines_of (a ++ b) = lines_of a ++ lines_of b.
Proof. unfold lines_of. rewrite map_app, concat_app. reflexivity. Qed.

Lemma lines_of_cons p ps : lines_of (p :: ps) = snd p ++ lines_of ps.
Proof. reflexivity. Qed.

Lemma all_lines_of cs0 ps p0 es0 : all_lines cs0 ps = lines_of ((p0, es0, cs0) :: ps).
Proof. reflexivity. Qed.

Lemma in_tail {A} (a x y : A) ps ps1 ps2 :
  a :: ps = ps1 ++ x :: y :: ps2 -> In y ps.
Proof.
  intro H. destruct ps1 as [|b ps1]; simpl in H; inversion H; subst.
  - left. reflexivity.
  - apply in_or_app. right. right. left. reflexivity.
Qed.

(** ** The hash token *)

Lemma vp_and (P R : mpred) v : (P && valid_pointer v) * R |-- valid_pointer v.
Proof. apply sepcon_valid_pointer1. apply andp_left2. apply derives_refl. Qed.

Lemma tok_test (P R : mpred) v :
  (P && valid_pointer v) * R |-- denote_tc_test_eq v (Vlong Int64.zero).
Proof.
  apply denote_tc_test_eq_split; [apply vp_and|].
  apply valid_pointer_null.
Qed.

Lemma and_drop (P Q : mpred) : (P && Q) |-- P.
Proof. apply andp_left1. apply derives_refl. Qed.

(** ** Tactics shared by the body proofs *)

Ltac if_seq := first [ apply semax_if_seq | apply seq_assoc1; if_seq ].

Ltac dead :=
  exfalso;
  match goal with
  | H : ?a <> ?a |- _ => apply H; reflexivity
  | H : Int.repr 0 <> Int.zero |- _ => apply H; reflexivity
  | H : Int64.repr 0 <> Int64.zero |- _ => apply H; reflexivity
  | H : Int64.repr 1 = Int64.zero |- _ => apply Int64.one_not_zero; exact H
  | H : isptr (Vlong _) |- _ => exact H
  | H : isptr (Vint _) |- _ => exact H
  | H : Int.repr 1 = Int.zero |- _ => apply Int.one_not_zero; exact H
  | H : Int.one = Int.zero |- _ => apply Int.one_not_zero; exact H
  | H : false = true |- _ => discriminate H
  | H : true = false |- _ => discriminate H
  end.

Ltac set_temp i v :=
  match goal with |- context [temp i ?x] => replace x with v by (eq64; fail) end.
