(** * Tactics for symbolic Clight execution *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Errors Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec.
Import ListNotations.
Local Open Scope Z_scope.

(** Evaluating the operators of [Cop] without touching [ge], [Int.repr]
    and the like. *)
Ltac csimpl := cbv beta iota zeta delta [sem_binary_operation sem_add sem_sub sem_mul sem_div sem_mod
  sem_and sem_or sem_xor sem_shl sem_shr sem_cmp sem_binarith sem_cast sem_unary_operation sem_notbool
  sem_notint sem_neg bool_val classify_add classify_sub classify_cmp classify_binarith classify_cast
  classify_bool classify_shift classify_switch classify_neg classify_notint binarith_type typeconv
  remove_attributes change_attributes sem_add_ptr_int sem_add_ptr_long sem_switch_arg cast_int_int
  cast_int_long option_map attr_union noattr tulong tlong tint tuint tschar tuchar tptr tbool tvoid
  tshort tushort Ctypes.sizeof Archi.ptr64 ptrofs_of_int sem_shift typeof access_mode].

(** ** Normal forms of values *)

Lemma ptrofs_add_repr a b : Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a + b).
Proof. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr. Qed.
Lemma ptrofs_sub_repr a b : Ptrofs.sub (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a - b).
Proof. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_sub; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr. Qed.
Lemma ptrofs_mul_repr a b : Ptrofs.mul (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a * b).
Proof. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr. Qed.
Lemma int_add_repr a b : Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof. apply Int.eqm_samerepr. apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr. Qed.
Lemma int_sub_repr a b : Int.sub (Int.repr a) (Int.repr b) = Int.repr (a - b).
Proof. apply Int.eqm_samerepr. apply Int.eqm_sub; apply Int.eqm_sym, Int.eqm_unsigned_repr. Qed.
Lemma long_add_repr a b : Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof. apply Int64.eqm_samerepr. apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr. Qed.
Lemma long_sub_repr a b : Int64.sub (Int64.repr a) (Int64.repr b) = Int64.repr (a - b).
Proof. apply Int64.eqm_samerepr. apply Int64.eqm_sub; apply Int64.eqm_sym, Int64.eqm_unsigned_repr. Qed.

Lemma ptrofs_of_ints_repr z : Int.min_signed <= z <= Int.max_signed -> Ptrofs.of_ints (Int.repr z) = Ptrofs.repr z.
Proof. intros H. unfold Ptrofs.of_ints. rewrite Int.signed_repr by exact H. reflexivity. Qed.
Lemma ptrofs_of_intu_repr z : 0 <= z <= Int.max_unsigned -> Ptrofs.of_intu (Int.repr z) = Ptrofs.repr z.
Proof. intros H. unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Int.unsigned_repr by exact H. reflexivity. Qed.
Lemma ptrofs_of_int64_repr z : Ptrofs.of_int64 (Int64.repr z) = Ptrofs.repr z.
Proof.
  unfold Ptrofs.of_int64. apply Ptrofs.eqm_samerepr.
  unfold Ptrofs.eqm. rewrite Ptrofs.modulus_eq64 by reflexivity.
  apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.
Lemma ptrofs_to_int64_repr z : Ptrofs.to_int64 (Ptrofs.repr z) = Int64.repr z.
Proof.
  unfold Ptrofs.to_int64. apply Int64.eqm_samerepr.
  unfold Int64.eqm. rewrite <- Ptrofs.modulus_eq64 by reflexivity.
  apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.
Lemma int_signed_repr_c z : Int.min_signed <= z <= Int.max_signed -> Int.signed (Int.repr z) = z.
Proof. apply Int.signed_repr. Qed.
Lemma int_unsigned_repr_c z : 0 <= z <= Int.max_unsigned -> Int.unsigned (Int.repr z) = z.
Proof. apply Int.unsigned_repr. Qed.
Lemma long_unsigned_repr_c z : 0 <= z <= Int64.max_unsigned -> Int64.unsigned (Int64.repr z) = z.
Proof. apply Int64.unsigned_repr. Qed.
Lemma ptrofs_unsigned_repr_c z : 0 <= z <= Ptrofs.max_unsigned -> Ptrofs.unsigned (Ptrofs.repr z) = z.
Proof. apply Ptrofs.unsigned_repr. Qed.

Lemma ptrofs_ltu_repr a b : 0 <= a <= Ptrofs.max_unsigned -> 0 <= b <= Ptrofs.max_unsigned ->
  Ptrofs.ltu (Ptrofs.repr a) (Ptrofs.repr b) = (a <? b).
Proof.
  intros Ha Hb. unfold Ptrofs.ltu. rewrite !Ptrofs.unsigned_repr by assumption.
  destruct (zlt a b); symmetry; [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
Qed.
Lemma ptrofs_eq_repr a b : 0 <= a <= Ptrofs.max_unsigned -> 0 <= b <= Ptrofs.max_unsigned ->
  Ptrofs.eq (Ptrofs.repr a) (Ptrofs.repr b) = (a =? b).
Proof.
  intros Ha Hb. unfold Ptrofs.eq. rewrite !Ptrofs.unsigned_repr by assumption.
  destruct (zeq a b); symmetry; [apply Z.eqb_eq|apply Z.eqb_neq]; lia.
Qed.
Lemma int_eq_repr a b : 0 <= a <= Int.max_unsigned -> 0 <= b <= Int.max_unsigned ->
  Int.eq (Int.repr a) (Int.repr b) = (a =? b).
Proof.
  intros Ha Hb. unfold Int.eq. rewrite !Int.unsigned_repr by assumption.
  destruct (zeq a b); symmetry; [apply Z.eqb_eq|apply Z.eqb_neq]; lia.
Qed.
Lemma int_ltu_repr a b : 0 <= a <= Int.max_unsigned -> 0 <= b <= Int.max_unsigned ->
  Int.ltu (Int.repr a) (Int.repr b) = (a <? b).
Proof.
  intros Ha Hb. unfold Int.ltu. rewrite !Int.unsigned_repr by assumption.
  destruct (zlt a b); symmetry; [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
Qed.
Lemma int_lt_repr a b : Int.min_signed <= a <= Int.max_signed -> Int.min_signed <= b <= Int.max_signed ->
  Int.lt (Int.repr a) (Int.repr b) = (a <? b).
Proof.
  intros Ha Hb. unfold Int.lt. rewrite !Int.signed_repr by assumption.
  destruct (zlt a b); symmetry; [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
Qed.
Lemma long_eq_repr a b : 0 <= a <= Int64.max_unsigned -> 0 <= b <= Int64.max_unsigned ->
  Int64.eq (Int64.repr a) (Int64.repr b) = (a =? b).
Proof.
  intros Ha Hb. unfold Int64.eq. rewrite !Int64.unsigned_repr by assumption.
  destruct (zeq a b); symmetry; [apply Z.eqb_eq|apply Z.eqb_neq]; lia.
Qed.
Lemma long_ltu_repr a b : 0 <= a <= Int64.max_unsigned -> 0 <= b <= Int64.max_unsigned ->
  Int64.ltu (Int64.repr a) (Int64.repr b) = (a <? b).
Proof.
  intros Ha Hb. unfold Int64.ltu. rewrite !Int64.unsigned_repr by assumption.
  destruct (zlt a b); symmetry; [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
Qed.

(** ** Pointer comparisons (same block, both in bounds or one past) *)

Lemma cmp_ptr_same m c b o1 o2 :
  Mem.weak_valid_pointer m b (Ptrofs.unsigned o1) = true ->
  Mem.weak_valid_pointer m b (Ptrofs.unsigned o2) = true ->
  cmp_ptr m c (Vptr b o1) (Vptr b o2) = Some (Val.of_bool (Ptrofs.cmpu c o1 o2)).
Proof.
  intros H1 H2. unfold cmp_ptr. simpl. unfold Mem.weak_valid_pointer in H1, H2.
  rewrite dec_eq_true, H1, H2. reflexivity.
Qed.

Lemma cmp_ptr_null m c b o :
  Mem.weak_valid_pointer m b (Ptrofs.unsigned o) = true -> c = Cne \/ c = Ceq ->
  cmp_ptr m c (Vptr b o) (Vlong Int64.zero) = Some (Val.of_bool (match c with Ceq => false | _ => true end)).
Proof.
  intros H1 Hc. unfold cmp_ptr. simpl. unfold Mem.weak_valid_pointer in H1. rewrite H1. simpl.
  destruct Hc as [-> | ->]; reflexivity.
Qed.

Lemma cmp_null_ptr64 m c b o :
  Mem.weak_valid_pointer m b (Ptrofs.unsigned o) = true -> c = Cne \/ c = Ceq ->
  (if Archi.ptr64 then Val.cmplu_bool (Mem.valid_pointer m) c (Vptr b o) (Vlong (Int64.repr 0))
   else Val.cmpu_bool (Mem.valid_pointer m) c (Vptr b o) (Vlong (Int64.repr 0)))
  = Some (match c with Ceq => false | _ => true end).
Proof.
  intros H1 Hc. simpl. unfold Mem.weak_valid_pointer in H1. rewrite H1. simpl.
  destruct Hc as [-> | ->]; reflexivity.
Qed.

(** ** Lookups *)

Ltac lookup_temp :=
  match goal with
  | H : temps ?le _ |- ?le ! _ = Some _ => eapply (temps_get _ _ _ _ H); reflexivity
  end.

Lemma vars_get e V id x : vars e V -> assoc id V = Some x -> e ! id = Some x.
Proof. intros H. apply H. Qed.

Ltac lookup_var :=
  match goal with
  | H : vars ?e _ |- ?e ! _ = Some _ => eapply (vars_get _ _ _ _ H); reflexivity
  end.

Ltac lookup_novar :=
  match goal with
  | H : novar ?e _ |- ?e ! _ = None => apply H; simpl; tauto
  end.

(** ** Numeric side conditions *)

Lemma int_max_unsigned_eq : Int.max_unsigned = 4294967295. Proof. reflexivity. Qed.
Lemma int_max_signed_eq : Int.max_signed = 2147483647. Proof. reflexivity. Qed.
Lemma int_min_signed_eq : Int.min_signed = -2147483648. Proof. reflexivity. Qed.
Lemma long_max_unsigned_eq : Int64.max_unsigned = 18446744073709551615. Proof. reflexivity. Qed.
Lemma long_max_signed_eq : Int64.max_signed = 9223372036854775807. Proof. reflexivity. Qed.
Lemma long_min_signed_eq : Int64.min_signed = -9223372036854775808. Proof. reflexivity. Qed.
Lemma ptrofs_max_unsigned_eq : Ptrofs.max_unsigned = 18446744073709551615. Proof. reflexivity. Qed.
Lemma ptrofs_modulus_eq : Ptrofs.modulus = 18446744073709551616. Proof. reflexivity. Qed.

Ltac mod_facts :=
  repeat match goal with
  | |- context [?a mod ?c] =>
      lazymatch goal with
      | _ : 0 <= a mod c < c |- _ => fail
      | _ => pose proof (Z.mod_pos_bound a c ltac:(lia))
      end
  end.

Ltac rng := mod_facts; rewrite ?int_max_unsigned_eq, ?int_max_signed_eq, ?int_min_signed_eq, ?long_max_unsigned_eq,
  ?long_max_signed_eq, ?long_min_signed_eq, ?ptrofs_max_unsigned_eq, ?ptrofs_modulus_eq in *; lia.

(** ** Normalizing values *)

Lemma of_bool_vint (c : bool) : Val.of_bool c = Vint (if c then Int.one else Int.zero).
Proof. destruct c; reflexivity. Qed.
Lemma int_eq_bool_zero (c : bool) : Int.eq (if c then Int.one else Int.zero) Int.zero = negb c.
Proof. destruct c; reflexivity. Qed.
Lemma negb_negb' (c : bool) : negb (negb c) = c. Proof. destruct c; reflexivity. Qed.
Lemma ptrofs_cmpu_lt a b : Ptrofs.cmpu Clt a b = Ptrofs.ltu a b. Proof. reflexivity. Qed.
Lemma ptrofs_cmpu_ge a b : Ptrofs.cmpu Cge a b = negb (Ptrofs.ltu a b). Proof. reflexivity. Qed.
Lemma ptrofs_cmpu_le a b : Ptrofs.cmpu Cle a b = negb (Ptrofs.ltu b a). Proof. reflexivity. Qed.
Lemma ptrofs_cmpu_gt a b : Ptrofs.cmpu Cgt a b = Ptrofs.ltu b a. Proof. reflexivity. Qed.
Lemma ptrofs_cmpu_eq a b : Ptrofs.cmpu Ceq a b = Ptrofs.eq a b. Proof. reflexivity. Qed.
Lemma ptrofs_cmpu_ne a b : Ptrofs.cmpu Cne a b = negb (Ptrofs.eq a b). Proof. reflexivity. Qed.
Lemma int_cmp_ne a b : Int.cmp Cne a b = negb (Int.eq a b). Proof. reflexivity. Qed.
Lemma int_cmp_eq a b : Int.cmp Ceq a b = Int.eq a b. Proof. reflexivity. Qed.
Lemma int_cmpu_ne a b : Int.cmpu Cne a b = negb (Int.eq a b). Proof. reflexivity. Qed.
Lemma int_cmpu_eq a b : Int.cmpu Ceq a b = Int.eq a b. Proof. reflexivity. Qed.
Lemma int_cmpu_lt a b : Int.cmpu Clt a b = Int.ltu a b. Proof. reflexivity. Qed.
Lemma int_cmpu_ge a b : Int.cmpu Cge a b = negb (Int.ltu a b). Proof. reflexivity. Qed.
Lemma int_cmpu_le a b : Int.cmpu Cle a b = negb (Int.ltu b a). Proof. reflexivity. Qed.
Lemma int_cmpu_gt a b : Int.cmpu Cgt a b = Int.ltu b a. Proof. reflexivity. Qed.
Lemma int_cmp_lt a b : Int.cmp Clt a b = Int.lt a b. Proof. reflexivity. Qed.
Lemma int_cmp_ge a b : Int.cmp Cge a b = negb (Int.lt a b). Proof. reflexivity. Qed.
Lemma int_cmp_le a b : Int.cmp Cle a b = negb (Int.lt b a). Proof. reflexivity. Qed.
Lemma int_cmp_gt a b : Int.cmp Cgt a b = Int.lt b a. Proof. reflexivity. Qed.
Lemma long_cmpu_ne a b : Int64.cmpu Cne a b = negb (Int64.eq a b). Proof. reflexivity. Qed.
Lemma long_cmpu_eq a b : Int64.cmpu Ceq a b = Int64.eq a b. Proof. reflexivity. Qed.
Lemma long_cmpu_lt a b : Int64.cmpu Clt a b = Int64.ltu a b. Proof. reflexivity. Qed.
Lemma long_cmpu_ge a b : Int64.cmpu Cge a b = negb (Int64.ltu a b). Proof. reflexivity. Qed.
Lemma long_cmpu_le a b : Int64.cmpu Cle a b = negb (Int64.ltu b a). Proof. reflexivity. Qed.
Lemma long_cmpu_gt a b : Int64.cmpu Cgt a b = Int64.ltu b a. Proof. reflexivity. Qed.

Lemma long_of_int_repr z : Int.min_signed <= z <= Int.max_signed -> Int64.repr (Int.signed (Int.repr z)) = Int64.repr z.
Proof. intros H. rewrite Int.signed_repr by exact H. reflexivity. Qed.
Lemma long_of_intu_repr z : 0 <= z <= Int.max_unsigned -> Int64.repr (Int.unsigned (Int.repr z)) = Int64.repr z.
Proof. intros H. rewrite Int.unsigned_repr by exact H. reflexivity. Qed.
Lemma ptrofs_mul_1 a : Ptrofs.mul (Ptrofs.repr 1) a = a.
Proof. rewrite Ptrofs.mul_commut. apply Ptrofs.mul_one. Qed.

Lemma int_zero_ext8_repr z : 0 <= z < 256 -> Int.zero_ext 8 (Int.repr z) = Int.repr z.
Proof.
  intros H. unfold Int.zero_ext. rewrite Int.unsigned_repr by rng.
  rewrite Zbits.Zzero_ext_mod by lia. rewrite Z.mod_small; [reflexivity|].
  change (two_p 8) with 256. lia.
Qed.

(** One normalization pass on a hypothesis.  Side conditions on constants
    are decided by [rng]; those on symbolic values by the context. *)
Ltac vnorm_in H :=
  repeat (first
    [ rewrite ptrofs_mul_1 in H
    | rewrite ptrofs_add_repr in H | rewrite ptrofs_sub_repr in H | rewrite ptrofs_mul_repr in H
    | rewrite int_add_repr in H | rewrite int_sub_repr in H
    | rewrite long_add_repr in H | rewrite long_sub_repr in H
    | rewrite ptrofs_of_int64_repr in H | rewrite ptrofs_to_int64_repr in H
    | rewrite ptrofs_of_ints_repr in H by rng | rewrite ptrofs_of_intu_repr in H by rng
    | rewrite long_of_int_repr in H by rng | rewrite long_of_intu_repr in H by rng
    | rewrite of_bool_vint in H | rewrite int_eq_bool_zero in H | rewrite negb_negb' in H
    | rewrite ptrofs_cmpu_lt in H | rewrite ptrofs_cmpu_ge in H | rewrite ptrofs_cmpu_le in H
    | rewrite ptrofs_cmpu_gt in H | rewrite ptrofs_cmpu_eq in H | rewrite ptrofs_cmpu_ne in H
    | rewrite int_cmp_ne in H | rewrite int_cmp_eq in H | rewrite int_cmpu_ne in H | rewrite int_cmpu_eq in H
    | rewrite int_cmpu_lt in H | rewrite int_cmpu_ge in H | rewrite int_cmpu_le in H | rewrite int_cmpu_gt in H
    | rewrite int_cmp_lt in H | rewrite int_cmp_ge in H | rewrite int_cmp_le in H | rewrite int_cmp_gt in H
    | rewrite long_cmpu_ne in H | rewrite long_cmpu_eq in H | rewrite long_cmpu_lt in H
    | rewrite long_cmpu_ge in H | rewrite long_cmpu_le in H | rewrite long_cmpu_gt in H
    | rewrite ptrofs_ltu_repr in H by rng | rewrite ptrofs_eq_repr in H by rng
    | rewrite int_eq_repr in H by rng | rewrite int_ltu_repr in H by rng | rewrite int_lt_repr in H by rng
    | rewrite long_eq_repr in H by rng | rewrite long_ltu_repr in H by rng
    | rewrite int_zero_ext8_repr in H by rng ]).

(** ** Expressions *)

Definition field_ofs (sid fid : ident) : res (Z * bitfield) :=
  match (genv_cenv ge) ! sid with Some co => field_offset ge fid (co_members co) | None => Error nil end.
Definition ufield_ofs (sid fid : ident) : res (Z * bitfield) :=
  match (genv_cenv ge) ! sid with Some co => union_field_offset ge fid (co_members co) | None => Error nil end.

Lemma eval_Efield_struct_off e le m a fid ty b ofs sid att delta :
  eval_expr ge e le m a (Vptr b ofs) -> typeof a = Tstruct sid att ->
  field_ofs sid fid = OK (delta, Full) ->
  eval_lvalue ge e le m (Efield a fid ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) Full.
Proof.
  intros H1 H2. unfold field_ofs.
  case_eq ((genv_cenv ge) ! sid); [intros co E H3 | intros _ H3; discriminate H3].
  exact (eval_Efield_struct ge e le m a fid ty b ofs sid co att delta Full H1 H2 E H3).
Qed.

Lemma eval_Efield_union_off e le m a fid ty b ofs sid att delta :
  eval_expr ge e le m a (Vptr b ofs) -> typeof a = Tunion sid att ->
  ufield_ofs sid fid = OK (delta, Full) ->
  eval_lvalue ge e le m (Efield a fid ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) Full.
Proof.
  intros H1 H2. unfold ufield_ofs.
  case_eq ((genv_cenv ge) ! sid); [intros co E H3 | intros _ H3; discriminate H3].
  exact (eval_Efield_union ge e le m a fid ty b ofs sid co att delta Full H1 H2 E H3).
Qed.

Ltac solve_load := fail "solve_load: no rule".
Ltac vnorm_hook := idtac.

Ltac binop :=
  vnorm_hook; csimpl;
  lazymatch goal with
  | |- cmp_ptr _ _ (Vptr _ _) (Vptr _ _) = Some _ =>
      rewrite cmp_ptr_same; [reflexivity|solve_wvalid|solve_wvalid]
  | |- cmp_ptr _ _ (Vptr _ _) (Vlong (Int64.repr 0)) = Some _ =>
      change (Int64.repr 0) with Int64.zero; rewrite cmp_ptr_null; [reflexivity|solve_wvalid|tauto]
  | |- cmp_ptr _ _ (Vptr _ _) (Vlong Int64.zero) = Some _ =>
      rewrite cmp_ptr_null; [reflexivity|solve_wvalid|tauto]
  | |- match (if Archi.ptr64 then Val.cmplu_bool _ _ (Vptr _ _) (Vlong (Int64.repr 0)) else _) with _ => _ end = Some _ =>
      rewrite cmp_null_ptr64; [reflexivity|solve_wvalid|tauto]
  | |- _ => first [reflexivity | vnorm_hook; reflexivity]
  end
with solve_wvalid := fail "solve_wvalid: no rule".

Ltac castt := vnorm_hook; csimpl; reflexivity.
Ltac unopt := vnorm_hook; csimpl; reflexivity.

Ltac deref :=
  first
    [ apply deref_loc_reference; reflexivity
    | apply deref_loc_copy; reflexivity
    | eapply deref_loc_value; [reflexivity|solve_loadv] ]
with solve_loadv := fail "solve_loadv: no rule".

Ltac ev :=
  lazymatch goal with
  | |- eval_expr _ _ _ _ (Econst_int _ _) _ => apply eval_Econst_int
  | |- eval_expr _ _ _ _ (Econst_long _ _) _ => apply eval_Econst_long
  | |- eval_expr _ _ _ _ (Etempvar _ _) _ => apply eval_Etempvar; lookup_temp
  | |- eval_expr _ _ _ _ (Ebinop _ _ _ _) _ => eapply eval_Ebinop; [ev|ev|binop]
  | |- eval_expr _ _ _ _ (Eunop _ _ _) _ => eapply eval_Eunop; [ev|unopt]
  | |- eval_expr _ _ _ _ (Ecast _ _) _ => eapply eval_Ecast; [ev|castt]
  | |- eval_expr _ _ _ _ (Eaddrof _ _) _ => eapply eval_Eaddrof; evl
  | |- eval_expr _ _ _ _ (Esizeof _ _) _ => apply eval_Esizeof
  | |- eval_expr _ _ _ _ _ _ => eapply eval_Elvalue; [evl|deref]
  end
with evl :=
  lazymatch goal with
  | |- eval_lvalue _ ?e _ _ (Evar ?id _) _ _ _ =>
      let r := eval vm_compute in (e ! id) in
      lazymatch r with
      | Some _ => eapply eval_Evar_local; reflexivity
      | None =>
          let g := eval vm_compute in (Genv.find_symbol ge id) in
          lazymatch g with
          | Some ?bl => eapply (eval_Evar_global _ _ _ _ _ bl); [reflexivity|vm_compute; reflexivity]
          end
      end
  | |- eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ => eapply eval_Ederef; ev
  | |- eval_lvalue _ _ _ _ (Efield ?a ?fid _) _ _ _ =>
      let ta := eval cbv [typeof] in (typeof a) in
      lazymatch ta with
      | Tstruct ?sid _ =>
          let r := eval vm_compute in (field_ofs sid fid) in
          let E := fresh in
          assert (E : field_ofs sid fid = r) by (vm_compute; reflexivity);
          eapply eval_Efield_struct_off; [ev|reflexivity|exact E]
      | Tunion ?sid _ =>
          let r := eval vm_compute in (ufield_ofs sid fid) in
          let E := fresh in
          assert (E : ufield_ofs sid fid = r) by (vm_compute; reflexivity);
          eapply eval_Efield_union_off; [ev|reflexivity|exact E]
      end
  end.

Ltac evlist :=
  lazymatch goal with
  | |- eval_exprlist _ _ _ _ nil _ _ => apply eval_Enil
  | |- eval_exprlist _ _ _ _ (_ :: _) _ _ => eapply eval_Econs; [ev|castt|evlist]
  end.

(** ** Function entry *)

Ltac allocs m vars e kont :=
  lazymatch vars with
  | nil => kont e m
  | (?id, ?ty) :: ?rest =>
      let sz := eval vm_compute in (sizeof ge ty) in
      let A := fresh "A" in let m1 := fresh "m" in let b1 := fresh "b" in
      destruct (Mem.alloc m 0 sz) as [m1 b1] eqn:A;
      allocs m1 rest (PTree.set id (b1, ty) e) kont
  end.

Lemma alloc_variables_step e m id ty vars m1 b1 e2 m2 sz :
  sz = sizeof ge ty -> Mem.alloc m 0 sz = (m1, b1) ->
  alloc_variables ge (PTree.set id (b1, ty) e) m1 vars e2 m2 ->
  alloc_variables ge e m ((id, ty) :: vars) e2 m2.
Proof. intros -> H1 H2. econstructor; eauto. Qed.

Ltac solve_allocs :=
  try lazymatch goal with
  | |- alloc_variables _ _ _ (fn_vars ?f) _ _ =>
      let vs := eval cbv [f fn_vars] in (fn_vars f) in change (fn_vars f) with vs
  end;
  lazymatch goal with
  | |- alloc_variables _ _ _ nil _ _ => apply alloc_variables_nil
  | |- alloc_variables _ _ _ (_ :: _) _ _ =>
      eapply alloc_variables_step; [vm_compute; reflexivity|eassumption|solve_allocs]
  end.

Lemma norepet_check (l : list ident) :
  (if list_norepet_dec peq l then true else false) = true -> list_norepet l.
Proof. destruct (list_norepet_dec peq l); [auto|discriminate]. Qed.

Lemma disjoint_check (l1 l2 : list ident) :
  forallb (fun x => negb (existsb (Pos.eqb x) l2)) l1 = true -> list_disjoint l1 l2.
Proof.
  intros H x y Hx Hy E. subst y. rewrite forallb_forall in H. specialize (H x Hx).
  apply negb_true_iff in H. assert (existsb (Pos.eqb x) l2 = true).
  { apply existsb_exists. exists x. split; [exact Hy|apply Pos.eqb_refl]. }
  congruence.
Qed.

Ltac enter :=
  lazymatch goal with
  | |- reaches (Callstate (Internal ?f) ?args ?k ?m) _ =>
      let vs := eval cbv [f fn_vars] in (fn_vars f) in
      allocs m vs (PTree.empty (block * type)) ltac:(fun e m' =>
            eapply (r_entry f args k m e _ m');
            [ constructor;
              [ vm_compute; repeat constructor; simpl; intuition discriminate
              | vm_compute; repeat constructor; simpl; intuition discriminate
              | vm_compute; intros ? ? H1 H2; simpl in H1, H2; intuition subst; discriminate
              | solve_allocs
              | reflexivity ]
            | ])
  end.
