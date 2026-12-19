(** * Symbolic execution: the tactics

    [step] takes one statement of the goal [reaches (State ...) P].  The
    state is described by [temps le L] (temporaries) and [minv m0 fpw R m]
    (memory), plus facts [m0 |= X] about the caller's memory that the
    function does not write.  Expressions are evaluated by [ev]; values
    are put in normal form by [vnorm]. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

(** ** More normal forms *)

Lemma load_result_long x : Val.load_result Mint64 (Vlong x) = Vlong x. Proof. reflexivity. Qed.
Lemma load_result_ptr b o : Val.load_result Mint64 (Vptr b o) = Vptr b o. Proof. reflexivity. Qed.
Lemma load_result_int x : Val.load_result Mint32 (Vint x) = Vint x. Proof. reflexivity. Qed.
Lemma load_result_u8 x : Val.load_result Mint8unsigned (Vint x) = Vint (Int.zero_ext 8 x). Proof. reflexivity. Qed.
Lemma load_result_s8 x : Val.load_result Mint8signed (Vint x) = Vint (Int.sign_ext 8 x). Proof. reflexivity. Qed.

(** Facts on the 256 values of a byte, checked by computation. *)
Fixpoint zall (P : Z -> bool) (n : nat) : bool :=
  match n with O => true | S n' => P (Z.of_nat n') && zall P n' end.

Lemma zall_ok P n : zall P n = true -> forall u, 0 <= u < Z.of_nat n -> P u = true.
Proof.
  induction n as [|n IH]; intros H u Hu; simpl in *; [lia|].
  apply andb_true_iff in H. destruct H as [H1 H2].
  destruct (Z.eq_dec u (Z.of_nat n)) as [->|E]; [exact H1|apply IH; [exact H2|lia]].
Qed.

Definition sbyte (u : Z) : Z := if u <? 128 then u else u - 256.

Lemma sign_ext_byte u : 0 <= u < 256 -> Int.sign_ext 8 (Int.repr u) = Int.repr (sbyte u).
Proof.
  intros Hu. apply Int.same_if_eq.
  apply (zall_ok (fun u => Int.eq (Int.sign_ext 8 (Int.repr u)) (Int.repr (sbyte u))) 256); [|exact Hu].
  vm_compute. reflexivity.
Qed.

Lemma byte_signed_sbyte x : Byte.signed x = sbyte (Byte.unsigned x).
Proof.
  unfold Byte.signed, sbyte. change Byte.half_modulus with 128. change Byte.modulus with 256.
  destruct (zlt _ _) as [H|H]; destruct (Z.ltb_spec (Byte.unsigned x) 128); lia.
Qed.

Lemma decode_int_single x : decode_int [x] = Byte.unsigned x.
Proof. unfold decode_int, rev_if_be. destruct Archi.big_endian; simpl; lia. Qed.

Lemma decode_s8 x : decode_val Mint8signed [Byte x] = Vint (Int.repr (Byte.signed x)).
Proof.
  unfold decode_val. simpl. rewrite decode_int_single. f_equal.
  rewrite byte_signed_sbyte. apply sign_ext_byte. pose proof (Byte.unsigned_range x). change Byte.modulus with 256 in *. lia.
Qed.

Lemma decode_u8 x : decode_val Mint8unsigned [Byte x] = Vint (Int.repr (Byte.unsigned x)).
Proof.
  unfold decode_val. simpl. rewrite decode_int_single. f_equal.
  unfold Int.zero_ext. rewrite Int.unsigned_repr by (pose proof (Byte.unsigned_range x); change Byte.modulus with 256 in *; rng).
  rewrite Zbits.Zzero_ext_mod by lia. rewrite Z.mod_small; [reflexivity|].
  pose proof (Byte.unsigned_range x). change Byte.modulus with 256 in *. change (two_p 8) with 256. lia.
Qed.

Lemma int_eq_repr_s a b : Int.min_signed <= a <= Int.max_signed -> Int.min_signed <= b <= Int.max_signed ->
  Int.eq (Int.repr a) (Int.repr b) = (a =? b).
Proof.
  intros Ha Hb. destruct (Z.eqb_spec a b) as [->|E]; [apply Int.eq_true|].
  apply Int.eq_false. intros H. apply E. rewrite <- (Int.signed_repr a Ha), <- (Int.signed_repr b Hb), H. reflexivity.
Qed.

Lemma zero_ext8_signed x : Int.zero_ext 8 (Int.repr (Byte.signed x)) = Int.repr (Byte.unsigned x).
Proof.
  rewrite byte_signed_sbyte. pose proof (Byte.unsigned_range x). change Byte.modulus with 256 in *.
  apply Int.same_if_eq.
  apply (zall_ok (fun u => Int.eq (Int.zero_ext 8 (Int.repr (sbyte u))) (Int.repr u)) 256); [vm_compute; reflexivity|lia].
Qed.

Lemma byte_unsigned_repr_c z : 0 <= z <= 255 -> Byte.unsigned (Byte.repr z) = z.
Proof. intros H. apply Byte.unsigned_repr. change Byte.max_unsigned with 255. lia. Qed.
Lemma byte_signed_repr_c z : -128 <= z <= 127 -> Byte.signed (Byte.repr z) = z.
Proof. intros H. apply Byte.signed_repr. change Byte.min_signed with (-128). change Byte.max_signed with 127. lia. Qed.

Lemma call_cont_is k : is_call_cont k -> call_cont k = k.
Proof. destruct k; simpl; tauto. Qed.

Lemma ptrofs_zero_repr : Ptrofs.zero = Ptrofs.repr 0. Proof. reflexivity. Qed.
Lemma int_zero_repr : Int.zero = Int.repr 0. Proof. reflexivity. Qed.
Lemma int_one_repr : Int.one = Int.repr 1. Proof. reflexivity. Qed.
Lemma long_zero_repr : Int64.zero = Int64.repr 0. Proof. reflexivity. Qed.
Lemma long_one_repr : Int64.one = Int64.repr 1. Proof. reflexivity. Qed.
Lemma if_negb_int c : (if negb c then Int.zero else Int.one) = (if c then Int.one else Int.zero).
Proof. destruct c; reflexivity. Qed.
Lemma int_eq_repr_zero a : 0 <= a <= Int.max_unsigned -> Int.eq (Int.repr a) Int.zero = (a =? 0).
Proof.
  intros Ha. destruct (Z.eqb_spec a 0) as [->|E]; [reflexivity|].
  apply Int.eq_false. intros H. apply E.
  assert (Int.unsigned (Int.repr a) = a) by (apply Int.unsigned_repr; lia).
  rewrite H in *. change (Int.unsigned Int.zero) with 0 in *. lia.
Qed.
Lemma int_eq_repr_zero_s a : Int.min_signed <= a <= Int.max_signed -> Int.eq (Int.repr a) Int.zero = (a =? 0).
Proof.
  intros Ha. destruct (Z.eqb_spec a 0) as [->|E]; [reflexivity|].
  apply Int.eq_false. intros H. apply E.
  assert (Int.signed (Int.repr a) = a) by (apply Int.signed_repr; lia).
  rewrite H in *. change (Int.signed Int.zero) with 0 in *. lia.
Qed.
Lemma long_eq_repr_zero a : 0 <= a <= Int64.max_unsigned -> Int64.eq (Int64.repr a) Int64.zero = (a =? 0).
Proof.
  intros Ha. destruct (Z.eqb_spec a 0) as [->|E]; [reflexivity|].
  apply Int64.eq_false. intros H. apply E.
  assert (Int64.unsigned (Int64.repr a) = a) by (apply Int64.unsigned_repr; lia).
  rewrite H in *. change (Int64.unsigned Int64.zero) with 0 in *. lia.
Qed.

Lemma zadd_0_r' a : a + 0 = a. Proof. lia. Qed.
Lemma int_zero_ext8_mod z : Int.zero_ext 8 (Int.repr z) = Int.repr (z mod 256).
Proof.
  unfold Int.zero_ext. rewrite Zbits.Zzero_ext_mod by lia. change (two_p 8) with 256.
  rewrite Int.unsigned_repr_eq. f_equal. change Int.modulus with (256 * 16777216).
  rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z_mod_plus_full. apply Z.mod_mod; lia.
Qed.
Lemma int_eq_bool_zero_rev (c : bool) : Int.eq (if c then Int.zero else Int.one) Int.zero = c.
Proof. destruct c; reflexivity. Qed.
Lemma zsub_add_add a b c : a + b - (a + c) = b - c. Proof. lia. Qed.
Lemma int_eq_one_zero : Int.eq Int.one Int.zero = false. Proof. reflexivity. Qed.
Lemma int_eq_zero_zero : Int.eq Int.zero Int.zero = true. Proof. reflexivity. Qed.
Lemma negb_true' : negb true = false. Proof. reflexivity. Qed.
Lemma negb_false' : negb false = true. Proof. reflexivity. Qed.

(** Pointer difference within one block, element size 1. *)
Lemma eq_block_refl {A} (b : block) (x y : A) : (if eq_block b b then x else y) = x.
Proof. rewrite dec_eq_true. reflexivity. Qed.
Lemma zle_1_maxs : proj_sumbool (zle 1 Ptrofs.max_signed) = true. Proof. reflexivity. Qed.
Lemma zlt_0_1_maxs : zlt 0 1 && zle 1 Ptrofs.max_signed = true. Proof. reflexivity. Qed.
Lemma ptrofs_divs_1 o : Ptrofs.divs o (Ptrofs.repr 1) = o.
Proof. change (Ptrofs.repr 1) with Ptrofs.one. apply Ptrofs.divs_one. reflexivity. Qed.
Lemma vptrofs_repr z : Vptrofs (Ptrofs.repr z) = Vlong (Int64.repr z).
Proof. unfold Vptrofs. simpl. rewrite ptrofs_to_int64_repr. reflexivity. Qed.
Lemma int_repr_long_unsigned z : Int.repr (Int64.unsigned (Int64.repr z)) = Int.repr z.
Proof.
  apply Int.eqm_samerepr. unfold Int.eqm.
  apply Zbits.eqmod_divides with Int64.modulus.
  - apply Zbits.eqmod_sym. exact (Int64.eqm_unsigned_repr z).
  - exists (two_p 32). reflexivity.
Qed.
Lemma ptrofs_add_assoc_repr o a b : Ptrofs.repr (o + a + b) = Ptrofs.repr (o + (a + b)). Proof. f_equal; lia. Qed.

Lemma nth_error_map_Byte (s : list byte) n : (n < length s)%nat ->
  nth_error (map Byte s) n = Some (Byte (nth n s Byte.zero)).
Proof.
  revert n. induction s as [|a s IH]; intros [|n] Hn; simpl in *; try lia; [reflexivity|].
  apply IH. lia.
Qed.

Lemma mb_weak_valid m p b o L z :
  m |= mb p b o L -> perm_order p Nonempty -> o <= z <= o + Z.of_nat (length L) -> (0 < length L)%nat ->
  Mem.weak_valid_pointer m b z = true.
Proof. intros (_ & _ & H) Hp Hz Hl. eapply rgp_weak_valid; eassumption. Qed.

Lemma byte_ranges x : -128 <= Byte.signed x <= 127 /\ 0 <= Byte.unsigned x <= 255.
Proof.
  pose proof (Byte.signed_range x). pose proof (Byte.unsigned_range x).
  change Byte.min_signed with (-128) in *. change Byte.max_signed with 127 in *.
  change Byte.modulus with 256 in *. lia.
Qed.

Lemma fresh_ne m0 p b' o l b :
  m0 |= mb p b' o l -> (0 < length l)%nat -> ~ Mem.valid_block m0 b -> b' <> b.
Proof.
  intros H Hl Hv E. subst. apply Hv. eapply (m_valid _ m0 b o H). simpl. split; [reflexivity|lia].
Qed.

Lemma seps_nth_disj m R i j p b o l p' b' o' l' :
  m |= seps R -> nth_error R i = Some (mb p b o l) -> nth_error R j = Some (mb p' b' o' l') -> i <> j ->
  b <> b' \/ o + Z.of_nat (length l) <= o' \/ o' + Z.of_nat (length l') <= o \/ l = [] \/ l' = [].
Proof.
  revert i j. induction R as [|X R IH]; intros [|i] [|j] Hm Hi Hj Hij; simpl in *; try discriminate; try lia.
  - inversion Hi; subst. destruct Hm as (_ & Hm & D).
    destruct (peq b b') as [<-|Hb]; [|left; exact Hb].
    destruct l as [|x l]; [right; right; right; left; reflexivity|].
    destruct l' as [|x' l']; [right; right; right; right; reflexivity|].
    destruct (zle (o + Z.of_nat (length (x :: l))) o') as [H|H]; [right; left; exact H|].
    destruct (zle (o' + Z.of_nat (length (x' :: l'))) o) as [H'|H']; [right; right; left; exact H'|].
    exfalso. pose proof (seps_nth _ _ _ _ Hm Hj) as Hj'.
    apply (D b (Z.max o o')); simpl; [split; [reflexivity|simpl in *; lia]|].
    eapply seps_nth_fp; [exact Hj|simpl; split; [reflexivity|simpl in *; lia]].
  - inversion Hj; subst. destruct Hm as (_ & Hm & D).
    destruct (peq b b') as [<-|Hb]; [|left; exact Hb].
    destruct l as [|x l]; [right; right; right; left; reflexivity|].
    destruct l' as [|x' l']; [right; right; right; right; reflexivity|].
    destruct (zle (o + Z.of_nat (length (x :: l))) o') as [H|H]; [right; left; exact H|].
    destruct (zle (o' + Z.of_nat (length (x' :: l'))) o) as [H'|H']; [right; right; left; exact H'|].
    exfalso. apply (D b (Z.max o o')); simpl; [split; [reflexivity|simpl in *; lia]|].
    eapply seps_nth_fp; [exact Hi|simpl; split; [reflexivity|simpl in *; lia]].
  - eapply IH; [exact (proj1 (proj2 Hm))|exact Hi|exact Hj|lia].
Qed.

(** Numeric side conditions, with the ranges of the bytes in sight. *)
Ltac byte_facts :=
  repeat match goal with
  | |- context [Byte.signed ?x] =>
      lazymatch goal with
      | _ : -128 <= Byte.signed x <= 127 /\ _ |- _ => fail
      | _ => pose proof (byte_ranges x)
      end
  | |- context [Byte.unsigned ?x] =>
      lazymatch goal with
      | _ : -128 <= Byte.signed x <= 127 /\ _ |- _ => fail
      | _ => pose proof (byte_ranges x)
      end
  end.

Ltac zfacts := idtac.
Ltac zrng := byte_facts; zfacts; rng.

(** ** Normalizing values in the goal *)

Ltac is_poslit p :=
  lazymatch p with
  | xH => idtac
  | xO ?q => is_poslit q
  | xI ?q => is_poslit q
  end.
Ltac is_zlit z :=
  lazymatch z with
  | Z0 => idtac
  | Zpos ?p => is_poslit p
  | Zneg ?p => is_poslit p
  end.

Lemma negb_t : negb true = false. Proof. reflexivity. Qed.
Lemma negb_f : negb false = true. Proof. reflexivity. Qed.
Lemma andb_t b : true && b = b. Proof. reflexivity. Qed.
Lemma andb_f b : false && b = false. Proof. reflexivity. Qed.
Lemma orb_t b : true || b = true. Proof. reflexivity. Qed.
Lemma orb_f b : false || b = b. Proof. reflexivity. Qed.

Ltac simpl_lits :=
  repeat match goal with
  | |- context [?a =? ?b] => is_zlit a; is_zlit b;
      let c := eval vm_compute in (a =? b) in change (a =? b) with c
  | |- context [?a <? ?b] => is_zlit a; is_zlit b;
      let c := eval vm_compute in (a <? b) in change (a <? b) with c
  | |- context [?a <=? ?b] => is_zlit a; is_zlit b;
      let c := eval vm_compute in (a <=? b) in change (a <=? b) with c
  | |- context [?a + ?b] => is_zlit a; is_zlit b;
      let c := eval vm_compute in (a + b) in change (a + b) with c
  | |- context [?a - ?b] => is_zlit a; is_zlit b;
      let c := eval vm_compute in (a - b) in change (a - b) with c
  end;
  rewrite ?negb_t, ?negb_f, ?andb_t, ?andb_f, ?orb_t, ?orb_f.

Ltac vnorm :=
  repeat (first
    [ rewrite ptrofs_zero_repr | rewrite if_negb_int
    | rewrite int_eq_repr_zero by zrng | rewrite int_eq_repr_zero_s by zrng | rewrite long_eq_repr_zero by zrng
    | rewrite ptrofs_mul_1
    | rewrite ptrofs_add_repr | rewrite ptrofs_sub_repr | rewrite ptrofs_mul_repr
    | rewrite int_add_repr | rewrite int_sub_repr
    | rewrite long_add_repr | rewrite long_sub_repr
    | rewrite ptrofs_of_int64_repr | rewrite ptrofs_to_int64_repr
    | rewrite ptrofs_of_ints_repr by zrng | rewrite ptrofs_of_intu_repr by zrng
    | rewrite long_of_int_repr by zrng | rewrite long_of_intu_repr by zrng
    | rewrite load_result_long | rewrite load_result_ptr | rewrite load_result_int
    | rewrite load_result_u8 | rewrite load_result_s8
    | rewrite decode_s8 | rewrite decode_u8
    | rewrite of_bool_vint | rewrite int_eq_bool_zero | rewrite negb_negb'
    | rewrite ptrofs_cmpu_lt | rewrite ptrofs_cmpu_ge | rewrite ptrofs_cmpu_le
    | rewrite ptrofs_cmpu_gt | rewrite ptrofs_cmpu_eq | rewrite ptrofs_cmpu_ne
    | rewrite int_cmp_ne | rewrite int_cmp_eq | rewrite int_cmpu_ne | rewrite int_cmpu_eq
    | rewrite int_cmpu_lt | rewrite int_cmpu_ge | rewrite int_cmpu_le | rewrite int_cmpu_gt
    | rewrite int_cmp_lt | rewrite int_cmp_ge | rewrite int_cmp_le | rewrite int_cmp_gt
    | rewrite long_cmpu_ne | rewrite long_cmpu_eq | rewrite long_cmpu_lt
    | rewrite long_cmpu_ge | rewrite long_cmpu_le | rewrite long_cmpu_gt
    | rewrite ptrofs_ltu_repr by zrng | rewrite ptrofs_eq_repr by zrng
    | rewrite int_eq_repr by zrng | rewrite int_eq_repr_s by zrng
    | rewrite int_ltu_repr by zrng | rewrite int_lt_repr by zrng
    | rewrite long_eq_repr by zrng | rewrite long_ltu_repr by zrng
    | rewrite zero_ext8_signed
    | rewrite byte_unsigned_repr_c by zrng | rewrite byte_signed_repr_c by zrng
    | rewrite int_zero_ext8_repr by zrng | rewrite int_zero_ext8_mod
    | rewrite ptrofs_add_assoc_repr
    | rewrite zadd_0_r'
    | rewrite zsub_add_add | rewrite int_eq_bool_zero_rev | rewrite Z.sub_diag | rewrite int_eq_one_zero | rewrite int_eq_zero_zero | rewrite negb_true' | rewrite negb_false' | rewrite eq_block_refl | rewrite zle_1_maxs | rewrite zlt_0_1_maxs | rewrite ptrofs_divs_1 | rewrite vptrofs_repr | rewrite int_repr_long_unsigned
    | rewrite int_signed_repr_c by zrng | rewrite int_unsigned_repr_c by zrng
    | rewrite long_unsigned_repr_c by zrng ]); simpl_lits.

Ltac vnorm_hook ::= vnorm.

(** [v = ?v']: put [v] in normal form. *)
Ltac vnorm_eq := vnorm; reflexivity.

(** ** Finding memory *)

Ltac find_mb R b n :=
  lazymatch R with
  | mb ?p b ?o ?l :: _ => constr:((n, mb p b o l))
  | _ :: ?R' => find_mb R' b (S n)
  end.

(** The offset of [z] from the base [o] of a region, a constant. *)
Ltac off_of z o :=
  lazymatch z with
  | (o + ?d)%Z => d
  | o => constr:(0%Z)
  | _ => lazymatch o with 0%Z => z end
  end.

Ltac simpl_ge :=
  repeat match goal with
  | |- context [alignof_blockcopy ?g ?T] =>
      let v := eval vm_compute in (alignof_blockcopy g T) in
      let E := fresh in assert (E : alignof_blockcopy g T = v) by (vm_compute; reflexivity); rewrite E; clear E
  | |- context [Ctypes.sizeof ?g ?T] =>
      let v := eval vm_compute in (Ctypes.sizeof g T) in
      let E := fresh in assert (E : Ctypes.sizeof g T = v) by (vm_compute; reflexivity); rewrite E; clear E
  | E : length (cmv ?c) = ?n |- context [length (cmv ?c)] => is_var c; rewrite E
  | |- context [Z.of_nat ?n] =>
      tryif (match n with context [?x] => is_var x; let T := type of x in lazymatch T with list _ => idtac end end) then fail else
      let v := eval vm_compute in (Z.of_nat n) in
      let E := fresh in assert (E : Z.of_nat n = v) by (vm_compute; reflexivity); rewrite E; clear E
  end; rewrite ?Z.add_0_r.

Ltac solve_align :=
  simpl_ge;
  first
    [ apply Z.divide_1_l
    | apply Z.mod_divide; [discriminate|reflexivity]
    | assumption
    | apply Z.divide_add_r; [assumption|apply Z.mod_divide; [discriminate|reflexivity]]
    | lazymatch goal with H : (?n | ?o) |- (?k | ?o) =>
        apply (Z.divide_trans k n o); [apply Z.mod_divide; [discriminate|reflexivity] | exact H] end
    | lazymatch goal with H : (?n | ?o) |- (?k | ?o + _) =>
        apply Z.divide_add_r;
        [ apply (Z.divide_trans k n o); [apply Z.mod_divide; [discriminate|reflexivity] | exact H]
        | apply Z.mod_divide; [discriminate|reflexivity] ] end ].

(** A fact [m |= X] about block [b] in [m]: from [minv], or carried
    over from the caller's memory. *)
Ltac mb_fact m b HF :=
  first
    [ lazymatch goal with
      | Hm : minv _ _ ?R m |- _ =>
          let r := find_mb R b O in
          lazymatch r with
          | (?i, ?X) => pose proof (minv_get _ _ R m i X Hm eq_refl) as HF
          end
      end
    | lazymatch goal with
      | Hm : minv ?m0 _ _ m, HX : m_pred (mb ?p b ?o ?l) ?m0 |- _ =>
          pose proof (minv_transport _ _ _ m (mb p b o l) Hm HX ltac:(intros; simpl in *; tauto)) as HF
      end ].

Ltac solve_nth :=
  first [ apply nth_error_map_Byte; zrng | reflexivity ].

Ltac solve_loadv ::=
  lazymatch goal with
  | |- Mem.loadv ?ch ?m (Vptr ?b ?ofs) = Some _ =>
      vnorm;
      lazymatch goal with
      | |- Mem.loadv ?ch ?m (Vptr ?b (Ptrofs.repr ?z)) = Some _ =>
          let F := fresh "HF" in
          mb_fact m b F;
          lazymatch type of F with
          | m_pred (mb ?p b ?o (cmv ?cs)) m =>
              let d := off_of z o in
              let kk := eval vm_compute in (Z.to_nat d) in
              replace z with (o + Z.of_nat kk) by (first [reflexivity|simpl; lia]);
              eapply (mb_loadv m p b o cs kk); [exact F|reflexivity|solve_align]
          | m_pred (mb ?p b ?o ?l) m =>
              let j := off_of z o in
              eapply (mb_loadv_byte m p b o l j);
              [ exact F
              | solve_nth
              | zrng
              | first [left; reflexivity|right; reflexivity] ]
          end
      end
  end.

Ltac solve_perm :=
  first [ apply perm_refl | apply perm_F_any | apply perm_W_R | apply perm_any_N | assumption ].

Ltac solve_wvalid ::=
  lazymatch goal with
  | |- Mem.weak_valid_pointer ?m ?b ?z = true =>
      let F := fresh "HF" in
      mb_fact m b F;
      eapply (mb_weak_valid m _ b _ _ z F);
      [ solve_perm
      | vnorm; rewrite ?ptrofs_unsigned_repr_c by (rewrite ?length_map; zrng); rewrite ?length_map; zrng
      | simpl; rewrite ?length_map; zrng ]
  end.

(** ** Statements *)

Ltac rm_l id L :=
  lazymatch L with
  | nil => L
  | (?i, ?v) :: ?L' =>
      let r := rm_l id L' in
      let c := eval vm_compute in (Pos.eqb id i) in
      lazymatch c with true => r | false => constr:((i, v) :: r) end
  end.

Ltac norm_temps H' :=
  lazymatch type of H' with
  | temps ?l ((?id, ?v) :: rm ?id ?L) =>
      let L' := rm_l id L in change (temps l ((id, v) :: L')) in H'
  | _ => idtac
  end.

Ltac new_temps :=
  let le' := fresh "le" in let H' := fresh "HL" in
  intros le' H'; norm_temps H';
  try match goal with
  | HL : temps ?le _ |- _ => tryif constr_eq HL H' then fail else (clear HL; try clear le)
  end.

Ltac new_mem :=
  let m' := fresh "m" in let H' := fresh "Hm" in
  intros m' H'; cbn [set_nth rm_nth app] in H'; cbv [set_nth rm_nth];
  match goal with
  | Hm : minv _ _ _ ?m |- _ => tryif constr_eq Hm H' then fail else (clear Hm; try clear m)
  end.

Ltac find_index :=
  lazymatch goal with
  | |- nth_error ?R ?i = Some (mb _ ?b _ _) =>
      let r := find_mb R b O in
      lazymatch r with (?n, _) => unify i n end; reflexivity
  end.

Ltac solve_ofs :=
  lazymatch goal with
  | |- ?ofs = Ptrofs.repr (?o + Z.of_nat ?kk) =>
      vnorm;
      lazymatch goal with
      | |- Ptrofs.repr ?z = _ =>
          let d := off_of z o in
          let n := eval vm_compute in (Z.to_nat d) in
          unify kk n; f_equal; first [reflexivity|simpl; lia]
      end
  end.

Ltac solve_wr :=
  first [ left; assumption
        | right; simpl_ge; intros; simpl; left; split; [reflexivity|]; simpl_ge; lia
        | right; intros; simpl; left; split; [reflexivity|]; simpl_ge; simpl in *; lia
        | right; intros; simpl; right; left; split; [reflexivity|]; simpl_ge; simpl in *; lia
        | right; intros; simpl in *; lia | right; intros; simpl in *; tauto
        | right; let o := fresh "o" in let Ho := fresh "Ho" in intros o Ho; simpl in Ho;
          lazymatch goal with H : forall o, _ <= o < _ -> ?f ?b o |- ?f ?b _ => apply H; lia end ].

Ltac solve_disj :=
  simpl_ge;
  first
    [ left;
      lazymatch goal with
      | |- ?b' <> ?b =>
          lazymatch goal with
          | HX : m_pred (mb _ b' _ _) ?m0, Hf : ~ Mem.valid_block ?m0 b |- _ =>
              eapply (fresh_ne _ _ _ _ _ _ HX); [first [simpl; lia | vm_compute; lia] | exact Hf]
          end
      end
    | right; left; lia
    | right; right; left; lia
    | right; right; right; lia
    | left;
      lazymatch goal with
      | |- ?b' <> ?b =>
          lazymatch goal with
          | HX : m_pred (mb _ b _ _) ?m0, Hf : ~ Mem.valid_block ?m0 b' |- _ =>
              apply not_eq_sym; eapply (fresh_ne _ _ _ _ _ _ HX); [first [match goal with E : length _ = _ |- _ => rewrite E; lia end | simpl; lia] | exact Hf]
          end
      end ].

Ltac bool_val_tac := vnorm; csimpl; first [reflexivity | rewrite ?Mem.weak_valid_pointer_spec; reflexivity].

Ltac frees_loop :=
  lazymatch goal with
  | |- exists _ _, nth_error _ _ = _ /\ _ =>
      eexists; eexists; split; [find_index|];
      split; [reflexivity|]; split; [vm_compute; reflexivity|]; split; [assumption|];
      new_mem; frees_loop
  | _ => idtac
  end.

Ltac frees_tac :=
  lazymatch goal with
  | |- frees _ _ _ _ (blocks_of_env ge ?e) _ =>
      let bl := eval vm_compute in (blocks_of_env ge e) in
      let E := fresh in
      assert (E : blocks_of_env ge e = bl) by (vm_compute; reflexivity); rewrite E; clear E
  | _ => idtac
  end;
  cbn [frees]; frees_loop.

Ltac step :=
  lazymatch goal with
  | |- reaches (State ?f (if true then ?a else _) ?k ?e ?le ?m) ?P => change (reaches (State f a k e le m) P)
  | |- reaches (State ?f (if false then _ else ?b) ?k ?e ?le ?m) ?P => change (reaches (State f b k e le m) P)
  | |- reaches (State _ (Ssequence _ _) _ _ _ _) _ => apply r_seq
  | |- reaches (State _ Sskip (Kseq _ _) _ _ _) _ => apply r_skip_seq
  | |- reaches (State _ Scontinue (Kseq _ _) _ _ _) _ => apply r_continue_seq
  | |- reaches (State _ Sbreak (Kseq _ _) _ _ _) _ => apply r_break_seq
  | |- reaches (State _ (Slabel _ _) _ _ _ _) _ => apply r_label
  | |- reaches (State _ (Sloop _ _) _ _ _ _) _ => apply r_loop
  | |- reaches (State _ Sskip (Kloop1 _ _ _) _ _ _) _ => apply r_skip_loop1
  | |- reaches (State _ Scontinue (Kloop1 _ _ _) _ _ _) _ => apply r_continue_loop1
  | |- reaches (State _ Sbreak (Kloop1 _ _ _) _ _ _) _ => apply r_break_loop1
  | |- reaches (State _ Sskip (Kloop2 _ _ _) _ _ _) _ => apply r_skip_loop2
  | |- reaches (State _ Sbreak (Kloop2 _ _ _) _ _ _) _ => apply r_break_loop2
  | |- reaches (State _ Sskip (Kswitch _) _ _ _) _ => apply r_skip_switch
  | |- reaches (State _ Sbreak (Kswitch _) _ _ _) _ => apply r_break_switch
  | |- reaches (State _ Scontinue (Kswitch _) _ _ _) _ => apply r_continue_switch
  | |- reaches (State _ (Sset _ _) _ _ ?le _) _ =>
      lazymatch goal with
      | HL : temps le _ |- _ => eapply (r_set_g _ _ _ _ _ _ _ _ _ _ _ HL); [ev | vnorm_eq | new_temps]
      end
  | |- reaches (State _ (Sreturn (Some _)) _ _ _ ?m) _ =>
      lazymatch goal with
      | Hm : minv _ _ _ m |- _ => eapply r_return_g; [ev | csimpl; reflexivity | vnorm_eq | exact Hm | frees_tac]
      end
  | |- reaches (State _ (Sreturn None) _ _ _ ?m) _ =>
      lazymatch goal with
      | Hm : minv _ _ _ m |- _ => eapply r_return0_g; [exact Hm | frees_tac]
      end
  | |- reaches (State _ (Sifthenelse _ _ _) _ _ _ _) _ =>
      eapply r_if_g; [ev | bool_val_tac | vnorm_eq | ]
  | |- reaches (State _ (Sassign _ _) _ _ _ ?m) _ =>
      lazymatch goal with
      | Hm : minv _ _ _ m |- _ =>
          first
            [ eapply r_copy_g;
              [ evl | ev | reflexivity | reflexivity | exact Hm | find_index | solve_perm
              | lazymatch goal with |- m_pred (mb _ ?b _ _) _ => let F := fresh "HF" in mb_fact m b F; exact F end
              | solve_ofs | reflexivity | solve_ofs
              | first [ reflexivity | apply csplit_whole; etransitivity; [eassumption|reflexivity] ]
              | simpl_ge; first [lia | zrng] | solve_align | solve_align
              | solve_disj | solve_wr | new_mem ]
            | eapply r_store_g;
              [ evl | ev | csimpl; reflexivity | vnorm_eq | reflexivity | exact Hm | find_index | solve_perm
              | solve_ofs | reflexivity | solve_align | solve_wr | new_mem ]
            | eapply r_store_byte_g;
              [ evl | ev | csimpl; reflexivity | reflexivity | first [left; reflexivity|right; reflexivity]
              | exact Hm | find_index | solve_perm | vnorm; reflexivity | zrng | solve_wr | new_mem ] ]
      end
  end.

(** ** Function entry *)

Ltac enter_raw :=
  lazymatch goal with
  | |- reaches (Callstate (Internal ?f) ?args ?k ?m) _ =>
      let vs := eval cbv [f fn_vars] in (fn_vars f) in
      allocs m vs (PTree.empty (block * type)) ltac:(fun e m' => eapply (r_entry f args k m e _ m'))
  end;
  [ constructor;
    [ apply norepet_check; vm_compute; reflexivity
    | apply norepet_check; vm_compute; reflexivity
    | apply disjoint_check; vm_compute; reflexivity
    | solve_allocs
    | reflexivity ]
  | ].

(** Case on the condition of an [if] the step left. *)
Ltac split_if :=
  lazymatch goal with
  | |- reaches (State _ (if negb (?a =? ?b) then _ else _) _ _ _ _) _ =>
      destruct (Z.eqb_spec a b); cbn [negb]
  | |- reaches (State _ (if (?a =? ?b) then _ else _) _ _ _ _) _ =>
      destruct (Z.eqb_spec a b)
  | |- reaches (State _ (if negb (?a <? ?b) then _ else _) _ _ _ _) _ =>
      destruct (Z.ltb_spec a b); cbn [negb]
  | |- reaches (State _ (if (?a <? ?b) then _ else _) _ _ _ _) _ =>
      destruct (Z.ltb_spec a b)
  | |- reaches (State _ (if ?c then _ else _) _ _ _ _) _ =>
      let Hc := fresh "Hc" in destruct c eqn:Hc
  end.

Lemma r_if_t f (c : bool) a b k e le m P :
  c = true -> reaches (State f a k e le m) P -> reaches (State f (if c then a else b) k e le m) P.
Proof. intros ->. exact (fun H => H). Qed.
Lemma r_if_f f (c : bool) a b k e le m P :
  c = false -> reaches (State f b k e le m) P -> reaches (State f (if c then a else b) k e le m) P.
Proof. intros ->. exact (fun H => H). Qed.

(** Decide a small boolean goal [c = true/false] from the context. *)
Ltac bdec :=
  repeat match goal with
  | |- context [?a =? ?b] =>
      first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia]
  | |- context [?a <? ?b] =>
      first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
  | |- context [?a <=? ?b] =>
      first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
  end; cbn [negb andb orb]; reflexivity.

(** [split_if], pruning a branch the context already rules out. *)
Ltac split_ifd :=
  first [ apply r_if_t; [solve [bdec] |]
        | apply r_if_f; [solve [bdec] |]
        | split_if; try (match goal with
                         | H : true = false |- _ => discriminate H
                         | H : false = true |- _ => discriminate H end) ].

(** Run up to the next loop (not entering it). *)
Ltac run_to_loop :=
  repeat (lazymatch goal with
          | |- reaches (State _ (Sloop _ _) _ _ _ _) _ => fail
          | _ => step
          end).

Lemma minv_unch_all m0 L m : minv m0 (fun _ _ => False) L m -> Mem.unchanged_on (fun _ _ => True) m0 m.
Proof.
  intros Hm. destruct (minv_exit _ _ _ _ Hm) as [_ Hu].
  eapply Mem.unchanged_on_implies; [exact Hu|]. intros; tauto.
Qed.

(** ** Callee set-up

    The goal: [reaches (Callstate (Internal f) args k m) _], with
    [Hm : minv m fpw W m] in the context. *)

Ltac le_pairs le :=
  lazymatch le with
  | PTree.set ?id ?v ?le' => let r := le_pairs le' in constr:((id, v) :: r)
  | _ => constr:(@nil (ident * val))
  end.

Ltac setup_callee :=
  enter_raw;
  repeat match goal with
  | A : Mem.alloc ?mm 0 ?sz = (?m', ?b), Hm : minv _ _ _ ?mm |- _ =>
      let Hf := fresh "Hfr" in let Hm' := fresh "Hm" in
      destruct (minv_alloc _ _ _ _ _ _ _ Hm A ltac:(rng)) as [Hm' Hf]; clear Hm A
  end;
  match goal with
  | Hm : minv _ _ _ _ |- _ =>
      cbv [Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in Hm; rewrite ?cmv_bytes_undef in Hm; cbv [repeat] in Hm
  end;
  lazymatch goal with
  | |- reaches (State _ _ _ _ ?le0 _) _ =>
      let L := le_pairs le0 in
      let HL := fresh "HL" in
      assert (HL : temps le0 L) by (apply temps_of_forall; repeat (apply Forall_cons; [reflexivity|]); apply Forall_nil);
      revert HL; generalize le0; let le := fresh "le" in intros le HL
  end;
  lazymatch goal with
  | |- reaches (State ?f _ _ _ _ _) _ =>
      let b := eval cbv [f fn_body] in (fn_body f) in change (fn_body f) with b
  end.

(** Finish at a [Returnstate]: [minv] gives the frame facts. *)
Ltac finish_ret Hk :=
  let Hm' := fresh "Hm'" in
  intros Hm'; cbn [call_cont]; rewrite ?(call_cont_is _ Hk);
  eexists; eexists; split; [reflexivity|];
  destruct (minv_exit _ _ _ _ Hm') as [? ?].
