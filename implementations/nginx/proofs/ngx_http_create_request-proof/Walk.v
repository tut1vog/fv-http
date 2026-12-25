(** * Tactics and values for a walk through a function (IV245-IV248)

    [BodyRun] and [CopyRun] follow functions of nginx statement by statement
    over a list of cells ([Cells.St]).  What they share: the value of a
    difference of two pointers into one buffer, of the comparisons with it,
    of a bitfield known to be 0; and one tactic for each kind of step. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem InitRun CreateRun Cells KeepRun.
Import ListNotations.
Local Open Scope Z_scope.

Ltac noev H := inv H; [|match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end].
Ltac tval H X := let E0 := fresh in assert (E0 := temp_val _ _ _ _ _ _ _ H X); clear H; subst.

Section Walk.
  Variable ge : genv.
  Variables create palloc pcalloc : fundef.
  Variable A : Alloc ge create palloc pcalloc.
  Local Notation own := (own _ _ _ _ A).
  Local Notation E := empty_env.
  Local Notation At := (At ge).
  Variable rdy : mem -> Prop.
  Local Notation St := (St ge create palloc pcalloc A rdy).

  Lemma rd_bits i ws le m a p d q wd ps L n v : St ws m -> At le m a p d (Bits I32 Unsigned q wd) -> match a with Efield _ _ _ => True | _ => False end ->
    nth_error ws i = Some (rg p n, L) -> fits_in p n -> typeof a = tint -> In (d, Mint32, bits0 ps) L -> (forall j, q <= j < q + wd -> In j ps) ->
    0 <= q -> 0 < wd -> q + wd <= 32 -> eval_expr ge E le m a v -> v = Vint Int.zero.
  Proof.
    intros HS Ha Sh I Ft Ty If Ip Q0 W0 QW Ev. destruct (st_nth _ _ _ _ _ _ _ _ _ _ _ HS I) as [_ F]. unfold Facts in F. rewrite Forall_forall in F. specialize (F _ If).
    inv Ev; try contradiction. match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (Ha _ _ _ X) as (b & o & -> & -> & -> & ->) end. cbn [fits_in rg] in *.
    cbn in F. destruct F as (D0 & D1 & w' & Ld & B).
    match goal with X : deref_loc _ _ _ _ _ _ |- _ => rewrite Ty in X; inv X end.
    match goal with X : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv X end. cbn [bitsize_intsize bitsize_carrier chunk_for_carrier] in *.
    match goal with X : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in X; destruct (zle _ _); [|discriminate X]; rewrite (ofs_add _ _ n) in X by lia end.
    destruct (bits0_extract _ _ q wd B Q0 W0 QW Ip) as (c1 & -> & Ex).
    match goal with X : Mem.load _ _ _ _ = Some (Vint ?c0) |- _ => rewrite Ld in X; injection X as -> end.
    unfold bitfield_extract. change (first_bit I32 q wd) with q. cbn. rewrite Ex. reflexivity.
  Qed.

  (** *** Differences and comparisons of what the buffer holds *)

  Lemma diff_val le m x z b o1 o2 n v : eval_expr ge E le m (Ebinop Osub (Etempvar x (tptr tuchar)) (Etempvar z (tptr tuchar)) tlong) v ->
    le ! x = Some (Vptr b o1) -> le ! z = Some (Vptr b o2) -> Ptrofs.unsigned o1 = Ptrofs.unsigned o2 + n -> 0 <= n <= Int64.max_signed -> v = Vlong (Int64.repr n).
  Proof.
    intros H X Z Q N. noev H. repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [tval H X|tval H Z] end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename H into S end. cbn in S. unfold sem_sub in S. cbn in S.
    destruct (eq_block b b) as [_|N0]; [|contradiction]. cbn in S. injection S as <-. unfold Vptrofs. change Archi.ptr64 with true. cbv iota.
    change Int64.max_signed with 9223372036854775807 in N. f_equal. unfold Ptrofs.divs, Ptrofs.sub. rewrite Q. replace (Ptrofs.unsigned o2 + n - Ptrofs.unsigned o2) with n by lia.
    rewrite !Ptrofs.signed_repr by (change Ptrofs.min_signed with (-9223372036854775808); change Ptrofs.max_signed with 9223372036854775807; lia). rewrite Z.quot_1_r.
    unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia). reflexivity.
  Qed.
  Lemma lt64 a b : Int64.min_signed <= a <= Int64.max_signed -> Int64.min_signed <= b <= Int64.max_signed -> Int64.lt (Int64.repr a) (Int64.repr b) = if zlt a b then true else false.
  Proof. intros Ha Hb. unfold Int64.lt. rewrite !Int64.signed_repr by assumption. destruct (zlt a b); reflexivity. Qed.
  Lemma of_bool_if m b bb : bool_val (Val.of_bool b) tint m = Some bb -> bb = b.
  Proof. destruct b; intros B; vm_compute in B; congruence. Qed.
  Lemma cast_lu i m : sem_cast (Vlong i) tlong tulong m = Some (Vlong i).
  Proof. reflexivity. Qed.
  Lemma cast_ul i m : sem_cast (Vlong i) tulong tlong m = Some (Vlong i).
  Proof. reflexivity. Qed.
  Lemma sem_gt i j m : sem_binary_operation ge Ogt (Vlong i) tlong (Vlong j) tlong m = Some (Val.of_bool (Int64.lt j i)).
  Proof. reflexivity. Qed.
  Lemma sem_le i m : sem_binary_operation ge Ole (Vlong i) tlong (Vint (Int.repr 0)) tint m = Some (Val.of_bool (negb (Int64.lt (Int64.repr 0) i))).
  Proof. reflexivity. Qed.
  Lemma sem_padd b o i m : sem_binary_operation ge Oadd (Vptr b o) (tptr tuchar) (Vlong i) tulong m = Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_int64 i)))).
  Proof. reflexivity. Qed.
  Lemma gt_val le m x z n cl v bb : eval_expr ge E le m (Ebinop Ogt (Ecast (Etempvar x tulong) tlong) (Etempvar z tlong) tint) v ->
    le ! x = Some (Vlong (Int64.repr n)) -> le ! z = Some (Vlong (Int64.repr cl)) -> Int64.min_signed <= n <= Int64.max_signed -> Int64.min_signed <= cl <= Int64.max_signed ->
    bool_val v tint m = Some bb -> bb = if zlt cl n then true else false.
  Proof.
    intros H X Z Hn Hc B. noev H. match goal with H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => noev H end. repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [tval H X|tval H Z] end.
    match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in H; first [rewrite cast_lu in H|rewrite cast_ul in H]; injection H as <- end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite sem_gt in H; injection H as <- end.
    rewrite lt64 in B by assumption. exact (of_bool_if _ _ _ B).
  Qed.
  Lemma le_val le m z cl v bb : eval_expr ge E le m (Ebinop Ole (Etempvar z tlong) (Econst_int (Int.repr 0) tint) tint) v ->
    le ! z = Some (Vlong (Int64.repr cl)) -> Int64.min_signed <= cl <= Int64.max_signed -> bool_val v tint m = Some bb -> bb = if zlt 0 cl then false else true.
  Proof.
    intros H Z Hc B. noev H. match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => tval H Z end. match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply const_val in H; subst end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite sem_le in H; injection H as <- end.
    rewrite lt64 in B by (try assumption; split; vm_compute; discriminate). rewrite (of_bool_if _ _ _ B). clear. destruct (zlt 0 cl); reflexivity.
  Qed.
  Lemma plus_val le m x z b o cl v : eval_expr ge E le m (Ebinop Oadd (Etempvar x (tptr tuchar)) (Ecast (Etempvar z tlong) tulong) (tptr tuchar)) v ->
    le ! x = Some (Vptr b o) -> le ! z = Some (Vlong (Int64.repr cl)) -> 0 <= cl <= Int64.max_signed -> v = Vptr b (Ptrofs.repr (Ptrofs.unsigned o + cl)).
  Proof.
    intros H X Z Hc. noev H. match goal with H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => noev H end. repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [tval H X|tval H Z] end.
    match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in H; first [rewrite cast_lu in H|rewrite cast_ul in H]; injection H as <- end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite sem_padd in H; injection H as <- end.
    change Int64.max_signed with 9223372036854775807 in Hc. f_equal. rewrite Ptrofs.mul_commut, Ptrofs.mul_one. unfold Ptrofs.add, Ptrofs.of_int64.
    rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). rewrite (Ptrofs.unsigned_repr cl) by (change Ptrofs.max_unsigned with 18446744073709551615; lia). reflexivity.
  Qed.

  Lemma Rt : forall m y ch b z v m', (fun _ : mem => True) m -> own m y -> (forall i, z <= i < z + size_chunk ch -> inr y b i) -> Mem.store ch m b z v = Some m' -> (fun _ : mem => True) m'.
  Proof. intros. exact I. Qed.

  Lemma sem_gtu i j m : sem_binary_operation ge Ogt (Vlong i) tulong (Vlong j) tulong m = Some (Val.of_bool (Int64.ltu j i)).
  Proof. reflexivity. Qed.
  Lemma ltu64 a b : 0 <= a <= Int64.max_signed -> 0 <= b <= Int64.max_signed -> Int64.ltu (Int64.repr a) (Int64.repr b) = if zlt a b then true else false.
  Proof.
    change Int64.max_signed with 9223372036854775807. intros Ha Hb. unfold Int64.ltu. rewrite !Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). destruct (zlt a b); reflexivity.
  Qed.
  (** [n > (size_t) (p - q)]: is there no room. *)
  Lemma room_val le m x y z b o1 o2 n k v bb :
    eval_expr ge E le m (Ebinop Ogt (Etempvar x tulong) (Ecast (Ebinop Osub (Etempvar y (tptr tuchar)) (Etempvar z (tptr tuchar)) tlong) tulong) tint) v ->
    le ! x = Some (Vlong (Int64.repr n)) -> le ! y = Some (Vptr b o1) -> le ! z = Some (Vptr b o2) -> Ptrofs.unsigned o1 = Ptrofs.unsigned o2 + k ->
    0 <= n <= Int64.max_signed -> 0 <= k <= Int64.max_signed -> bool_val v tint m = Some bb -> bb = if zlt k n then true else false.
  Proof.
    intros H X Y Z Q Hn Hk B. noev H. match goal with H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => noev H end. match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => tval H X end.
    match goal with H : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => eapply diff_val in H; [|eassumption|eassumption|exact Q|exact Hk]; subst end.
    match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite cast_lu in H; injection H as <- end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite sem_gtu in H; injection H as <- end.
    rewrite ltu64 in B by assumption. exact (of_bool_if _ _ _ B).
  Qed.
  Lemma plus_len le m x z b o n v : eval_expr ge E le m (Ebinop Oadd (Etempvar x (tptr tuchar)) (Etempvar z tulong) (tptr tuchar)) v ->
    le ! x = Some (Vptr b o) -> le ! z = Some (Vlong (Int64.repr n)) -> 0 <= n <= Int64.max_signed -> v = Vptr b (Ptrofs.repr (Ptrofs.unsigned o + n)).
  Proof.
    intros H X Z Hc. noev H. repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [tval H X|tval H Z] end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite sem_padd in H; injection H as <- end.
    change Int64.max_signed with 9223372036854775807 in Hc. f_equal. rewrite Ptrofs.mul_commut, Ptrofs.mul_one. unfold Ptrofs.add, Ptrofs.of_int64.
    rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). rewrite (Ptrofs.unsigned_repr n) by (change Ptrofs.max_unsigned with 18446744073709551615; lia). reflexivity.
  Qed.
  Lemma sem_eqz i m : sem_binary_operation ge Oeq (Vlong i) tulong (Vint (Int.repr 0)) tint m = Some (Val.of_bool (Int64.eq i (Int64.repr 0))).
  Proof. reflexivity. Qed.
  (** [n == 0], as the operand of [||]. *)
  Lemma eqz_val le m z n v : eval_expr ge E le m (Ecast (Ebinop Oeq (Etempvar z tulong) (Econst_int (Int.repr 0) tint) tint) tbool) v ->
    le ! z = Some (Vlong (Int64.repr n)) -> 0 <= n <= Int64.max_signed -> v = Val.of_bool (if zeq n 0 then true else false).
  Proof.
    intros H Z Hn. noev H. match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => noev H end. match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => tval H Z end.
    match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply const_val in H; subst end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite sem_eqz in H; injection H as <- end.
    assert (Q : Int64.eq (Int64.repr n) (Int64.repr 0) = if zeq n 0 then true else false).
    { change Int64.max_signed with 9223372036854775807 in Hn. unfold Int64.eq. rewrite !Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). destruct (zeq n 0); reflexivity. }
    rewrite Q in *. destruct (zeq n 0); match goal with H : sem_cast _ _ _ _ = Some _ |- _ => vm_compute in H; injection H as <- end; reflexivity.
  Qed.
End Walk.

(** A region that an allocation has added. *)
Lemma st_grow ge cr pa pc A (rdy : mem -> Prop) ws x m m' : let own := own _ _ _ _ A in Cells.St ge cr pa pc A rdy ws m -> Dj (map fst ws) -> keeps own m m' -> rdy m' ->
  own m' x -> (forall y, own m y -> apart y x) -> Cells.St ge cr pa pc A rdy ((x, []) :: ws) m' /\ Dj (x :: map fst ws).
Proof.
  intros own0 [_ H] D Kp R Ox Ap. split; [split; [exact R|]; constructor; [split; [exact Ox|constructor]|]|].
  - rewrite Forall_forall in *. intros w Iw. destruct (H _ Iw) as [Oy Fy]. destruct (Kp _ Oy) as [Oy' Uy]. split; [exact Oy'|]. exact (facts_unch _ _ _ _ Uy Fy).
  - constructor; [|exact D]. apply Forall_forall. intros y Iy. apply in_map_iff in Iy. destruct Iy as (w & <- & Iw). rewrite Forall_forall in H. apply apart_sym, Ap. exact (proj1 (H _ Iw)).
Qed.
Lemma st_true ge cr pa pc A rdy ws m : Cells.St ge cr pa pc A rdy ws m -> Cells.St ge cr pa pc A (fun _ => True) ws m.
Proof. intros [_ H]. split; [exact I|exact H]. Qed.
Lemma bytes_app a : forall i b, bytes_from i (a ++ b) = bytes_from i a ++ bytes_from (i + Z.of_nat (length a)) b.
Proof. induction a as [|x a IH]; intros i b; cbn [app bytes_from length]; [f_equal; lia|]. rewrite IH. do 2 f_equal. f_equal. lia. Qed.
Lemma bytes_at w : forall i f, In f (bytes_from i w) -> exists k z, nth_error w k = Some z /\ f = (i + Z.of_nat k, Mint8unsigned, is (Vint z)).
Proof.
  induction w as [|x w IH]; intros i f H; [destruct H|]. destruct H as [<-|H]; [exists O, x; split; [reflexivity|]; rewrite Z.add_0_r; reflexivity|].
  destruct (IH _ _ H) as (k & z & N & ->). exists (S k), z. split; [exact N|]. do 2 f_equal. lia.
Qed.

Ltac walk_cenv := match goal with H : Unit _ _ _ _ _ |- _ => rewrite ?(foff_cenv _ _ _ _ _ H) | _ => idtac end.
Ltac lv := cbn [lvp typeof]; walk_cenv; match goal with |- ?l = _ => let r := eval vm_compute in l in change l with r end; reflexivity.
Ltac temps :=
  match goal with |- Post _ _ _ (State _ _ _ _ (PTree.set ?id ?v ?le) _) =>
    repeat match goal with H : le ! ?x = Some ?w |- _ =>
      first [ assert ((PTree.set id v le) ! x = Some w) by (rewrite PTree.gso; [exact H|vm_compute; discriminate]); clear H | clear H ] end;
    let le' := fresh "le" in set (le' := PTree.set id v le) in *; clearbody le' end.
Ltac know := match goal with |- Post _ _ _ (State _ _ _ _ (PTree.set ?id ?v ?le) _) => pose proof (PTree.gss id v le) end; temps.
Ltac seqs := repeat (apply p_seq || apply p_skip).
Ltac find := cbn [In]; repeat first [left; reflexivity|right].
Ltac at_ := eapply at_lvp; [lv|eassumption|eassumption].
Ltac rdi i := apply p_set; let v := fresh "v" in let Ev := fresh "Ev" in intros v Ev;
  eapply (s_rd _ _ _ _ _ _ i) in Ev; [|eassumption|at_|exact I|cbn [nth_error]; reflexivity|eassumption|reflexivity|]; [|find]; subst v; know.
Ltac rdb i pz := apply p_set; let v := fresh "v" in let Ev := fresh "Ev" in intros v Ev;
  eapply (rd_bits _ _ _ _ _ _ i) with (ps := pz) in Ev; [|eassumption|at_|exact I|cbn [nth_error]; reflexivity|eassumption|reflexivity|find|intros; cbn [In]; lia|lia|lia|lia]; subst v; know.
Ltac simp H := change Mptr with Mint64 in H; cbv [upd drop filter clear_of size_chunk Z.leb Z.add Z.compare Pos.compare Pos.compare_cont Pos.add Pos.succ orb app] in H.
Ltac fits := first [reflexivity|apply andb_true_intro; cbn [size_chunk]; rewrite !Z.leb_le; lia].
Ltac redo := match goal with H : Cells.St _ _ _ _ _ _ _ _ |- _ => clear H end; let m := fresh "m" in let HS := fresh "HS" in intros m HS; simp HS.
Ltac wrn D rs j Q0 := eapply (s_new _ _ _ _ _ _ rs) with (i := j) (Q := Q0); [eassumption|exact D|at_|cbn [nth_error]; reflexivity|eassumption|reflexivity|fits| |]; [|redo].
Ltac wr D rs j := eapply (s_store _ _ _ _ _ _ rs) with (i := j); [eassumption|exact D|at_|cbn [nth_error]; reflexivity|eassumption|reflexivity|fits|]; redo.
Ltac wrb D rs j := eapply (s_bits _ _ _ _ _ _ rs) with (i := j); [eassumption|exact D|at_|cbn [nth_error]; reflexivity|eassumption|reflexivity|reflexivity|left; reflexivity|]; redo.
Ltac pl j d k := exists j; do 3 eexists; exists d, k; split; [cbn [nth_error]; reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|];
  repeat constructor; cbn [size_chunk]; lia.
(** Evaluate an expression over temporaries and constants. *)
Ltac ev := repeat first [eapply eval_Etempvar; eassumption|econstructor].
Ltac calc w := apply p_set; let v := fresh "v" in let Ev := fresh "Ev" in intros v Ev; assert (v = w) as -> by (eapply expr_det; [exact Ev|ev; reflexivity]); clear Ev; know.
Ltac ifc b := apply p_if; let v := fresh "v" in let bz := fresh "bz" in let Ev := fresh "Ev" in let Bv := fresh "Bv" in intros v bz Ev Bv;
  assert (bz = b) as -> by (let H := fresh in let w := open_constr:(_ : val) in assert (H : v = w) by (eapply expr_det; [exact Ev|ev; reflexivity]); subst v; vm_compute in Bv; congruence); clear Ev Bv v.
Ltac ent f := apply p_entry; let e := fresh "e" in let le := fresh "le" in let m1 := fresh "m1" in let En := fresh "En" in intros e le m1 En; inv En;
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end;
  match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [f fn_params bind_parameter_temps] in H; injection H as H end.
Ltac ent2 := match goal with H : _ = ?le |- _ => is_var le; clear H end;
  repeat match goal with H : list_norepet _ |- _ => clear H | H : list_disjoint _ _ |- _ => clear H end.
(** The callee is the one of the premise [H]. *)
Ltac callee H := let Ef := fresh "Ef" in let Ea := fresh "Ea" in let Ff := fresh "Ff" in let vf := fresh "vf" in let args := fresh "args" in let fd := fresh "fd" in
  apply p_call with (1 := eq_refl); intros vf args fd Ef Ea Ff; pose proof (fd_of _ _ _ _ _ _ _ _ _ _ H Ef Ff) as ->; clear Ef Ff vf.
(** A state follows from one with more facts. *)
Ltac weak HS := eapply st_weak; [exact HS|]; repeat apply Forall_cons; try apply Forall_nil;
  first [apply Forall_forall; let x := fresh in let Ix := fresh in intros x Ix; exists (snd x); split; [rewrite <- surjective_pairing; cbn [In]; tauto|apply incl_refl]
        |eexists; (split; [cbn [fst]; find|cbn [snd]; let x := fresh in let Ix := fresh in intros x Ix; cbn [In] in Ix |- *; tauto])].
