From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Events Globalenvs Smallstep.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import Recycle PointerSlots TypedEffects Effects SmallEffects ClightDet.
Import ListNotations.
Local Open Scope Z_scope.
Inductive Kind := Chain | Buffer | Pool | Root | Data.
Definition cn := Tstruct _ngx_chain_s noattr.
Definition bf := Tstruct _ngx_buf_s noattr.
Definition pl := Tstruct _ngx_pool_s noattr.
Definition local_kind id :=
 if Pos.eqb id _cl then Some Chain else
 if Pos.eqb id _p then Some Pool else
 if Pos.eqb id _free || Pos.eqb id _busy || Pos.eqb id _out then Some Root else None.
Definition var id ty := Etempvar id ty.
Definition root id := Ederef (var id (tptr (tptr cn))) (tptr cn).
Definition field a ty f fty := Efield (Ederef a ty) f fty.
Definition cl := var _cl (tptr cn).
Definition cb := field cl cn _buf (tptr bf).
Section Recycle.
Variable ge : genv.
Hypothesis CE : genv_cenv ge = prog_comp_env prog.
Variable class : Kind -> val -> Prop.
Variable slots : list Slot.
Hypothesis separate : separated slots.
Let Inv := inv class slots local_kind.
Let EO := expr_ok class ge slots local_kind.
Let LV := lvalue_ok class ge slots local_kind.
Let AK := at_kind class slots.
Hypothesis root_layout : forall b o, class Root (Vptr b o) -> AK b o Chain.
Hypothesis chain_layout : forall b o, class Chain (Vptr b o) ->
 AK b (Ptrofs.add o (Ptrofs.repr 0)) Buffer /\ AK b (Ptrofs.add o (Ptrofs.repr 8)) Chain.
Hypothesis buffer_layout : forall b o, class Buffer (Vptr b o) ->
 AK b (Ptrofs.add o (Ptrofs.repr 0)) Data /\ AK b (Ptrofs.add o (Ptrofs.repr 8)) Data /\
 AK b (Ptrofs.add o (Ptrofs.repr 32)) Data.
Hypothesis pool_layout : forall b o, class Pool (Vptr b o) ->
 AK b (Ptrofs.add o (Ptrofs.repr 48)) Chain.
Hypothesis stable : forall k v, class k v -> Val.load_result Mint64 v = v.
Hypothesis null_chain : class Chain Vnullptr.
Lemma root_lv id : local_kind id = Some Root -> LV (root id) Chain.
Proof. intro K. apply (deref_lvalue class ge slots local_kind _ _ Root Chain); [apply var_ok; exact K|exact root_layout]. Qed.
Lemma root_expr id : local_kind id = Some Root -> EO (root id) Chain.
Proof. intro K. eapply load_ok; [apply root_lv; exact K|reflexivity|intros; eapply deref_shape; eassumption]. Qed.
Lemma cl_expr : EO cl Chain.
Proof. apply var_ok. reflexivity. Qed.
Lemma chain_lv f k : (f = _buf /\ k = Buffer) \/ (f = _next /\ k = Chain) ->
 LV (field cl cn f (if Pos.eqb f _buf then tptr bf else tptr cn)) k.
Proof.
 intros [[-> ->]|[-> ->]]; eapply field_lvalue; [exact cl_expr| |exact cl_expr|];
 intros b o B; eexists _, _; split; [rewrite CE; reflexivity| |rewrite CE; reflexivity|];
 split; [rewrite CE; reflexivity| |rewrite CE; reflexivity|].
 - exact (proj1 (chain_layout b o B)).
 - exact (proj2 (chain_layout b o B)).
Qed.
Lemma cb_expr : EO cb Buffer.
Proof. eapply load_ok; [apply (chain_lv _ _ (or_introl (conj eq_refl eq_refl)))|reflexivity|intros; eapply field_shape; eassumption]. Qed.
Lemma next_expr : EO (field cl cn _next (tptr cn)) Chain.
Proof. eapply load_ok; [apply (chain_lv _ _ (or_intror (conj eq_refl eq_refl)))|reflexivity|intros; eapply field_shape; eassumption]. Qed.
Lemma buffer_lv f : f = _pos \/ f = _last \/ f = _start -> LV (field cb bf f (tptr tuchar)) Data.
Proof.
 intros F. eapply field_lvalue; [exact cb_expr|]. intros b o B.
 destruct F as [-> | [-> | ->]]; eexists _, _; split; [rewrite CE; reflexivity| |rewrite CE; reflexivity| |rewrite CE; reflexivity|];
 split; try (rewrite CE; reflexivity).
 - exact (proj1 (buffer_layout b o B)).
 - exact (proj1 (proj2 (buffer_layout b o B))).
 - exact (proj2 (proj2 (buffer_layout b o B))).
Qed.
Lemma start_expr : EO (field cb bf _start (tptr tuchar)) Data.
Proof. eapply load_ok; [apply buffer_lv; auto|reflexivity|intros; eapply field_shape; eassumption]. Qed.
Definition pool_chain := field (var _p (tptr pl)) pl _chain (tptr cn).
Lemma pool_lv : LV pool_chain Chain.
Proof.
 eapply field_lvalue; [apply var_ok; reflexivity|]. intros b o B.
 eexists _, _. split; [rewrite CE; reflexivity|]. split; [rewrite CE; reflexivity|exact (pool_layout b o B)].
Qed.
Lemma pool_expr : EO pool_chain Chain.
Proof. eapply load_ok; [exact pool_lv|reflexivity|intros; eapply field_shape; eassumption]. Qed.
Lemma zero_expr : EO (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) Chain.
Proof.
 intros e le m v I E.
 assert (K : eval_expr ge e le m (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) Vnullptr).
 { eapply eval_Ecast; [apply eval_Econst_int|reflexivity]. }
 assert (v = Vnullptr) as -> by (eapply expr_det; eassumption).
 exact null_chain.
Qed.
Lemma pointer_assign a rhs k ta tr : LV a k -> EO rhs k ->
 typeof a = tptr ta -> typeof rhs = tptr tr -> assign_ok ge Inv a rhs.
Proof.
 intros L R A B. eapply assignment_ok; [exact separate|exact L|exact R|rewrite A; reflexivity| |exact (stable k)].
 intros v m v' V C. rewrite A,B in C. destruct v; cbn in C; try congruence; destruct Archi.ptr64; congruence.
Qed.
Ltac solve_lvalue := first [apply root_lv; reflexivity | apply pool_lv |
 apply (chain_lv _ _ (or_intror (conj eq_refl eq_refl))) |
 apply buffer_lv; auto].
Ltac solve_expr := first [apply root_expr; reflexivity | exact cl_expr | exact next_expr |
 exact pool_expr | exact start_expr | exact zero_expr].
Theorem recycle_certified : certified ge Inv (fn_body f_ngx_chain_update_chains).
Proof.
 cbn [fn_body f_ngx_chain_update_chains Swhile certified].
 repeat match goal with |- _ /\ _ => split end; try exact I.
 all: first [apply untracked_set; reflexivity |
 eapply tracked_set; [reflexivity|solve_expr] |
 eapply pointer_assign; [solve_lvalue|solve_expr|reflexivity|reflexivity]].
Qed.
Theorem recycle_targets : targets class ge slots local_kind (fn_body f_ngx_chain_update_chains).
Proof.
 cbn [fn_body f_ngx_chain_update_chains Swhile targets].
 repeat match goal with |- _ /\ _ => split end; try exact I.
 all: eexists; split; [solve_lvalue|reflexivity].
Qed.
Variables (initial : mem) (protected : block -> Z -> Prop).
Hypothesis outside : forall sl, In sl slots -> forall z,
 address sl <= z < address sl + 8 -> ~ protected (block_of sl) z.
Let FI := frame_inv class slots local_kind initial protected.
Definition memory_at s := match s with
 | State _ _ _ _ _ m | Callstate _ _ _ m | Returnstate _ _ m => m end.
Theorem recycle_prefix le m t s : FI le m ->
 star step2 ge (State f_ngx_chain_update_chains (fn_body f_ngx_chain_update_chains) Kstop empty_env le m) t s ->
 Mem.unchanged_on protected initial (memory_at s).
Proof.
 intros I R. assert (S : state_ok ge FI s).
 { eapply prefix_preserves; [exact R|]. cbn [state_ok]. split; [reflexivity|].
   split; [|split; [exact Logic.I|exact I]].
   apply certified_frame; [exact outside|exact recycle_certified|exact recycle_targets]. }
 destruct s; cbn [state_ok memory_at] in *.
 - exact (proj2 (proj2 (proj2 (proj2 S)))).
 - contradiction.
 - destruct S as [_ [l [_ U]]]. exact U.
Qed.
(** From the call.  On entry the local [cl] has no value yet, so the class of
    chain pointers must contain [Vundef]; nothing is asked of [tag]. *)
Theorem recycle_call_prefix p free busy out tag t s :
 represented slots initial -> class Chain Vundef -> class Pool p ->
 class Root free -> class Root busy -> class Root out ->
 star step2 ge (Callstate (Internal f_ngx_chain_update_chains) [p; free; busy; out; tag] Kstop initial) t s ->
 Mem.unchanged_on protected initial (memory_at s).
Proof.
 intros Rep Un Pp Fr Bu Ou R.
 destruct (call_prefix ge FI f_ngx_chain_update_chains [p; free; busy; out; tag] initial t s)
   as [->|S]; try exact R; try reflexivity.
 - apply certified_frame; [exact outside|exact recycle_certified|exact recycle_targets].
 - intros le B. cbn [fn_params fn_temps f_ngx_chain_update_chains bind_parameter_temps] in B.
   injection B as <-. split; [|apply Mem.unchanged_on_refl]. split; [exact Rep|].
   intros id k K. unfold local_kind in K.
   destruct (Pos.eqb_spec id _cl) as [->|_]; [injection K as <-; eexists; split; [reflexivity|exact Un]|].
   destruct (Pos.eqb_spec id _p) as [->|_]; [injection K as <-; eexists; split; [reflexivity|exact Pp]|].
   destruct (Pos.eqb_spec id _free) as [->|_]; [injection K as <-; eexists; split; [reflexivity|exact Fr]|].
   destruct (Pos.eqb_spec id _busy) as [->|_]; [injection K as <-; eexists; split; [reflexivity|exact Bu]|].
   destruct (Pos.eqb_spec id _out) as [->|_]; [injection K as <-; eexists; split; [reflexivity|exact Ou]|].
   discriminate K.
 - apply Mem.unchanged_on_refl.
 - destruct s; cbn [state_ok memory_at] in *.
   + exact (proj2 (proj2 (proj2 (proj2 S)))).
   + contradiction.
   + destruct S as [_ [l [_ U]]]. exact U.
Qed.
End Recycle.

Print Assumptions recycle_certified.


Print Assumptions recycle_prefix.

Print Assumptions recycle_call_prefix.
