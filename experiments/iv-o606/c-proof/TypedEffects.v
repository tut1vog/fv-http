From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import PointerSlots Effects ClightDet ReqMem.
Import ListNotations.
Local Open Scope Z_scope.
Section Typed.
Context {Kind : Type}.
Variable class : Kind -> val -> Prop.
Variable ge : genv.
Variable slots : list Slot.
Hypothesis apart : separated slots.
Variable locals : ident -> option Kind.
Definition env_ok le := forall id k, locals id = Some k -> exists v, le ! id = Some v /\ class k v.
Definition inv le m := represented slots m /\ env_ok le.
Definition expr_ok a k := forall e le m v, inv le m -> eval_expr ge e le m a v -> class k v.
Definition at_kind b o k := exists s, In s slots /\ block_of s = b /\ address s = Ptrofs.unsigned o /\ permits s = class k.
Definition lvalue_ok a k := forall e le m b o bit, inv le m ->
 eval_lvalue ge e le m a b o bit -> bit = Full /\ at_kind b o k.
Lemma var_ok id ty k : locals id = Some k -> expr_ok (Etempvar id ty) k.
Proof.
 intros K e le m v [M L] E. destruct (L id k K) as [w [W C]].
 inversion E; subst; [congruence|]. match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inversion H end.
Qed.
Lemma load_ok a k : lvalue_ok a k -> access_mode (typeof a) = By_value Mint64 ->
 (forall e le m v, eval_expr ge e le m a v -> exists b o bit, eval_lvalue ge e le m a b o bit /\ deref_loc (typeof a) m b o bit v) ->
 expr_ok a k.
Proof.
 intros L A Shape e le m v I E. destruct (Shape _ _ _ _ E) as (b & o & bit & V & D).
 destruct (L _ _ _ _ _ _ I V) as [-> [s [S [B [O P]]]]].
 destruct (proj1 I s S) as [w [W C]]. rewrite B, O in W. rewrite P in C.
 inversion D; subst; rewrite A in *; try discriminate.
 match goal with H : By_value Mint64 = By_value _ |- _ => injection H as <- end.
 match goal with H : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in H; destruct (zle _ _) in H; congruence end.
Qed.
Lemma assignment_ok a rhs k : lvalue_ok a k -> expr_ok rhs k ->
 access_mode (typeof a) = By_value Mint64 ->
 (forall v m v', class k v -> sem_cast v (typeof rhs) (typeof a) m = Some v' -> v' = v) ->
 (forall v, class k v -> Val.load_result Mint64 v = v) -> assign_ok ge inv a rhs.
Proof.
 intros L R A Cast Ptr e le m b o bit v0 v m' I Lv Ev Cv S.
 assert (V : class k v0) by (eapply R; eauto).
 assert (v = v0) as -> by (eapply Cast; eauto).
 destruct (L _ _ _ _ _ _ I Lv) as [-> [sl [Sl [B [O P]]]]].
 inversion S; subst; rewrite A in *; try discriminate.
 match goal with H : By_value Mint64 = By_value _ |- _ => injection H as <- end.
 split; [|exact (proj2 I)].
 match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; destruct (zle _ _) in H; [|discriminate];
   eapply (write_slot slots m sl v0 m'); [exact apart|exact (proj1 I)|exact Sl|rewrite (Ptr v0 V), P; exact V|rewrite O; exact H] end.
Qed.
Lemma tracked_set id a k : locals id = Some k -> expr_ok a k -> set_ok ge inv id a.
Proof.
 intros K R e le m v I E. split; [exact (proj1 I)|].
 intros id' k' K'. destruct (peq id' id) as [->|N].
 - rewrite K in K'. injection K' as <-. exists v. split; [apply PTree.gss|eapply R; eauto].
 - destruct (proj2 I _ _ K') as [w [W C]]. exists w. rewrite PTree.gso by auto. auto.
Qed.
Lemma untracked_set id a : locals id = None -> set_ok ge inv id a.
Proof.
 intros K e le m v I E. split; [exact (proj1 I)|].
 intros id' k' K'. destruct (peq id' id) as [->|N]; [congruence|].
 destruct (proj2 I _ _ K') as [w [W C]]. exists w. rewrite PTree.gso by auto. auto.
Qed.
Lemma field_lvalue base sid attr f ty k0 k : expr_ok base k0 ->
 (forall b o, class k0 (Vptr b o) -> exists co d,
   (genv_cenv ge) ! sid = Some co /\
   field_offset ge f (co_members co) = Errors.OK (d,Full) /\
   at_kind b (Ptrofs.add o (Ptrofs.repr d)) k) ->
 lvalue_ok (Efield (Ederef base (Tstruct sid attr)) f ty) k.
Proof.
 intros E Map e le m b o bit I L. inversion L; subst; cbn [typeof] in *; try discriminate.
 match goal with H : Tstruct sid attr = Tstruct _ _ |- _ => injection H as <- <- end.
 match goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inversion H; subst; clear H end.
 match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inversion H; subst; clear H end.
 cbn [typeof] in *. match goal with H : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inversion H; subst; clear H end; try discriminate.
 match goal with H : eval_expr _ _ _ _ base (Vptr ?b0 ?o0) |- _ =>
  destruct (Map b0 o0 (E _ _ _ _ I H)) as (co0 & d & G & F & K) end.
 assert (co0 = co) by congruence. subst co0.
 rewrite F in H8. injection H8 as <- <-.
 auto.
Qed.
Lemma field_shape e le m a f ty v : eval_expr ge e le m (Efield a f ty) v ->
 exists b o bit, eval_lvalue ge e le m (Efield a f ty) b o bit /\ deref_loc ty m b o bit v.
Proof. inversion 1; subst. eauto. Qed.
Lemma deref_shape e le m a ty v : eval_expr ge e le m (Ederef a ty) v ->
 exists b o bit, eval_lvalue ge e le m (Ederef a ty) b o bit /\ deref_loc ty m b o bit v.
Proof. inversion 1; subst. eauto. Qed.
Lemma deref_lvalue base ty k0 k : expr_ok base k0 ->
 (forall b o, class k0 (Vptr b o) -> at_kind b o k) ->
 lvalue_ok (Ederef base ty) k.
Proof. intros E Map e le m b o bit I L. inversion L; subst. split; [reflexivity|]. apply Map. eapply E; eauto. Qed.
Variable initial : mem.
Variable protected : block -> Z -> Prop.
Hypothesis outside : forall sl, In sl slots -> forall z,
 address sl <= z < address sl + 8 -> ~ protected (block_of sl) z.
Definition frame_inv le m := inv le m /\ Mem.unchanged_on protected initial m.
Fixpoint targets s : Prop := match s with
 | Sassign a _ => exists k, lvalue_ok a k /\ access_mode (typeof a) = By_value Mint64
 | Ssequence a b | Sloop a b | Sifthenelse _ a b => targets a /\ targets b
 | _ => True end.
Lemma write_frame a rhs : assign_ok ge inv a rhs -> targets (Sassign a rhs) ->
 assign_ok ge frame_inv a rhs.
Proof.
 intros C [k [L Mode]] e le m b o bit v0 v m' [I U] Lv Ev Cast S.
 split; [eapply C; eauto|].
 destruct (L _ _ _ _ _ _ I Lv) as [-> [sl [SL [B [O P]]]]].
 eapply Mem.unchanged_on_trans; [exact U|]. inversion S; subst; rewrite Mode in *; try discriminate.
 match goal with H : By_value Mint64 = By_value _ |- _ => injection H as <- end.
 match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H;
 destruct (zle _ _) in H; [|discriminate]; eapply Mem.store_unchanged_on; [exact H|] end.
 intros z Z. apply (outside sl SL z). rewrite O. exact Z.
Qed.
Lemma set_frame id a : set_ok ge inv id a -> set_ok ge frame_inv id a.
Proof. intros C e le m v [I U] E. split; [eapply C; eauto|exact U]. Qed.
Theorem certified_frame s : certified ge inv s -> targets s -> certified ge frame_inv s.
Proof.
 induction s; cbn; intros C T; try contradiction; try exact I.
 - eapply write_frame; eauto.
 - apply set_frame; exact C.
 - destruct C, T. split; auto.
 - destruct C, T. split; auto.
 - destruct C, T. split; auto.
Qed.
End Typed.
