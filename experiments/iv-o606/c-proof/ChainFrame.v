From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Events Globalenvs Smallstep.
From compcert Require Import Ctypes Cop Clight ClightBigstep Clightdefs.
From NginxFV Require Import ChainRaw ReqMem ClightDet Effects SmallEffects.
Import ListNotations.
Local Open Scope Z_scope.
Section Frame.
Variable ge : genv.
Hypothesis CE : genv_cenv ge = prog_comp_env prog.
Definition cn := Tstruct _ngx_chain_s noattr.
Definition bf := Tstruct _ngx_buf_s noattr.
Definition field (f : ident) (ty : type) := Efield (Ederef (Etempvar _in (tptr cn)) cn) f ty.
Lemma node_lvp f ty d : (f = _buf /\ d = 0) \/ (f = _next /\ d = 8) -> lvp ge (field f ty) = Some (_in,d,Full).
Proof. intros [[-> ->]|[-> ->]]; unfold lvp, field, foff; rewrite CE; reflexivity. Qed.
Lemma read_ptr e le m f ty d b o w v :
 ((f = _buf /\ d = 0) \/ (f = _next /\ d = 8)) ->
 le ! _in = Some (Vptr b o) ->
 Mem.load Mint64 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) = Some w ->
 eval_expr ge e le m (field f (tptr ty)) v -> v = w.
Proof.
 intros F T L E. inversion E; subst.
 match goal with V : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
   destruct (lvp_sound ge e le m b o _ _ _ _ (node_lvp _ _ _ F) T _ _ _ V) as (-> & -> & ->) end.
 match goal with D : deref_loc _ _ _ _ _ _ |- _ => inversion D; subst; cbn in *; try discriminate end.
 injection H1 as <-. change Mptr with Mint64 in H2. destruct (zle _ _) in H2; congruence.
Qed.
Lemma null_field e le m f ty v : le ! _in = Some Vnullptr ->
 eval_expr ge e le m (field f ty) v -> False.
Proof.
 intros T E. unfold field in E.
 repeat match goal with
 | H : eval_expr _ _ _ _ _ _ |- _ => inversion H; subst; clear H
 | H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H; subst; clear H
 | H : deref_loc _ _ _ _ _ _ |- _ => inversion H; subst; clear H
 end; cbn [Vnullptr Archi.ptr64 typeof cn] in *; congruence.
Qed.
Definition dest f ty := Efield (Ederef (field _buf (tptr bf)) bf) f ty.
Lemma dest_at e le m f ty b o b' o' bit :
 eval_expr ge e le m (field _buf (tptr bf)) (Vptr b o) ->
 (f = _pos \/ f = _file_pos) ->
 eval_lvalue ge e le m (dest f ty) b' o' bit ->
 b' = b /\ o' = Ptrofs.add o (Ptrofs.repr (if Pos.eqb f _pos then 0 else 16)) /\ bit = Full.
Proof.
 intros E F L.
 assert (A : eval_lvalue ge e le m (dest f ty) b
   (Ptrofs.add o (Ptrofs.repr (if Pos.eqb f _pos then 0 else 16))) Full).
 { unfold dest. eapply eval_Efield_struct.
   - eapply eval_Elvalue; [apply eval_Ederef; exact E|apply deref_loc_copy; reflexivity].
   - reflexivity.
   - rewrite CE. reflexivity.
   - rewrite CE. destruct F as [-> | ->]; reflexivity. }
 exact (lvalue_det ge _ _ _ _ _ _ _ _ _ _ L A).
Qed.
Lemma dest_base e le m f ty b o bit : eval_lvalue ge e le m (dest f ty) b o bit ->
 exists b0 o0, eval_expr ge e le m (field _buf (tptr bf)) (Vptr b0 o0).
Proof.
 intros L. unfold dest in L. inversion L; subst; cbn [typeof bf] in *; try discriminate.
 match goal with E : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inversion E; subst; clear E end.
 match goal with V : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inversion V; subst; clear V end.
 eauto.
Qed.
End Frame.



Record Node := Nd { nb : block; no : ptrofs; bb : block; bo : ptrofs; next : val }.
Definition cp n := Vptr (nb n) (no n).
Definition bp n := Vptr (bb n) (bo n).
Definition offset o d := Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)).
Section Graph.
Variable ge : genv.
Hypothesis CE : genv_cenv ge = prog_comp_env prog.
Variables (nodes : list Node) (initial : mem) (protected : block -> Z -> Prop).
Definition valid v := v = Vnullptr \/ exists n, In n nodes /\ v = cp n.
Hypothesis graph : forall n, In n nodes ->
 Mem.load Mint64 initial (nb n) (offset (no n) 0) = Some (bp n) /\
 Mem.load Mint64 initial (nb n) (offset (no n) 8) = Some (next n) /\ valid (next n).
Hypothesis metadata_protected : forall n, In n nodes -> forall d z,
 d = 0 \/ d = 8 -> offset (no n) d <= z < offset (no n) d + 8 -> protected (nb n) z.
Hypothesis cursors_separate : forall n, In n nodes -> forall d z,
 d = 0 \/ d = 16 -> offset (bo n) d <= z < offset (bo n) d + 8 -> ~ protected (bb n) z.
Definition invariant le m := Mem.unchanged_on protected initial m /\
 exists v, le ! _in = Some v /\ valid v.
Lemma read_graph m n d w : Mem.unchanged_on protected initial m -> In n nodes ->
 (d = 0 /\ w = bp n) \/ (d = 8 /\ w = next n) ->
 Mem.load Mint64 m (nb n) (offset (no n) d) = Some w.
Proof.
 intros U I [[-> ->]|[-> ->]]; eapply Mem.load_unchanged_on; [exact U| | |exact U| |].
 - intros z Z. apply (metadata_protected n I 0 z); cbn in *; auto.
 - exact (proj1 (graph n I)).
 - intros z Z. apply (metadata_protected n I 8 z); cbn in *; auto.
 - exact (proj1 (proj2 (graph n I))).
Qed.
Lemma read_buffer e le m v : invariant le m ->
 eval_expr ge e le m (field _buf (tptr bf)) v ->
 exists n, In n nodes /\ le ! _in = Some (cp n) /\ v = bp n.
Proof.
 intros (U & w & T & V) E. destruct V as [Z|[n [I Z]]].
 - subst w. exfalso. exact (null_field _ _ _ _ _ _ _ T E).
 - subst w. exists n. repeat split; auto.
   eapply read_ptr; [exact CE|left; auto|exact T| |exact E].
   apply read_graph; auto.
Qed.
Lemma cursor_store f ty : (f = _pos \/ f = _file_pos) ->
 (ty = tptr tuchar \/ ty = tlong) -> store_ok ge invariant (dest f ty).
Proof.
 intros F Ty e le m b o bits v m' I L S.
 destruct (dest_base _ _ _ _ _ _ _ _ _ L) as (b0 & o0 & E).
 destruct (read_buffer _ _ _ _ I E) as (n & N & T & B).
 unfold bp in B. injection B as -> ->.
 destruct (dest_at ge CE _ _ _ _ _ _ _ _ _ _ E F L) as (-> & -> & ->).
 destruct I as [U V]. split; [|exact V].
 eapply Mem.unchanged_on_trans; [exact U|].
 inversion S; subst; cbn [typeof dest] in *.
 - destruct Ty as [-> | ->]; cbn in H; injection H as <-;
   match goal with St : Mem.storev _ _ _ _ = Some _ |- _ =>
     cbn [Mem.storev] in St; destruct (zle _ _) in St; [|discriminate];
     eapply Mem.store_unchanged_on; [exact St|] end;
   intros z Z; apply (cursors_separate n N (if Pos.eqb f _pos then 0 else 16) z); try exact Z; destruct F as [-> | ->]; vm_compute; auto.
 - destruct Ty as [-> | ->]; discriminate.
Qed.
Lemma other_set id a : id <> _in -> set_ok ge invariant id a.
Proof.
 intros N e le m v [U [w [T V]]] E. split; [exact U|].
 exists w. split; [rewrite PTree.gso; auto|exact V].
Qed.
Lemma next_set : set_ok ge invariant _in (field _next (tptr cn)).
Proof.
 intros e le m v (U & w & T & V) E. destruct V as [Z|[n [N Z]]].
 - subst w. exfalso. exact (null_field _ _ _ _ _ _ _ T E).
 - subst w. assert (Q : v = next n).
   { eapply read_ptr; [exact CE|right; auto|exact T| |exact E]. apply read_graph; auto. }
   subst v. split; [exact U|]. exists (next n). split; [apply PTree.gss|exact (proj2 (proj2 (graph n N)))].
Qed.
Theorem chain_certified : certified ge invariant (fn_body f_ngx_chain_update_sent).
Proof.
 cbn [fn_body f_ngx_chain_update_sent certified]. repeat match goal with |- _ /\ _ => split end; try exact I.
 all: first [apply other_set; discriminate | apply next_set |
   apply store_assign; apply cursor_store; [left; reflexivity|left; reflexivity] |
   apply store_assign; apply cursor_store; [right; reflexivity|right; reflexivity]].
Qed.
Theorem chain_frame e le m t le' m' out :
 exec_stmt function_entry2 ge e le m (fn_body f_ngx_chain_update_sent) t le' m' out ->
 invariant le m -> invariant le' m'.
Proof. intros E I. exact (effects _ _ _ _ _ _ _ _ _ _ E chain_certified I). Qed.
Definition memory_at s := match s with
 | State _ _ _ _ _ m | Callstate _ _ _ m | Returnstate _ _ m => m end.
Theorem chain_prefix le m t s :
 invariant le m ->
 star step2 ge (State f_ngx_chain_update_sent (fn_body f_ngx_chain_update_sent) Kstop empty_env le m) t s ->
 Mem.unchanged_on protected initial (memory_at s).
Proof.
 intros I R. assert (S : state_ok ge invariant s).
 { eapply prefix_preserves; [exact R|]. cbn [state_ok]. split; [reflexivity|].
   split; [exact chain_certified|]. split; [exact Logic.I|exact I]. }
 destruct s; cbn [state_ok memory_at] in *.
 - exact (proj1 (proj2 (proj2 (proj2 S)))).
 - contradiction.
 - destruct S as [_ [l [U _]]]. exact U.
Qed.
Theorem chain_call_prefix input sent t s : valid input ->
 star step2 ge (Callstate (Internal f_ngx_chain_update_sent) [input; sent] Kstop initial) t s ->
 Mem.unchanged_on protected initial (memory_at s).
Proof.
 intros V R. destruct (call_prefix ge invariant f_ngx_chain_update_sent [input; sent] initial t s)
   as [->|S]; try exact R; try reflexivity; try exact chain_certified.
 - intros le B. cbn [fn_params fn_temps f_ngx_chain_update_sent bind_parameter_temps] in B.
   injection B as <-. split; [apply Mem.unchanged_on_refl|].
   exists input. split; [reflexivity|exact V].
 - apply Mem.unchanged_on_refl.
 - destruct s; cbn [state_ok memory_at] in *.
   + exact (proj1 (proj2 (proj2 (proj2 S)))).
   + contradiction.
   + destruct S as [_ [l [U _]]]. exact U.
Qed.
End Graph.

Print Assumptions chain_frame.



Print Assumptions chain_prefix.

Print Assumptions chain_call_prefix.
