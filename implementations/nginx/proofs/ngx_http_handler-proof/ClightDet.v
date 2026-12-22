(** * Clight steps with no external event are deterministic

    CompCert proves Clight receptive, not determinate.  Here: [eval_expr],
    [eval_lvalue], [assign_loc] and [function_entry2] are functional
    ([eval_det], [assign_loc_det], [entry2_det]), so a step of [step2] from
    a state that is neither an external call nor a builtin has one
    successor and the empty trace ([step2_det]).

    [first_call ge fd s s']: [s'] is the first state, on the execution from
    [s], that calls the function [fd].  [quiet_first_call]: if some
    execution reaches such a state through quiet states only, every
    [first_call] from [s] ends there.  This is what turns one execution
    into a statement about all of them. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Events Globalenvs Smallstep.
From compcert Require Import Ctypes Cop Clight.
Import ListNotations.

Section Det.
  Variable ge : genv.

  Lemma load_bitfield_det ty sz sg p w m a v1 v2 :
    load_bitfield ty sz sg p w m a v1 -> load_bitfield ty sz sg p w m a v2 -> v1 = v2.
  Proof. intros A B. inv A; inv B. congruence. Qed.

  Lemma deref_loc_det ty m b o bf v1 v2 : deref_loc ty m b o bf v1 -> deref_loc ty m b o bf v2 -> v1 = v2.
  Proof. intros A B. inv A; inv B; try congruence. eapply load_bitfield_det; eassumption. Qed.

  Lemma assign_loc_det ty m b o bf v m1 m2 :
    assign_loc ge ty m b o bf v m1 -> assign_loc ge ty m b o bf v m2 -> m1 = m2.
  Proof.
    intros A B. inv A; inv B; try congruence.
    repeat match goal with H : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv H end. congruence.
  Qed.

  Ltac no_lv := try match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [inv H] end.
  Ltac usex := match goal with IH : _, H : eval_expr _ _ _ _ _ _ |- _ =>
    let E := fresh "E" in pose proof (IH _ H) as E; clear IH; inv E end.

  Lemma eval_det e le m :
    (forall a v1, eval_expr ge e le m a v1 -> forall v2, eval_expr ge e le m a v2 -> v1 = v2) /\
    (forall a b1 o1 f1, eval_lvalue ge e le m a b1 o1 f1 ->
       forall b2 o2 f2, eval_lvalue ge e le m a b2 o2 f2 -> b1 = b2 /\ o1 = o2 /\ f1 = f2).
  Proof.
    apply eval_expr_lvalue_ind.
    - intros i ty v2 H. inv H; no_lv. reflexivity.
    - intros i ty v2 H. inv H; no_lv. reflexivity.
    - intros i ty v2 H. inv H; no_lv. reflexivity.
    - intros i ty v2 H. inv H; no_lv. reflexivity.
    - intros id ty v L v2 H. inv H; no_lv. congruence.
    - intros a ty loc ofs _ IH v2 H. inv H; no_lv.
      match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (IH _ _ _ H) as (-> & -> & _) end. reflexivity.
    - intros op a ty v1 v _ IH S v2 H. inv H; no_lv. usex. congruence.
    - intros op a1 a2 ty v1 v2 v _ IH1 _ IH2 S v3 H. inv H; no_lv.
      match goal with H1 : eval_expr _ _ _ _ a1 _, H2 : eval_expr _ _ _ _ a2 _ |- _ =>
        pose proof (IH1 _ H1); pose proof (IH2 _ H2) end. congruence.
    - intros a ty v1 v _ IH S v2 H. inv H; no_lv. usex. congruence.
    - intros t1 ty v2 H. inv H; no_lv. reflexivity.
    - intros t1 ty v2 H. inv H; no_lv. reflexivity.
    - intros a loc ofs bf v L IH D v2 H. inv H; try solve [inv L].
      match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (IH _ _ _ H) as (-> & -> & ->) end.
      eapply deref_loc_det; eassumption.
    - intros id l ty L b2 o2 f2 H. inv H; [repeat split; congruence|congruence].
    - intros id l ty L F b2 o2 f2 H. inv H; [congruence|repeat split; congruence].
    - intros a ty l ofs _ IH b2 o2 f2 H. inv H. usex. auto.
    - intros a i ty l ofs id co att delta bf _ IH T C F b2 o2 f2 H. inv H; [|congruence]. usex.
      repeat split; congruence.
    - intros a i ty l ofs id co att delta bf _ IH T C F b2 o2 f2 H. inv H; [congruence|]. usex.
      repeat split; congruence.
  Qed.

  Lemma expr_det e le m a v1 v2 : eval_expr ge e le m a v1 -> eval_expr ge e le m a v2 -> v1 = v2.
  Proof. intros A B. exact (proj1 (eval_det e le m) a v1 A v2 B). Qed.

  Lemma lvalue_det e le m a b1 o1 f1 b2 o2 f2 :
    eval_lvalue ge e le m a b1 o1 f1 -> eval_lvalue ge e le m a b2 o2 f2 -> b1 = b2 /\ o1 = o2 /\ f1 = f2.
  Proof. intros A B. exact (proj2 (eval_det e le m) a b1 o1 f1 A b2 o2 f2 B). Qed.

  Lemma exprlist_det e le m al tl v1 : eval_exprlist ge e le m al tl v1 -> forall v2, eval_exprlist ge e le m al tl v2 -> v1 = v2.
  Proof.
    induction 1 as [|a bl ty tyl x1 x2 vl E C L IH]; intros v2 B; inv B; [reflexivity|].
    match goal with H : eval_expr _ _ _ _ a ?w |- _ => assert (x1 = w) by (eapply expr_det; eassumption); subst end.
    f_equal; [congruence|auto].
  Qed.

  Lemma alloc_det e m vs e1 m1 : alloc_variables ge e m vs e1 m1 -> forall e2 m2, alloc_variables ge e m vs e2 m2 -> e1 = e2 /\ m1 = m2.
  Proof.
    induction 1; intros e2' m2' B; inv B; [auto|].
    match goal with A : Mem.alloc ?m _ _ = _, A' : Mem.alloc ?m _ _ = _ |- _ => rewrite A in A'; inv A' end. auto.
  Qed.

  Lemma entry2_det f vs m e1 l1 m1 e2 l2 m2 :
    function_entry2 ge f vs m e1 l1 m1 -> function_entry2 ge f vs m e2 l2 m2 -> e1 = e2 /\ l1 = l2 /\ m1 = m2.
  Proof.
    intros A B. inv A; inv B.
    match goal with H1 : alloc_variables _ _ _ _ e1 _, H2 : alloc_variables _ _ _ _ e2 _ |- _ =>
      destruct (alloc_det _ _ _ _ _ H1 _ _ H2) as [-> ->] end.
    repeat split; congruence.
  Qed.

  (** States whose steps raise no event: not a builtin, not an external call. *)
  Definition quiet (s : state) : Prop :=
    match s with
    | State _ (Sbuiltin _ _ _ _) _ _ _ _ => False
    | Callstate (External _ _ _ _) _ _ _ => False
    | _ => True
    end.

  Ltac same :=
    repeat match goal with
    | A : eval_expr _ ?e ?le ?m ?a ?v, B : eval_expr _ ?e ?le ?m ?a ?w |- _ =>
        lazymatch v with w => fail | _ => idtac end;
        let E := fresh in assert (E : v = w) by (eapply expr_det; eassumption); (subst v || subst w || (inv E))
    | A : eval_exprlist _ ?e ?le ?m ?a ?t ?v, B : eval_exprlist _ ?e ?le ?m ?a ?t ?w |- _ =>
        lazymatch v with w => fail | _ => idtac end;
        assert (v = w) by (eapply exprlist_det; eassumption); subst
    end.

  Theorem step2_det s t1 s1 t2 s2 : quiet s -> step2 ge s t1 s1 -> step2 ge s t2 s2 ->
    t1 = E0 /\ t2 = E0 /\ s1 = s2.
  Proof.
    intros Q A B. unfold step2 in *.
    inv A; inv B; cbn [quiet] in Q; try contradiction; same;
      repeat match goal with H : ?x = Sskip \/ _ |- _ => destruct H as [H|H]; try discriminate H; try subst end;
      try discriminate; try contradiction;
      try (repeat split; congruence).
    - match goal with A1 : eval_lvalue _ _ _ _ _ _ _ _, A2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
        destruct (lvalue_det _ _ _ _ _ _ _ _ _ _ A1 A2) as (-> & -> & ->) end.
      match goal with H1 : sem_cast ?a ?b ?c ?d = Some ?x, H2 : sem_cast ?a ?b ?c ?d = Some ?y |- _ =>
        assert (x = y) by congruence; subst end.
      match goal with A1 : assign_loc _ _ _ _ _ _ _ ?m1, A2 : assign_loc _ _ _ _ _ _ _ ?m2 |- _ =>
        rewrite (assign_loc_det _ _ _ _ _ _ _ _ A1 A2) end. auto.
    - match goal with H1 : classify_fun ?a = _, H2 : classify_fun ?a = _ |- _ => rewrite H1 in H2; inv H2 end.
      same. repeat split; congruence.
    - match goal with H1 : bool_val ?v ?t ?m = Some ?x, H2 : bool_val ?v ?t ?m = Some ?y |- _ =>
        assert (x = y) by congruence; subst end. auto.
    - match goal with A1 : function_entry2 _ _ _ _ _ _ _, A2 : function_entry2 _ _ _ _ _ _ _ |- _ =>
        destruct (entry2_det _ _ _ _ _ _ _ _ _ A1 A2) as (-> & -> & ->) end. auto.
  Qed.

  (** ** The first call of a function *)

  Definition calls (fd : fundef) (s : state) : Prop :=
    match s with Callstate fd' _ _ _ => fd' = fd | _ => False end.

  Inductive first_call (fd : fundef) : state -> state -> Prop :=
  | FC_here s : calls fd s -> first_call fd s s
  | FC_step s t s1 s2 : ~ calls fd s -> step2 ge s t s1 -> first_call fd s1 s2 -> first_call fd s s2.

  Inductive quiet_path (fd : fundef) : state -> state -> Prop :=
  | QP_here s : quiet_path fd s s
  | QP_step s s1 s2 : quiet s -> ~ calls fd s -> step2 ge s E0 s1 -> quiet_path fd s1 s2 -> quiet_path fd s s2.

  Lemma qp_trans fd a b c : quiet_path fd a b -> quiet_path fd b c -> quiet_path fd a c.
  Proof. induction 1; intros H'; [exact H'|]. eapply QP_step; eauto. Qed.

  Theorem quiet_first_call fd s s1 s2 : quiet_path fd s s1 -> calls fd s1 -> first_call fd s s2 -> s2 = s1.
  Proof.
    induction 1 as [s|s s' s1 Q N St P IH]; intros C F.
    - inv F; [reflexivity|contradiction].
    - inv F; [contradiction|].
      match goal with H : step2 _ _ ?t _ |- _ => destruct (step2_det _ _ _ _ _ Q St H) as (_ & _ & E) end. subst. auto.
  Qed.

  Lemma quiet_is_first fd s s1 : quiet_path fd s s1 -> calls fd s1 -> first_call fd s s1.
  Proof. induction 1; intros C; [apply FC_here; exact C|]. eapply FC_step; eauto. Qed.
End Det.
