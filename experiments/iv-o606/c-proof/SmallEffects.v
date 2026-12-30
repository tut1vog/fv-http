From Stdlib Require Import List ZArith.
From compcert Require Import Coqlib Maps Integers Values AST Memory Events Globalenvs Smallstep.
From compcert Require Import Ctypes Cop Clight.
From NginxFV Require Import Effects.
Section Steps.
Variable ge : genv.
Variable Inv : temp_env -> mem -> Prop.
Let C := certified ge Inv.
Fixpoint stack_ok k : Prop :=
 match k with
 | Kstop => True
 | Kseq s k => C s /\ stack_ok k
 | Kloop1 s1 s2 k | Kloop2 s1 s2 k => C s1 /\ C s2 /\ stack_ok k
 | _ => False
 end.
Definition state_ok s : Prop :=
 match s with
 | State f s k e le m => e = empty_env /\ C s /\ stack_ok k /\ Inv le m
 | Returnstate v k m => k = Kstop /\ exists le, Inv le m
 | _ => False
 end.
Lemma stack_call k : stack_ok k -> call_cont k = Kstop.
Proof. induction k; cbn; intuition. Qed.
Theorem step_preserves s t s' : step2 ge s t s' -> state_ok s -> state_ok s'.
Proof.
 intros S. unfold step2 in S. inversion S; subst; cbn [state_ok C certified stack_ok];
 intros SAFE; try contradiction.
 all: try destruct SAFE as (E & C0 & K & I).
 all: subst; cbn [blocks_of_env empty_env] in *.
 all: try solve [intuition eauto using stack_call].
 - destruct b; tauto.
 - split; [auto using stack_call|].
   match goal with F : Mem.free_list _ _ = Some _ |- _ => cbn in F; injection F as <- end. eauto.
 - split; [auto using stack_call|].
   match goal with F : Mem.free_list _ _ = Some _ |- _ => cbn in F; injection F as <- end. eauto.
 - split; [destruct k; cbn in *; tauto|].
   match goal with F : Mem.free_list _ _ = Some _ |- _ => cbn in F; injection F as <- end. eauto.
 - destruct SAFE as [BAD _]. discriminate.
Qed.
Theorem prefix_preserves s t s' : star step2 ge s t s' -> state_ok s -> state_ok s'.
Proof. induction 1; eauto using step_preserves. Qed.
Lemma enter_ok f args m t s : fn_vars f = nil -> C (fn_body f) ->
 (forall le, bind_parameter_temps (fn_params f) args
   (create_undef_temps (fn_temps f)) = Some le -> Inv le m) ->
 step2 ge (Callstate (Internal f) args Kstop m) t s -> state_ok s.
Proof.
 intros Vars Cert Init S. unfold step2 in S. inversion S; subst.
 match goal with E : function_entry2 _ _ _ _ _ _ _ |- _ => inversion E; subst end.
 match goal with A : alloc_variables _ _ _ _ _ _ |- _ => rewrite Vars in A; inversion A; subst end.
 cbn [state_ok stack_ok]. repeat split; auto.
Qed.
Theorem call_prefix f args m t s : fn_vars f = nil -> C (fn_body f) ->
 (forall le, bind_parameter_temps (fn_params f) args
   (create_undef_temps (fn_temps f)) = Some le -> Inv le m) ->
 star step2 ge (Callstate (Internal f) args Kstop m) t s ->
 s = Callstate (Internal f) args Kstop m \/ state_ok s.
Proof.
 intros Vars Cert Init R. inversion R; subst; [left; reflexivity|].
 right. eapply prefix_preserves; [eassumption|]. eapply enter_ok; eauto.
Qed.
End Steps.
Print Assumptions prefix_preserves.
