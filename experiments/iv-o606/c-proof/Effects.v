From Stdlib Require Import List ZArith.
From compcert Require Import Coqlib Maps Integers Values AST Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight ClightBigstep.

Section Check.
Variable ge : genv.
Variable Inv : temp_env -> mem -> Prop.
Definition set_ok id a := forall e le m v, Inv le m -> eval_expr ge e le m a v -> Inv (PTree.set id v le) m.
Definition store_ok a := forall e le m loc ofs bf v m', Inv le m ->
  eval_lvalue ge e le m a loc ofs bf -> assign_loc ge (typeof a) m loc ofs bf v m' -> Inv le m'.
Definition assign_ok a rhs := forall e le m loc ofs bf v0 v m', Inv le m ->
  eval_lvalue ge e le m a loc ofs bf -> eval_expr ge e le m rhs v0 ->
  sem_cast v0 (typeof rhs) (typeof a) m = Some v ->
  assign_loc ge (typeof a) m loc ofs bf v m' -> Inv le m'.
Lemma store_assign a rhs : store_ok a -> assign_ok a rhs.
Proof. unfold store_ok, assign_ok. eauto. Qed.
Fixpoint certified s : Prop :=
 match s with
 | Sskip | Sbreak | Scontinue | Sreturn _ => True
 | Sset id a => set_ok id a
 | Sassign a rhs => assign_ok a rhs
 | Ssequence a b | Sloop a b => certified a /\ certified b
 | Sifthenelse _ a b => certified a /\ certified b
 | _ => False
 end.
Theorem effects e le m s t le' m' out : exec_stmt function_entry2 ge e le m s t le' m' out ->
 certified s -> Inv le m -> Inv le' m'.
Proof.
 intro E. induction E; cbn; intros C I; try contradiction; try assumption.
 - eapply C; eauto.
 - eapply C; eauto.
 - destruct C. apply IHE2; auto.
 - destruct C. apply IHE; auto.
 - destruct C. apply IHE; auto. destruct b; auto.
 - destruct C. apply IHE; auto.
 - destruct C. apply IHE2; auto.
 - destruct C. apply IHE3; [split; auto|]. apply IHE2; auto.
Qed.
End Check.
Print Assumptions effects.
