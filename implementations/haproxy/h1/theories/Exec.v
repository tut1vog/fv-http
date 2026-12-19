(** * One Clight step at a time

    [r_*]: for each statement form, the step [step2] takes from it, stated
    backwards on [reaches].  The tactic [run] picks the lemma from the shape
    of the statement and continuation.

    Temporaries and local variables are tracked by the hypotheses
    [temps le L] and [vars e V]: association lists, so that a lookup is a
    computation on concrete identifiers. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Temporaries and variables *)

Fixpoint assoc {A} (id : ident) (l : list (ident * A)) : option A :=
  match l with
  | [] => None
  | (i, v) :: l' => if Pos.eqb id i then Some v else assoc id l'
  end.

Fixpoint rm {A} (id : ident) (l : list (ident * A)) : list (ident * A) :=
  match l with
  | [] => []
  | (i, v) :: l' => if Pos.eqb id i then rm id l' else (i, v) :: rm id l'
  end.

Definition temps (le : temp_env) (L : list (ident * val)) : Prop :=
  forall id v, assoc id L = Some v -> le ! id = Some v.

Lemma temps_get le L id v : temps le L -> assoc id L = Some v -> le ! id = Some v.
Proof. intros H. apply H. Qed.

Lemma assoc_rm {A} id i (l : list (ident * A)) : id <> i -> assoc id (rm i l) = assoc id l.
Proof.
  intros Hne. induction l as [|[j w] l IH]; [reflexivity|]. simpl.
  destruct (Pos.eqb i j) eqn:E1, (Pos.eqb id j) eqn:E2; simpl; try rewrite E2; auto.
  apply Pos.eqb_eq in E1, E2. subst. congruence.
Qed.

Lemma temps_set le L id v : temps le L -> temps (PTree.set id v le) ((id, v) :: rm id L).
Proof.
  intros H j w Hj. simpl in Hj. destruct (Pos.eqb j id) eqn:E.
  - apply Pos.eqb_eq in E. subst. inversion Hj. apply PTree.gss.
  - apply Pos.eqb_neq in E. rewrite PTree.gso by exact E. apply H.
    rewrite assoc_rm in Hj by exact E. exact Hj.
Qed.

Lemma temps_weaken le L L' : temps le L -> (forall id v, assoc id L' = Some v -> assoc id L = Some v) -> temps le L'.
Proof. intros H Hs id v Hv. apply H, Hs, Hv. Qed.

Definition vars (e : env) (V : list (ident * (block * type))) : Prop :=
  forall id x, assoc id V = Some x -> e ! id = Some x.

(** Globals are not shadowed by locals: [e ! id = None]. *)
Definition novar (e : env) (ids : list ident) : Prop := forall id, In id ids -> e ! id = None.

(** ** Statements *)

Section STEPS.
Variable P : state -> Prop.

Lemma r_seq f s1 s2 k e le m :
  reaches (State f s1 (Kseq s2 k) e le m) P -> reaches (State f (Ssequence s1 s2) k e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_skip_seq f s k e le m :
  reaches (State f s k e le m) P -> reaches (State f Sskip (Kseq s k) e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_continue_seq f s k e le m :
  reaches (State f Scontinue k e le m) P -> reaches (State f Scontinue (Kseq s k) e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_break_seq f s k e le m :
  reaches (State f Sbreak k e le m) P -> reaches (State f Sbreak (Kseq s k) e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_set f id a k e le m v :
  eval_expr ge e le m a v ->
  reaches (State f Sskip k e (PTree.set id v le) m) P -> reaches (State f (Sset id a) k e le m) P.
Proof. intros H. apply reaches_step. constructor. exact H. Qed.

Lemma r_if f a s1 s2 k e le m v b :
  eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b ->
  reaches (State f (if b then s1 else s2) k e le m) P ->
  reaches (State f (Sifthenelse a s1 s2) k e le m) P.
Proof. intros H1 H2. apply reaches_step. econstructor; eauto. Qed.

Lemma r_assign f a1 a2 k e le m b ofs v2 v ch m' :
  eval_lvalue ge e le m a1 b ofs Full -> eval_expr ge e le m a2 v2 ->
  sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
  access_mode (typeof a1) = By_value ch ->
  Ptrofs.unsigned ofs + size_chunk ch <= Ptrofs.modulus ->
  Mem.store ch m b (Ptrofs.unsigned ofs) v = Some m' ->
  reaches (State f Sskip k e le m') P -> reaches (State f (Sassign a1 a2) k e le m) P.
Proof.
  intros H1 H2 H3 H4 H0 H5. apply reaches_step.
  eapply step_assign; [exact H1|exact H2|exact H3|eapply assign_loc_value; [exact H4|]].
  simpl. destruct (zle _ _); [exact H5|lia].
Qed.

Lemma r_assign_copy f a1 a2 k e le m b ofs b' ofs' bytes m' :
  eval_lvalue ge e le m a1 b ofs Full -> eval_expr ge e le m a2 (Vptr b' ofs') ->
  typeof a2 = typeof a1 ->
  access_mode (typeof a1) = By_copy ->
  (alignof_blockcopy ge (typeof a1) | Ptrofs.unsigned ofs') ->
  (alignof_blockcopy ge (typeof a1) | Ptrofs.unsigned ofs) ->
  b' <> b \/ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
          \/ Ptrofs.unsigned ofs' + sizeof ge (typeof a1) <= Ptrofs.unsigned ofs
          \/ Ptrofs.unsigned ofs + sizeof ge (typeof a1) <= Ptrofs.unsigned ofs' ->
  Mem.loadbytes m b' (Ptrofs.unsigned ofs') (sizeof ge (typeof a1)) = Some bytes ->
  Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = Some m' ->
  reaches (State f Sskip k e le m') P -> reaches (State f (Sassign a1 a2) k e le m) P.
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9. apply reaches_step.
  eapply step_assign with (v := Vptr b' ofs');
    [exact H1|exact H2| |eapply assign_loc_copy; [exact H4|intros; exact H5|intros; exact H6|exact H7|exact H8|exact H9]].
  rewrite H3. destruct (typeof a1) as [| [] []| | [] | | | | |]; try discriminate H4;
  unfold sem_cast; simpl; rewrite ?dec_eq_true; reflexivity.
Qed.

Lemma r_loop f s1 s2 k e le m :
  reaches (State f s1 (Kloop1 s1 s2 k) e le m) P -> reaches (State f (Sloop s1 s2) k e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_skip_loop1 f s1 s2 k e le m :
  reaches (State f s2 (Kloop2 s1 s2 k) e le m) P -> reaches (State f Sskip (Kloop1 s1 s2 k) e le m) P.
Proof. apply reaches_step. constructor. auto. Qed.

Lemma r_continue_loop1 f s1 s2 k e le m :
  reaches (State f s2 (Kloop2 s1 s2 k) e le m) P -> reaches (State f Scontinue (Kloop1 s1 s2 k) e le m) P.
Proof. apply reaches_step. constructor. auto. Qed.

Lemma r_break_loop1 f s1 s2 k e le m :
  reaches (State f Sskip k e le m) P -> reaches (State f Sbreak (Kloop1 s1 s2 k) e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_skip_loop2 f s1 s2 k e le m :
  reaches (State f (Sloop s1 s2) k e le m) P -> reaches (State f Sskip (Kloop2 s1 s2 k) e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_break_loop2 f s1 s2 k e le m :
  reaches (State f Sskip k e le m) P -> reaches (State f Sbreak (Kloop2 s1 s2 k) e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_skip_switch f k e le m :
  reaches (State f Sskip k e le m) P -> reaches (State f Sskip (Kswitch k) e le m) P.
Proof. apply reaches_step. constructor. auto. Qed.

Lemma r_break_switch f k e le m :
  reaches (State f Sskip k e le m) P -> reaches (State f Sbreak (Kswitch k) e le m) P.
Proof. apply reaches_step. constructor. auto. Qed.

Lemma r_continue_switch f k e le m :
  reaches (State f Scontinue k e le m) P -> reaches (State f Scontinue (Kswitch k) e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_label f l s k e le m :
  reaches (State f s k e le m) P -> reaches (State f (Slabel l s) k e le m) P.
Proof. apply reaches_step. constructor. Qed.

Lemma r_goto f l k e le m s' k' :
  find_label l (fn_body f) (call_cont k) = Some (s', k') ->
  reaches (State f s' k' e le m) P -> reaches (State f (Sgoto l) k e le m) P.
Proof. intros H. apply reaches_step. econstructor. exact H. Qed.

Lemma r_switch f a sl k e le m v n :
  eval_expr ge e le m a v -> sem_switch_arg v (typeof a) = Some n ->
  reaches (State f (seq_of_labeled_statement (select_switch n sl)) (Kswitch k) e le m) P ->
  reaches (State f (Sswitch a sl) k e le m) P.
Proof. intros H1 H2. apply reaches_step. econstructor; eauto. Qed.

Lemma r_return1 f a k e le m v v' m' :
  eval_expr ge e le m a v -> sem_cast v (typeof a) (fn_return f) m = Some v' ->
  Mem.free_list m (blocks_of_env ge e) = Some m' ->
  P (Returnstate v' (call_cont k) m') ->
  reaches (State f (Sreturn (Some a)) k e le m) P.
Proof. intros H1 H2 H3 H4. eapply reaches_step; [econstructor; eauto|]. apply reaches_now, H4. Qed.

Lemma r_return0 f k e le m m' :
  Mem.free_list m (blocks_of_env ge e) = Some m' ->
  P (Returnstate Vundef (call_cont k) m') ->
  reaches (State f (Sreturn None) k e le m) P.
Proof. intros H1 H2. eapply reaches_step; [econstructor; eauto|]. apply reaches_now, H2. Qed.

Lemma r_skip_call f k e le m m' :
  is_call_cont k -> Mem.free_list m (blocks_of_env ge e) = Some m' ->
  P (Returnstate Vundef k m') ->
  reaches (State f Sskip k e le m) P.
Proof. intros H1 H2 H3. eapply reaches_step; [econstructor; eauto|]. apply reaches_now, H3. Qed.

(** A call: the callee's run is given by its own lemma ([Q]). *)
Lemma r_call f optid a al k e le m tyargs tyres cconv vf vargs fd (Q : state -> Prop) :
  classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
  eval_expr ge e le m a vf -> eval_exprlist ge e le m al tyargs vargs ->
  Genv.find_funct ge vf = Some fd -> type_of_fundef fd = Tfunction tyargs tyres cconv ->
  reaches (Callstate fd vargs (Kcall optid f e le k) m) Q ->
  (forall S, Q S -> reaches S P) ->
  reaches (State f (Scall optid a al) k e le m) P.
Proof.
  intros H1 H2 H3 H4 H5 H6 H7. eapply reaches_step; [econstructor; eauto|].
  eapply reaches_trans; [exact H6|exact H7].
Qed.

Lemma r_returnstate v optid f e le k m :
  reaches (State f Sskip k e (set_opttemp optid v le) m) P ->
  reaches (Returnstate v (Kcall optid f e le k) m) P.
Proof. apply reaches_step. constructor. Qed.

End STEPS.

(** ** Function entry *)

Lemma r_entry f vargs k m e le m1 (P : state -> Prop) :
  function_entry2 ge f vargs m e le m1 ->
  reaches (State f (fn_body f) k e le m1) P ->
  reaches (Callstate (Internal f) vargs k m) P.
Proof. intros H. apply reaches_step. econstructor. exact H. Qed.

(** ** Function entry: temporaries and variables *)

Lemma temps_of_forall le L : Forall (fun p => le ! (fst p) = Some (snd p)) L -> temps le L.
Proof.
  intros H id v. induction H as [|[i w] L Hp _ IH]; simpl; [discriminate|].
  destruct (Pos.eqb id i) eqn:E; [|exact IH].
  apply Pos.eqb_eq in E. subst. intros Hv. inversion Hv. subst. exact Hp.
Qed.

Lemma vars_of_forall e V : Forall (fun p => e ! (fst p) = Some (snd p)) V -> vars e V.
Proof.
  intros H id v. induction H as [|[i w] L Hp _ IH]; simpl; [discriminate|].
  destruct (Pos.eqb id i) eqn:E; [|exact IH].
  apply Pos.eqb_eq in E. subst. intros Hv. inversion Hv. subst. exact Hp.
Qed.

Lemma temps_set' le L id v : temps le L -> temps (PTree.set id v le) ((id, v) :: L).
Proof.
  intros H j w Hj. simpl in Hj. destruct (Pos.eqb j id) eqn:E.
  - apply Pos.eqb_eq in E. subst. inversion Hj. apply PTree.gss.
  - apply Pos.eqb_neq in E. rewrite PTree.gso by exact E. apply H. exact Hj.
Qed.
