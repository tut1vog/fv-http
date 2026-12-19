(** * funspec_sub with an update of ghost state before the call

    [NDsubsume_subsume] (VST floyd/subsume_funspec.v) with the
    precondition's entailment under [fupd]: the adapter of a handler
    whose contract keeps its own record (ghost state) allocates the
    record there, and drops it after (own_dealloc). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require VST.veric.slice.
Local Open Scope logic.

Definition NDfunspec_sub_fupd (f1 f2 : funspec) :=
match f1 with
| mk_funspec tpsig1 cc1 (rmaps.ConstType A1) P1 Q1 _ _ =>
    match f2 with
    | mk_funspec tpsig2 cc2 (rmaps.ConstType As) P2 Q2 _ _ =>
        (tpsig1=tpsig2 /\ cc1=cc2) /\
        forall x2 (gargs:argsEnviron),
        ((!! (argsHaveTyps(snd gargs)(fst tpsig1)) && P2 nil x2 gargs)
         |-- |={Ensembles.Full_set}=> (EX x1:_, EX F:_,
                           (F * (P1 nil x1 gargs)) &&
                               (!! (forall rho',
                                           ((!! (ve_of rho' = Map.empty (block * type))) &&
                                                 (F * (Q1 nil x1 rho')))
                                         |-- (Q2 nil x2 rho')))))
 | _ => False end
 | _ => False end.

Lemma NDsubsume_subsume_fupd f1 f2 :
  is_NDfunspec f2 -> NDfunspec_sub_fupd f1 f2 -> funspec_sub f1 f2.
Proof.
  intros H0 H1.
  destruct f1, f2; hnf in H1.
  destruct A; try contradiction. destruct A0; try contradiction.
  destruct H1 as [[Et Ec] H3]; split; [split; auto|].
  subst t0 c0.
  intros ts1 x1 rho.
  specialize (H3 x1).
  simpl in H0.
  specialize (H0 ts1). destruct H0 as [H0 H0'].
  rewrite H0.
  eapply derives_trans; [apply H3 | clear H3 ].
  apply fupd_mono.
  apply (exp_right (@nil Type)). simpl.
  apply exp_derives; intros x2.
  apply exp_derives; intros F.
  apply andp_derives; trivial. simpl. apply prop_left. intro HH. apply prop_right.
  rewrite H0'. exact HH.
Qed.

(** A fresh record for a handler (its contract's [ghost_var gsh1 l g]). *)
Lemma new_record {A : Type} (v : A) :
  emp |-- |={Ensembles.Full_set}=> EX g : gname, ghost_var slice.gsh1 v g.
Proof.
  unfold ghost_var. eapply derives_trans; [apply (own_alloc(RA := @pos_PCM (discrete_PCM A)) (Some (slice.gsh1, v)))|].
  - simpl. apply slice.gsh1_not_bot.
  - apply bupd_fupd.
Qed.

(** [L |-- B * ?R]: [?R] becomes what is left of [L] after [B]. *)
Lemma emp_frame (P : mpred) : P |-- emp * P.
Proof. rewrite emp_sepcon; auto. Qed.

Ltac sep_list t :=
  match t with
  | ?x * ?y => let l1 := sep_list x in let l2 := sep_list y in constr:(l1 ++ l2)
  | _ => constr:([t])
  end.

Ltac frame_out :=
  match goal with |- ?L |-- ?B * ?R =>
    let l := sep_list L in let l := eval cbv [app] in l in
    let b := sep_list B in let b := eval cbv [app] in b in
    apply derives_trans with (fold_right_sepcon l);
    [ unfold fold_right_sepcon; cancel
    | apply derives_trans with (fold_right_sepcon b * R);
      [ cancel_for_evar_frame; try apply emp_frame | unfold fold_right_sepcon; cancel ] ]
  end.
