(* PF12–PF17: proof routes, partial proofs, residual obligations and
   alternative proofs.

   PF-II asks what an unfinished safety proof has rigorously established.
   The answers here, over the objects of PFOblig.v:
   - a route is sound, and so is every partial state of it: what is
     proved can be discharged, leaving a conditional guarantee whose
     premise is exactly the residual obligations (PF12, PF15, PF16);
   - an obligation of a route is a sufficient condition, not in general a
     necessary one; refuting it kills the route but says nothing about
     the goal unless the route is exact (PF13, PF14, PF16);
   - another route can still succeed: the inductive-invariant example
     shows a specification barrier on a system that is safe (PF17);
   - the barrier tags have the semantic readings stated at the end, and
     the tags themselves carry no semantic content (PF17).

   No axiom is used; nothing classical is needed.  Decidable equality of
   obligation names is taken as an explicit argument where a single
   obligation is singled out. *)

From Stdlib Require Import List Lia.
Import ListNotations.
From FvHttp Require Import PFTrace PFOblig.

(* ------------------------------------------------------------------ *)
(* PF12. Decomposition soundness.                                       *)

(* PF12: a complete state that is correct for w0 proves the goal at w0. *)
Theorem pf12_allproved_goal : forall F (R : Route F) st w0,
  AllProved R st -> Valid R st w0 -> Goal F w0.
Proof.
  intros F R st w0 Ha Hv. apply (rsound R). intros i Hi.
  exact (proj1 (Hv i Hi) (Ha i Hi)).
Qed.

(* PF12: a complete state entails the goal in every world it leaves open. *)
Theorem pf12_allproved_entails : forall F (R : Route F) st,
  AllProved R st -> Entails R st (Goal F).
Proof. intros F R st Ha w Hf; exact (pf12_allproved_goal F R st w Ha Hf). Qed.

(* The frame whose goal is a given condition on the same worlds. *)
Definition sub_frame (F : Frame) (C : W F -> Prop) : Frame :=
  {| W := W F; Goal := C |}.

Section Compose.
  Context {F : Frame} (R : Route F)
          (eqd : forall x y : I R, {x = y} + {x <> y})
          (i0 : I R) (R' : Route (sub_frame F (ob R i0))).

  Definition comp_ob (k : I R + I R') (w : W F) : Prop :=
    match k with inl i => ob R i w | inr j => ob R' j w end.

  Definition comp_idx : list (I R + I R') :=
    map inl (remove eqd i0 (idx R)) ++ map inr (idx R').

  Lemma comp_rsound : forall w,
    (forall k, In k comp_idx -> comp_ob k w) -> Goal F w.
  Proof.
    intros w H. apply (rsound R). intros i Hi.
    destruct (eqd i i0) as [->|Hne].
    - exact (rsound R' w (fun j Hj =>
               H (inr j) (in_or_app _ _ _ (or_intror (in_map _ _ _ Hj))))).
    - exact (H (inl i) (in_or_app _ _ _
               (or_introl (in_map _ _ _ (in_in_remove eqd _ Hne Hi))))).
  Qed.

  (* Obligation i0 of R replaced by the obligations of the sub-route R'. *)
  Definition compose : Route F :=
    @Build_Route F (I R + I R') comp_ob comp_idx comp_rsound.

  Lemma comp_idx_inl : forall i, In (inl i) comp_idx -> In i (idx R) /\ i <> i0.
  Proof.
    intros i H. apply in_app_or in H. destruct H as [H|H];
      apply in_map_iff in H; destruct H as [x [E Hx]]; try discriminate.
    injection E as ->. exact (in_remove eqd _ _ _ Hx).
  Qed.

  Lemma comp_idx_inr : forall j, In (inr j) comp_idx -> In j (idx R').
  Proof.
    intros j H. apply in_app_or in H. destruct H as [H|H];
      apply in_map_iff in H; destruct H as [x [E Hx]]; try discriminate.
    injection E as ->. exact Hx.
  Qed.

  (* PF12: soundness of refining obligation i0 by a sub-route. *)
  Theorem pf12_compose_sound : forall w,
    (forall i, In i (idx R) -> i <> i0 -> ob R i w) ->
    (forall j, In j (idx R') -> ob R' j w) -> Goal F w.
  Proof.
    intros w H1 H2. apply comp_rsound. intros [i|j] Hk; simpl.
    - destruct (comp_idx_inl i Hk) as [Hi Hne]. exact (H1 i Hi Hne).
    - exact (H2 j (comp_idx_inr j Hk)).
  Qed.

  Definition comp_st (st : PState R) (st' : PState R') : PState compose :=
    fun k => match k with inl i => st i | inr j => st' j end.

  (* PF12: facts of the two partial states are facts of the composed state. *)
  Theorem pf12_compose_facts : forall st st' w,
    Facts R st w -> Facts R' st' w -> Facts compose (comp_st st st') w.
  Proof.
    intros st st' w H1 H2 [i|j] Hk; simpl.
    - exact (H1 i (proj1 (comp_idx_inl i Hk))).
    - exact (H2 j (comp_idx_inr j Hk)).
  Qed.

  (* PF12: R proved except i0, and R' proved, give a complete composed state. *)
  Theorem pf12_compose_allproved : forall st st',
    (forall i, In i (idx R) -> i <> i0 -> st i = Proved) ->
    AllProved R' st' -> AllProved compose (comp_st st st').
  Proof.
    intros st st' H1 H2 [i|j] Hk; simpl.
    - destruct (comp_idx_inl i Hk) as [Hi Hne]. exact (H1 i Hi Hne).
    - exact (H2 j (comp_idx_inr j Hk)).
  Qed.
End Compose.

(* An exact route: every obligation is necessary for the goal. *)
Definition Exact {F} (R : Route F) : Prop :=
  forall w, Goal F w -> forall i, In i (idx R) -> ob R i w.

(* PF12: for an exact route the goal is equivalent to the conjunction. *)
Theorem pf12_exact_iff : forall F (R : Route F), Exact R ->
  forall w, Goal F w <-> (forall i, In i (idx R) -> ob R i w).
Proof. intros F R Hx w; split; [exact (Hx w) | exact (rsound R w)]. Qed.

(* PF12: exactness is necessity of every obligation. *)
Theorem pf12_exact_necessary : forall F (R : Route F),
  Exact R <-> (forall i, In i (idx R) -> Necessary F (ob R i)).
Proof.
  intros F R; split.
  - intros Hx i Hi w Hg; exact (Hx w Hg i Hi).
  - intros Hn w Hg i Hi; exact (Hn i Hi w Hg).
Qed.

(* ------------------------------------------------------------------ *)
(* PF13/PF14. Sufficient versus necessary.                              *)

(* PF13: the conjunction of a route's obligations is sufficient. *)
Theorem pf13_route_sufficient : forall F (R : Route F),
  Sufficient F (fun w => forall i, In i (idx R) -> ob R i w).
Proof. intros F R; exact (rsound R). Qed.

(* Worked frame: worlds are numbers, the goal is n < 10. *)
Definition lt10 : Frame := {| W := nat; Goal := fun n => n < 10 |}.

Lemma r_zero_sound : forall n : nat, (forall i : unit, In i [tt] -> n = 0) -> n < 10.
Proof. intros n H. rewrite (H tt (or_introl eq_refl)). lia. Qed.

Lemma r_small_sound : forall n : nat, (forall i : unit, In i [tt] -> n < 5) -> n < 10.
Proof. intros n H. specialize (H tt (or_introl eq_refl)). lia. Qed.

(* Route 1: the single obligation n = 0.  Route 2: the single obligation n < 5. *)
Definition r_zero : Route lt10 :=
  @Build_Route lt10 unit (fun _ n => n = 0) [tt] r_zero_sound.
Definition r_small : Route lt10 :=
  @Build_Route lt10 unit (fun _ n => n < 5) [tt] r_small_sound.

(* PF14: a single obligation of a route need not be necessary. *)
Theorem pf14_single_not_necessary :
  exists F (R : Route F) i, In i (idx R) /\ ~ Necessary F (ob R i).
Proof.
  exists lt10, r_zero, tt. split; [left; reflexivity|].
  intro H. specialize (H 3). cbn in H. assert (3 = 0) by (apply H; lia). discriminate.
Qed.

(* PF14: refuting a necessary condition at w refutes the goal at w. *)
Theorem pf14_necessary_refute : forall F (C : W F -> Prop) w,
  Necessary F C -> ~ C w -> ~ Goal F w.
Proof. intros F C w Hn Hc Hg; exact (Hc (Hn w Hg)). Qed.

(* PF14: a refuted merely sufficient condition is compatible with the goal. *)
Theorem pf14_sufficient_refute_uninformative :
  exists F (C : W F -> Prop) w, Sufficient F C /\ ~ C w /\ Goal F w.
Proof.
  exists lt10, (fun n => n = 0), 3. cbn. split; [|split].
  - intros n ->; cbn; lia.
  - discriminate.
  - lia.
Qed.

(* PF14: "sufficient condition refuted implies goal false" is not a valid rule. *)
Theorem pf14_sufficient_refute_not_sound :
  ~ (forall F (C : W F -> Prop) w, Sufficient F C -> ~ C w -> ~ Goal F w).
Proof.
  intro H. destruct pf14_sufficient_refute_uninformative as [F [C [w [Hs [Hc Hg]]]]].
  exact (H F C w Hs Hc Hg).
Qed.

(* PF14: for a necessary and sufficient condition, refutation is refutation of the goal. *)
Theorem pf14_iff_refute : forall F (C : W F -> Prop),
  Necessary F C -> Sufficient F C -> forall w, ~ C w <-> ~ Goal F w.
Proof.
  intros F C Hn Hs w; split.
  - intros Hc Hg; exact (Hc (Hn w Hg)).
  - intros Hg Hc; exact (Hg (Hs w Hc)).
Qed.

(* ------------------------------------------------------------------ *)
(* PF15. Partial proofs.                                                *)

(* PF15: every partial state entails "residual obligations imply the goal". *)
Theorem pf15_partial_sound : forall F (R : Route F) st,
  Entails R st (fun w => Residual R st w -> Goal F w).
Proof.
  intros F R st w Hf Hr. apply (rsound R). intros i Hi.
  destruct (st i) eqn:E.
  - exact (proj1 (Hf i Hi) E).
  - apply (Hr i Hi). rewrite E; discriminate.
  - apply (Hr i Hi). rewrite E; discriminate.
Qed.

(* PF15: in the actual world, discharging the residual obligations gives the goal. *)
Theorem pf15_partial_valid : forall F (R : Route F) st w0,
  Valid R st w0 -> Residual R st w0 -> Goal F w0.
Proof. intros F R st w0 Hv; exact (pf15_partial_sound F R st w0 Hv). Qed.

(* Mark obligation i as proved, leaving the others unchanged. *)
Definition prove {F} (R : Route F) (eqd : forall x y : I R, {x = y} + {x <> y})
  (st : PState R) (i : I R) : PState R :=
  fun j => if eqd j i then Proved else st j.

Lemma prove_same : forall F (R : Route F) eqd st i, prove R eqd st i i = Proved.
Proof. intros; unfold prove; destruct (eqd i i); [reflexivity | contradiction]. Qed.

Lemma prove_other : forall F (R : Route F) eqd st i j,
  j <> i -> prove R eqd st i j = st j.
Proof. intros; unfold prove; destruct (eqd j i); [contradiction | reflexivity]. Qed.

(* PF15: the residual after proving i is the old residual without i. *)
Theorem pf15_prove_residual : forall F (R : Route F) eqd st i w,
  Residual R (prove R eqd st i) w <->
  (forall j, In j (idx R) -> j <> i -> st j <> Proved -> ob R j w).
Proof.
  intros F R eqd st i w; split.
  - intros H j Hj Hne Hp. apply (H j Hj). rewrite prove_other by exact Hne. exact Hp.
  - intros H j Hj Hp. destruct (eqd j i) as [->|Hne].
    + exfalso; exact (Hp (prove_same F R eqd st i)).
    + rewrite prove_other in Hp by exact Hne. exact (H j Hj Hne Hp).
Qed.

(* PF15: proving an obligation weakens the residual premise. *)
Theorem pf15_prove_residual_weaker : forall F (R : Route F) eqd st i w,
  Residual R st w -> Residual R (prove R eqd st i) w.
Proof.
  intros F R eqd st i w H. apply pf15_prove_residual.
  intros j Hj _ Hp; exact (H j Hj Hp).
Qed.

(* PF15: hence the new conditional guarantee implies the old one, pointwise. *)
Theorem pf15_prove_guarantee_stronger : forall F (R : Route F) eqd st i w,
  (Residual R (prove R eqd st i) w -> Goal F w) -> (Residual R st w -> Goal F w).
Proof.
  intros F R eqd st i w H Hr; exact (H (pf15_prove_residual_weaker F R eqd st i w Hr)).
Qed.

(* PF15: the state after the discharge still carries its conditional guarantee. *)
Corollary pf15_prove_partial_sound : forall F (R : Route F) eqd st i,
  Entails R (prove R eqd st i) (fun w => Residual R (prove R eqd st i) w -> Goal F w).
Proof. intros; apply pf15_partial_sound. Qed.

Lemma prove_facts_intro : forall F (R : Route F) eqd st i w,
  Facts R st w -> ob R i w -> Facts R (prove R eqd st i) w.
Proof.
  intros F R eqd st i w Hf Ho j Hj. destruct (eqd j i) as [->|Hne].
  - rewrite prove_same. split; [intros _; exact Ho | discriminate].
  - rewrite prove_other by exact Hne. exact (Hf j Hj).
Qed.

Lemma prove_facts_elim : forall F (R : Route F) eqd st i w,
  In i (idx R) -> st i <> Refuted -> Facts R (prove R eqd st i) w -> Facts R st w.
Proof.
  intros F R eqd st i w Hi Hnr Hf j Hj. destruct (eqd j i) as [->|Hne].
  - split.
    + intros _. apply (proj1 (Hf i Hi)). apply prove_same.
    + intro E; contradiction.
  - specialize (Hf j Hj). rewrite prove_other in Hf by exact Hne. exact Hf.
Qed.

(* PF15: a correct proof of i keeps the state correct for the actual world. *)
Theorem pf15_prove_valid : forall F (R : Route F) eqd st i w0,
  Valid R st w0 -> ob R i w0 -> Valid R (prove R eqd st i) w0.
Proof. intros; apply prove_facts_intro; assumption. Qed.

(* PF15: monotonicity: discharging a non-refuted obligation keeps every guarantee. *)
Theorem pf15_prove_monotone : forall F (R : Route F) eqd st i (Q : W F -> Prop),
  In i (idx R) -> st i <> Refuted -> Entails R st Q -> Entails R (prove R eqd st i) Q.
Proof.
  intros F R eqd st i Q Hi Hnr He w Hf.
  exact (He w (prove_facts_elim F R eqd st i w Hi Hnr Hf)).
Qed.

(* ------------------------------------------------------------------ *)
(* PF16. Residual obligations and conditional conclusions.              *)

(* PF16: with nothing refuted, the open obligations alone imply the goal. *)
Theorem pf16_conditional_open : forall F (R : Route F) st,
  (forall i, In i (idx R) -> st i <> Refuted) ->
  Entails R st (fun w =>
    (forall i, In i (idx R) -> (exists b, st i = Open b) -> ob R i w) -> Goal F w).
Proof.
  intros F R st Hn w Hf Ho. apply (rsound R). intros i Hi.
  destruct (st i) eqn:E.
  - exact (proj1 (Hf i Hi) E).
  - exfalso; exact (Hn i Hi E).
  - exact (Ho i Hi (ex_intro _ b E)).
Qed.

(* PF16: a refuted obligation kills the route in every world the facts allow. *)
Theorem pf16_route_dead : forall F (R : Route F) st,
  SomeRefuted R st -> Entails R st (fun w => ~ (forall i, In i (idx R) -> ob R i w)).
Proof. intros F R st [i [Hi E]] w Hf Hall. exact (proj2 (Hf i Hi) E (Hall i Hi)). Qed.

(* PF16: no completion of a dead route is correct for the actual world. *)
Theorem pf16_dead_no_completion : forall F (R : Route F) st w0,
  SomeRefuted R st -> Valid R st w0 ->
  forall st', AllProved R st' -> ~ Valid R st' w0.
Proof.
  intros F R st w0 Hs Hv st' Ha Hv'.
  apply (pf16_route_dead F R st Hs w0 Hv). intros i Hi.
  exact (proj1 (Hv' i Hi) (Ha i Hi)).
Qed.

(* PF16: for an exact route, a correct refutation refutes the goal. *)
Theorem pf16_exact_refuted : forall F (R : Route F) st w0,
  Exact R -> SomeRefuted R st -> Valid R st w0 -> ~ Goal F w0.
Proof.
  intros F R st w0 Hx [i [Hi E]] Hv Hg.
  exact (proj2 (Hv i Hi) E (Hx w0 Hg i Hi)).
Qed.

(* ------------------------------------------------------------------ *)
(* PF17. Alternative proofs: route failure is not semantic failure.     *)

Definition all_refuted {F} (R : Route F) : PState R := fun _ => Refuted.
Definition all_proved {F} (R : Route F) : PState R := fun _ => Proved.

(* PF17: route n = 0 is refuted at 3 while route n < 5 is proved there, and 3 < 10. *)
Example pf17_two_routes :
  Valid r_zero (all_refuted r_zero) 3 /\ SomeRefuted r_zero (all_refuted r_zero) /\
  Valid r_small (all_proved r_small) 3 /\ AllProved r_small (all_proved r_small) /\
  Goal lt10 3.
Proof.
  split; [|split; [|split; [|split]]].
  - intros i _; split; [discriminate | cbn; discriminate].
  - exists tt; split; [left; reflexivity | reflexivity].
  - intros i _; split; [intros _; cbn; lia | discriminate].
  - intros i _; reflexivity.
  - cbn; lia.
Qed.

(* PF17: a refuted obligation of some route does not refute the goal in general. *)
Theorem pf17_route_failure_not_falsity :
  ~ (forall F (R : Route F) st w0, Valid R st w0 -> SomeRefuted R st -> ~ Goal F w0).
Proof.
  intro H. destruct pf17_two_routes as [Hv [Hs [_ [_ Hg]]]].
  exact (H lt10 r_zero _ 3 Hv Hs Hg).
Qed.

(* PF17: the refuted route of the example is not exact. *)
Theorem pf17_r_zero_not_exact : ~ Exact r_zero.
Proof.
  intro Hx. destruct pf17_two_routes as [Hv [Hs [_ [_ Hg]]]].
  exact (pf16_exact_refuted lt10 r_zero _ 3 Hx Hs Hv Hg).
Qed.

(* --- Safety instance: the inductive-invariant route. --- *)

Definition Reach (L : LTS) (s : St L) : Prop :=
  exists s0 ls, Init L s0 /\ exec L s0 ls s.

(* The system whose "traces" are the reachable states. *)
Definition reach_sys (L : LTS) : Sys := {| Tr := St L; Allows := Reach L |}.

Lemma exec_snoc : forall L s ls m a s',
  exec L s ls m -> Step L m a s' -> exec L s (ls ++ [a]) s'.
Proof.
  intros L s ls m a s' H; induction H as [s|s b s1 ls m Hs He IH]; intros Hst; simpl.
  - econstructor; [exact Hst | constructor].
  - econstructor; [exact Hs | exact (IH Hst)].
Qed.

Lemma exec_inv : forall L (Inv : St L -> Prop),
  (forall s a s', Inv s -> Step L s a s' -> Inv s') ->
  forall s ls s', exec L s ls s' -> Inv s -> Inv s'.
Proof.
  intros L Inv Hc s ls s' H; induction H as [s|s a s1 ls s' Hs He IH]; intros Hi.
  - exact Hi.
  - exact (IH (Hc s a s1 Hi Hs)).
Qed.

(* PF17: an inductive invariant inside Good gives safety of the reachable states. *)
Theorem pf17_invariant_safe : forall L (Inv Good : St L -> Prop),
  (forall s, Init L s -> Inv s) ->
  (forall s a s', Inv s -> Step L s a s' -> Inv s') ->
  (forall s, Inv s -> Good s) -> Safe (reach_sys L) Good.
Proof.
  intros L Inv Good H0 Hc Hg s [s0 [ls [Hi He]]].
  exact (Hg s (exec_inv L Inv Hc s0 ls s He (H0 s0 Hi))).
Qed.

(* PF17: state safety implies the trace property "every end state is Good". *)
Theorem pf17_reach_safe_traces : forall L (Good : St L -> Prop),
  Safe (reach_sys L) Good ->
  Safe (lts_sys L) (fun t => forall s0 s, Init L s0 -> exec L s0 t s -> Good s).
Proof. intros L Good Hs t _ s0 s Hi He. apply Hs. exists s0, t. split; assumption. Qed.

(* Worlds of the safety frame: transition systems on fixed states and labels. *)
Record TS (X A : Type) := { tinit : X -> Prop; tstep : X -> A -> X -> Prop }.
Arguments tinit {X A} _ _.
Arguments tstep {X A} _ _ _ _.

Definition lts_of {X A} (T : TS X A) : LTS :=
  {| St := X; Lbl := A; Init := tinit T; Step := tstep T |}.

Definition safety_frame (X A : Type) (Good : X -> Prop) : Frame :=
  {| W := TS X A; Goal := fun T => Safe (reach_sys (lts_of T)) Good |}.

Inductive InvOb := OInit | OStep | OGood.

(* The three obligations for a (world-dependent) candidate invariant Inv. *)
Definition inv_ob {X A} (Good : X -> Prop) (Inv : TS X A -> X -> Prop)
  (o : InvOb) (T : TS X A) : Prop :=
  match o with
  | OInit => forall s, tinit T s -> Inv T s
  | OStep => forall s a s', Inv T s -> tstep T s a s' -> Inv T s'
  | OGood => forall s, Inv T s -> Good s
  end.

Lemma inv_rsound : forall X A (Good : X -> Prop) (Inv : TS X A -> X -> Prop) (T : TS X A),
  (forall o, In o [OInit; OStep; OGood] -> inv_ob Good Inv o T) ->
  Safe (reach_sys (lts_of T)) Good.
Proof.
  intros X A Good Inv T H.
  apply (pf17_invariant_safe (lts_of T) (Inv T) Good).
  - exact (H OInit (or_introl eq_refl)).
  - exact (H OStep (or_intror (or_introl eq_refl))).
  - exact (H OGood (or_intror (or_intror (or_introl eq_refl)))).
Qed.

Definition inv_route (X A : Type) (Good : X -> Prop) (Inv : TS X A -> X -> Prop)
  : Route (safety_frame X A Good) :=
  @Build_Route (safety_frame X A Good) InvOb (inv_ob Good Inv) [OInit; OStep; OGood]
    (inv_rsound X A Good Inv).

(* PF17: the inductive-invariant route is sound for safety (by construction). *)
Theorem pf17_inv_route_sound : forall X A Good Inv (T : TS X A),
  (forall o, In o (idx (inv_route X A Good Inv)) -> ob (inv_route X A Good Inv) o T) ->
  Safe (reach_sys (lts_of T)) Good.
Proof. intros X A Good Inv T; exact (rsound (inv_route X A Good Inv) T). Qed.

Definition reach_inv {X A} (T : TS X A) : X -> Prop := Reach (lts_of T).

(* PF17: with the reachable states as invariant the route is exact. *)
Theorem pf17_reach_route_exact : forall X A Good,
  Exact (inv_route X A Good (@reach_inv X A)).
Proof.
  intros X A Good T Hs o _. destruct o; cbn.
  - intros s Hi. exists s, []. split; [exact Hi | constructor].
  - intros s a s' [s0 [ls [Hi He]]] Hst. exists s0, (ls ++ [a]).
    split; [exact Hi | exact (exec_snoc (lts_of T) s0 ls s a s' He Hst)].
  - intros s Hr. exact (Hs s Hr).
Qed.

(* PF17: for the reachable-states route the last obligation is the goal itself. *)
Theorem pf17_reach_residual_is_goal : forall X A Good (T : TS X A),
  ob (inv_route X A Good (@reach_inv X A)) OGood T <-> Goal (safety_frame X A Good) T.
Proof. intros; split; intro H; exact H. Qed.

(* Concrete system: start at 0, step by +2.  Good := not 3. *)
Definition ev_T : TS nat unit := {| tinit := fun s => s = 0; tstep := fun s _ s' => s' = S (S s) |}.
Definition not3 (n : nat) : Prop := n <> 3.

(* Candidate invariant Good itself, and the even numbers. *)
Definition good_route := inv_route nat unit not3 (fun _ => not3).
Definition even_route := inv_route nat unit not3 (fun _ s => Nat.even s = true).

Definition good_st : PState good_route :=
  fun o => match o with OStep => Refuted | _ => Proved end.

(* PF17: the even-number invariant proves every obligation at ev_T. *)
Theorem pf17_even_route_valid :
  Valid even_route (all_proved even_route) ev_T /\ AllProved even_route (all_proved even_route).
Proof.
  split; [|intros o _; reflexivity].
  intros o _; split; [|discriminate]; intros _; destruct o; cbn.
  - intros s ->; reflexivity.
  - intros s _ s' H ->; exact H.
  - intros s H E; subst s; discriminate H.
Qed.

(* PF17: ev_T is safe. *)
Theorem pf17_ev_safe : Goal (safety_frame nat unit not3) ev_T.
Proof.
  destruct pf17_even_route_valid as [Hv Ha].
  exact (pf12_allproved_goal _ even_route _ ev_T Ha Hv).
Qed.

(* PF17: Good is not inductive at ev_T: 1 -> 3; the state good_st is correct there. *)
Theorem pf17_good_route_valid : Valid good_route good_st ev_T.
Proof.
  intros o _; destruct o; split; intro E; try discriminate E; cbn.
  - intros s ->; discriminate.
  - intro H. exact (H 1 tt 3 ltac:(discriminate) eq_refl eq_refl).
  - intros s H; exact H.
Qed.

(* PF17: specification barrier: route refuted, alternative route proved, system safe. *)
Theorem pf17_spec_barrier :
  Valid good_route good_st ev_T /\ SomeRefuted good_route good_st /\
  Valid even_route (all_proved even_route) ev_T /\
  AllProved even_route (all_proved even_route) /\
  Goal (safety_frame nat unit not3) ev_T.
Proof.
  destruct pf17_even_route_valid as [Hv Ha].
  split; [exact pf17_good_route_valid|].
  split; [exists OStep; split; [right; left; reflexivity | reflexivity]|].
  split; [exact Hv|]. split; [exact Ha|]. exact pf17_ev_safe.
Qed.

(* PF17: the route with candidate invariant Good is not exact. *)
Theorem pf17_good_route_not_exact : ~ Exact good_route.
Proof.
  intro Hx. destruct pf17_spec_barrier as [Hv [Hs [_ [_ Hg]]]].
  exact (pf16_exact_refuted _ good_route good_st ev_T Hx Hs Hv Hg).
Qed.

(* --- Model barrier. --- *)

(* PF17: a route whose obligations follow from Assm proves the goal under Assm. *)
Theorem pf17_model_route : forall F (R : Route F) (Assm : W F -> Prop),
  (forall i w, In i (idx R) -> Assm w -> ob R i w) ->
  forall w, Assm w -> Goal F w.
Proof. intros F R Assm H w Ha. apply (rsound R). intros i Hi; exact (H i w Hi Ha). Qed.

(* PF17: a world satisfying Assm and not the goal blocks every such route. *)
Theorem pf17_model_barrier : forall F (Assm : W F -> Prop) w,
  Assm w -> ~ Goal F w ->
  forall R : Route F, ~ (forall i w', In i (idx R) -> Assm w' -> ob R i w').
Proof. intros F Assm w Ha Hg R H. exact (Hg (pf17_model_route F R Assm H w Ha)). Qed.

(* Concrete: knowing only the initial state is 0 is not enough; +1 steps reach 3. *)
Definition bad_T : TS nat unit := {| tinit := fun s => s = 0; tstep := fun s _ s' => s' = S s |}.
Definition init0 (T : TS nat unit) : Prop := forall s, tinit T s <-> s = 0.

(* PF17: bad_T satisfies init0 and is unsafe. *)
Theorem pf17_bad_unsafe : init0 bad_T /\ ~ Goal (safety_frame nat unit not3) bad_T.
Proof.
  split; [intros s; split; intro H; exact H|].
  intro H. apply (H 3); [|reflexivity].
  exists 0, [tt; tt; tt]. split; [reflexivity|].
  apply exec_cons with 1; [reflexivity|].
  apply exec_cons with 2; [reflexivity|].
  apply exec_cons with 3; [reflexivity|]. constructor.
Qed.

(* PF17: model barrier: no route for not3 has all obligations derivable from init0. *)
Theorem pf17_model_barrier_example : forall R : Route (safety_frame nat unit not3),
  ~ (forall i w, In i (idx R) -> init0 w -> ob R i w).
Proof.
  intro R. destruct pf17_bad_unsafe as [Ha Hg].
  exact (pf17_model_barrier (safety_frame nat unit not3) init0 bad_T Ha Hg R).
Qed.

(* --- Evidence barrier. --- *)

(* PF17: with all but premise i proved, the guarantee is exactly "premise implies goal". *)
Theorem pf17_evidence_conditional : forall F (R : Route F)
  (eqd : forall x y : I R, {x = y} + {x <> y}) st i,
  (forall j, In j (idx R) -> j <> i -> st j = Proved) ->
  Entails R st (fun w => ob R i w -> Goal F w).
Proof.
  intros F R eqd st i H w Hf Hp. apply (rsound R). intros j Hj.
  destruct (eqd j i) as [->|Hne]; [exact Hp | exact (proj1 (Hf j Hj) (H j Hj Hne))].
Qed.

Definition bool_frame : Frame := {| W := bool; Goal := fun b => b = true |}.

Lemma prem_sound : forall w : bool,
  (forall i : bool, In i [true; false] -> if i then True else w = true) -> w = true.
Proof. intros w H; exact (H false (or_intror (or_introl eq_refl))). Qed.

(* Obligation true: an internal lemma (trivial).  Obligation false: an external premise. *)
Definition prem_route : Route bool_frame :=
  @Build_Route bool_frame bool (fun i w => if i then True else w = true) [true; false]
    prem_sound.

Definition prem_st : PState prem_route := fun i => if i then Proved else Open BEvidence.

(* PF17: evidence barrier: conditional guarantee holds, unconditional one fails. *)
Theorem pf17_evidence_example :
  Entails prem_route prem_st (fun w => ob prem_route false w -> Goal bool_frame w) /\
  Valid prem_route prem_st false /\ ~ Goal bool_frame false /\
  ~ Entails prem_route prem_st (Goal bool_frame).
Proof.
  assert (Hv : Valid prem_route prem_st false).
  { intros i _; destruct i; split; intro E; try discriminate E; exact Logic.I. }
  split; [|split; [exact Hv | split]].
  - apply (pf17_evidence_conditional _ prem_route Bool.bool_dec).
    intros j _ Hne; destruct j; [reflexivity | contradiction].
  - discriminate.
  - intro He. discriminate (He false Hv).
Qed.

(* --- Technical barrier. --- *)

(* Two states that differ only in the barrier tags of open entries. *)
Definition SameUpToTags {F} (R : Route F) (st st' : PState R) : Prop :=
  forall i, st i = st' i \/ (exists b b', st i = Open b /\ st' i = Open b').

Lemma retag_facts_dir : forall F (R : Route F) st st' w,
  SameUpToTags R st st' -> Facts R st w -> Facts R st' w.
Proof.
  intros F R st st' w H Hf i Hi. destruct (H i) as [E|[b [b' [E1 E2]]]].
  - rewrite <- E; exact (Hf i Hi).
  - rewrite E2; split; discriminate.
Qed.

(* PF17: facts do not depend on barrier tags. *)
Theorem pf17_tags_no_facts : forall F (R : Route F) st st' w,
  SameUpToTags R st st' -> (Facts R st w <-> Facts R st' w).
Proof.
  intros F R st st' w H; split; [apply retag_facts_dir; exact H|].
  apply retag_facts_dir. intro i. destruct (H i) as [E|[b [b' [E1 E2]]]].
  - left; symmetry; exact E.
  - right; exists b', b; split; assumption.
Qed.

(* PF17: hence guarantees do not depend on barrier tags. *)
Corollary pf17_tags_no_entails : forall F (R : Route F) st st' (Q : W F -> Prop),
  SameUpToTags R st st' -> (Entails R st Q <-> Entails R st' Q).
Proof.
  intros F R st st' Q H; split; intros He w Hf; apply He;
    [apply (pf17_tags_no_facts F R st st' w H) | apply (pf17_tags_no_facts F R st st' w H)];
    exact Hf.
Qed.

(* PF17: an open obligation already entailed by the facts adds nothing when proved. *)
Theorem pf17_tech_entailed : forall F (R : Route F) eqd st i,
  In i (idx R) -> st i <> Refuted -> Entails R st (ob R i) ->
  forall w, Facts R st w <-> Facts R (prove R eqd st i) w.
Proof.
  intros F R eqd st i Hi Hnr He w; split.
  - intro Hf; exact (prove_facts_intro F R eqd st i w Hf (He w Hf)).
  - exact (prove_facts_elim F R eqd st i w Hi Hnr).
Qed.

(* --- Safety link: refuting a necessary trace obligation gives a Violation. --- *)

Definition sys_of (T : Type) (A : T -> Prop) : Sys := {| Tr := T; Allows := A |}.

(* Worlds: trace sets that allow the fixed trace t. *)
Definition allow_frame (T : Type) (P : T -> Prop) (t : T) : Frame :=
  {| W := { A : T -> Prop | A t }; Goal := fun w => Safe (sys_of T (proj1_sig w)) P |}.

(* PF17: "t is good" is necessary for safety in every world allowing t. *)
Theorem pf17_trace_ob_necessary : forall T (P : T -> Prop) t,
  Necessary (allow_frame T P t) (fun _ => P t).
Proof. intros T P t [A Ha] Hs. exact (Hs t Ha). Qed.

(* PF17: a refuted obligation implying "t is good" gives a Violation, constructively. *)
Theorem pf17_route_refute_violation : forall T (P : T -> Prop) t
  (R : Route (allow_frame T P t)) st w0 i,
  In i (idx R) -> st i = Refuted -> Valid R st w0 ->
  (P t -> ob R i w0) -> Violation (sys_of T (proj1_sig w0)) P.
Proof.
  intros T P t R st w0 i Hi E Hv Hpo. exists t. split.
  - exact (proj2_sig w0).
  - intro Hp. exact (proj2 (Hv i Hi) E (Hpo Hp)).
Qed.
