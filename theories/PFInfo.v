(* PF18–PF19: the information order on partial proof states, and what is
   lost when a state is forgotten down to a three-valued verdict.

   Information is semantic.  The models of a state are the worlds its
   facts leave possible; its guarantees are the predicates true in all of
   them ([Entails]).  One state knows more than another when it has fewer
   models, equivalently more guarantees.  The syntactic order on statuses
   (Open below Proved and Refuted) is sufficient for the semantic order
   but not necessary (PF18).  Forgetting a state to a [Verdict] identifies
   states with strictly different guarantees, so no decoder can recover
   the models from the verdict (PF19).

   No axiom is used; DNE appears as an explicit hypothesis in the one
   place it is needed. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From FvHttp Require Import PFLogic PFVerdict PFOblig.

(* ================================================================== *)
(* PF18: information ordering.                                         *)

(* Status refinement: an open obligation may become anything; a settled
   one stays settled.  Barrier tags are ignored. *)
Inductive sle : Status -> Status -> Prop :=
| sle_open : forall b s, sle (Open b) s
| sle_proved : sle Proved Proved
| sle_refuted : sle Refuted Refuted.

Definition stle {F} (R : Route F) (st1 st2 : PState R) : Prop :=
  forall i, In i (idx R) -> sle (st1 i) (st2 i).

(* Semantic order: models of st2 are models of st1. *)
Definition info_le {F} (R : Route F) (st1 st2 : PState R) : Prop :=
  forall w, Facts R st2 w -> Facts R st1 w.

(* Strict semantic order, with a world that st2 excludes and st1 does not. *)
Definition info_lt {F} (R : Route F) (st1 st2 : PState R) : Prop :=
  info_le R st1 st2 /\ exists w, Facts R st1 w /\ ~ Facts R st2 w.

(* Strict semantic order, negative form (constructively weaker). *)
Definition info_slt {F} (R : Route F) (st1 st2 : PState R) : Prop :=
  info_le R st1 st2 /\ ~ info_le R st2 st1.

(* PF18: status refinement is reflexive. *)
Lemma sle_refl : forall s, sle s s.
Proof. intros [| | b]; constructor. Qed.

(* PF18: status refinement is transitive. *)
Lemma sle_trans : forall s1 s2 s3, sle s1 s2 -> sle s2 s3 -> sle s1 s3.
Proof. intros s1 s2 s3 H1 H2; inversion H1; subst; inversion H2; subst; constructor. Qed.

(* PF18: a status above Proved is Proved. *)
Lemma sle_proved_up : forall s, sle Proved s -> s = Proved.
Proof. intros s H; inversion H; reflexivity. Qed.

(* PF18: a status above Refuted is Refuted. *)
Lemma sle_refuted_up : forall s, sle Refuted s -> s = Refuted.
Proof. intros s H; inversion H; reflexivity. Qed.

(* PF18: the state order is reflexive. *)
Theorem stle_refl : forall F (R : Route F) st, stle R st st.
Proof. intros F R st i _; apply sle_refl. Qed.

(* PF18: the state order is transitive. *)
Theorem stle_trans : forall F (R : Route F) st1 st2 st3,
  stle R st1 st2 -> stle R st2 st3 -> stle R st1 st3.
Proof. intros F R st1 st2 st3 H1 H2 i Hi; exact (sle_trans _ _ _ (H1 i Hi) (H2 i Hi)). Qed.

(* PF18: the all-open state is below every state. *)
Theorem stle_open_bot : forall F (R : Route F) b st, stle R (st_open R b) st.
Proof. intros F R b st i _; constructor. Qed.

(* PF18: the semantic order is reflexive. *)
Theorem info_le_refl : forall F (R : Route F) st, info_le R st st.
Proof. intros F R st w H; exact H. Qed.

(* PF18: the semantic order is transitive. *)
Theorem info_le_trans : forall F (R : Route F) st1 st2 st3,
  info_le R st1 st2 -> info_le R st2 st3 -> info_le R st1 st3.
Proof. intros F R st1 st2 st3 H1 H2 w H; exact (H1 w (H2 w H)). Qed.

(* PF18: fewer models iff more guarantees. *)
Theorem info_le_entails_iff : forall F (R : Route F) st1 st2,
  info_le R st1 st2 <-> (forall Q, Entails R st1 Q -> Entails R st2 Q).
Proof.
  intros F R st1 st2; split.
  - intros H Q HE w Hw; exact (HE w (H w Hw)).
  - intros H; apply (H (Facts R st1)); intros w Hw; exact Hw.
Qed.

(* PF18 (acceptance 4): refining statuses never removes information. *)
Theorem stle_info_le : forall F (R : Route F) st1 st2,
  stle R st1 st2 -> info_le R st1 st2.
Proof.
  intros F R st1 st2 Hle w Hf i Hi; destruct (Hf i Hi) as [Hp Hr]; split.
  - intros E; apply Hp; apply sle_proved_up; rewrite <- E; exact (Hle i Hi).
  - intros E; apply Hr; apply sle_refuted_up; rewrite <- E; exact (Hle i Hi).
Qed.

(* PF18 (acceptance 4): every guarantee of st1 is a guarantee of st2. *)
Corollary stle_entails : forall F (R : Route F) st1 st2 Q,
  stle R st1 st2 -> Entails R st1 Q -> Entails R st2 Q.
Proof. intros F R st1 st2 Q H; apply (proj1 (info_le_entails_iff F R st1 st2)), stle_info_le, H. Qed.

(* PF18: every state guarantees the goal conditional on its residual. *)
Theorem entails_residual_goal : forall F (R : Route F) st,
  Entails R st (fun w => Residual R st w -> Goal F w).
Proof.
  intros F R st w Hf Hres; apply (rsound R); intros i Hi.
  destruct (Hf i Hi) as [Hp _].
  destruct (st i) eqn:E.
  - exact (Hp eq_refl).
  - apply Hres; [exact Hi | rewrite E; discriminate].
  - apply Hres; [exact Hi | rewrite E; discriminate].
Qed.

(* PF18: refining a state shrinks its residual premise. *)
Theorem stle_residual : forall F (R : Route F) st1 st2 w,
  stle R st1 st2 -> Residual R st1 w -> Residual R st2 w.
Proof.
  intros F R st1 st2 w Hle Hr i Hi Hn; apply Hr; [exact Hi|].
  intros E; apply Hn; apply sle_proved_up; rewrite <- E; exact (Hle i Hi).
Qed.

(* PF18: the conditional guarantee of st1 is a guarantee of st2, which
   also has its own, with a weaker premise. *)
Theorem stle_conditional : forall F (R : Route F) st1 st2,
  stle R st1 st2 ->
  Entails R st2 (fun w => Residual R st1 w -> Goal F w) /\
  (forall w, Facts R st2 w -> (Residual R st2 w -> Goal F w) ->
                              (Residual R st1 w -> Goal F w)).
Proof.
  intros F R st1 st2 Hle; split.
  - exact (stle_entails F R st1 st2 _ Hle (entails_residual_goal F R st1)).
  - intros w _ H Hr; exact (H (stle_residual F R st1 st2 w Hle Hr)).
Qed.

(* PF18: validity for the actual world passes down the state order. *)
Theorem valid_down : forall F (R : Route F) st1 st2 w0,
  Valid R st2 w0 -> stle R st1 st2 -> Valid R st1 w0.
Proof. intros F R st1 st2 w0 Hv Hle; exact (stle_info_le F R st1 st2 Hle w0 Hv). Qed.

(* Converse counterexample: two copies of the same obligation. *)
Definition fr_dup : Frame := {| W := bool; Goal := fun w => w = true |}.

Definition rt_dup : Route fr_dup.
Proof.
  refine {| I := bool; ob := fun (_ : bool) (w : W fr_dup) => w = true; idx := [true; false] |}.
  intros w H; exact (H true (or_introl eq_refl)).
Defined.

Definition dup_one : PState rt_dup := fun i => if i then Proved else Open BTech.
Definition dup_two : PState rt_dup := fun _ => Proved.

(* PF18: the semantic order does not imply the status order; proving an
   obligation already implied by the proved ones adds no information. *)
Theorem info_le_not_stle :
  exists F (R : Route F) st1 st2, info_le R st1 st2 /\ ~ stle R st1 st2.
Proof.
  exists fr_dup, rt_dup, dup_two, dup_one; split.
  - intros w Hf i _; split; [intros _ | discriminate].
    exact (proj1 (Hf true (or_introl eq_refl)) eq_refl).
  - intros H; specialize (H false (or_intror (or_introl eq_refl))).
    inversion H.
Qed.

(* PF18: in that instance the two states are semantically equivalent. *)
Theorem dup_equiv : forall w, Facts rt_dup dup_one w <-> Facts rt_dup dup_two w.
Proof.
  intros w; split; intros Hf i _; destruct i; simpl; split; try discriminate;
    intros _; exact (proj1 (Hf true (or_introl eq_refl)) eq_refl).
Qed.

(* PF18: the witness-world strict order gives the negative one. *)
Theorem info_lt_slt : forall F (R : Route F) st1 st2,
  info_lt R st1 st2 -> info_slt R st1 st2.
Proof.
  intros F R st1 st2 [Hle [w [H1 H2]]]; split; [exact Hle|].
  intros H; exact (H2 (H w H1)).
Qed.

(* PF18: negative strictness iff a guarantee of st2 is not one of st1. *)
Theorem info_slt_iff : forall F (R : Route F) st1 st2,
  info_slt R st1 st2 <->
  info_le R st1 st2 /\ exists Q, Entails R st2 Q /\ ~ Entails R st1 Q.
Proof.
  intros F R st1 st2; split.
  - intros [Hle Hn]; split; [exact Hle|].
    exists (Facts R st2); split; [intros w H; exact H | exact Hn].
  - intros [Hle [Q [H2 H1]]]; split; [exact Hle|].
    intros H; apply H1; exact (proj1 (info_le_entails_iff F R st2 st1) H Q H2).
Qed.

(* PF18: strictness yields a guarantee of st2 that st1 lacks. *)
Theorem info_lt_new_guarantee : forall F (R : Route F) st1 st2,
  info_lt R st1 st2 -> exists Q, Entails R st2 Q /\ ~ Entails R st1 Q.
Proof. intros F R st1 st2 H; exact (proj2 (proj1 (info_slt_iff F R st1 st2) (info_lt_slt F R st1 st2 H))). Qed.

(* PF18: with DNE as a hypothesis, the two strict orders coincide. *)
Theorem info_lt_iff_dne : DNE -> forall F (R : Route F) st1 st2,
  info_lt R st1 st2 <->
  info_le R st1 st2 /\ exists Q, Entails R st2 Q /\ ~ Entails R st1 Q.
Proof.
  intros Dne F R st1 st2; split.
  - intros H; exact (conj (proj1 H) (info_lt_new_guarantee F R st1 st2 H)).
  - intros [Hle [Q [H2 H1]]]; split; [exact Hle|].
    apply Dne; intros Hno; apply H1; intros w Hw.
    apply Dne; intros HnQ; apply Hno; exists w; split; [exact Hw|].
    intros Hf; exact (HnQ (H2 w Hf)).
Qed.

(* ================================================================== *)
(* PF19: information forgetting.                                       *)

Definition is_proved (s : Status) : bool :=
  match s with Proved => true | _ => false end.

Definition is_refuted (s : Status) : bool :=
  match s with Refuted => true | _ => false end.

(* Forget a state to a verdict: VSafe when every obligation is proved. *)
Definition forget {F} (R : Route F) (st : PState R) : Verdict :=
  if forallb (fun i => is_proved (st i)) (idx R) then VSafe else VUnknown.

(* Exact routes: every obligation is necessary for the goal. *)
Definition ExactR {F} (R : Route F) : Prop :=
  forall w, Goal F w -> forall i, In i (idx R) -> ob R i w.

(* Forget with refutations: VViolated when some obligation is refuted. *)
Definition forgetx {F} (R : Route F) (st : PState R) : Verdict :=
  if forallb (fun i => is_proved (st i)) (idx R) then VSafe
  else if existsb (fun i => is_refuted (st i)) (idx R) then VViolated
  else VUnknown.

(* PF19: is_proved reflects Proved. *)
Lemma is_proved_true : forall s, is_proved s = true <-> s = Proved.
Proof. intros [| | b]; simpl; split; congruence. Qed.

(* PF19: is_refuted reflects Refuted. *)
Lemma is_refuted_true : forall s, is_refuted s = true <-> s = Refuted.
Proof. intros [| | b]; simpl; split; congruence. Qed.

(* PF19: the all-proved check reflects AllProved. *)
Lemma forallb_proved_iff : forall F (R : Route F) st,
  forallb (fun i => is_proved (st i)) (idx R) = true <-> AllProved R st.
Proof.
  intros F R st; rewrite forallb_forall; split.
  - intros H i Hi; exact (proj1 (is_proved_true _) (H i Hi)).
  - intros H i Hi; exact (proj2 (is_proved_true _) (H i Hi)).
Qed.

(* PF19: the refuted check reflects SomeRefuted. *)
Lemma existsb_refuted_iff : forall F (R : Route F) st,
  existsb (fun i => is_refuted (st i)) (idx R) = true <-> SomeRefuted R st.
Proof.
  intros F R st; rewrite existsb_exists; split.
  - intros [i [Hi E]]; exists i; split; [exact Hi | exact (proj1 (is_refuted_true _) E)].
  - intros [i [Hi E]]; exists i; split; [exact Hi | exact (proj2 (is_refuted_true _) E)].
Qed.

(* PF19: forget is VSafe exactly on complete states. *)
Theorem forget_safe_iff : forall F (R : Route F) st,
  forget R st = VSafe <-> AllProved R st.
Proof.
  intros F R st; unfold forget; rewrite <- forallb_proved_iff.
  destruct (forallb _ _); split; congruence.
Qed.

(* PF19: forget never says VViolated. *)
Theorem forget_not_violated : forall F (R : Route F) st, forget R st <> VViolated.
Proof. intros F R st; unfold forget; destruct (forallb _ _); discriminate. Qed.

(* PF19: forget is VUnknown exactly on incomplete states. *)
Theorem forget_unknown_iff : forall F (R : Route F) st,
  forget R st = VUnknown <-> ~ AllProved R st.
Proof.
  intros F R st; rewrite <- forallb_proved_iff; unfold forget.
  destruct (forallb _ _); split; congruence.
Qed.

(* PF19: forget is sound: a valid state forgotten to VSafe proves the goal. *)
Theorem forget_sound : forall F (R : Route F) st w0,
  Valid R st w0 -> forget R st = VSafe -> Goal F w0.
Proof.
  intros F R st w0 Hv H; apply (rsound R); intros i Hi.
  pose proof (proj1 (forget_safe_iff F R st) H i Hi) as E.
  exact (proj1 (Hv i Hi) E).
Qed.

(* PF19: forgetx is VSafe exactly when forget is. *)
Lemma forgetx_safe_iff : forall F (R : Route F) st,
  forgetx R st = VSafe <-> AllProved R st.
Proof.
  intros F R st; unfold forgetx; rewrite <- forallb_proved_iff.
  destruct (forallb _ _); [split; congruence|].
  destruct (existsb _ _); split; congruence.
Qed.

(* PF19: forgetx is VViolated exactly on incomplete states with a refutation. *)
Lemma forgetx_violated_iff : forall F (R : Route F) st,
  forgetx R st = VViolated <-> ~ AllProved R st /\ SomeRefuted R st.
Proof.
  intros F R st; unfold forgetx; rewrite <- forallb_proved_iff, <- existsb_refuted_iff.
  destruct (forallb _ _), (existsb _ _); split; intros H; try congruence;
    try (destruct H; congruence); split; congruence.
Qed.

(* PF19: forgetx is sound for VSafe. *)
Theorem forgetx_sound_safe : forall F (R : Route F) st w0,
  Valid R st w0 -> forgetx R st = VSafe -> Goal F w0.
Proof.
  intros F R st w0 Hv H; apply (forget_sound F R st w0 Hv).
  apply forget_safe_iff, forgetx_safe_iff, H.
Qed.

(* PF19: on an exact route forgetx is sound for VViolated. *)
Theorem forgetx_sound_violated : forall F (R : Route F) st w0,
  ExactR R -> Valid R st w0 -> forgetx R st = VViolated -> ~ Goal F w0.
Proof.
  intros F R st w0 Hx Hv H Hg.
  destruct (proj2 (proj1 (forgetx_violated_iff F R st) H)) as [i [Hi E]].
  exact (proj2 (Hv i Hi) E (Hx w0 Hg i Hi)).
Qed.

(* PF19: forget is below forgetx in the verdict order. *)
Theorem forget_le_forgetx : forall F (R : Route F) st, vle (forget R st) (forgetx R st).
Proof. intros F R st; unfold vle, forget, forgetx; destruct (forallb _ _); auto. Qed.

(* PF19: forget is monotone along the state order. *)
Theorem forget_monotone : forall F (R : Route F) st1 st2,
  stle R st1 st2 -> vle (forget R st1) (forget R st2).
Proof.
  intros F R st1 st2 Hle; unfold vle.
  destruct (forget R st1) eqn:E; auto.
  - right; symmetry; apply forget_safe_iff; intros i Hi.
    apply sle_proved_up; rewrite <- (proj1 (forget_safe_iff F R st1) E i Hi); exact (Hle i Hi).
  - exfalso; exact (forget_not_violated F R st1 E).
Qed.

(* PF19: forgetx is monotone along the state order. *)
Theorem forgetx_monotone : forall F (R : Route F) st1 st2,
  stle R st1 st2 -> vle (forgetx R st1) (forgetx R st2).
Proof.
  intros F R st1 st2 Hle; unfold vle.
  destruct (forgetx R st1) eqn:E; auto; right; symmetry.
  - apply forgetx_safe_iff; intros i Hi.
    apply sle_proved_up; rewrite <- (proj1 (forgetx_safe_iff F R st1) E i Hi); exact (Hle i Hi).
  - destruct (proj2 (proj1 (forgetx_violated_iff F R st1) E)) as [i [Hi Ei]].
    assert (E2 : st2 i = Refuted)
      by (apply sle_refuted_up; rewrite <- Ei; exact (Hle i Hi)).
    apply forgetx_violated_iff; split.
    + intros H; rewrite (H i Hi) in E2; discriminate.
    + exists i; split; assumption.
Qed.

(* PF19: two states with the same verdict and strictly different content
   defeat every decoder from verdicts to models. *)
Theorem no_decoder_of : forall F (R : Route F) st1 st2,
  forget R st1 = forget R st2 -> info_lt R st1 st2 ->
  ~ exists rec : Verdict -> (W F -> Prop),
      forall st w, rec (forget R st) w <-> Facts R st w.
Proof.
  intros F R st1 st2 E [_ [w [H1 H2]]] [rec Hrec].
  apply H2; apply (Hrec st2 w); rewrite <- E; apply (Hrec st1 w); exact H1.
Qed.

(* General loss: on any route with two distinct obligations i, j, where
   obligation i is not valid in the frame, proving i is invisible to
   forget but strictly adds information. *)
Definition prove_only {F} (R : Route F)
  (eqd : forall x y : I R, {x = y} + {x <> y}) (i : I R) b : PState R :=
  fun k => if eqd k i then Proved else Open b.

(* PF19: forget loses information on every route with two obligations,
   one of which is not valid in the frame. *)
Theorem forget_loses_general : forall F (R : Route F)
  (eqd : forall x y : I R, {x = y} + {x <> y}) i j b w,
  In i (idx R) -> In j (idx R) -> i <> j -> ~ ob R i w ->
  forget R (st_open R b) = VUnknown /\
  forget R (prove_only R eqd i b) = VUnknown /\
  info_lt R (st_open R b) (prove_only R eqd i b) /\
  Entails R (prove_only R eqd i b) (ob R i) /\ ~ Entails R (st_open R b) (ob R i).
Proof.
  intros F R eqd i j b w Hi Hj Hij Hw.
  assert (Hlt : info_lt R (st_open R b) (prove_only R eqd i b)).
  { split.
    - apply stle_info_le, stle_open_bot.
    - exists w; split; [apply facts_open|].
      intros Hf; apply Hw; apply (proj1 (Hf i Hi)); unfold prove_only.
      destruct (eqd i i) as [_|n]; [reflexivity | contradiction]. }
  split; [|split; [|split; [exact Hlt|split]]].
  - apply forget_unknown_iff; intros H; specialize (H i Hi); discriminate.
  - apply forget_unknown_iff; intros H; specialize (H j Hj); unfold prove_only in H.
    destruct (eqd j i); [congruence | discriminate].
  - intros v Hf; apply (proj1 (Hf i Hi)); unfold prove_only.
    destruct (eqd i i) as [_|n]; [reflexivity | contradiction].
  - intros H; exact (Hw (H w (facts_open F R b w))).
Qed.

(* ------------------------------------------------------------------ *)
(* The bool^3 example: goal = A /\ B /\ C, route [A; B; C].           *)

Definition W3 := (bool * bool * bool)%type.
Definition cA (w : W3) : Prop := fst (fst w) = true.
Definition cB (w : W3) : Prop := snd (fst w) = true.
Definition cC (w : W3) : Prop := snd w = true.

Definition fr3 : Frame := {| W := W3; Goal := fun w => cA w /\ cB w /\ cC w |}.

Inductive O3 := oA | oB | oC.

Definition ob3 (o : O3) : W3 -> Prop :=
  match o with oA => cA | oB => cB | oC => cC end.

Definition rt3 : Route fr3.
Proof.
  refine {| I := O3; ob := (ob3 : O3 -> W fr3 -> Prop); idx := [oA; oB; oC] |}.
  intros w H; simpl; split; [|split].
  - exact (H oA (or_introl eq_refl)).
  - exact (H oB (or_intror (or_introl eq_refl))).
  - exact (H oC (or_intror (or_intror (or_introl eq_refl)))).
Defined.

(* D1: only A proved.  D2: A and B proved.  D3: as D2, other tag on C. *)
Definition D1 : PState rt3 := fun o => match o with oA => Proved | _ => Open BTech end.
Definition D2 : PState rt3 := fun o => match o with oC => Open BTech | _ => Proved end.
Definition D3 : PState rt3 := fun o => match o with oC => Open BEvidence | _ => Proved end.

(* The conditional guarantee "C suffices for the goal". *)
Definition QC (w : W3) : Prop := cC w -> Goal fr3 w.

(* PF19: the route of the example is exact. *)
Theorem rt3_exact : ExactR rt3.
Proof.
  intros w [Ha [Hb Hc]] i Hi; simpl in Hi.
  destruct Hi as [<-|[<-|[<-|[]]]]; assumption.
Qed.

(* PF19: D1 is below D2 in the state order. *)
Theorem D1_stle_D2 : stle rt3 D1 D2.
Proof. intros [| |] _; simpl; constructor. Qed.

(* PF19: D1 guarantees "B and C suffice"; D2 guarantees "C suffices". *)
Theorem D_conditional :
  Entails rt3 D1 (fun w => cB w /\ cC w -> Goal fr3 w) /\ Entails rt3 D2 QC.
Proof.
  split.
  - intros w Hf [Hb Hc]; split; [|split; assumption].
    exact (proj1 (Hf oA (or_introl eq_refl)) eq_refl).
  - intros w Hf Hc; split; [|split; [|exact Hc]].
    + exact (proj1 (Hf oA (or_introl eq_refl)) eq_refl).
    + exact (proj1 (Hf oB (or_intror (or_introl eq_refl))) eq_refl).
Qed.

(* PF19 (acceptance 3): the same verdict, strictly different knowledge. *)
Theorem forget_information_loss :
  forget rt3 D1 = VUnknown /\ forget rt3 D2 = VUnknown /\
  info_lt rt3 D1 D2 /\ Entails rt3 D2 QC /\ ~ Entails rt3 D1 QC /\ D1 <> D2.
Proof.
  assert (Hf1 : Facts rt3 D1 (true, false, true)).
  { intros i _; destruct i; simpl; split; try discriminate; reflexivity. }
  assert (Hlt : info_lt rt3 D1 D2).
  { split; [exact (stle_info_le _ _ _ _ D1_stle_D2)|].
    exists (true, false, true); split; [exact Hf1|].
    intros Hf; specialize (proj1 (Hf oB (or_intror (or_introl eq_refl))) eq_refl).
    simpl; unfold cB; simpl; discriminate. }
  split; [reflexivity|]; split; [reflexivity|]; split; [exact Hlt|].
  split; [exact (proj2 D_conditional)|]; split.
  - intros H; destruct (H (true, false, true) Hf1 eq_refl) as [_ [Hb _]].
    discriminate.
  - intros E; destruct Hlt as [_ [w [H1 H2]]]; rewrite E in H1; exact (H2 H1).
Qed.

(* PF19: forgetx also maps D1 and D2 to VUnknown. *)
Theorem forgetx_information_loss :
  forgetx rt3 D1 = VUnknown /\ forgetx rt3 D2 = VUnknown.
Proof. split; reflexivity. Qed.

(* PF19: no decoder recovers the models of a state from its verdict. *)
Theorem forget_no_decoder :
  ~ exists rec : Verdict -> (W fr3 -> Prop),
      forall st w, rec (forget rt3 st) w <-> Facts rt3 st w.
Proof.
  destruct forget_information_loss as [E1 [E2 [Hlt _]]].
  apply (no_decoder_of _ _ D1 D2); [congruence | exact Hlt].
Qed.

(* PF19: barrier tags are lost too: D2 and D3 differ only in the tag on C,
   have the same models, and the same forget and forgetx values. *)
Theorem forget_loses_tag :
  D2 <> D3 /\ (forall w, Facts rt3 D2 w <-> Facts rt3 D3 w) /\
  forget rt3 D2 = forget rt3 D3 /\ forgetx rt3 D2 = forgetx rt3 D3.
Proof.
  split; [|split; [|split; reflexivity]].
  - intros E; assert (H : D2 oC = D3 oC) by (rewrite E; reflexivity); discriminate.
  - intros w; split; intros Hf i Hi; specialize (Hf i Hi); destruct i; simpl in *;
      split; try discriminate; intros _; exact (proj1 Hf eq_refl).
Qed.
