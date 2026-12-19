(* PF21–PF30 (PF-III): consistency and non-vacuity of partial proofs.

   PF-II measured what a partial proof state knows by its guarantees,
   [Entails st Q := forall w, Facts st w -> Q w].  That measure has a
   classical weak point: when no world satisfies the facts, every Q is
   entailed (vacuous truth).  A state that claims A and not A "proves"
   every safety conclusion and its negation.  This file studies when a
   state, or a combination of states, has a non-empty semantic basis.

   A. General evidence states: lists of claims about worlds, with merge
      (append), and an embedding of route states ([ev_of]); a partial
      merge of route states of one route ([pmerge]).
   B. PF21–PF22: satisfiability and consistency; their gap is exactly DNE.
   C. PF23: vacuous entailment.
   D. PF24: non-vacuous guarantees.
   E. PF25: validity in the actual world implies satisfiability.
   F. PF26: evidence combination; co-valid evidence merges safely.
   G. PF27: separately consistent is not jointly consistent.
   H. PF28: an unsatisfiable state is the top of the information order,
      so information alone does not measure progress.
   I. PF29: conditional guarantees and their non-vacuity; after a
      refutation the PF15 guarantee "residual implies goal" is vacuous.
   J. PF30 / PF-F02: three levels of negative guarantee and which level
      each interface promises.

   No axiom is used; classical principles appear only as explicit
   hypotheses (DNE). *)

From Stdlib Require Import List Bool.
Import ListNotations.
From FvHttp Require Import PFLogic PFTrace PFDecide PFVerdict PFDual PFOblig PFRoute PFInfo.

(* ================================================================== *)
(* A. Evidence states.                                                 *)

(* A general evidence state: a finite list of claims about worlds. *)
Definition Ev (F : Frame) := list (W F -> Prop).

(* The worlds an evidence state leaves possible. *)
Definition FactsE {F} (E : Ev F) (w : W F) : Prop := forall c, In c E -> c w.

(* Guarantees of an evidence state. *)
Definition EntailsE {F} (E : Ev F) (Q : W F -> Prop) : Prop :=
  forall w, FactsE E w -> Q w.

(* Evidence correct for the actual world w0. *)
Definition ValidE {F} (E : Ev F) (w0 : W F) : Prop := FactsE E w0.

(* Combination of evidence: all claims of both. *)
Definition mergeE {F} (E1 E2 : Ev F) : Ev F := E1 ++ E2.

(* PF26 support: facts of the empty evidence state hold everywhere. *)
Lemma factsE_nil : forall F (w : W F), FactsE (F := F) [] w.
Proof. intros F w c []. Qed.

(* PF26 support: facts of a cons are the head claim and the tail facts. *)
Lemma factsE_cons : forall F (c : W F -> Prop) E w,
  FactsE (c :: E) w <-> c w /\ FactsE E w.
Proof.
  intros F c E w; split.
  - intros H; split; [apply H; left; reflexivity | intros c' Hc; apply H; right; exact Hc].
  - intros [Hc HE] c' [<-|Hin]; [exact Hc | exact (HE c' Hin)].
Qed.

(* The claims a route state makes about one obligation. *)
Definition claim_of {F} (R : Route F) (st : PState R) (i : I R) : list (W F -> Prop) :=
  match st i with
  | Proved => [ob R i]
  | Refuted => [fun w => ~ ob R i w]
  | Open _ => []
  end.

(* Embedding of a route state as an evidence state. *)
Definition ev_of {F} (R : Route F) (st : PState R) : Ev F :=
  flat_map (claim_of R st) (idx R).

(* PF21 support: the embedding preserves facts exactly. *)
Theorem ev_of_facts : forall F (R : Route F) st w,
  FactsE (ev_of R st) w <-> Facts R st w.
Proof.
  intros F R st w; split.
  - intros H i Hi; split; intros E.
    + apply H, in_flat_map; exists i; split; [exact Hi|].
      unfold claim_of; rewrite E; left; reflexivity.
    + refine (H (fun w => ~ ob R i w) _); apply in_flat_map; exists i; split; [exact Hi|].
      unfold claim_of; rewrite E; left; reflexivity.
  - intros H c Hc; apply in_flat_map in Hc; destruct Hc as [i [Hi Hc]].
    unfold claim_of in Hc; destruct (st i) eqn:E; simpl in Hc.
    + destruct Hc as [<-|[]]; exact (proj1 (H i Hi) E).
    + destruct Hc as [<-|[]]; exact (proj2 (H i Hi) E).
    + destruct Hc.
Qed.

(* PF21 support: route guarantees are the guarantees of the embedding. *)
Corollary ev_of_entails : forall F (R : Route F) st Q,
  EntailsE (ev_of R st) Q <-> Entails R st Q.
Proof.
  intros F R st Q; split.
  - intros H w Hw; apply H, ev_of_facts, Hw.
  - intros H w Hw; apply H, ev_of_facts, Hw.
Qed.

(* PF25 support: route validity is validity of the embedding. *)
Corollary ev_of_valid : forall F (R : Route F) st w0,
  ValidE (ev_of R st) w0 <-> Valid R st w0.
Proof. intros; apply ev_of_facts. Qed.

(* Partial merge of two statuses: None on a Proved/Refuted conflict;
   Open is neutral; for Open/Open the left tag is kept. *)
Definition smerge (s1 s2 : Status) : option Status :=
  match s1, s2 with
  | Open b, Open _ => Some (Open b)
  | Open _, s => Some s
  | s, Open _ => Some s
  | Proved, Proved => Some Proved
  | Refuted, Refuted => Some Refuted
  | _, _ => None
  end.

Definition smerge_t (s1 s2 : Status) : Status :=
  match smerge s1 s2 with Some s => s | None => s1 end.

Definition sconflict (s1 s2 : Status) : bool :=
  match smerge s1 s2 with Some _ => false | None => true end.

(* Partial merge of two route states of the same route. *)
Definition pmerge {F} (R : Route F) (st1 st2 : PState R) : option (PState R) :=
  if existsb (fun i => sconflict (st1 i) (st2 i)) (idx R) then None
  else Some (fun i => smerge_t (st1 i) (st2 i)).

(* PF26 support: a status conflict is exactly Proved against Refuted. *)
Lemma sconflict_iff : forall s1 s2,
  sconflict s1 s2 = true <->
  (s1 = Proved /\ s2 = Refuted) \/ (s1 = Refuted /\ s2 = Proved).
Proof.
  intros [| |b1] [| |b2]; simpl; split; intros H;
    try discriminate; try reflexivity; try (destruct H as [[? ?]|[? ?]]; discriminate);
    [left | right]; split; reflexivity.
Qed.

(* PF26 support: without conflict, the merged status is Proved (Refuted)
   exactly when one side is. *)
Lemma smerge_t_status : forall s1 s2, sconflict s1 s2 = false ->
  (smerge_t s1 s2 = Proved <-> s1 = Proved \/ s2 = Proved) /\
  (smerge_t s1 s2 = Refuted <-> s1 = Refuted \/ s2 = Refuted).
Proof.
  intros [| |b1] [| |b2] H; simpl in *; try discriminate;
    split; split; intros K; try (destruct K as [K|K]); try discriminate;
    try reflexivity; auto.
Qed.

(* PF26 support: a false existsb is false at every member. *)
Lemma existsb_false_in : forall A (f : A -> bool) l x,
  existsb f l = false -> In x l -> f x = false.
Proof.
  intros A f l x E Hx; apply not_true_iff_false; intros Hf.
  rewrite (proj2 (existsb_exists f l) (ex_intro _ x (conj Hx Hf))) in E; discriminate.
Qed.

(* PF26: when the merge is defined, its facts are the conjunction. *)
Theorem pmerge_facts : forall F (R : Route F) st1 st2 st,
  pmerge R st1 st2 = Some st ->
  forall w, Facts R st w <-> Facts R st1 w /\ Facts R st2 w.
Proof.
  intros F R st1 st2 st Hm w; unfold pmerge in Hm.
  destruct (existsb _ (idx R)) eqn:Ex; [discriminate|].
  injection Hm as <-.
  assert (Hs : forall i, In i (idx R) ->
    (smerge_t (st1 i) (st2 i) = Proved <-> st1 i = Proved \/ st2 i = Proved) /\
    (smerge_t (st1 i) (st2 i) = Refuted <-> st1 i = Refuted \/ st2 i = Refuted))
    by (intros i Hi; apply smerge_t_status;
        exact (existsb_false_in _ (fun i => sconflict (st1 i) (st2 i)) _ i Ex Hi)).
  split.
  - intros Hf; split; intros i Hi; destruct (Hs i Hi) as [[_ Hp] [_ Hr]];
      destruct (Hf i Hi) as [Fp Fr]; split; intros E;
      [apply Fp, Hp; left | apply Fr, Hr; left | apply Fp, Hp; right | apply Fr, Hr; right];
      exact E.
  - intros [H1 H2] i Hi; destruct (Hs i Hi) as [[Hp _] [Hr _]]; split; intros E.
    + destruct (Hp E) as [E'|E']; [exact (proj1 (H1 i Hi) E') | exact (proj1 (H2 i Hi) E')].
    + destruct (Hr E) as [E'|E']; [exact (proj2 (H1 i Hi) E') | exact (proj2 (H2 i Hi) E')].
Qed.

(* PF26: the merge is undefined exactly on a direct Proved/Refuted conflict. *)
Theorem pmerge_none_iff : forall F (R : Route F) st1 st2,
  pmerge R st1 st2 = None <->
  exists i, In i (idx R) /\
    ((st1 i = Proved /\ st2 i = Refuted) \/ (st1 i = Refuted /\ st2 i = Proved)).
Proof.
  intros F R st1 st2; unfold pmerge.
  destruct (existsb _ (idx R)) eqn:Ex; split; intros H; try reflexivity; try discriminate.
  - apply existsb_exists in Ex; destruct Ex as [i [Hi Hc]].
    exists i; split; [exact Hi | apply sconflict_iff, Hc].
  - destruct H as [i [Hi Hc]].
    pose proof (existsb_false_in _ _ _ i Ex Hi) as Hf; simpl in Hf.
    rewrite (proj2 (sconflict_iff _ _) Hc) in Hf; discriminate.
Qed.

(* PF26: when defined, the route merge agrees with merging the embeddings. *)
Theorem pmerge_ev_of : forall F (R : Route F) st1 st2 st,
  pmerge R st1 st2 = Some st ->
  forall w, FactsE (ev_of R st) w <-> FactsE (mergeE (ev_of R st1) (ev_of R st2)) w.
Proof.
  intros F R st1 st2 st Hm w.
  rewrite ev_of_facts, (pmerge_facts F R st1 st2 st Hm w).
  unfold mergeE, FactsE; split.
  - intros [H1 H2] c Hc; apply in_app_iff in Hc; destruct Hc as [Hc|Hc].
    + exact (proj2 (ev_of_facts F R st1 w) H1 c Hc).
    + exact (proj2 (ev_of_facts F R st2 w) H2 c Hc).
  - intros H; split; apply ev_of_facts; intros c Hc; apply H, in_app_iff;
      [left | right]; exact Hc.
Qed.

(* ================================================================== *)
(* B. PF21 Satisfiability, PF22 Consistency.                          *)

(* PF21: some world is compatible with the evidence. *)
Definition SatE {F} (E : Ev F) : Prop := exists w, FactsE E w.

(* PF21: some world is compatible with a route state. *)
Definition Sat {F} (R : Route F) (st : PState R) : Prop := exists w, Facts R st w.

(* PF22: the evidence does not entail falsity. *)
Definition ConsE {F} (E : Ev F) : Prop := ~ EntailsE E (fun _ => False).

(* PF22: route-state consistency. *)
Definition Cons {F} (R : Route F) (st : PState R) : Prop := ~ Entails R st (fun _ => False).

(* PF21: route satisfiability is satisfiability of the embedding. *)
Theorem sat_ev_of : forall F (R : Route F) st, Sat R st <-> SatE (ev_of R st).
Proof.
  intros F R st; split; intros [w Hw]; exists w; apply ev_of_facts; exact Hw.
Qed.

(* PF22: satisfiable evidence is consistent (constructive). *)
Theorem sat_cons : forall F (E : Ev F), SatE E -> ConsE E.
Proof. intros F E [w Hw] H; exact (H w Hw). Qed.

(* PF22 (acceptance 1): Sat(D) -> ~ Entails(D, False). *)
Theorem sat_not_entails_false : forall F (E : Ev F),
  SatE E -> ~ EntailsE E (fun _ => False).
Proof. exact sat_cons. Qed.

(* PF22 (acceptance 1, route form). *)
Theorem sat_not_entails_false_route : forall F (R : Route F) st,
  Sat R st -> ~ Entails R st (fun _ => False).
Proof. intros F R st [w Hw] H; exact (H w Hw). Qed.

(* PF22: consistency is exactly double-negated satisfiability. *)
Theorem cons_iff_nn_sat : forall F (E : Ev F), ConsE E <-> ~ ~ SatE E.
Proof.
  intros F E; split.
  - intros Hc Hn; apply Hc; intros w Hw; exact (Hn (ex_intro _ w Hw)).
  - intros Hnn He; apply Hnn; intros [w Hw]; exact (He w Hw).
Qed.

(* PF22: the converse of sat_cons, for all frames, is exactly DNE. *)
Theorem cons_sat_dne :
  (forall F (E : Ev F), ConsE E -> SatE E) <-> DNE.
Proof.
  split.
  - intros H P Hnn.
    destruct (H {| W := P; Goal := fun _ => True |} [])
      as [p _].
    + intros He; apply Hnn; intros p; exact (He p (factsE_nil {| W := P; Goal := fun _ => True |} p)).
    + exact p.
  - intros D F E Hc; apply D, (proj1 (cons_iff_nn_sat F E) Hc).
Qed.

(* PF22 support: a finite conjunction of decidable claims is decidable. *)
Lemma factsE_dec : forall F (E : Ev F) w,
  (forall c, In c E -> Dec (c w)) -> Dec (FactsE E w).
Proof.
  intros F E w; induction E as [|c E IH]; intros Hd.
  - left; apply factsE_nil.
  - destruct (Hd c (or_introl eq_refl)) as [Hc|Hc].
    + destruct (IH (fun c' H => Hd c' (or_intror H))) as [HE|HE].
      * left; apply factsE_cons; split; assumption.
      * right; intros H; apply HE, (proj2 (proj1 (factsE_cons F c E w) H)).
    + right; intros H; apply Hc, (proj1 (proj1 (factsE_cons F c E w) H)).
Qed.

(* PF22 support: bounded existential over a list of decidable predicates. *)
Lemma ex_list_dec : forall A (P : A -> Prop) (l : list A),
  (forall x, Dec (P x)) -> Dec (exists x, In x l /\ P x).
Proof.
  intros A P l Hd; induction l as [|a l IH].
  - right; intros [x [[] _]].
  - destruct (Hd a) as [Ha|Ha].
    + left; exists a; split; [left; reflexivity | exact Ha].
    + destruct IH as [[x [Hx Hp]]|Hn].
      * left; exists x; split; [right; exact Hx | exact Hp].
      * right; intros [x [[<-|Hx] Hp]]; [exact (Ha Hp) | exact (Hn (ex_intro _ x (conj Hx Hp)))].
Qed.

(* PF22: on a finitely enumerated frame with decidable claims,
   consistency implies satisfiability constructively. *)
Theorem cons_sat_finite : forall F (E : Ev F) (ws : list (W F)),
  (forall w, In w ws) -> (forall c w, In c E -> Dec (c w)) ->
  ConsE E -> SatE E.
Proof.
  intros F E ws Hws Hd Hc.
  assert (D : Dec (exists w, In w ws /\ FactsE E w))
    by (apply ex_list_dec; intros w; apply factsE_dec; intros c Hin; apply Hd, Hin).
  destruct D as [[w [_ Hw]]|Hn].
  - exists w; exact Hw.
  - exfalso; apply Hc; intros w Hw; apply Hn; exists w; split; [apply Hws | exact Hw].
Qed.

(* ================================================================== *)
(* C. PF23 Vacuous entailment.                                         *)

(* PF23: an unsatisfiable state entails every predicate. *)
Theorem unsat_entails_all : forall F (E : Ev F),
  ~ SatE E -> forall Q, EntailsE E Q.
Proof. intros F E Hn Q w Hw; exfalso; exact (Hn (ex_intro _ w Hw)). Qed.

(* PF23: entailing everything is exactly unsatisfiability. *)
Theorem entails_all_iff_unsat : forall F (E : Ev F),
  (forall Q, EntailsE E Q) <-> ~ SatE E.
Proof.
  intros F E; split.
  - intros H [w Hw]; exact (H (fun _ => False) w Hw).
  - apply unsat_entails_all.
Qed.

(* PF23: entailing falsity is exactly unsatisfiability. *)
Theorem entails_false_iff_unsat : forall F (E : Ev F),
  EntailsE E (fun _ => False) <-> ~ SatE E.
Proof.
  intros F E; split.
  - intros H [w Hw]; exact (H w Hw).
  - intros H; exact (unsat_entails_all F E H _).
Qed.

(* PF23: a state with a claim and its negation is unsatisfiable. *)
Theorem contra_unsat : forall F (E : Ev F) (c : W F -> Prop),
  In c E -> In (fun w => ~ c w) E -> ~ SatE E.
Proof. intros F E c H1 H2 [w Hw]; exact (Hw _ H2 (Hw c H1)). Qed.

(* PF23: such a state entails the goal and its negation. *)
Theorem contra_entails_goal_and_neg : forall F (E : Ev F) (c : W F -> Prop),
  In c E -> In (fun w => ~ c w) E ->
  EntailsE E (Goal F) /\ EntailsE E (fun w => ~ Goal F w).
Proof.
  intros F E c H1 H2; pose proof (contra_unsat F E c H1 H2) as Hn.
  split; apply unsat_entails_all, Hn.
Qed.

(* PF23: the reviewer's example, the state [A; not A]. *)
Theorem pf23_example : forall F (A : W F -> Prop),
  ~ SatE [A; fun w => ~ A w] /\
  EntailsE [A; fun w => ~ A w] (Goal F) /\
  EntailsE [A; fun w => ~ A w] (fun w => ~ Goal F w).
Proof.
  intros F A.
  assert (H1 : In A [A; fun w => ~ A w]) by (left; reflexivity).
  assert (H2 : In (fun w => ~ A w) [A; fun w => ~ A w]) by (right; left; reflexivity).
  split; [exact (contra_unsat F _ A H1 H2) | exact (contra_entails_goal_and_neg F _ A H1 H2)].
Qed.

(* PF23: an unsatisfiable route state entails the goal and its negation. *)
Theorem unsat_route_goal_and_neg : forall F (R : Route F) st,
  ~ Sat R st -> Entails R st (Goal F) /\ Entails R st (fun w => ~ Goal F w).
Proof.
  intros F R st Hn; split; intros w Hw; exfalso; exact (Hn (ex_intro _ w Hw)).
Qed.

(* PF23: entailing everything is unsatisfiability, for route states. *)
Theorem route_entails_all_iff_unsat : forall F (R : Route F) st,
  (forall Q, Entails R st Q) <-> ~ Sat R st.
Proof.
  intros F R st; split.
  - intros H [w Hw]; exact (H (fun _ => False) w Hw).
  - intros Hn Q w Hw; exfalso; exact (Hn (ex_intro _ w Hw)).
Qed.

(* ================================================================== *)
(* D. PF24 Non-vacuous guarantees.                                     *)

(* PF24: a guarantee with a non-empty semantic basis. *)
Definition NVEntails {F} (E : Ev F) (Q : W F -> Prop) : Prop :=
  SatE E /\ EntailsE E Q.

(* PF24: a non-vacuous guarantee is realised by a compatible world. *)
Theorem nv_witness : forall F (E : Ev F) Q,
  NVEntails E Q -> exists w, FactsE E w /\ Q w.
Proof. intros F E Q [[w Hw] He]; exists w; split; [exact Hw | exact (He w Hw)]. Qed.

(* PF24: a non-vacuous guarantee is not contradicted by another
   guarantee of the same state. *)
Theorem nv_not_contradicted : forall F (E : Ev F) Q,
  NVEntails E Q -> ~ EntailsE E (fun w => ~ Q w).
Proof. intros F E Q [[w Hw] He] Hn; exact (Hn w Hw (He w Hw)). Qed.

(* PF24: unsatisfiable iff some guarantee and its negation are both
   entailed (both directions constructive). *)
Theorem unsat_iff_contradictory : forall F (E : Ev F),
  ~ SatE E <-> exists Q, EntailsE E Q /\ EntailsE E (fun w => ~ Q w).
Proof.
  intros F E; split.
  - intros Hn; exists (fun _ => True); split; apply unsat_entails_all, Hn.
  - intros [Q [H1 H2]] [w Hw]; exact (H2 w Hw (H1 w Hw)).
Qed.

(* PF24: for an entailed Q, non-vacuity is the existence of a witness. *)
Theorem nv_iff_witness : forall F (E : Ev F) Q,
  EntailsE E Q -> (NVEntails E Q <-> exists w, FactsE E w /\ Q w).
Proof.
  intros F E Q He; split.
  - apply nv_witness.
  - intros [w [Hw _]]; split; [exists w; exact Hw | exact He].
Qed.

(* ================================================================== *)
(* E. PF25 Validity bridge.                                            *)

(* PF25: valid evidence is satisfiable. *)
Theorem validE_sat : forall F (E : Ev F) w0, ValidE E w0 -> SatE E.
Proof. intros F E w0 H; exists w0; exact H. Qed.

(* PF25: a valid route state is satisfiable. *)
Theorem valid_sat : forall F (R : Route F) st w0, Valid R st w0 -> Sat R st.
Proof. intros F R st w0 H; exists w0; exact H. Qed.

(* A one-obligation route over bool: the obligation is "w = true". *)
Definition bfr : Frame := {| W := bool; Goal := fun w => w = true |}.

(* PF25 support: soundness of the one-obligation bool route. *)
Lemma rt1_sound : forall w : W bfr,
  (forall i : unit, In i [tt] -> w = true) -> Goal bfr w.
Proof. intros w H; exact (H tt (or_introl eq_refl)). Qed.

Definition rt1 : Route bfr :=
  {| I := unit; ob := fun _ (w : W bfr) => w = true; idx := [tt]; rsound := rt1_sound |}.

Definition st1_proved : PState rt1 := fun _ => Proved.
Definition st1_refuted : PState rt1 := fun _ => Refuted.

(* PF25: satisfiable does not imply valid for the actual world. *)
Theorem sat_not_valid :
  exists F (E : Ev F) w0, SatE E /\ ~ ValidE E w0.
Proof.
  exists bfr, [fun w : W bfr => w = true], false; split.
  - exists true; apply factsE_cons; split; [reflexivity | apply factsE_nil].
  - intros H; specialize (H _ (or_introl eq_refl)); discriminate.
Qed.

(* PF25: the same for route states. *)
Theorem sat_not_valid_route :
  exists F (R : Route F) st w0, Sat R st /\ ~ Valid R st w0.
Proof.
  exists bfr, rt1, st1_proved, false; split.
  - exists true; intros [] _; split; [intros _; reflexivity | discriminate].
  - intros H; specialize (proj1 (H tt (or_introl eq_refl)) eq_refl); discriminate.
Qed.

(* PF25: valid evidence gives guarantees that are sound and non-vacuous. *)
Theorem valid_nv : forall F (E : Ev F) w0 Q,
  ValidE E w0 -> EntailsE E Q -> NVEntails E Q /\ Q w0.
Proof.
  intros F E w0 Q Hv He; split; [split; [exists w0; exact Hv | exact He] | exact (He w0 Hv)].
Qed.

(* PF25: the same for route states. *)
Theorem valid_nv_route : forall F (R : Route F) st w0 Q,
  Valid R st w0 -> Entails R st Q -> Sat R st /\ Entails R st Q /\ Q w0.
Proof.
  intros F R st w0 Q Hv He; split; [exists w0; exact Hv | split; [exact He | exact (He w0 Hv)]].
Qed.

(* ================================================================== *)
(* F. PF26 Evidence combination.                                       *)

(* PF26: facts of a merge are the conjunction of facts. *)
Theorem mergeE_facts : forall F (E1 E2 : Ev F) w,
  FactsE (mergeE E1 E2) w <-> FactsE E1 w /\ FactsE E2 w.
Proof.
  intros F E1 E2 w; unfold mergeE, FactsE; split.
  - intros H; split; intros c Hc; apply H, in_app_iff; [left | right]; exact Hc.
  - intros [H1 H2] c Hc; apply in_app_iff in Hc; destruct Hc as [Hc|Hc];
      [exact (H1 c Hc) | exact (H2 c Hc)].
Qed.

(* PF26: merging keeps the guarantees of the left side. *)
Theorem merge_entails_l : forall F (E1 E2 : Ev F) Q,
  EntailsE E1 Q -> EntailsE (mergeE E1 E2) Q.
Proof. intros F E1 E2 Q H w Hw; exact (H w (proj1 (proj1 (mergeE_facts F E1 E2 w) Hw))). Qed.

(* PF26: merging keeps the guarantees of the right side. *)
Theorem merge_entails_r : forall F (E1 E2 : Ev F) Q,
  EntailsE E2 Q -> EntailsE (mergeE E1 E2) Q.
Proof. intros F E1 E2 Q H w Hw; exact (H w (proj2 (proj1 (mergeE_facts F E1 E2 w) Hw))). Qed.

(* PF26: the semantic information order on evidence states. *)
Definition info_leE {F} (E1 E2 : Ev F) : Prop := forall w, FactsE E2 w -> FactsE E1 w.

(* PF26: fewer models iff more guarantees. *)
Theorem info_leE_entails_iff : forall F (E1 E2 : Ev F),
  info_leE E1 E2 <-> (forall Q, EntailsE E1 Q -> EntailsE E2 Q).
Proof.
  intros F E1 E2; split.
  - intros H Q HE w Hw; exact (HE w (H w Hw)).
  - intros H; apply (H (FactsE E1)); intros w Hw; exact Hw.
Qed.

(* PF26: the embedding reflects the PF18 information order. *)
Theorem info_le_ev_of : forall F (R : Route F) st1 st2,
  info_le R st1 st2 <-> info_leE (ev_of R st1) (ev_of R st2).
Proof.
  intros F R st1 st2; split.
  - intros H w Hw; apply ev_of_facts, H, ev_of_facts, Hw.
  - intros H w Hw; apply ev_of_facts, H, ev_of_facts, Hw.
Qed.

(* PF26: the merge is an upper bound of both sides. *)
Theorem merge_upper : forall F (E1 E2 : Ev F),
  info_leE E1 (mergeE E1 E2) /\ info_leE E2 (mergeE E1 E2).
Proof.
  intros F E1 E2; split; intros w Hw;
    [exact (proj1 (proj1 (mergeE_facts F E1 E2 w) Hw)) | exact (proj2 (proj1 (mergeE_facts F E1 E2 w) Hw))].
Qed.

(* PF26: the merge is the least upper bound. *)
Theorem merge_least : forall F (E1 E2 E3 : Ev F),
  info_leE E1 E3 -> info_leE E2 E3 -> info_leE (mergeE E1 E2) E3.
Proof.
  intros F E1 E2 E3 H1 H2 w Hw; apply mergeE_facts; split; [apply H1 | apply H2]; exact Hw.
Qed.

(* PF26 (acceptance 3): co-valid evidence merges into valid evidence. *)
Theorem merge_valid : forall F (E1 E2 : Ev F) w,
  ValidE E1 w -> ValidE E2 w -> ValidE (mergeE E1 E2) w.
Proof. intros F E1 E2 w H1 H2; apply mergeE_facts; split; assumption. Qed.

(* PF26 (acceptance 3): ... and so the merge is satisfiable. *)
Corollary merge_valid_sat : forall F (E1 E2 : Ev F) w,
  ValidE E1 w -> ValidE E2 w -> SatE (mergeE E1 E2).
Proof. intros F E1 E2 w H1 H2; exists w; apply merge_valid; assumption. Qed.

(* PF26 (acceptance 3, route form): co-valid route states never conflict,
   and their merge is valid. *)
Theorem pmerge_valid : forall F (R : Route F) st1 st2 w,
  Valid R st1 w -> Valid R st2 w ->
  exists st, pmerge R st1 st2 = Some st /\ Valid R st w.
Proof.
  intros F R st1 st2 w H1 H2.
  destruct (pmerge R st1 st2) as [st|] eqn:Hm.
  - exists st; split; [reflexivity|].
    apply (pmerge_facts F R st1 st2 st Hm w); split; assumption.
  - exfalso; apply pmerge_none_iff in Hm; destruct Hm as [i [Hi [[E1 E2]|[E1 E2]]]].
    + exact (proj2 (H2 i Hi) E2 (proj1 (H1 i Hi) E1)).
    + exact (proj2 (H1 i Hi) E1 (proj1 (H2 i Hi) E2)).
Qed.

(* PF26: the route merge, when defined, is the least upper bound in info_le. *)
Theorem pmerge_lub : forall F (R : Route F) st1 st2 st,
  pmerge R st1 st2 = Some st ->
  info_le R st1 st /\ info_le R st2 st /\
  (forall st3, info_le R st1 st3 -> info_le R st2 st3 -> info_le R st st3).
Proof.
  intros F R st1 st2 st Hm; split; [|split].
  - intros w Hw; exact (proj1 (proj1 (pmerge_facts F R st1 st2 st Hm w) Hw)).
  - intros w Hw; exact (proj2 (proj1 (pmerge_facts F R st1 st2 st Hm w) Hw)).
  - intros st3 H1 H2 w Hw; apply (pmerge_facts F R st1 st2 st Hm w); split;
      [apply H1 | apply H2]; exact Hw.
Qed.

(* ================================================================== *)
(* G. PF27 Joint consistency.                                          *)

(* PF27 (i): a direct conflict on one obligation; both states are
   satisfiable, the route merge is undefined. *)
Theorem pf27_direct_conflict :
  Sat rt1 st1_proved /\ Sat rt1 st1_refuted /\ pmerge rt1 st1_proved st1_refuted = None /\
  ~ SatE (mergeE (ev_of rt1 st1_proved) (ev_of rt1 st1_refuted)).
Proof.
  split; [|split; [|split; [reflexivity|]]].
  - exists true; intros [] _; split; [intros _; reflexivity | discriminate].
  - exists false; intros [] _; split; [discriminate | intros _; discriminate].
  - intros [w Hw]; apply mergeE_facts in Hw; destruct Hw as [H1 H2].
    apply ev_of_facts in H1, H2.
    exact (proj2 (H2 tt (or_introl eq_refl)) eq_refl (proj1 (H1 tt (or_introl eq_refl)) eq_refl)).
Qed.

(* PF27 (acceptance 2): separately satisfiable, jointly unsatisfiable. *)
Theorem pf27_sat_not_joint :
  exists F (E1 E2 : Ev F), SatE E1 /\ SatE E2 /\ ~ SatE (mergeE E1 E2).
Proof.
  destruct pf27_direct_conflict as [H1 [H2 [_ H3]]].
  exists bfr, (ev_of rt1 st1_proved), (ev_of rt1 st1_refuted).
  split; [apply sat_ev_of, H1 | split; [apply sat_ev_of, H2 | exact H3]].
Qed.

(* A two-obligation route over bool: "w = true" and "w = false". *)
Lemma rt2_sound : forall w : W bfr,
  (forall i : bool, In i [true; false] -> w = i) -> Goal bfr w.
Proof. intros w H; exact (H true (or_introl eq_refl)). Qed.

Definition rt2 : Route bfr :=
  {| I := bool; ob := fun (i : bool) (w : W bfr) => w = i; idx := [true; false];
     rsound := rt2_sound |}.

Definition st2_t : PState rt2 := fun i => if i then Proved else Open BTech.
Definition st2_f : PState rt2 := fun i => if i then Open BTech else Proved.
Definition st2_both : PState rt2 := fun _ => Proved.

(* PF27: the merged state of rt2, all obligations proved, is unsatisfiable. *)
Lemma st2_both_unsat : ~ Sat rt2 st2_both.
Proof.
  intros [w Hw].
  pose proof (proj1 (Hw true (or_introl eq_refl)) eq_refl) as Ht.
  pose proof (proj1 (Hw false (or_intror (or_introl eq_refl))) eq_refl) as Hf.
  simpl in Ht, Hf; congruence.
Qed.

(* PF27 (ii): no direct conflict: the route merge is defined, yet the
   two obligations are jointly unsatisfiable in the frame. *)
Theorem pf27_indirect_conflict :
  Sat rt2 st2_t /\ Sat rt2 st2_f /\
  exists st, pmerge rt2 st2_t st2_f = Some st /\ ~ Sat rt2 st.
Proof.
  split; [|split].
  - exists true; intros [|] _; split; try discriminate; intros _; reflexivity.
  - exists false; intros [|] _; split; try discriminate; intros _; reflexivity.
  - exists (fun i => smerge_t (st2_t i) (st2_f i)); split; [reflexivity|].
    intros [w Hw].
    pose proof (proj1 (Hw true (or_introl eq_refl)) eq_refl) as Ht.
    pose proof (proj1 (Hw false (or_intror (or_introl eq_refl))) eq_refl) as Hf.
    simpl in Ht, Hf; congruence.
Qed.

(* Three claims over bool * bool: x, y, not (x and y). *)
Definition fr22 : Frame := {| W := bool * bool; Goal := fun _ => True |}.
Definition cx : W fr22 -> Prop := fun w => fst w = true.
Definition cy : W fr22 -> Prop := fun w => snd w = true.
Definition cnxy : W fr22 -> Prop := fun w => ~ (fst w = true /\ snd w = true).

(* PF27: pairwise satisfiable does not imply jointly satisfiable. *)
Theorem pf27_pairwise_not_joint :
  SatE (mergeE [cx] [cy]) /\ SatE (mergeE [cx] [cnxy]) /\ SatE (mergeE [cy] [cnxy]) /\
  ~ SatE (mergeE [cx] (mergeE [cy] [cnxy])).
Proof.
  split; [|split; [|split]].
  - exists (true, true); intros c [<-|[<-|[]]]; reflexivity.
  - exists (true, false); intros c [<-|[<-|[]]]; [reflexivity|].
    intros [_ H]; discriminate.
  - exists (false, true); intros c [<-|[<-|[]]]; [reflexivity|].
    intros [H _]; discriminate.
  - intros [w Hw].
    apply (Hw cnxy); [right; right; left; reflexivity|].
    split; [apply (Hw cx); left | apply (Hw cy); right; left]; reflexivity.
Qed.

(* ================================================================== *)
(* H. PF28 Information progress.                                       *)

(* PF28 (acceptance 4): an unsatisfiable state is above every state. *)
Theorem unsat_top : forall F (E : Ev F),
  ~ SatE E -> forall E', info_leE E' E.
Proof. intros F E Hn E' w Hw; exfalso; exact (Hn (ex_intro _ w Hw)). Qed.

(* PF28: being a top element is exactly being unsatisfiable. *)
Theorem top_iff_unsat : forall F (E : Ev F),
  (forall E', info_leE E' E) <-> ~ SatE E.
Proof.
  intros F E; split.
  - intros H [w Hw]; exact (H [fun _ => False] w Hw _ (or_introl eq_refl)).
  - apply unsat_top.
Qed.

(* PF28 (acceptance 4, route form): an unsatisfiable route state is the
   top of the PF18 information order. *)
Theorem unsat_top_route : forall F (R : Route F) st,
  ~ Sat R st -> forall st', info_le R st' st.
Proof. intros F R st Hn st' w Hw; exfalso; exact (Hn (ex_intro _ w Hw)). Qed.

(* PF28: an unsatisfiable route state is strictly more informative than
   every satisfiable state. *)
Theorem unsat_above_sat : forall F (R : Route F) st st',
  ~ Sat R st -> Sat R st' -> info_lt R st' st.
Proof.
  intros F R st st' Hn [w Hw]; split; [apply unsat_top_route, Hn|].
  exists w; split; [exact Hw | intros H; exact (Hn (ex_intro _ w H))].
Qed.

(* PF28: consistent progress: more information, still satisfiable. *)
Definition ProgE {F} (E1 E2 : Ev F) : Prop := info_leE E1 E2 /\ SatE E2.

(* PF28: valid progress: more information, still valid at w0. *)
Definition ProgV {F} (E1 E2 : Ev F) (w0 : W F) : Prop := info_leE E1 E2 /\ ValidE E2 w0.

(* PF28: valid progress is consistent progress. *)
Theorem progV_progE : forall F (E1 E2 : Ev F) w0, ProgV E1 E2 w0 -> ProgE E1 E2.
Proof. intros F E1 E2 w0 [H Hv]; split; [exact H | exists w0; exact Hv]. Qed.

(* PF28: consistent progress never reaches the unsatisfiable top. *)
Theorem progE_not_top : forall F (E1 E2 : Ev F),
  ProgE E1 E2 -> ~ (forall E', info_leE E' E2).
Proof. intros F E1 E2 [_ Hs] Ht; exact (proj1 (top_iff_unsat F E2) Ht Hs). Qed.

(* PF28: satisfiability is downward closed in the information order. *)
Theorem sat_down : forall F (E1 E2 : Ev F), info_leE E1 E2 -> SatE E2 -> SatE E1.
Proof. intros F E1 E2 H [w Hw]; exists w; exact (H w Hw). Qed.

(* PF28: the same for route states. *)
Theorem sat_down_route : forall F (R : Route F) st1 st2,
  info_le R st1 st2 -> Sat R st2 -> Sat R st1.
Proof. intros F R st1 st2 H [w Hw]; exists w; exact (H w Hw). Qed.

(* PF28: validity is downward closed in the information order. *)
Theorem valid_downE : forall F (E1 E2 : Ev F) w0,
  info_leE E1 E2 -> ValidE E2 w0 -> ValidE E1 w0.
Proof. intros F E1 E2 w0 H Hv; exact (H w0 Hv). Qed.

(* PF28: merging co-valid evidence is valid progress over both sides. *)
Theorem merge_valid_progress : forall F (E1 E2 : Ev F) w0,
  ValidE E1 w0 -> ValidE E2 w0 ->
  ProgV E1 (mergeE E1 E2) w0 /\ ProgV E2 (mergeE E1 E2) w0.
Proof.
  intros F E1 E2 w0 H1 H2; pose proof (merge_valid F E1 E2 w0 H1 H2) as Hv.
  destruct (merge_upper F E1 E2) as [U1 U2]; split; split; assumption.
Qed.

(* PF28: a maximal, fully decided, all-proved route state can be
   unsatisfiable: it is the info top, strictly above every satisfiable
   state, and even forgets to VSafe; no valid state is like it. *)
Theorem pf28_decided_top :
  AllProved rt2 st2_both /\
  (forall st', stle rt2 st2_both st' -> stle rt2 st' st2_both) /\
  ~ Sat rt2 st2_both /\
  (forall st', info_le rt2 st' st2_both) /\
  (forall st', Sat rt2 st' -> info_lt rt2 st' st2_both) /\
  PFInfo.forget rt2 st2_both = VSafe /\
  (forall w0, ~ Valid rt2 st2_both w0).
Proof.
  split; [intros i _; reflexivity|].
  split; [|split; [exact st2_both_unsat|split; [|split; [|split; [reflexivity|]]]]].
  - intros st' H i Hi; specialize (H i Hi); unfold st2_both in *.
    rewrite (sle_proved_up _ H); constructor.
  - exact (unsat_top_route _ _ _ st2_both_unsat).
  - intros st' Hs; exact (unsat_above_sat _ _ _ _ st2_both_unsat Hs).
  - intros w0 Hv; exact (st2_both_unsat (valid_sat _ _ _ _ Hv)).
Qed.

(* ================================================================== *)
(* I. PF29 Conditional guarantees.                                     *)

(* PF29: an antecedent incompatible with the facts makes every
   conditional guarantee hold vacuously. *)
Theorem cond_vacuous : forall F (E : Ev F) (A : W F -> Prop),
  ~ (exists w, FactsE E w /\ A w) -> forall Q, EntailsE E (fun w => A w -> Q w).
Proof. intros F E A Hn Q w Hw Ha; exfalso; exact (Hn (ex_intro _ w (conj Hw Ha))). Qed.

(* PF29: in particular for Q and its negation at once. *)
Corollary cond_vacuous_both : forall F (E : Ev F) (A Q : W F -> Prop),
  ~ (exists w, FactsE E w /\ A w) ->
  EntailsE E (fun w => A w -> Q w) /\ EntailsE E (fun w => A w -> ~ Q w).
Proof. intros F E A Q Hn; split; apply cond_vacuous, Hn. Qed.

(* PF29: all conditionals hold iff the antecedent is incompatible. *)
Theorem cond_all_iff : forall F (E : Ev F) (A : W F -> Prop),
  (forall Q, EntailsE E (fun w => A w -> Q w)) <-> ~ (exists w, FactsE E w /\ A w).
Proof.
  intros F E A; split.
  - intros H [w [Hw Ha]]; exact (H (fun _ => False) w Hw Ha).
  - apply cond_vacuous.
Qed.

(* PF29: a non-vacuous conditional is realised by a world. *)
Theorem cond_nv_witness : forall F (E : Ev F) (A Q : W F -> Prop),
  (exists w, FactsE E w /\ A w) -> EntailsE E (fun w => A w -> Q w) ->
  exists w, FactsE E w /\ A w /\ Q w.
Proof.
  intros F E A Q [w [Hw Ha]] He; exists w; split; [exact Hw | split; [exact Ha | exact (He w Hw Ha)]].
Qed.

(* PF29: a non-vacuous conditional cannot be contradicted. *)
Theorem cond_nv_not_contra : forall F (E : Ev F) (A Q : W F -> Prop),
  (exists w, FactsE E w /\ A w) -> EntailsE E (fun w => A w -> Q w) ->
  ~ EntailsE E (fun w => A w -> ~ Q w).
Proof. intros F E A Q [w [Hw Ha]] He Hn; exact (Hn w Hw Ha (He w Hw Ha)). Qed.

(* PF29: conditioning on A is adding A as a claim. *)
Theorem cond_iff_add : forall F (E : Ev F) (A Q : W F -> Prop),
  EntailsE E (fun w => A w -> Q w) <-> EntailsE (A :: E) Q.
Proof.
  intros F E A Q; split.
  - intros H w Hw; apply factsE_cons in Hw; exact (H w (proj2 Hw) (proj1 Hw)).
  - intros H w Hw Ha; apply H, factsE_cons; split; assumption.
Qed.

(* PF29: satisfiability of A :: E is compatibility of A with the facts. *)
Theorem sat_add_iff : forall F (E : Ev F) (A : W F -> Prop),
  SatE (A :: E) <-> exists w, FactsE E w /\ A w.
Proof.
  intros F E A; split.
  - intros [w Hw]; apply factsE_cons in Hw; destruct Hw as [Ha Hw]; exists w; split; assumption.
  - intros [w [Hw Ha]]; exists w; apply factsE_cons; split; assumption.
Qed.

(* PF29 (acceptance 5): under a compatible antecedent the conditional
   guarantee is a non-vacuous guarantee of the conditioned state. *)
Theorem cond_nv_iff : forall F (E : Ev F) (A Q : W F -> Prop),
  (exists w, FactsE E w /\ A w) ->
  (EntailsE E (fun w => A w -> Q w) <-> NVEntails (A :: E) Q).
Proof.
  intros F E A Q Hc; rewrite cond_iff_add; split.
  - intros H; split; [apply sat_add_iff, Hc | exact H].
  - intros [_ H]; exact H.
Qed.

(* PF29: the PF15 conditional is non-vacuous iff the facts together with
   the residual are satisfiable. *)
Theorem residual_nv_iff : forall F (R : Route F) st,
  (exists w, Facts R st w /\ Residual R st w) <->
  SatE (mergeE (ev_of R st) [Residual R st]).
Proof.
  intros F R st; split.
  - intros [w [Hf Hr]]; exists w; apply mergeE_facts; split;
      [apply ev_of_facts, Hf | apply factsE_cons; split; [exact Hr | apply factsE_nil]].
  - intros [w Hw]; apply mergeE_facts in Hw; destruct Hw as [Hf Hr].
    exists w; split; [apply ev_of_facts, Hf | exact (proj1 (proj1 (factsE_cons _ _ _ _) Hr))].
Qed.

(* PF29: after a refutation, no world satisfies the facts and the residual. *)
Theorem refuted_residual_vacuous : forall F (R : Route F) st,
  SomeRefuted R st -> ~ exists w, Facts R st w /\ Residual R st w.
Proof.
  intros F R st [i [Hi E]] [w [Hf Hr]].
  apply (proj2 (Hf i Hi) E), (Hr i Hi); rewrite E; discriminate.
Qed.

(* PF29: so after a refutation "residual implies Q" is entailed for every
   Q, the goal and its negation alike: the PF15 guarantee is vacuous. *)
Corollary refuted_residual_all : forall F (R : Route F) st,
  SomeRefuted R st ->
  forall Q, Entails R st (fun w => Residual R st w -> Q w).
Proof.
  intros F R st Hs Q w Hf Hr; exfalso.
  exact (refuted_residual_vacuous F R st Hs (ex_intro _ w (conj Hf Hr))).
Qed.

(* PF29: the PF15 conditional is non-vacuous exactly when nothing is
   refuted and the route's obligations are jointly satisfiable. *)
Theorem residual_nv_route_iff : forall F (R : Route F) st,
  (exists w, Facts R st w /\ Residual R st w) <->
  (forall i, In i (idx R) -> st i <> Refuted) /\
  (exists w, forall i, In i (idx R) -> ob R i w).
Proof.
  intros F R st; split.
  - intros Hx; split.
    + intros i Hi E; exact (refuted_residual_vacuous F R st (ex_intro _ i (conj Hi E)) Hx).
    + destruct Hx as [w [Hf Hr]]; exists w; intros i Hi.
      destruct (st i) eqn:E.
      * exact (proj1 (Hf i Hi) E).
      * apply (Hr i Hi); rewrite E; discriminate.
      * apply (Hr i Hi); rewrite E; discriminate.
  - intros [Hn [w Hw]]; exists w; split.
    + intros i Hi; split; [intros _; exact (Hw i Hi) | intros E; contradiction (Hn i Hi E)].
    + intros i Hi _; exact (Hw i Hi).
Qed.

(* ================================================================== *)
(* J. PF30 / PF-F02: three levels of negative guarantee.               *)

(* PF30: Safe, not Safe, and an exhibited violating trace. *)
Inductive Lvl := LSafe | LNotSafe | LViolation.

Definition lvl_mean (l : Lvl) (M : Sys) (P : Prop_on M) : Prop :=
  match l with
  | LSafe => Safe M P
  | LNotSafe => ~ Safe M P
  | LViolation => Violation M P
  end.

(* PF30: a violation witness gives the negated level. *)
Theorem lvl_violation_notsafe : forall M P,
  lvl_mean LViolation M P -> lvl_mean LNotSafe M P.
Proof. intros M P; exact (violation_not_safe M P). Qed.

(* PF30: upgrading not-Safe to Violation uniformly is exactly DNE. *)
Theorem lvl_notsafe_violation_dne :
  (forall M P, lvl_mean LNotSafe M P -> lvl_mean LViolation M P) <-> DNE.
Proof. exact calib_not_safe_violation_dne. Qed.

(* PF30: Safe excludes both negative levels. *)
Theorem lvl_safe_excludes : forall M P,
  lvl_mean LSafe M P -> ~ lvl_mean LNotSafe M P /\ ~ lvl_mean LViolation M P.
Proof. intros M P Hs; split; [intros H; exact (H Hs) | exact (safe_not_violation M P Hs)]. Qed.

(* PF30: PFVerdict's VSound promises the Violation level for VViolated. *)
Theorem vsound_violated_level : forall (Fm : Fam) ver i,
  VSound Fm ver -> ver i = VViolated -> lvl_mean LViolation (sys Fm i) (prop Fm i).
Proof. intros Fm ver i H E; exact (proj2 (H i) E). Qed.

(* A frame of world-indexed systems whose goal is safety. *)
Definition safe_frame (Wt : Type) (S : Wt -> Sys) (P : forall w, Prop_on (S w)) : Frame :=
  {| W := Wt; Goal := fun w => Safe (S w) (P w) |}.

(* PF30: forgetx's VViolated, on an exact route with a valid state,
   promises only the not-Safe level. *)
Theorem forgetx_violated_level : forall Wt S P (R : Route (safe_frame Wt S P)) st w0,
  ExactR R -> Valid R st w0 -> PFInfo.forgetx R st = VViolated ->
  lvl_mean LNotSafe (S w0) (P w0).
Proof. intros Wt S P R st w0 Hx Hv E; exact (forgetx_sound_violated _ R st w0 Hx Hv E). Qed.

(* PF30: if every refuted obligation is implied by "t is good" for some
   allowed trace t, forgetx's VViolated reaches the Violation level
   (no exactness needed; cf. pf17_route_refute_violation). *)
Theorem forgetx_violated_violation : forall Wt S P (R : Route (safe_frame Wt S P)) st w0,
  Valid R st w0 -> PFInfo.forgetx R st = VViolated ->
  (forall i, In i (idx R) -> st i = Refuted ->
     exists t, Allows (S w0) t /\ (P w0 t -> ob R i w0)) ->
  lvl_mean LViolation (S w0) (P w0).
Proof.
  intros Wt S P R st w0 Hv E Ht.
  destruct (proj2 (proj1 (forgetx_violated_iff _ R st) E)) as [i [Hi Ei]].
  destruct (Ht i Hi Ei) as [t [Ha Hp]]; exists t; split; [exact Ha|].
  intros Hg; exact (proj2 (Hv i Hi) Ei (Hp Hg)).
Qed.

(* The goal itself as the single obligation of a route. *)
Lemma goal_route_sound : forall F (w : W F),
  (forall i : unit, In i [tt] -> Goal F w) -> Goal F w.
Proof. intros F w H; exact (H tt (or_introl eq_refl)). Qed.

Definition goal_route (F : Frame) : Route F :=
  {| I := unit; ob := fun _ w => Goal F w; idx := [tt]; rsound := goal_route_sound F |}.

(* PF30: the goal route is exact. *)
Lemma goal_route_exact : forall F, ExactR (goal_route F).
Proof. intros F w Hg i _; exact Hg. Qed.

(* PF30: upgrading forgetx's VViolated (exact route, valid state) to the
   Violation level for all safety frames is exactly DNE. *)
Theorem forgetx_violation_upgrade_dne :
  (forall Wt S P (R : Route (safe_frame Wt S P)) st w0,
     ExactR R -> Valid R st w0 -> PFInfo.forgetx R st = VViolated ->
     lvl_mean LViolation (S w0) (P w0)) <-> DNE.
Proof.
  split.
  - intros H Q Hnn.
    set (Fq := safe_frame unit (fun _ => prop_sys Q) (fun _ _ => False)).
    destruct (H unit (fun _ => prop_sys Q) (fun _ _ => False) (goal_route Fq)
                (fun _ => Refuted) tt (goal_route_exact Fq)) as [q _].
    + intros [] _; split; [discriminate|].
      intros _ Hs; apply Hnn; intros q; exact (Hs q Logic.I).
    + reflexivity.
    + exact q.
  - intros D Wt S P R st w0 Hx Hv E.
    apply (proj2 lvl_notsafe_violation_dne D).
    exact (forgetx_violated_level Wt S P R st w0 Hx Hv E).
Qed.
