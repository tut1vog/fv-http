(* PF11: proof obligations, proof routes and partial proof states.

   PF-II asks what an unfinished proof has already established.  The
   objects here are shared by PFRoute.v (PF12–PF17) and PFInfo.v
   (PF18–PF19).

   Worlds.  A frame fixes a type [W] of worlds and a goal [Goal] on them.
   A world is whatever the conclusion is about: a candidate system, a
   model with its parameters, an assignment to external assumptions.  The
   actual world is not known to the verifier; what a proof establishes is
   a statement about every world, so its information content is the set
   of worlds it leaves possible (PFInfo).  Working over worlds, not over
   one fixed proposition, is what makes "this state knows more than that
   one" a semantic statement and not a statement about data structures.

   Obligations.  An obligation is a predicate on worlds.  A route is a
   finite list of obligations whose conjunction implies the goal in
   every world ([rsound], PF12).  A route is one proof strategy; it says
   nothing about other strategies (PF17).

   Partial proof states.  Each obligation of a route is Proved, Refuted,
   or Open with a barrier tag (PF-II §3: technical, specification, model,
   evidence).  The tag is metadata recorded by whoever runs the proof:
   it does not change what the state says about worlds ([Facts] ignores
   it), and PFRoute states which tags have a semantic characterisation. *)

From Stdlib Require Import List.
Import ListNotations.

Record Frame := {
  W : Type;
  Goal : W -> Prop
}.

(* A proof route (decomposition) for the goal of a frame. *)
Record Route (F : Frame) := {
  I : Type;                       (* obligation names *)
  ob : I -> W F -> Prop;          (* what each obligation says *)
  idx : list I;                   (* the obligations of this route *)
  rsound : forall w, (forall i, In i idx -> ob i w) -> Goal F w
}.

Arguments I {F} r.
Arguments ob {F} r i w.
Arguments idx {F} r.
Arguments rsound {F} r w _.

(* PF-II §3: why an obligation is still open.  Recorded, not derived. *)
Inductive Barrier :=
| BTech       (* tactic, automation or resources *)
| BSpec       (* property too strong, auxiliary invariant missing *)
| BModel      (* model lacks a needed semantic constraint *)
| BEvidence.  (* an external premise without trusted evidence *)

Inductive Status :=
| Proved
| Refuted
| Open (b : Barrier).

(* A partial proof state of a route. *)
Definition PState {F} (R : Route F) := I R -> Status.

(* What a state says about a world: proved obligations hold there,
   refuted ones fail.  Open obligations constrain nothing. *)
Definition Facts {F} (R : Route F) (st : PState R) (w : W F) : Prop :=
  forall i, In i (idx R) ->
    (st i = Proved -> ob R i w) /\ (st i = Refuted -> ~ ob R i w).

(* A state is correct for the actual world w0 when its facts hold there:
   every Proved has a proof, every Refuted a refutation, about w0.  In
   use, a Proved entry stands for a closed Rocq proof of [ob R i w] for
   all worlds in scope, which in particular gives it for w0. *)
Definition Valid {F} (R : Route F) (st : PState R) (w0 : W F) : Prop :=
  Facts R st w0.

(* The guarantees of a state: what holds in every world it leaves open. *)
Definition Entails {F} (R : Route F) (st : PState R) (Q : W F -> Prop) : Prop :=
  forall w, Facts R st w -> Q w.

(* PF16: the residual obligations of a state, in a world. *)
Definition Residual {F} (R : Route F) (st : PState R) (w : W F) : Prop :=
  forall i, In i (idx R) -> st i <> Proved -> ob R i w.

(* The empty state (nothing proved yet) and complete states. *)
Definition st_open {F} (R : Route F) (b : Barrier) : PState R := fun _ => Open b.

Definition AllProved {F} (R : Route F) (st : PState R) : Prop :=
  forall i, In i (idx R) -> st i = Proved.

Definition SomeRefuted {F} (R : Route F) (st : PState R) : Prop :=
  exists i, In i (idx R) /\ st i = Refuted.

(* Sufficient and necessary conditions for the goal (PF13, PF14). *)
Definition Sufficient (F : Frame) (C : W F -> Prop) : Prop :=
  forall w, C w -> Goal F w.
Definition Necessary (F : Frame) (C : W F -> Prop) : Prop :=
  forall w, Goal F w -> C w.

(* Basic facts used by both PFRoute and PFInfo. *)

Lemma entails_sound : forall F (R : Route F) st Q w0,
  Valid R st w0 -> Entails R st Q -> Q w0.
Proof. intros F R st Q w0 Hv He; exact (He w0 Hv). Qed.

Lemma facts_open : forall F (R : Route F) b w, Facts R (st_open R b) w.
Proof. intros F R b w i _; split; discriminate. Qed.
