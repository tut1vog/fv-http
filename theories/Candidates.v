(** * Profile inference: candidate sets and evidence (AA02–AA04, AA07).

    The setting of a closed-source implementation.  We cannot read the
    code, so the only handle on it is a finite list of behaviour evidence
    [E = [(x1, o1); …; (xn, on)]]: input [xi] was given, observation [oi]
    was seen.  A hypothesis space [H] of profiles is fixed in advance, and
    every profile [p] has a semantics [sem p x o]: on input [x] the profile
    may be observed as [o] (a relation, so nondeterministic references are
    allowed; [Observation.v] gives the deterministic HTTP/1.1 instance,
    where [sem p x o] is [project L (spec p x) = o]).

    The candidate set is

      C(E) = { p ∈ H | ∀ (x, o) ∈ E, sem p x o }.

    This file proves the facts about [C] that do not depend on HTTP:

    - [cand_monotone], [cand_app]: more evidence can only remove
      candidates (AA03);
    - [inference_sound]: if the implementation is represented by some
      [p ∈ H], and every piece of evidence was really observed on the
      implementation, [p] is never removed (AA04);
    - [empty_refutes]: an empty candidate set proves that no profile in
      [H] represents the implementation (expressiveness gap, or evidence
      that was not really observed);
    - [candidate_safety], [determined_truth]: a property that holds on
      every candidate holds on the true profile, and a property on which
      all candidates agree is decided for the true profile, without
      identifying it (AA07).

    The trusted step is [Represents I p].  Evidence only shows
    [Observed(I) ⊆ Behaviour(I)], while every safety transfer below needs
    [Behaviour(I) ⊆ Behaviour(p)]: the two inclusions point in opposite
    directions, and [Limits.v] proves that no finite evidence can close the
    gap for an unrestricted implementation.  [Represents] is therefore an
    explicit premise of every theorem that speaks about the real
    implementation, never a conclusion. *)

From Stdlib Require Import List Bool.
Import ListNotations.

Section Candidates.

Variables P X O : Type.
Variable sem : P -> X -> O -> Prop.

Definition evidence := list (X * O).

(** [p] can produce every piece of evidence. *)
Definition Compatible (E : evidence) (p : P) : Prop :=
  Forall (fun e => sem p (fst e) (snd e)) E.

(** The candidate set, as a predicate: a set of profiles is kept as a
    logical constraint, not as a per-point three-valued summary
    ([H1Infer.three_valued_loses] shows what the summary would lose). *)
Definition Cand (H : P -> Prop) (E : evidence) (p : P) : Prop :=
  H p /\ Compatible E p.

(** ** AA03: evidence only shrinks the candidate set *)

Lemma compatible_app E E' p : Compatible (E ++ E') p <-> Compatible E p /\ Compatible E' p.
Proof. unfold Compatible. rewrite Forall_app. tauto. Qed.

Theorem cand_app H E E' p : Cand H (E ++ E') p <-> Cand H E p /\ Compatible E' p.
Proof. unfold Cand. rewrite compatible_app. tauto. Qed.

Theorem cand_monotone H E E' p :
  (forall e, In e E -> In e E') -> Cand H E' p -> Cand H E p.
Proof.
  intros Hin [Hh Hc]. split; [exact Hh|].
  unfold Compatible in *. rewrite Forall_forall in *. auto.
Qed.

Corollary cand_cons H e E p : Cand H (e :: E) p -> Cand H E p.
Proof. apply cand_monotone. intros e' He'. right. exact He'. Qed.

Theorem cand_nil H p : Cand H [] p <-> H p.
Proof. unfold Cand, Compatible. split; [tauto|]. intros Hh. split; [exact Hh|constructor]. Qed.

(** The hypothesis space can also be shrunk independently of the evidence. *)
Theorem cand_space_mono (H H' : P -> Prop) E p :
  (forall q, H' q -> H q) -> Cand H' E p -> Cand H E p.
Proof. intros Hs [Hh Hc]. split; [apply Hs, Hh|exact Hc]. Qed.

(** ** AA04: inference is sound when the implementation is representable *)

(** An implementation, seen through the same observation as the
    profiles: [I x o] means that on input [x] the implementation may be
    observed as [o]. *)
Definition impl := X -> O -> Prop.

(** The evidence was really observed on [I]. *)
Definition Observes (I : impl) (E : evidence) : Prop :=
  Forall (fun e => I (fst e) (snd e)) E.

(** [p] represents [I]: every behaviour of [I] is a behaviour of [p].
    This is the over-approximation direction that the composition
    theorems need ([Refine.gamma_accept_subset],
    [Refine.nosmuggle_front_refine]), and it is the trusted premise of
    closed-source modelling: no finite [E] establishes it
    ([Limits.finite_observation_insufficient]). *)
Definition Represents (I : impl) (p : P) : Prop := forall x o, I x o -> sem p x o.

Theorem inference_sound H I E p :
  H p -> Represents I p -> Observes I E -> Cand H E p.
Proof.
  intros Hh Hr Ho. split; [exact Hh|].
  unfold Compatible, Observes in *. rewrite Forall_forall in *.
  intros e He. apply Hr, Ho, He.
Qed.

(** Zero candidates: either the space cannot express the implementation,
    or some evidence was not really observed on it. *)
Theorem empty_refutes H I E :
  (forall p, ~ Cand H E p) -> Observes I E -> ~ exists p, H p /\ Represents I p.
Proof. intros He Ho [p [Hh Hr]]. exact (He p (inference_sound H I E p Hh Hr Ho)). Qed.

(** ** AA07: properties that hold under uncertainty *)

Theorem candidate_safety (S : P -> Prop) H I E p :
  (forall q, Cand H E q -> S q) -> H p -> Represents I p -> Observes I E -> S p.
Proof. intros Hall Hh Hr Ho. apply Hall, (inference_sound H I E p Hh Hr Ho). Qed.

(** All remaining candidates agree on [S]. *)
Definition PropertyDetermined (H : P -> Prop) (E : evidence) (S : P -> Prop) : Prop :=
  forall p q, Cand H E p -> Cand H E q -> (S p <-> S q).

(** Determination survives more evidence. *)
Theorem determined_monotone H E E' S :
  (forall e, In e E -> In e E') -> PropertyDetermined H E S -> PropertyDetermined H E' S.
Proof.
  intros Hin Hd p q Hp Hq. apply Hd; eapply cand_monotone; eauto.
Qed.

(** Any one remaining candidate answers [S] for the true profile. *)
Theorem determined_truth H I E S p q :
  PropertyDetermined H E S -> Cand H E q ->
  H p -> Represents I p -> Observes I E -> (S p <-> S q).
Proof. intros Hd Hq Hh Hr Ho. apply Hd; [eapply inference_sound; eauto|exact Hq]. Qed.

(** A property of the implementation is reached through a transfer law:
    [S p] and [p] representing [I] give [SI I].  This is how a profile-
    level safety statement becomes a statement about the real program
    (for back ends, [Refine.gamma_accept_subset] is such a law). *)
Theorem candidate_safety_impl (S : P -> Prop) (SI : impl -> Prop) H I E :
  (forall p, Represents I p -> S p -> SI I) ->
  (forall q, Cand H E q -> S q) ->
  (exists p, H p /\ Represents I p) -> Observes I E -> SI I.
Proof.
  intros Ht Hall [p [Hh Hr]] Ho. apply (Ht p Hr), (candidate_safety S H I E p); auto.
Qed.

(** ** Empty candidate sets and the four verdicts (AB04)

    [PropertyDetermined] is vacuously true when no candidate is left
    ([determined_vacuous]): an empty set "decides" every property and its
    negation.  A verdict to report therefore distinguishes four cases. *)

Theorem determined_vacuous H E S :
  (forall p, ~ Cand H E p) -> PropertyDetermined H E S /\ (forall p, Cand H E p -> S p) /\
                              (forall p, Cand H E p -> ~ S p).
Proof. intros He. split; [|split]; [intros p q Hp|intros p Hp|intros p Hp]; exfalso; exact (He p Hp). Qed.

(** Determined, with at least one candidate. *)
Definition DeterminedPlus (H : P -> Prop) (E : evidence) (S : P -> Prop) : Prop :=
  (exists p, Cand H E p) /\ PropertyDetermined H E S.

Inductive verdict4 := Confirmed | Refuted | Undetermined | Conflict.

Definition Judged (H : P -> Prop) (E : evidence) (S : P -> Prop) (v : verdict4) : Prop :=
  match v with
  | Confirmed => (exists p, Cand H E p) /\ forall p, Cand H E p -> S p
  | Refuted => (exists p, Cand H E p) /\ forall p, Cand H E p -> ~ S p
  | Undetermined => exists p q, Cand H E p /\ Cand H E q /\ S p /\ ~ S q
  | Conflict => forall p, ~ Cand H E p
  end.

(** At most one verdict holds. *)
Theorem judged_unique H E S v w : Judged H E S v -> Judged H E S w -> v = w.
Proof.
  destruct v, w; cbn; try reflexivity;
    try (intros [[p Hp] _] He; exfalso; exact (He p Hp));
    try (intros He [[p Hp] _]; exfalso; exact (He p Hp));
    try (intros (p & q & Hp & Hq & Sp & Sq) He; exfalso; exact (He p Hp));
    try (intros He (p & q & Hp & Hq & Sp & Sq); exfalso; exact (He p Hp)).
  - intros [[p Hp] H1] [_ H2]. exfalso. exact (H2 p Hp (H1 p Hp)).
  - intros [_ H1] (p & q & Hp & Hq & Sp & Sq). exfalso. exact (Sq (H1 q Hq)).
  - intros [[p Hp] H1] [_ H2]. exfalso. exact (H1 p Hp (H2 p Hp)).
  - intros [_ H1] (p & q & Hp & Hq & Sp & Sq). exfalso. exact (H1 p Hp Sp).
  - intros (p & q & Hp & Hq & Sp & Sq) [_ H1]. exfalso. exact (Sq (H1 q Hq)).
  - intros (p & q & Hp & Hq & Sp & Sq) [_ H1]. exfalso. exact (H1 p Hp Sp).
Qed.

(** [Confirmed] and [Refuted] are [DeterminedPlus]; conversely, a
    determined non-empty set is [Confirmed] or [Refuted] according to any
    one candidate. *)
Theorem judged_determined_plus H E S :
  Judged H E S Confirmed \/ Judged H E S Refuted -> DeterminedPlus H E S.
Proof.
  intros [[[p Hp] Hs]|[[p Hp] Hs]]; (split; [exists p; exact Hp|]); intros q r Hq Hr;
    split; intros Hx.
  - apply Hs, Hr.
  - apply Hs, Hq.
  - exfalso. exact (Hs q Hq Hx).
  - exfalso. exact (Hs r Hr Hx).
Qed.

Theorem determined_plus_judged H E S p :
  DeterminedPlus H E S -> Cand H E p ->
  (S p -> Judged H E S Confirmed) /\ (~ S p -> Judged H E S Refuted).
Proof.
  intros [Hne Hd] Hp. split; intros Hs; (split; [exact Hne|]); intros q Hq.
  - apply (Hd p q Hp Hq), Hs.
  - intros Sq. apply Hs, (Hd p q Hp Hq), Sq.
Qed.

(** Only a [Confirmed] verdict gives the property for the true profile,
    and only a [Refuted] one its negation. *)
Theorem judged_truth H I E S p :
  H p -> Represents I p -> Observes I E ->
  (Judged H E S Confirmed -> S p) /\ (Judged H E S Refuted -> ~ S p) /\ ~ Judged H E S Conflict.
Proof.
  intros Hh Hr Ho. pose proof (inference_sound H I E p Hh Hr Ho) as Hc.
  split; [|split].
  - intros [_ Hs]. apply Hs, Hc.
  - intros [_ Hs]. apply Hs, Hc.
  - intros He. exact (He p Hc).
Qed.

(** ** Finite spaces: the candidate set computed by filtering *)

Variable semb : P -> X -> O -> bool.
Hypothesis semb_spec : forall p x o, semb p x o = true <-> sem p x o.

Definition compatb (E : evidence) (p : P) : bool :=
  forallb (fun e => semb p (fst e) (snd e)) E.

Lemma compatb_spec E p : compatb E p = true <-> Compatible E p.
Proof.
  unfold compatb, Compatible. rewrite forallb_forall, Forall_forall.
  split; intros Hh e He; apply semb_spec, Hh, He.
Qed.

Definition cands (Hl : list P) (E : evidence) : list P := filter (compatb E) Hl.

Theorem cands_spec Hl E p : In p (cands Hl E) <-> Cand (fun q => In q Hl) E p.
Proof. unfold cands, Cand. rewrite filter_In, compatb_spec. tauto. Qed.

End Candidates.

Arguments Compatible {P X O} sem E p.
Arguments Cand {P X O} sem H E p.
Arguments Observes {X O} I E.
Arguments Represents {P X O} sem I p.
Arguments PropertyDetermined {P X O} sem H E S.
Arguments compatb {P X O} semb E p.
Arguments cands {P X O} semb Hl E.
Arguments DeterminedPlus {P X O} sem H E S.
Arguments Judged {P X O} sem H E S v.
