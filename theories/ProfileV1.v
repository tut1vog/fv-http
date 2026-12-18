(** * Profile v1: the frozen baseline (BH08, revised in BI01).

    Profile v1 is the 24-field [Profile] of Spec.v with the 24 probes of
    H1Infer.v.  Three kinds of freeze (review H03):

    - theorem freeze: the five propositions below, [V1Identification],
      [V1Algebra], [V1Coverage], [V1Abstraction], [V1Limits], each proved
      by the theorems that established its conjuncts, and their
      conjunction [profile_v1_baseline].  A change that breaks one of the
      results breaks this file.
    - interface freeze: the text of the five definitions is recorded in
      docs/profile-v1-freeze.txt; scripts/check-profile-v1.py fails when it
      changes.
    - semantic freeze: the same manifest records the definitions the v1
      semantics is made of (Bytes, Abnf, Grammar, Spec, Viable, Exec and
      H1Infer, comments and layout ignored), so two models with the same
      theorems but different [spec] are told apart.  [V1Compatible] is the
      theorem a later model owes: on embedded v1 profiles it reads every
      input as v1 does; [v1_compatible_self], [v1_compatible_obs].

    An extension is a new profile type with its own counterparts of the five
    propositions; a deliberate change of v1 semantics updates the manifest
    and docs/profile-v1.md says which results it affects. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Spec Exec Main H1Infer Candidates ObsEquiv InferenceValidation InferResult
  Coverage ProfileEquiv CloseCoverage PropertyVerdict ClassCount ParserSpace PrefixSufficient CoverDecomp
  BehaviourOrder Approximation BestApprox AcceptFilter MeetClosure ProfileClosure ConstrainedSilence.
Import ListNotations.

Theorem profile_v1_probes : length probes = 24.
Proof. reflexivity. Qed.

(** ** Identification: observations, classes, optimality, conflicts *)
Definition V1Identification : Prop :=
  length probes = 24 /\
  (forall k p, k < 24 -> facc p (probe_at k) = pform k p) /\
  (NoDup nf_list /\ N.of_nat (length nf_list) = 9437184%N /\
   (forall p, exists q, In q nf_list /\ acc_equiv p q) /\
   (forall q1 q2, In q1 nf_list -> In q2 nf_list -> acc_equiv q1 q2 -> q1 = q2)) /\
  ((forall p q, (forall i, i < 24 -> facc p (probe_at i) = facc q (probe_at i)) -> acc_equiv p q) /\
   (forall k (obs : nat -> Profile -> bool),
      (forall p q, (forall i, i < k -> obs i p = obs i q) -> acc_equiv p q) -> 24 <= k) /\
   (forall T, (forall p q, eval T p = eval T q -> acc_equiv p q) -> 24 <= depth T)) /\
  (forall o, infer_r o = IConflict <-> forall q, ~ Cand semA Hall (E_box o) q) /\
  (forall q, WellFormedPlus (spec q)).

Theorem v1_identification_baseline : V1Identification.
Proof.
  split; [exact profile_v1_probes|]. split; [exact probe_formula|].
  split; [exact classes_count|]. split; [exact probes_optimal|].
  split; [exact infer_conflict_iff|]. exact spec_wellformed_plus.
Qed.

(** ** Algebra: the order, the lattice, and its languages *)
Definition V1Algebra : Prop :=
  (forall p q, accept_le p q <-> obs_leq p q) /\
  (forall p q, canon p = canon q <-> acc_equiv p q) /\
  (forall p q, accept_le p (join p q)) /\ (forall p q, accept_le q (join p q)) /\
  (forall p q r, accept_le p r -> accept_le q r -> accept_le (join p q) r) /\
  (forall p q, accept_le (meet p q) p) /\ (forall p q, accept_le (meet p q) q) /\
  (forall p q r, accept_le r p -> accept_le r q -> accept_le r (meet p q)) /\
  (forall p q r, join p (meet q r) = meet (join p q) (join p r)) /\
  (forall p q r, meet p (join q r) = join (meet p q) (meet p r)) /\
  (forall p q x, facc (meet p q) x = facc p x && facc q x) /\
  (forall p q, Rho (lunion (gamma p) (gamma q)) (gamma (join p q))) /\
  (forall x, (exists p, facc p x = true) -> Principal x (minacc x)).

Theorem v1_algebra_baseline : V1Algebra.
Proof.
  split; [exact accept_le_iff_obs|]. split; [exact canon_iff|].
  split; [exact join_ub_l|]. split; [exact join_ub_r|]. split; [exact join_least|].
  split; [exact meet_lb_l|]. split; [exact meet_lb_r|]. split; [exact meet_greatest|].
  split; [exact join_meet_distr|]. split; [exact meet_join_distr|].
  split; [exact meet_is_intersection|]. split; [exact join_rho|]. exact minacc_least.
Qed.

(** ** Coverage: decidable between profiles, and its transfer to an
    implementation *)
Definition V1Coverage : Prop :=
  (forall p q, obs_leb p q = true <-> accept_le p q) /\
  (forall p q,
    (accept_le p q <-> obs_leq p q) /\
    (accept_le p q <-> AcceptCoverage (spec p) q) /\
    (accept_le p q <-> SemanticCloseCoverage (spec p) q) /\
    (accept_le p q <-> TraceCoverage (spec p) q) /\
    (accept_le p q <-> Covers q p) /\
    (accept_le p q -> CloseAwareCoverage (spec p) q)) /\
  (forall q o, Judged semA Hall (E_box o) (fun p => TraceCoverage (spec p) q) (cover_verdict q o)) /\
  (forall I f, TraceCoverage I f <-> TraceCoverage I lenient /\ AcceptCoverage I f) /\
  (forall I, PointwiseRep I -> SemanticCloseCoverage I lenient) /\
  (forall I, (exists p, Cand semA Hall (E_box (oracle_of I)) p) ->
     (SoundPlus I <-> SemanticCloseCoverage I lenient /\ UpperRepresented I)).

Theorem v1_coverage_baseline : V1Coverage.
Proof.
  split; [exact obs_leb_spec|]. split; [exact profile_cover_iff|].
  split; [exact cover_verdict_any|]. split; [exact trace_decomp|].
  split; [exact pointwise_close_lenient|]. exact sound_plus_iff.
Qed.

(** ** Abstraction: best bounds, the Galois connection, the closure *)
Definition V1Abstraction : Prop :=
  (forall I, UpperRepresented I ->
     exists s, infer_r (oracle_of I) = IConsistent s /\ LeastUpper I (InferResult.decode s)) /\
  (forall I, LowerRepresented I ->
     exists s, infer_r (oracle_of I) = IConsistent s /\ GreatestLower I (InferResult.decode s)) /\
  (forall I p, Cand semA Hall (E_box (oracle_of I)) p -> Upper I p -> LeastUpper I p) /\
  (forall I p, Cand semA Hall (E_box (oracle_of I)) p -> Lower I p -> GreatestLower I p) /\
  (forall L p, Representable L -> (UpperL L p <-> forall x, L x = true -> accept_le (minacc x) p)) /\
  (forall L u, DecidesUpper L u -> Representable L -> Galois L (alpha_by u)) /\
  (forall xs, Representable (lang xs) -> Galois (lang xs) (alpha_fin xs)) /\
  (forall p a, Galois (gamma p) a <-> acc_equiv a p) /\
  (forall L M, Rho L M -> LSub L M) /\
  (forall L1 L2 M1 M2, LSub L1 L2 -> Rho L1 M1 -> Rho L2 M2 -> LSub M1 M2) /\
  (forall L M N, Rho L M -> Rho M N -> LEq N M) /\
  (forall L M p, Rho L M -> LSub L (gamma p) -> LSub M (gamma p)) /\
  (forall L, ExactRep L <-> Rho L L) /\
  (forall L M a b, Galois L a -> Galois M b -> Galois (lunion L M) (join a b)).

Theorem v1_abstraction_baseline : V1Abstraction.
Proof.
  split; [exact least_upper_computed|]. split; [exact greatest_lower_computed|].
  split; [exact candidate_upper_is_least|]. split; [exact candidate_lower_is_greatest|].
  split; [intros L p; exact (upper_iff_minacc_all L p)|].
  split; [exact alpha_by_galois|]. split; [exact alpha_fin_galois|].
  split; [exact galois_insertion|]. split; [exact rho_extensive|]. split; [exact rho_monotone|].
  split; [exact rho_idempotent|]. split; [exact rho_least|]. split; [exact exact_iff_fixpoint|].
  exact galois_union.
Qed.

(** ** Limits: no finite observation budget decides representation, even
    over structured implementations *)
Definition V1Limits : Prop :=
  (forall I, Structured I <-> WellFormedPlus I /\ PointwiseRep I) /\
  (forall T, exists I1 I2, Structured I1 /\ Structured I2 /\
     (forall x, In x T -> oracle_of I1 x = oracle_of I2 x) /\ UpperRepresented I1 /\ ~ UpperRepresented I2) /\
  (forall T, exists I1 I2, Structured I1 /\ Structured I2 /\
     (forall x, In x T -> oracle_of I1 x = oracle_of I2 x) /\ LowerRepresented I1 /\ ~ LowerRepresented I2) /\
  (forall s n, exists I1 I2, Structured I1 /\ Structured I2 /\ run s (oracle_of I1) n = run s (oracle_of I2) n /\
     UpperRepresented I1 /\ ~ UpperRepresented I2) /\
  (forall s n, exists I1 I2, Structured I1 /\ Structured I2 /\ run s (oracle_of I1) n = run s (oracle_of I2) n /\
     LowerRepresented I1 /\ ~ LowerRepresented I2).

Theorem v1_limits_baseline : V1Limits.
Proof.
  split; [exact structured_iff|].
  split; [exact upper_rep_structured_finite_silent|]. split; [exact lower_rep_structured_finite_silent|].
  split; [exact upper_rep_structured_adaptive_silent|]. exact lower_rep_structured_adaptive_silent.
Qed.

Theorem profile_v1_baseline : V1Identification /\ V1Algebra /\ V1Coverage /\ V1Abstraction /\ V1Limits.
Proof.
  exact (conj v1_identification_baseline (conj v1_algebra_baseline (conj v1_coverage_baseline
           (conj v1_abstraction_baseline v1_limits_baseline)))).
Qed.

(** ** Semantic compatibility of a later model *)
Definition V1Compatible {P2 : Type} (spec2 : P2 -> parser) (embed : Profile -> P2) : Prop :=
  forall p x, spec2 (embed p) x = spec p x.

Theorem v1_compatible_self : V1Compatible spec (fun p => p).
Proof. intros p x. reflexivity. Qed.

(** A compatible model observes the embedded v1 profiles as v1 does, so
    the v1 identification results apply to them unchanged. *)
Theorem v1_compatible_obs {P2 : Type} (spec2 : P2 -> parser) (embed : Profile -> P2) :
  V1Compatible spec2 embed ->
  forall p k, k < 24 -> acc (spec2 (embed p) (probe_at k)) = pform k p.
Proof. intros C p k Hk. rewrite C. exact (probe_formula k p Hk). Qed.
