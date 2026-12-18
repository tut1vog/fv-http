(** * Profile v1: the frozen baseline (BH08).

    Profile v1 is the 24-field [Profile] of Spec.v with the 24 probes of
    H1Infer.v.  [profile_v1_baseline] restates, as one proposition, the
    results that later semantic extensions must keep (or deliberately
    replace): the size of the parameter space, the behaviour order and its
    lattice, the closure of BH, the computation of the best bounds, the
    structural decomposition of coverage, and the limits of observation.
    Each conjunct is proved by the theorem that established it, so a
    change that breaks one of them breaks this file.  Its
    [Print Assumptions] is checked in CI with the other inference
    theorems.

    An extension (more fields, more probes) is a new profile type; its
    counterpart of this file is the regression target, and the theorems
    named below say what the counterpart must state. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main H1Infer Candidates ObsEquiv InferenceValidation InferResult
  Coverage ProfileEquiv CloseCoverage ClassCount ParserSpace PrefixSufficient CoverDecomp BehaviourOrder
  Approximation BestApprox AcceptFilter MeetClosure ProfileClosure ConstrainedSilence.
Import ListNotations.

Theorem profile_v1_probes : length probes = 24.
Proof. reflexivity. Qed.

Theorem profile_v1_baseline :
  (* the parameter space: 24 probes, 3 * 3 * 2^20 behaviour classes *)
  length probes = 24 /\
  length nf_list = 3 * 3 * 2 ^ 20 /\
  (forall q, WellFormedPlus (spec q)) /\
  (* the behaviour order is read off the probes, and is a lattice whose
     meet is intersection *)
  (forall p q, accept_le p q <-> obs_leq p q) /\
  (forall p q, canon p = canon q <-> acc_equiv p q) /\
  (forall p q r, accept_le p r -> accept_le q r -> accept_le (join p q) r) /\
  MeetInter /\
  (forall x, (exists p, facc p x = true) -> Principal x (minacc x)) /\
  (* the relational Galois connection and its closure *)
  (forall L p, Representable L -> (UpperL L p <-> forall x, L x = true -> accept_le (minacc x) p)) /\
  (forall xs, Representable (lang xs) -> Galois (lang xs) (alpha_fin xs)) /\
  (forall p a, Galois (gamma p) a <-> acc_equiv a p) /\
  (forall L M, Rho L M -> LSub L M /\ Rho M M) /\
  (forall L, ExactRep L <-> Rho L L) /\
  (forall p q, Rho (lunion (gamma p) (gamma q)) (gamma (join p q))) /\
  (* best bounds are computed by the inference *)
  (forall I, UpperRepresented I ->
     exists s, infer_r (oracle_of I) = IConsistent s /\ LeastUpper I (InferResult.decode s)) /\
  (forall I, LowerRepresented I ->
     exists s, infer_r (oracle_of I) = IConsistent s /\ GreatestLower I (InferResult.decode s)) /\
  (* coverage splits into a structural part and an acceptance part *)
  (forall I f, TraceCoverage I f <-> TraceCoverage I lenient /\ AcceptCoverage I f) /\
  (* no finite observation budget decides representation, even over
     structured implementations *)
  (forall T, exists I1 I2, Structured I1 /\ Structured I2 /\
     (forall x, In x T -> oracle_of I1 x = oracle_of I2 x) /\ UpperRepresented I1 /\ ~ UpperRepresented I2) /\
  (forall T, exists I1 I2, Structured I1 /\ Structured I2 /\
     (forall x, In x T -> oracle_of I1 x = oracle_of I2 x) /\ LowerRepresented I1 /\ ~ LowerRepresented I2).
Proof.
  split; [exact profile_v1_probes|].
  split; [exact nf_list_length|].
  split; [exact spec_wellformed_plus|].
  split; [exact accept_le_iff_obs|].
  split; [exact canon_iff|].
  split; [exact join_least|].
  split; [exact meet_inter|].
  split; [exact minacc_least|].
  split; [intros L p; exact (upper_iff_minacc_all L p)|].
  split; [exact alpha_fin_galois|].
  split; [exact galois_insertion|].
  split; [intros L M H; exact (conj (rho_extensive L M H) (rho_closed L M H))|].
  split; [exact exact_iff_fixpoint|].
  split; [exact join_rho|].
  split; [exact least_upper_computed|].
  split; [exact greatest_lower_computed|].
  split; [exact trace_decomp|].
  split; [exact upper_rep_structured_finite_silent|].
  exact lower_rep_structured_finite_silent.
Qed.
