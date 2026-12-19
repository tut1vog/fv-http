(** * Profile v2: the frozen baseline (BX01)

    Profile v2 is a v1 profile [b] together with a finite residual domain
    [D], a set [S] of its classes and a residual reader [Mr]; the extended
    reference is [ext_model b (gamma D S) Mr] (ExtContract.v).  BR–BW
    established its theory.  This file freezes it the way ProfileV1.v
    freezes v1:

    - theorem freeze: the propositions below, each proved by the theorems
      that established its conjuncts, and [profile_v2_baseline];
      [V2Lifecycle] (bridge/theories/ProfileV2Life.v) is the part that goes
      through EA3.
    - interface freeze: the text of the definitions [V2Decomposition] ...
      [V2Limits] and [V2Lifecycle] is recorded in docs/profile-v2-freeze.txt.
    - semantic freeze: the same manifest records the definition sentences
      the v2 notions are made of ([core], [gamma], [ext_model], [SLe],
      [verdict], ...), comments and layout ignored;
      scripts/check-profile-v2.py checks both.

    Profile v1 is unchanged: the two conservativity results are
    [conservative_empty] (in [V2Decomposition]) and [ext_contract_v1] (in
    [V2Contract]); [V2Lifecycle] adds [safelife_ext_empty].

    The semantic freeze covers the listed definitions only, not everything
    they depend on ([req_sim], [WellFormedPlus], [SafeLifeM], ...); see
    docs/profile-research-summary.md section 2.

    The statements are about abstract parsers and synthetic witnesses; they
    say nothing about any real implementation without the evidence that
    docs/profile-research-summary.md lists. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun H1Infer Coverage BehaviourOrder Approximation
  ImplContract Expressiveness CoreResidual ResidualDomain ParserSpace PrefixSufficient StreamRealize ExtContract
  StructOrder StructSelect.
Import ListNotations.

(** ** Decomposition: A(I) = Core ⊎ Residual; extended upper bounds *)
Definition V2Decomposition : Prop :=
  (forall I x, acc (I x) = core I x || residual I x) /\
  (forall I (C R : bytes -> bool),
     (forall x, acc (I x) = C x || R x) ->
     (forall x, C x = true -> facc lenient x = true) -> (forall x, R x = true -> facc lenient x = false) ->
     forall x, C x = core I x /\ R x = residual I x) /\
  (forall I p R, Outside R ->
     (ExtendedUpper I p R <-> Upper (core_parser I) p /\ forall x, residual I x = true -> R x = true)) /\
  (forall I p, ExtendedUpper I p (fun _ => false) <-> Upper I p) /\
  (forall I, Representable I <-> forall x, ~ Residual I x).

Theorem v2_decomposition_baseline : V2Decomposition.
Proof.
  split; [exact decompose|]. split; [exact canonical_unique|]. split; [exact extended_iff|].
  split; [exact conservative_empty|exact rep_iff_no_residual].
Qed.

(** ** Abstraction: finite residual classes, Galois connection, optimum *)
Definition V2Abstraction : Prop :=
  (forall D X S, Outside X ->
     ((forall i, InAlpha D X i -> S i = true) <-> (forall x, X x = true -> gamma D S x = true))) /\
  (forall D I P S, LeastUpper (core_parser I) P -> IsAlpha D (residual I) S ->
     ExtUp D I (P, S) /\ forall E, ExtUp D I E -> ext_le D (P, S) E).

Theorem v2_abstraction_baseline : V2Abstraction.
Proof. split; [exact galois|exact optimal_extended]. Qed.

(** ** Realization: streaming parsers and structured refinement *)
Definition V2Realization : Prop :=
  (forall A, Realizable A <-> UpClosed A /\ A [] = false) /\
  (forall D I p S Rr, SRefines I (ext_srel p (gamma D S) Rr) -> ExtUp D I (p, S)).

Theorem v2_realization_baseline : V2Realization.
Proof. split; [exact realizable_iff|exact srefine_extup]. Qed.

(** ** Contract: the extended reference and its conservativity *)
Definition V2Contract : Prop :=
  (forall b G Mr, WellFormedPlus Mr -> Compatible G (spec b) Mr -> WellFormedPlus (ext_model b G Mr)) /\
  (forall D S Mr I b, ExtContract D S Mr I b <-> SRefinesSim I (rel_of (ext_model b (gamma D S) Mr))) /\
  (forall D Mr I b, ExtContract D empty Mr I b <-> Contract all_inputs I b).

Theorem v2_contract_baseline : V2Contract.
Proof. split; [exact ext_model_wfp|]. split; [exact ext_contract_iff|exact ext_contract_v1]. Qed.

(** ** Order: the structured preorder, its meet and join on relations *)
Definition V2Order : Prop :=
  (forall I, SLe I I) /\ (forall I J K, SLe I J -> SLe J K -> SLe I K) /\
  (forall I M, SLe I M -> forall x, acc (I x) = true -> acc (M x) = true) /\
  (forall H I M1 M2, SLeast H I M1 -> SLeast H I M2 -> SEq M1 M2) /\
  (forall H I Ml Ms, LangLeast H I Ml -> SLeast H I Ms -> forall x, acc (Ml x) = true -> acc (Ms x) = true) /\
  (forall R1 R2 R, RLe R1 R -> RLe R2 R -> RLe (runion R1 R2) R) /\
  (forall R1 R2, RLe (rmeet R1 R2) R1 /\ RLe (rmeet R1 R2) R2) /\
  (forall R R1 R2, RLe R R1 -> RLe R R2 -> RLe R (rmeet R1 R2)).

Theorem v2_order_baseline : V2Order.
Proof.
  split; [exact sle_refl|]. split; [exact sle_trans|]. split; [exact sle_lang|].
  split; [exact sleast_unique|]. split; [exact lang_below_struct|]. split; [exact runion_least|].
  split; [exact rmeet_lower|exact rmeet_greatest].
Qed.

(** ** Selection: optimal references of a fixed finite class *)
Definition SLeDecided {A} (g : A -> parser) (Hs : list A) (I : parser) (dI : A -> bool) (d : A -> A -> bool) : Prop :=
  (forall a, In a Hs -> (dI a = true <-> SLe I (g a))) /\
  (forall a b, In a (cands Hs dI) -> In b (cands Hs dI) -> (d a b = true <-> SLe (g a) (g b))).

Definition V2Selection : Prop :=
  (forall A (g : A -> parser) Hs I dI d, SLeDecided g Hs I dI d ->
     (forall M, HCls g Hs M -> SLe I M -> exists a, In a (front Hs dI d) /\ SLe (g a) M) /\
     (forall M, SMinimal (HCls g Hs) I M <-> exists a, In a (front Hs dI d) /\ M = g a) /\
     ((exists M, SLeast (HCls g Hs) I M) <->
        front Hs dI d <> [] /\ forall a b, In a (front Hs dI d) -> In b (front Hs dI d) -> SEq (g a) (g b))) /\
  (forall A (g : A -> parser) Hs I ci cc, CertOK g Hs I ci cc ->
     (verdict Hs ci cc = VNone -> forall M, HCls g Hs M -> ~ SLe I M) /\
     (forall m, verdict Hs ci cc = VUnique m -> SLeast (HCls g Hs) I (g m)) /\
     (forall F, verdict Hs ci cc = VMany F -> ~ exists M, SLeast (HCls g Hs) I M)) /\
  (forall A (Hs : list A) ci cc, verdict Hs ci cc = VUnknown <-> complete Hs ci cc = false).

Theorem v2_selection_baseline : V2Selection.
Proof.
  split; [|split].
  - intros A g Hs I dI d [DI D]. split; [exact (fin_cover A g Hs I dI d DI D)|].
    split; [exact (fin_minimal_iff A g Hs I dI d DI D)|exact (fin_least_iff A g Hs I dI d DI D)].
  - intros A g Hs I ci cc OK. split; [exact (verdict_none A g Hs I ci cc OK)|split].
    + intros m V. exact (proj1 (verdict_unique A g Hs I ci cc OK m V)).
    + intros F V. exact (proj2 (proj2 (proj2 (verdict_many A g Hs I ci cc OK F V)))).
  - intros A Hs ci cc. exact (verdict_unknown_iff A Hs ci cc).
Qed.

(** ** Limits: what v2 does not give *)
Definition V2Limits : Prop :=
  (* the optimal extended language need not be streaming-realizable *)
  (WellFormedPlus zpar /\ Realizable (oracle_of zpar) /\ forall E, ExtUp rd3 zpar E -> ~ Realizable (eacc rd3 E)) /\
  (* an extended upper bound need not be a structured refinement *)
  (forall D Rr, WellFormedPlus (relabel lenient req_b) /\ ExtUp D (relabel lenient req_b) (lenient, empty) /\
     ~ SRefines (relabel lenient req_b) (ext_srel lenient (gamma D empty) Rr)) /\
  (* no common structured upper bound, although the languages agree *)
  (WellFormedPlus (take_one req_a false) /\ WellFormedPlus (take_one req_b false) /\
   (forall x, acc (take_one req_a false x) = acc (take_one req_b false x)) /\
   ~ exists M, SLe (take_one req_a false) M /\ SLe (take_one req_b false) M) /\
  (* the language optimum can be strictly better than the structured one *)
  (LangLeast pair_class (headp x41 req_a) (headp x41 req_b) /\
   SLeast pair_class (headp x41 req_a) (take_one req_a false) /\
   acc (take_one req_a false [x42]) = true /\ acc (headp x41 req_b [x42]) = false) /\
  (* intersection is not the meet *)
  (RLe (rel_of (take_one req_a true)) (rel_of (take_one req_a false)) /\
   RLe (rel_of (take_one req_a true)) (rel_of (take_one req_a true)) /\
   ~ RLe (rel_of (take_one req_a true)) (rinter (rel_of (take_one req_a false)) (rel_of (take_one req_a true)))) /\
  (* candidates in a fixed-profile extended class, no least reference *)
  (ExtAt rd_nul lenient rs_ab (en fa) /\ ExtAt rd_nul lenient rs_ab (en fb) /\
   SLe ib (en fa) /\ SLe ib (en fb) /\ ~ exists M, SLeast (ExtAt rd_nul lenient rs_ab) ib M) /\
  (* missing evidence is not absence *)
  (CertOK (getp psa) [0; 1; 2] ia cid cca /\ verdict [0; 1; 2] cid cca = VUnknown /\
   exists M, HCls (getp psa) [0; 1; 2] M /\ SLe ia M).

Theorem v2_limits_baseline : V2Limits.
Proof.
  split; [exact optimal_not_realizable|]. split; [exact extup_not_srefine|].
  split; [exact no_common_upper|]. split; [exact struct_price|]. split; [exact rinter_not_glb|].
  split; [exact extat_no_least|exact inst_d_unknown].
Qed.

Theorem profile_v2_baseline :
  V2Decomposition /\ V2Abstraction /\ V2Realization /\ V2Contract /\ V2Order /\ V2Selection /\ V2Limits.
Proof.
  split; [exact v2_decomposition_baseline|]. split; [exact v2_abstraction_baseline|].
  split; [exact v2_realization_baseline|]. split; [exact v2_contract_baseline|].
  split; [exact v2_order_baseline|]. split; [exact v2_selection_baseline|exact v2_limits_baseline].
Qed.
