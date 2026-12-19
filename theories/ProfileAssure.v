(** * Profile evidence and PF assurance (PF41–PF49)

    A connection module.  It imports the closed-source Profile theory
    ([UpperEvidence], [Approximation], [Candidates], [BestApprox],
    [ImplContract], ...) and the abstract proof-and-falsification theory
    ([PFTrace], [PFTransfer], [PFCons], [PFOblig]) and proves statements
    that relate the two.  The dependency is one way: no PF file imports
    this file or any HTTP module.

    Observation spaces (PF49).  Three systems are used, and every result
    below says which one it speaks about:
    - [acc_sys I]: traces are inputs, allowed when [I] accepts them (the
      accept language);
    - [prof_sys p]: the same for the reference parser [spec p];
    - [parse_sys I]: traces are pairs (input, parse outcome), allowed when
      [I] produces that accepting outcome on that input.
    The system level (connections, downstream components, deployments) is
    not modelled here, and no theorem below speaks about it.

    - PF41 [acc_sys], [prof_sys], [parse_sys], [obs_acc];
      [prof_sys_spec], [parse_accept_exact].
    - PF42 [upper_covers], [upper_safe_transfer], [upper_iff_transfer],
      [parse_pull_transfer]; the acceptance limit [accept_not_parse],
      [accept_not_parse_strict].
    - PF43 [consistency_no_cover], [consistency_no_transfer].
    - PF44 [contract_transfer], [class_transfer], [hcontract_transfer],
      [hcontract_transfer_bound], [probe_check_needed].
    - PF45 [cand_frame], [ev_list], [cand_ev]; [factsE_ev_list],
      [cand_sat_iff], [cand_entails_iff], [cand_valid_iff],
      [exact_world_valid].
    - PF46 [C1], [C2], [C3]; [candidate_assurance],
      [candidate_assurance_nv], [c2_c1], [c1_c3_not_c2], [no_c1_vacuous],
      [vacuous_example], [c3_needed]; three-valued verdict [CJudge],
      [CMeans], [lower_reflects], [lower_violation_transfer],
      [cjudge_sound], [cviolated_upper_not_enough].
    - PF47 [merge_cand], [pf47_jointly_unsat], [pf47_not_one_impl],
      [true_obs_joint].
    - PF48 [c3_monotone], [c3_monotone_pf], [nv_lost], [covercand_box],
      [covercand_app], [c2_lost].
    - PF49 [pf49_boundary]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono H1Infer Candidates InferenceValidation InferResult Coverage
  ProfileEquiv BehaviourOrder Approximation BestApprox ParserSpace PrefixSufficient ImplContract IndepParser IndepService
  IndepFamily UpperEvidence.
From FvHttp Require PFTrace PFTransfer PFCons PFOblig.
Import ListNotations.

(* ================================================================== *)
(** ** PF41: semantic adapter *)

(* PF41: the accept language of a parser as a PF system. *)
Definition acc_sys (I : parser) : PFTrace.Sys :=
  {| PFTrace.Tr := bytes; PFTrace.Allows := fun x => acc (I x) = true |}.

(* PF41: the accept language of a profile as a PF system. *)
Definition prof_sys (p : Profile) : PFTrace.Sys :=
  {| PFTrace.Tr := bytes; PFTrace.Allows := fun x => facc p x = true |}.

(* PF41: full parse results (input, accepting outcome) as a PF system. *)
Definition parse_sys (I : parser) : PFTrace.Sys :=
  {| PFTrace.Tr := bytes * outcome;
     PFTrace.Allows := fun xo => I (fst xo) = snd xo /\ acc (snd xo) = true |}.

(* PF41: the observation from parse traces to accept traces. *)
Definition obs_acc : bytes * outcome -> bytes := fst.

(* PF41: a profile system is the accept system of its reference parser. *)
Theorem prof_sys_spec p : prof_sys p = acc_sys (spec p).
Proof. reflexivity. Qed.

(* PF41: for one parser, forgetting the outcome is an exact abstraction
   of parse traces onto accept traces. *)
Theorem parse_accept_exact I : @PFTransfer.Exact (parse_sys I) (acc_sys I) obs_acc.
Proof.
  split.
  - intros [x o] [H1 H2]. cbn in *. rewrite H1. exact H2.
  - intros x Hx. exists (x, I x). split; [split; [reflexivity|exact Hx]|reflexivity].
Qed.

(* ================================================================== *)
(** ** PF42: Profile coverage is PF coverage *)

(* PF42: [Upper I p] is exactly PF coverage of [acc_sys I] by [prof_sys p]
   along the identity. *)
Theorem upper_covers I p : Upper I p <-> @PFTransfer.Covers (acc_sys I) (prof_sys p) (fun x : bytes => x).
Proof. split; intros H x; exact (H x). Qed.

(* PF42: the identity preserves any property of inputs. *)
Lemma id_preserves I p (P : bytes -> Prop) : @PFTransfer.Preserves (acc_sys I) (prof_sys p) (fun x : bytes => x) P P.
Proof. intros t _ H. exact H. Qed.

(* PF42: an upper profile transfers safety of the accept language
   (via PFTransfer.safe_transfer). *)
Theorem upper_safe_transfer I p (P : bytes -> Prop) :
  Upper I p -> PFTrace.Safe (prof_sys p) P -> PFTrace.Safe (acc_sys I) P.
Proof.
  intros U. exact (PFTransfer.safe_transfer (acc_sys I) (prof_sys p) (fun x : bytes => x) P P
                     (proj1 (upper_covers I p) U) (id_preserves I p P)).
Qed.

(* PF42: [Upper I p] is exactly what transfer of every accept-level
   safety property from [p] to [I] needs. *)
Theorem upper_iff_transfer I p :
  Upper I p <-> forall P : bytes -> Prop, PFTrace.Safe (prof_sys p) P -> PFTrace.Safe (acc_sys I) P.
Proof.
  split.
  - intros U P. exact (upper_safe_transfer I p P U).
  - intros H x A. exact (H (fun y => facc p y = true) (fun t Ht => Ht) x A).
Qed.

(* PF42: an accept-level guarantee reaches the parse level only as a
   pulled-back property (two layers: PFTransfer.safe_transfer_pull). *)
Theorem parse_pull_transfer I p (PM : bytes -> Prop) :
  Upper I p -> PFTrace.Safe (prof_sys p) PM ->
  PFTrace.Safe (parse_sys I) (@PFTransfer.pullP (parse_sys I) (acc_sys I) obs_acc PM).
Proof.
  intros U S. apply (PFTransfer.safe_transfer_pull (parse_sys I) (acc_sys I) obs_acc PM).
  - exact (proj1 (parse_accept_exact I)).
  - exact (upper_safe_transfer I p PM U S).
Qed.

(** The acceptance limit: [Accept_I ⊆ Accept_p] is not coverage of parse
    results.  [flipped p] reads like [spec p] but reports the opposite
    close flag. *)
Definition flip_close (J : parser) : parser := fun x =>
  match J x with OAccept r rest c => OAccept r rest (negb c) | o => o end.

Definition flipped (p : Profile) : parser := flip_close (spec p).

(* PF42 support: flipping the close flag keeps acceptance. *)
Lemma flip_close_acc J x : acc (flip_close J x) = acc (J x).
Proof. unfold flip_close. destruct (J x); reflexivity. Qed.

(* PF42 support: flipping the close flag changes every accepting outcome. *)
Lemma flip_close_differs J x : acc (J x) = true -> flip_close J x <> J x.
Proof.
  unfold flip_close. destruct (J x) as [r rest c|s|]; cbn; intros A; [|discriminate A|discriminate A].
  intros E. injection E as E. destruct c; discriminate E.
Qed.

(* PF42: a parse-level property: the outcome is the reference outcome. *)
Definition POut (p : Profile) : bytes * outcome -> Prop := fun xo => snd xo = spec p (fst xo).

(* PF42 (acceptance limit): on any input [p] accepts, [flipped p] is
   covered at the accept level, not at the parse level; the parse-level
   property [POut p] is safe for [spec p], violated by [flipped p], and
   not expressible through the accept observation
   (via PFTransfer.not_observable_no_factor). *)
Theorem accept_not_parse p x : facc p x = true ->
  Upper (flipped p) p /\
  @PFTransfer.Covers (acc_sys (flipped p)) (prof_sys p) (fun y : bytes => y) /\
  ~ @PFTransfer.Covers (parse_sys (flipped p)) (parse_sys (spec p)) (fun t : bytes * outcome => t) /\
  PFTrace.Safe (parse_sys (spec p)) (POut p) /\
  PFTrace.Violation (parse_sys (flipped p)) (POut p) /\
  ~ @PFTransfer.Observable (parse_sys (flipped p)) (acc_sys (flipped p)) obs_acc (POut p) /\
  ~ exists PM : bytes -> Prop, forall t, POut p t <-> PM (obs_acc t).
Proof.
  intros F.
  assert (U : Upper (flipped p) p).
  { intros y A. unfold flipped in A. rewrite flip_close_acc in A. exact A. }
  assert (D : flipped p x <> spec p x) by exact (flip_close_differs (spec p) x F).
  assert (Ax : acc (flipped p x) = true) by (unfold flipped; rewrite flip_close_acc; exact F).
  destruct (PFTransfer.not_observable_no_factor (parse_sys (flipped p)) (acc_sys (flipped p)) obs_acc
              (POut p) (x, spec p x) (x, flipped p x) eq_refl eq_refl
              (fun E => D E)) as [No Nf].
  split; [exact U|split; [exact (proj1 (upper_covers _ _) U)|]].
  split; [intros C; destruct (C (x, flipped p x) (conj eq_refl Ax)) as [E _]; exact (D (eq_sym E))|].
  split; [intros [y o] [E _]; cbn in *; symmetry; exact E|].
  split; [exists (x, flipped p x); split; [exact (conj eq_refl Ax)|intros E; exact (D E)]|].
  split; [exact No|exact Nf].
Qed.

(* A request [strict] accepts: "GET / HTTP/1.1", "Host: a", empty line. *)
Definition x0 : bytes := base ++ CRLF.

(* PF42 support: [strict] accepts [x0]. *)
Lemma strict_x0 : facc strict x0 = true.
Proof. vm_compute. reflexivity. Qed.

(* PF42 (acceptance limit, concrete instance with [strict]). *)
Corollary accept_not_parse_strict :
  Upper (flipped strict) strict /\
  ~ @PFTransfer.Covers (parse_sys (flipped strict)) (parse_sys (spec strict)) (fun t : bytes * outcome => t) /\
  PFTrace.Safe (parse_sys (spec strict)) (POut strict) /\
  PFTrace.Violation (parse_sys (flipped strict)) (POut strict) /\
  ~ exists PM : bytes -> Prop, forall t, POut strict t <-> PM (obs_acc t).
Proof.
  destruct (accept_not_parse strict x0 strict_x0) as (U & _ & C & S & V & _ & N).
  repeat split; assumption.
Qed.

(* ================================================================== *)
(** ** PF43: observation consistency is not coverage *)

(* PF43: the property "inside the strict accept language". *)
Definition P0 : bytes -> Prop := fun x => facc strict x = true.

(* PF43: from UpperEvidence.consistency_not_coverage: the inferred
   profile of [no_root] is consistent with its probes and safe for [P0],
   yet [no_root] violates [P0]: a model-safe, system-violates case. *)
Theorem consistency_no_cover :
  exists I p, ObsConsistent I p /\ ~ @PFTransfer.Covers (acc_sys I) (prof_sys p) (fun x : bytes => x) /\
    PFTrace.Safe (prof_sys p) P0 /\ PFTrace.Violation (acc_sys I) P0 /\ ~ UpperRepresented I.
Proof.
  destruct consistency_not_coverage as (_ & _ & _ & (s & E & Eq & Nu) & NU).
  exists no_root, (InferResult.decode s).
  split; [exact (infer_consistent_nonempty _ _ E)|].
  split; [intros C; exact (Nu (proj2 (upper_covers _ _) C))|].
  split; [intros x H; unfold P0; rewrite <- (Eq x); exact H|].
  split; [exists w_skip; split; [exact no_root_w|unfold P0; rewrite strict_w; discriminate]|exact NU].
Qed.

(* PF43: consistency alone does not transfer safety. *)
Corollary consistency_no_transfer :
  ~ (forall I p (P : bytes -> Prop), ObsConsistent I p -> PFTrace.Safe (prof_sys p) P -> PFTrace.Safe (acc_sys I) P).
Proof.
  intros H. destruct consistency_no_cover as (I & p & C & _ & S & V & _).
  exact (PFTrace.safe_not_violation _ _ (H I p P0 C S) V).
Qed.

(* ================================================================== *)
(** ** PF44: contract evidence as an explicit transfer premise *)

(* PF44: a contract bound transfers accept-level safety
   (ImplContract.contract_accept_cov, then PF safe_transfer). *)
Theorem contract_transfer I b (P : bytes -> Prop) :
  Contract all_inputs I b -> PFTrace.Safe (prof_sys b) P -> PFTrace.Safe (acc_sys I) P.
Proof. intros K. exact (upper_safe_transfer I b P (contract_accept_cov I b K)). Qed.

(* PF44: inference over an admissible class transfers safety
   (UpperEvidence.class_inference). *)
Theorem class_transfer H I s (P : bytes -> Prop) :
  Admissible H -> H I -> infer_r (oracle_of I) = IConsistent s ->
  PFTrace.Safe (prof_sys (InferResult.decode s)) P -> PFTrace.Safe (acc_sys I) P.
Proof. intros A HI E. exact (upper_safe_transfer I _ P (proj1 (class_inference H I s A HI E))). Qed.

(* PF44: accept-equivalent profiles have the same safe properties.
   (Proved on the unfolded trace type: comparing [Tr (prof_sys p)] with
   [Tr (prof_sys q)] directly makes conversion unfold [spec].) *)
Lemma equiv_safe p q (P : bytes -> Prop) :
  acc_equiv p q -> (PFTrace.Safe (prof_sys p) P <-> PFTrace.Safe (prof_sys q) P).
Proof.
  intros Eq. unfold PFTrace.Safe. cbn.
  split; intros H x Hx; apply H; [rewrite (Eq x)|rewrite <- (Eq x)]; exact Hx.
Qed.

(* PF44: the contract class: the inferred profile transfers safety
   (UpperEvidence.hcontract_inference). *)
Theorem hcontract_transfer b I s (P : bytes -> Prop) :
  HContract b I -> infer_r (oracle_of I) = IConsistent s ->
  PFTrace.Safe (prof_sys (InferResult.decode s)) P -> PFTrace.Safe (acc_sys I) P.
Proof.
  intros K E. destruct (hcontract_inference b I s K E) as [L _].
  exact (upper_safe_transfer I _ P (proj1 L)).
Qed.

(* PF44: in the contract class, safety of the inferred profile is safety
   of the contract bound. *)
Theorem hcontract_transfer_bound b I s (P : bytes -> Prop) :
  HContract b I -> infer_r (oracle_of I) = IConsistent s ->
  (PFTrace.Safe (prof_sys (InferResult.decode s)) P <-> PFTrace.Safe (prof_sys b) P).
Proof. intros K E. exact (equiv_safe _ _ P (proj2 (hcontract_inference b I s K E))). Qed.

(* PF44: the observation half of the contract premise cannot be dropped:
   [no_root] has a source contract with bound [pskip], which does
   transfer safety, but fails the probe check, and its inferred profile
   is safe for [P0] while [no_root] violates [P0]
   (UpperEvidence.no_root_excluded). *)
Theorem probe_check_needed :
  exists s, infer_r (oracle_of no_root) = IConsistent s /\
    Contract all_inputs no_root pskip /\ probe_lowerb no_root pskip = false /\ ~ HContract pskip no_root /\
    (forall P : bytes -> Prop, PFTrace.Safe (prof_sys pskip) P -> PFTrace.Safe (acc_sys no_root) P) /\
    PFTrace.Safe (prof_sys (InferResult.decode s)) P0 /\ PFTrace.Violation (acc_sys no_root) P0.
Proof.
  destruct consistency_not_coverage as (_ & K & _ & (s & E & Eq & _) & _).
  destruct no_root_excluded as [Pb _].
  exists s. split; [exact E|split; [exact K|split; [exact Pb|]]].
  split; [intros [_ P]; rewrite Pb in P; discriminate P|].
  split; [intros P; exact (contract_transfer no_root pskip P K)|].
  split; [intros x H; unfold P0; rewrite <- (Eq x); exact H|].
  exists w_skip. split; [exact no_root_w|unfold P0; rewrite strict_w; discriminate].
Qed.

(* ================================================================== *)
(** ** PF45: candidate profiles as PF worlds *)

(* PF45: worlds are profiles; the goal is accept-level safety for [P]. *)
Definition cand_frame (P : bytes -> Prop) : PFOblig.Frame :=
  {| PFOblig.W := Profile; PFOblig.Goal := fun p => PFTrace.Safe (prof_sys p) P |}.

(* PF45: one PF claim per observation. *)
Definition ev_list (P : bytes -> Prop) (E : evidence bytes bool) : PFCons.Ev (cand_frame P) :=
  map (fun e (p : Profile) => semA p (fst e) (snd e)) E.

(* PF45: the evidence state of the 24 probe answers of [I]. *)
Definition cand_ev (P : bytes -> Prop) (I : parser) : PFCons.Ev (cand_frame P) :=
  ev_list P (E_box (oracle_of I)).

(* PF45: the worlds an evidence state leaves are the candidates. *)
Lemma factsE_ev_list P E p : PFCons.FactsE (ev_list P E) p <-> Cand semA Hall E p.
Proof.
  unfold PFCons.FactsE, ev_list, Cand, Compatible, Hall. rewrite Forall_forall. split.
  - intros H. split; [exact Logic.I|]. intros e He.
    exact (H _ (in_map (fun e (p : Profile) => semA p (fst e) (snd e)) E e He)).
  - intros [_ H] c Hc. apply in_map_iff in Hc as (e & <- & He). exact (H e He).
Qed.

(* PF45: merging evidence states is appending observations. *)
Lemma ev_list_app P E1 E2 : PFCons.mergeE (ev_list P E1) (ev_list P E2) = ev_list P (E1 ++ E2).
Proof. unfold PFCons.mergeE, ev_list. rewrite map_app. reflexivity. Qed.

(* PF45: PF satisfiability of the probe evidence is consistent inference
   (UpperEvidence.obs_consistent_iff_infer). *)
Theorem cand_sat_iff P I : PFCons.SatE (cand_ev P I) <-> exists s, infer_r (oracle_of I) = IConsistent s.
Proof.
  rewrite <- obs_consistent_iff_infer. unfold PFCons.SatE, ObsConsistent, cand_ev.
  split; intros (p & H); exists p; apply factsE_ev_list; exact H.
Qed.

(* PF45: a PF guarantee of the probe evidence is safety of every
   consistent candidate. *)
Theorem cand_entails_iff P I :
  PFCons.EntailsE (cand_ev P I) (PFOblig.Goal (cand_frame P)) <->
  forall p, ObsConsistent I p -> PFTrace.Safe (prof_sys p) P.
Proof.
  unfold PFCons.EntailsE, ObsConsistent, cand_ev. split.
  - intros H p C. exact (H p (proj2 (factsE_ev_list P _ p) C)).
  - intros H p F. exact (H p (proj1 (factsE_ev_list P _ p) F)).
Qed.

(* PF45: a world is valid for the probe evidence iff it is consistent. *)
Theorem cand_valid_iff P I p : PFCons.ValidE (cand_ev P I) p <-> ObsConsistent I p.
Proof. exact (factsE_ev_list P _ p). Qed.

(* PF45: a profile with exactly the accept language of [I] is a valid
   world of its probe evidence. *)
Theorem exact_world_valid P I p : (forall x, acc (I x) = facc p x) -> PFCons.ValidE (cand_ev P I) p.
Proof.
  intros H. apply cand_valid_iff. unfold ObsConsistent. apply cand_box. intros k Hk.
  rewrite <- probe_formula by exact Hk. unfold oracle_of. symmetry. exact (H _).
Qed.

(* ================================================================== *)
(** ** PF46: candidate assurance and its three conditions *)

(* PF46 (C1): the candidate set is not empty. *)
Definition C1 (I : parser) : Prop := exists p, ObsConsistent I p.
(* PF46 (C2): actual coverage: some candidate is an upper bound of [I]. *)
Definition C2 (I : parser) : Prop := UpperRepresented I.
(* PF46 (C3): every candidate is safe. *)
Definition C3 (I : parser) (P : bytes -> Prop) : Prop :=
  forall p, ObsConsistent I p -> PFTrace.Safe (prof_sys p) P.

(* PF46: C2 and C3 give accept-level safety of [I] (PF safe_transfer). *)
Theorem candidate_assurance I (P : bytes -> Prop) : C2 I -> C3 I P -> PFTrace.Safe (acc_sys I) P.
Proof. intros (p & Cp & Up) H. exact (upper_safe_transfer I p P Up (H p Cp)). Qed.

(* PF46: C2 implies C1. *)
Theorem c2_c1 I : C2 I -> C1 I.
Proof. intros (p & Cp & _). exists p. exact Cp. Qed.

(* PF46: in PF terms: under C2 the candidate guarantee is non-vacuous
   (PFCons.NVEntails) and transfers to [I]. *)
Theorem candidate_assurance_nv I (P : bytes -> Prop) :
  C2 I -> PFCons.EntailsE (cand_ev P I) (PFOblig.Goal (cand_frame P)) ->
  PFCons.NVEntails (cand_ev P I) (PFOblig.Goal (cand_frame P)) /\ PFTrace.Safe (acc_sys I) P.
Proof.
  intros U H. split.
  - split; [|exact H]. destruct (c2_c1 I U) as (p & Cp). exists p. exact (proj2 (cand_valid_iff P I p) Cp).
  - exact (candidate_assurance I P U (proj1 (cand_entails_iff P I) H)).
Qed.

(* PF46 (a): C1 and C3 without C2 do not give safety: [no_root]. *)
Theorem c1_c3_not_c2 : exists I (P : bytes -> Prop), C1 I /\ C3 I P /\ ~ C2 I /\ PFTrace.Violation (acc_sys I) P.
Proof.
  destruct consistency_not_coverage as (_ & _ & _ & (s & E & Eq & _) & NU).
  pose proof (infer_consistent_nonempty _ _ E) as Cd.
  exists no_root, P0. split; [exists (InferResult.decode s); exact Cd|].
  split; [|split; [exact NU|exists w_skip; split; [exact no_root_w|unfold P0; rewrite strict_w; discriminate]]].
  intros p Cp x Hx. unfold P0. rewrite <- (Eq x). exact (candidates_equiv no_root p _ Cp Cd x Hx).
Qed.

(* PF46 (b): without C1, C3 holds for every property, vacuously
   (PFCons.unsat_entails_all). *)
Theorem no_c1_vacuous I : ~ C1 I -> forall P : bytes -> Prop, C3 I P.
Proof.
  intros N P.
  assert (Hn : ~ PFCons.SatE (cand_ev P I)).
  { intros (p & Hp). apply N. exists p. exact (proj1 (cand_valid_iff P I p) Hp). }
  exact (proj1 (cand_entails_iff P I) (PFCons.unsat_entails_all (cand_frame P) (cand_ev P I) Hn _)).
Qed.

(* A parser accepting exactly probe 4: probes 4 and 12 conflict. *)
Definition only_p4 : parser := set_parser (fun x => bytes_eqb x (probe_at 4)).

(* PF46 (b), concrete: no candidate, C3 holds even for [False], and the
   parser violates [False]. *)
Theorem vacuous_example :
  ~ C1 only_p4 /\ C3 only_p4 (fun _ => False) /\ PFTrace.Violation (acc_sys only_p4) (fun _ => False).
Proof.
  assert (N : ~ C1 only_p4).
  { intros (p & Cp). exact (box_conflict (oracle_of only_p4) ltac:(vm_compute; reflexivity)
                              ltac:(vm_compute; reflexivity) p Cp). }
  split; [exact N|split; [exact (no_c1_vacuous only_p4 N _)|]].
  exists (probe_at 4). split; [vm_compute; reflexivity|intros []].
Qed.

(* PF46 (c): C1 and C2 without C3 do not give safety: [spec strict]. *)
Theorem c3_needed : exists I (P : bytes -> Prop), C1 I /\ C2 I /\ ~ C3 I P /\ PFTrace.Violation (acc_sys I) P.
Proof.
  assert (Cs : ObsConsistent (spec strict) strict).
  { apply cand_box. intros k Hk. rewrite <- probe_formula by exact Hk. reflexivity. }
  destruct upper_rep_not_identifiable as (_ & U & _).
  exists (spec strict), (fun x => x <> x0).
  split; [exists strict; exact Cs|split; [exact U|]].
  split; [intros H; exact (H strict Cs x0 strict_x0 eq_refl)|].
  exists x0. split; [exact strict_x0|intros H; exact (H eq_refl)].
Qed.

(** A three-valued candidate verdict and what each value means. *)
Inductive CVerdict := CSafe | CViolated | COpen.

(* PF46: the judgement on the candidate set. *)
Definition CJudge (I : parser) (P : bytes -> Prop) (v : CVerdict) : Prop :=
  match v with
  | CSafe => C3 I P
  | CViolated => forall p, ObsConsistent I p -> PFTrace.Violation (prof_sys p) P
  | COpen => True
  end.

(* PF46: the claim each verdict makes about [I]. *)
Definition CMeans (I : parser) (P : bytes -> Prop) (v : CVerdict) : Prop :=
  match v with
  | CSafe => PFTrace.Safe (acc_sys I) P
  | CViolated => PFTrace.Violation (acc_sys I) P
  | COpen => True
  end.

(* PF46: a lower profile is PF reflection along the identity. *)
Theorem lower_reflects I p : Lower I p <-> @PFTransfer.Reflects (acc_sys I) (prof_sys p) (fun x : bytes => x).
Proof.
  split.
  - intros L u H. exists u. split; [exact (L u H)|reflexivity].
  - intros R x H. destruct (R x H) as (t & Ht & <-). exact Ht.
Qed.

(* PF46: a lower profile transfers violations (PFTransfer.violation_transfer). *)
Theorem lower_violation_transfer I p (P : bytes -> Prop) :
  Lower I p -> PFTrace.Violation (prof_sys p) P -> PFTrace.Violation (acc_sys I) P.
Proof.
  intros L. exact (PFTransfer.violation_transfer (acc_sys I) (prof_sys p) (fun x : bytes => x) P P
                     (proj1 (lower_reflects I p) L) (fun t _ H => H)).
Qed.

(* PF46: CSafe is sound under C2, CViolated under a lower candidate. *)
Theorem cjudge_sound I (P : bytes -> Prop) v :
  C2 I -> LowerRepresented I -> CJudge I P v -> CMeans I P v.
Proof.
  intros U L. destruct v; cbn.
  - exact (candidate_assurance I P U).
  - intros H. destruct L as (p & Cp & Lp). exact (lower_violation_transfer I p P Lp (H p Cp)).
  - intros _. exact Logic.I.
Qed.

(* A parser that rejects everything. *)
Definition reject_all : parser := fun _ => OReject 400.

(* PF46: CViolated is not sound under C2 alone: every candidate of
   [reject_all] violates the property, [reject_all] is safe for it
   (PFTransfer.safe_empty), and no candidate is a lower bound. *)
Theorem cviolated_upper_not_enough :
  exists I (P : bytes -> Prop), C2 I /\ CJudge I P CViolated /\ PFTrace.Safe (acc_sys I) P /\ ~ LowerRepresented I.
Proof.
  assert (Cs : ObsConsistent reject_all strict).
  { apply cand_box. intros k Hk. rewrite strict_probes by exact Hk. reflexivity. }
  assert (Le : forall p, ObsConsistent reject_all p -> facc p x0 = true).
  { intros p Cp. exact (candidates_equiv reject_all strict p Cs Cp x0 strict_x0). }
  exists reject_all, (fun x => x <> x0).
  split; [exists strict; split; [exact Cs|intros x H; discriminate H]|].
  split; [intros p Cp; exists x0; split; [exact (Le p Cp)|intros H; exact (H eq_refl)]|].
  split; [apply PFTransfer.safe_empty; intros (t & Ht); discriminate Ht|].
  intros (p & Cp & Lp). pose proof (Lp x0 (Le p Cp)) as H. discriminate H.
Qed.

(* ================================================================== *)
(** ** PF47: evidence consistency *)

Definition E1 : evidence bytes bool := [(probe_at 0, true)].
Definition E2 : evidence bytes bool := [(probe_at 0, false)].

(* PF47: PF merge of evidence states is the candidate set of the
   appended evidence (PFCons.mergeE_facts, Candidates.cand_app). *)
Theorem merge_cand P Ea Eb p :
  PFCons.FactsE (PFCons.mergeE (ev_list P Ea) (ev_list P Eb)) p <-> Cand semA Hall (Ea ++ Eb) p.
Proof.
  rewrite PFCons.mergeE_facts, !factsE_ev_list, cand_app.
  unfold Cand, Hall. tauto.
Qed.

(* PF47: each evidence state is satisfiable, their merge is not. *)
Theorem pf47_jointly_unsat P :
  PFCons.SatE (ev_list P E1) /\ PFCons.SatE (ev_list P E2) /\
  ~ PFCons.SatE (PFCons.mergeE (ev_list P E1) (ev_list P E2)) /\
  PFCons.EntailsE (PFCons.mergeE (ev_list P E1) (ev_list P E2)) (fun _ => False).
Proof.
  assert (N : ~ PFCons.SatE (PFCons.mergeE (ev_list P E1) (ev_list P E2))).
  { intros (p & H). apply merge_cand in H as [_ H]. unfold Compatible in H.
    inversion H as [|a l Ha Ht]; subst. inversion Ht as [|b l' Hb _]; subst.
    cbn in Ha, Hb. unfold semA, ObsEquiv.semf in Ha, Hb. rewrite Ha in Hb. discriminate Hb. }
  split; [exists lenient; apply factsE_ev_list; split; [exact Logic.I|]; constructor; [vm_compute; reflexivity|constructor]|].
  split; [exists strict; apply factsE_ev_list; split; [exact Logic.I|]; constructor; [vm_compute; reflexivity|constructor]|].
  split; [exact N|exact (PFCons.unsat_entails_all _ _ N _)].
Qed.

(* PF47: E1 and E2 are not both observations of one implementation. *)
Theorem pf47_not_one_impl : ~ exists I, incl (E1 ++ E2) (E_box (oracle_of I)).
Proof.
  intros (I & H).
  pose proof (H _ (or_introl eq_refl)) as A. pose proof (H _ (or_intror (or_introl eq_refl))) as B.
  unfold E_box in A, B. apply in_map_iff in A as (x & Ex & _). apply in_map_iff in B as (y & Ey & _).
  injection Ex as -> Ex. injection Ey as -> Ey. rewrite Ex in Ey. discriminate Ey.
Qed.

(* PF47: true observations of an implementation with a candidate are
   jointly satisfiable (Candidates.cand_monotone). *)
Theorem true_obs_joint P I Ea Eb :
  C1 I -> incl Ea (E_box (oracle_of I)) -> incl Eb (E_box (oracle_of I)) ->
  PFCons.SatE (PFCons.mergeE (ev_list P Ea) (ev_list P Eb)).
Proof.
  intros (p & Cp) Ha Hb. exists p. apply merge_cand.
  apply (cand_monotone _ _ _ semA Hall (Ea ++ Eb) (E_box (oracle_of I))); [|exact Cp].
  intros e He. apply in_app_iff in He as [He|He]; [exact (Ha e He)|exact (Hb e He)].
Qed.

(* ================================================================== *)
(** ** PF48: assurance monotonicity *)

(* PF48: more evidence keeps C3 (Candidates.cand_app). *)
Theorem c3_monotone (P : bytes -> Prop) E E' :
  (forall p, Cand semA Hall E p -> PFTrace.Safe (prof_sys p) P) ->
  forall p, Cand semA Hall (E ++ E') p -> PFTrace.Safe (prof_sys p) P.
Proof. intros H p C. exact (H p (proj1 (proj1 (cand_app _ _ _ semA Hall E E' p) C))). Qed.

(* PF48: the same in PF terms (PFCons.merge_entails_l). *)
Theorem c3_monotone_pf P E E' :
  PFCons.EntailsE (ev_list P E) (PFOblig.Goal (cand_frame P)) ->
  PFCons.EntailsE (ev_list P (E ++ E')) (PFOblig.Goal (cand_frame P)).
Proof. intros H. rewrite <- ev_list_app. exact (PFCons.merge_entails_l _ _ _ _ H). Qed.

(* PF48: non-vacuity (C1) can be lost: the guarantee for the trivially
   true property is non-vacuous on E1 and vacuous on E1 ++ E2. *)
Theorem nv_lost :
  PFCons.NVEntails (ev_list (fun _ => True) E1) (PFOblig.Goal (cand_frame (fun _ => True))) /\
  ~ PFCons.NVEntails (ev_list (fun _ => True) (E1 ++ E2)) (PFOblig.Goal (cand_frame (fun _ => True))) /\
  forall P, PFCons.EntailsE (ev_list P (E1 ++ E2)) (PFOblig.Goal (cand_frame P)).
Proof.
  split; [split; [exact (proj1 (pf47_jointly_unsat _))|intros p _ x _; exact Logic.I]|].
  split; [intros [S _]; rewrite <- ev_list_app in S; exact (proj1 (proj2 (proj2 (pf47_jointly_unsat _))) S)|].
  intros P. rewrite <- ev_list_app. exact (PFCons.unsat_entails_all _ _ (proj1 (proj2 (proj2 (pf47_jointly_unsat P)))) _).
Qed.

(* PF48: C2 relative to an evidence list. *)
Definition CoverCand (I : parser) (E : evidence bytes bool) : Prop := exists p, Cand semA Hall E p /\ Upper I p.

(* PF48: on the probe evidence, it is C2. *)
Theorem covercand_box I : CoverCand I (E_box (oracle_of I)) <-> C2 I.
Proof. split; intros H; exact H. Qed.

(* PF48: C2 survives more evidence exactly when some covering candidate
   is compatible with it (Candidates.cand_app). *)
Theorem covercand_app I E E' :
  CoverCand I (E ++ E') <-> exists p, Cand semA Hall E p /\ Upper I p /\ Compatible semA E' p.
Proof.
  split.
  - intros (p & C & U). apply cand_app in C as [C K]. exists p. tauto.
  - intros (p & C & U & K). exists p. split; [apply cand_app; split; assumption|exact U].
Qed.

(* PF48: C2 can be lost by true observations: [pskip] covers [no_root]
   with no evidence, the 24 true probe answers of [no_root] remove every
   covering candidate. *)
Theorem c2_lost :
  CoverCand no_root [] /\ Observes (Iacc (oracle_of no_root)) (E_box (oracle_of no_root)) /\
  ~ CoverCand no_root ([] ++ E_box (oracle_of no_root)).
Proof.
  destruct consistency_not_coverage as (_ & _ & U & _ & NU).
  split; [exists pskip; split; [apply cand_nil; exact Logic.I|exact U]|].
  split; [exact (box_observes _)|].
  intros H. exact (NU (proj1 (covercand_box no_root) H)).
Qed.

(* ================================================================== *)
(** ** PF49: the assurance boundary *)

(* PF49: which level each result speaks about.  (1) An upper profile
   transfers accept-level safety; (2) to the parse level only pulled-back
   (accept-observable) properties transfer; (3) a parse-level property
   can be safe for the profile and violated by an implementation that the
   profile covers at the accept level, and no accept-level property
   expresses it; (4) observation consistency without coverage transfers
   nothing.  The system level is not modelled. *)
Theorem pf49_boundary :
  (forall I p (P : bytes -> Prop), Upper I p -> PFTrace.Safe (prof_sys p) P -> PFTrace.Safe (acc_sys I) P) /\
  (forall I p (PM : bytes -> Prop), Upper I p -> PFTrace.Safe (prof_sys p) PM ->
     PFTrace.Safe (parse_sys I) (@PFTransfer.pullP (parse_sys I) (acc_sys I) obs_acc PM)) /\
  (exists I p (PO : bytes * outcome -> Prop), Upper I p /\ PFTrace.Safe (parse_sys (spec p)) PO /\
     PFTrace.Violation (parse_sys I) PO /\ ~ exists PM : bytes -> Prop, forall t, PO t <-> PM (obs_acc t)) /\
  (exists I p (P : bytes -> Prop), ObsConsistent I p /\ PFTrace.Safe (prof_sys p) P /\ PFTrace.Violation (acc_sys I) P).
Proof.
  split; [exact upper_safe_transfer|split; [exact parse_pull_transfer|split]].
  - destruct accept_not_parse_strict as (U & _ & S & V & N).
    exists (flipped strict), strict, (POut strict). repeat split; assumption.
  - destruct consistency_no_cover as (I & p & C & _ & S & V & _). exists I, p, P0. exact (conj C (conj S V)).
Qed.
