(** * When inference can be trusted: the evidence obligation (BN01–BN10)

    The 24 probe answers of an implementation [I] decide a candidate
    profile; whether that profile also covers everything [I] accepts is a
    separate proposition, which no finite observation confirms.  This file
    separates the two, characterises [UpperRepresented] (necessary and
    sufficient conditions), shows by a well-formed independent parser that
    consistency does not imply coverage, states admissible implementation
    classes and inference correctness over a class, and splits class
    membership into a source obligation (a contract) and a finite
    observation obligation (24 probe runs).

    - BN01 [ObsConsistent], [Upper]; [obs_consistent_iff_infer];
      [upper_rep_iff_infer]: [UpperRepresented I] holds exactly when
      inference returns [IConsistent s] and [decode s] covers [I];
      [consistent_not_upper], [upper_not_consistent]: neither of the two
      propositions implies the other.
    - BN02 [ProbeLower]; [upper_rep_iff_probe_lower]: [UpperRepresented I]
      exactly when some upper bound does not overshoot [I] on the probes;
      [upper_rep_iff_least]: exactly when a least upper exists and does
      not overshoot; [upper_rep_refuted]: one accepted input outside the
      inferred profile refutes it.
    - BN03 [contract_probe_upper]: a contract with bound [b] and the 24
      probe checks for [b] give [LeastUpper I b];
      [strict_contract_upper]: a contract with bound [strict] needs no
      probe check.
    - BN04 [v11_only], [shared_required_not_identified]: two well-formed
      implementations that read every [Required] request the same way,
      give the same probe answers and are both [UpperRepresented], yet
      accept different languages.
    - BN05 [no_root], [consistency_not_coverage]: a well-formed,
      independently proved parser with a profile upper bound whose probe
      answers are consistent and whose inferred profile is not an upper
      bound; so it is not [UpperRepresented].
    - BN06–BN07 [Admissible], [class_inference], [admissible_iff]:
      inference is correct on every member of a class exactly when the
      class is admissible.
    - BN08 [HContract], [probe_lowerb], [probe_lowerb_spec],
      [hcontract_admissible], [HStrict], [hstrict_admissible]; members
      [fam_member], [indep_member], [get_only_member], [v11_member]; a
      non-member [no_root_excluded].
    - BN09 [evidence_member], [mod_member], [gate_member]: membership from
      the existing source evidence ([Evidence], [mod_contract]) and
      deployment domains.
    - BN10 [conditional_guarantee], [evidence_guarantee]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono H1Infer Candidates InferenceValidation InferResult Coverage
  ProfileEquiv BehaviourOrder Approximation BestApprox ParserSpace PrefixSufficient ImplContract IndepParser IndepService
  IndepFamily.
From FvHttp Require ContractEvidence DeployDomain.
Import ListNotations.

(** ** BN01: observation consistency and upper coverage *)

Definition ObsConsistent (I : parser) (p : Profile) : Prop := Cand semA Hall (E_box (oracle_of I)) p.

Theorem obs_consistent_iff_infer I : (exists p, ObsConsistent I p) <-> exists s, infer_r (oracle_of I) = IConsistent s.
Proof.
  split.
  - intros (p & Hp). destruct (infer_r (oracle_of I)) as [|s] eqn:E; [|exists s; reflexivity].
    exfalso. exact (proj1 (infer_conflict_iff _) E p Hp).
  - intros (s & E). exists (InferResult.decode s). exact (infer_consistent_nonempty _ _ E).
Qed.

Theorem upper_rep_iff_infer I :
  UpperRepresented I <-> exists s, infer_r (oracle_of I) = IConsistent s /\ Upper I (InferResult.decode s).
Proof.
  split.
  - intros U. destruct (least_upper_computed I U) as (s & E & [Hu _]). exists s. split; assumption.
  - intros (s & E & Hu). exists (InferResult.decode s). split; [exact (infer_consistent_nonempty _ _ E)|exact Hu].
Qed.

(** ** BN02: necessary and sufficient conditions *)

Definition ProbeLower (I : parser) (p : Profile) : Prop :=
  forall k, k < 24 -> facc p (probe_at k) = true -> acc (I (probe_at k)) = true.

Lemma obs_consistent_iff_probe I p : Upper I p -> (ObsConsistent I p <-> ProbeLower I p).
Proof.
  intros Hu. unfold ObsConsistent. rewrite cand_box. split.
  - intros H k Hk Hp. rewrite (probe_formula k p Hk), (H k Hk) in Hp. exact Hp.
  - intros H k Hk. unfold oracle_of. rewrite <- (probe_formula k p Hk).
    destruct (acc (I (probe_at k))) eqn:A; [exact (Hu _ A)|].
    destruct (facc p (probe_at k)) eqn:F; [rewrite (H k Hk F) in A; discriminate|reflexivity].
Qed.

Theorem upper_rep_iff_probe_lower I : UpperRepresented I <-> exists p, Upper I p /\ ProbeLower I p.
Proof.
  split.
  - intros (p & C & Hu). exists p. split; [exact Hu|exact (proj1 (obs_consistent_iff_probe I p Hu) C)].
  - intros (p & Hu & L). exists p. split; [exact (proj2 (obs_consistent_iff_probe I p Hu) L)|exact Hu].
Qed.

Theorem upper_rep_iff_least I : UpperRepresented I <-> exists u, LeastUpper I u /\ ProbeLower I u.
Proof.
  split.
  - intros (p & C & Hu). exists p. split; [exact (candidate_upper_is_least I p C Hu)|].
    exact (proj1 (obs_consistent_iff_probe I p Hu) C).
  - intros (u & [Hu _] & L). apply upper_rep_iff_probe_lower. exists u. split; assumption.
Qed.

(** Every upper bound is at least the least one, so a least upper that
    overshoots on a probe rules out every candidate. *)
Corollary least_overshoot_not_rep I u k : LeastUpper I u -> k < 24 -> facc u (probe_at k) = true ->
  acc (I (probe_at k)) = false -> ~ UpperRepresented I.
Proof.
  intros Lu Hk F A U. destruct (proj1 (upper_rep_iff_least I) U) as (v & Lv & Pv).
  pose proof (least_upper_unique I u v Lu Lv) as E. rewrite E in F. rewrite (Pv k Hk F) in A. discriminate.
Qed.

Theorem upper_rep_refuted I s x : infer_r (oracle_of I) = IConsistent s -> acc (I x) = true ->
  facc (InferResult.decode s) x = false -> ~ UpperRepresented I.
Proof.
  intros E A F U. destruct (proj1 (upper_rep_iff_infer I) U) as (s' & E' & Hu).
  rewrite E in E'. injection E' as <-. rewrite (Hu x A) in F. discriminate.
Qed.

(** ** BN03: structural sufficient conditions *)

Theorem contract_probe_upper I b : Contract all_inputs I b -> ProbeLower I b ->
  UpperRepresented I /\ LeastUpper I b /\ ObsConsistent I b.
Proof.
  intros K L. pose proof (contract_accept_cov I b K) as Hu.
  pose proof (proj2 (obs_consistent_iff_probe I b Hu) L) as C.
  split; [exists b; split; assumption|split; [exact (candidate_upper_is_least I b C Hu)|exact C]].
Qed.

Lemma strict_probe_lower I : ProbeLower I strict.
Proof. intros k Hk F. rewrite (probe_formula k strict Hk), (strict_probes k Hk) in F. discriminate. Qed.

Corollary strict_contract_upper I : Contract all_inputs I strict -> UpperRepresented I /\ LeastUpper I strict.
Proof. intros K. destruct (contract_probe_upper I strict K (strict_probe_lower I)) as (U & L & _). split; assumption. Qed.

(** ** BN05: consistency does not imply coverage *)

(** [fam true] behind a domain that refuses the target "/": it refuses
    probe 3, so all its probe answers are false and inference returns a
    profile equivalent to [strict]; yet it reads a POST after an empty
    line, which [strict] rejects. *)
Definition no_root : parser :=
  ContractEvidence.gate (DeployDomain.msg_domain (fun r => negb (bytes_eqb (req_target r) [x2f])) (fam true)) (fam true).

Lemma no_root_probes k : k < 24 -> oracle_of no_root (probe_at k) = false.
Proof.
  intros Hk. destruct (Nat.eq_dec k 3) as [->|N]; [vm_compute; reflexivity|].
  pose proof (ptheta_probes true k Hk) as P. cbn [ptheta] in P. rewrite (pskip_probes k Hk N) in P.
  unfold oracle_of in *. unfold no_root, ContractEvidence.gate.
  destruct (DeployDomain.msg_domain _ (fam true) (probe_at k)); [exact P|reflexivity].
Qed.

Definition w_skip : bytes := [CR; LF] ++ ser q_post.

Lemma no_root_w : acc (no_root w_skip) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma strict_w : facc strict w_skip = false.
Proof. vm_compute. reflexivity. Qed.

Lemma no_root_wfplus : WellFormedPlus no_root.
Proof. exact (DeployDomain.msg_domain_wfplus _ _ (fam_wfplus true)). Qed.

Lemma no_root_upper : Upper no_root pskip.
Proof. exact (contract_accept_cov _ _ (DeployDomain.gate_contract _ _ _ _ (fam_contract_self true))). Qed.

Theorem consistency_not_coverage :
  WellFormedPlus no_root /\ Contract all_inputs no_root pskip /\ Upper no_root pskip /\
  (exists s, infer_r (oracle_of no_root) = IConsistent s /\ acc_equiv (InferResult.decode s) strict /\
             ~ Upper no_root (InferResult.decode s)) /\
  ~ UpperRepresented no_root.
Proof.
  assert (Cs : ObsConsistent no_root strict).
  { apply cand_box. intros k Hk. rewrite no_root_probes, strict_probes by exact Hk. reflexivity. }
  destruct (proj1 (obs_consistent_iff_infer no_root) (ex_intro _ strict Cs)) as (s & E).
  pose proof (infer_consistent_nonempty _ _ E) as Cd.
  assert (Eq : acc_equiv (InferResult.decode s) strict)
    by exact (accept_le_antisym _ _ (candidates_equiv no_root _ _ Cd Cs) (candidates_equiv no_root _ _ Cs Cd)).
  assert (Nu : ~ Upper no_root (InferResult.decode s)).
  { intros Hu. pose proof (Hu _ no_root_w) as F. rewrite Eq, strict_w in F. discriminate. }
  split; [exact no_root_wfplus|split; [exact (DeployDomain.gate_contract _ _ _ _ (fam_contract_self true))|]].
  split; [exact no_root_upper|split; [exists s; split; [exact E|split; assumption]|]].
  intros U. destruct (proj1 (upper_rep_iff_infer no_root) U) as (s' & E' & Hu).
  rewrite E in E'. injection E' as <-. exact (Nu Hu).
Qed.

Corollary upper_not_consistent : Upper (spec strict) lenient /\ ~ ObsConsistent (spec strict) lenient.
Proof.
  split; [intros x H; exact (facc_mono strict lenient x (profile_le_lenient strict) H)|].
  intros C. pose proof (proj1 (cand_box _ _) C 0) as C0. clear C. rename C0 into C. specialize (C ltac:(lia)). vm_compute in C. discriminate.
Qed.

Corollary consistent_not_upper : exists I p, ObsConsistent I p /\ ~ Upper I p.
Proof.
  destruct consistency_not_coverage as (_ & _ & _ & (s & E & _ & N) & _).
  exists no_root, (InferResult.decode s). split; [exact (infer_consistent_nonempty _ _ E)|exact N].
Qed.

(** ** BN04: the same observations and the same functional lower bound *)

(** [indep] restricted to HTTP/1.1 messages: every [Required] request is
    HTTP/1.1, so both read all of [Required] the same way. *)
Definition v11_only : parser :=
  ContractEvidence.gate (DeployDomain.msg_domain (fun r => Nat.eqb (snd (req_version r)) 1) indep) indep.

Lemma v11_service q rest : Required q = true ->
  v11_only (ser q ++ rest) = OAccept (svc_request q) rest (negb (persistent 1 (sv_fields q))).
Proof.
  intros R. pose proof (service_complete q rest R) as E. unfold v11_only, ContractEvidence.gate, DeployDomain.msg_domain.
  rewrite E. reflexivity.
Qed.

Lemma v11_probes k : k < 24 -> oracle_of v11_only (probe_at k) = false.
Proof.
  intros H. pose proof (indep_probes k H) as P. unfold oracle_of in *. unfold v11_only, ContractEvidence.gate.
  destruct (DeployDomain.msg_domain _ indep (probe_at k)); [exact P|reflexivity].
Qed.

Lemma v11_contract : Contract all_inputs v11_only strict.
Proof. exact (DeployDomain.gate_contract _ _ _ _ (indep_contract strict)). Qed.

Definition w10 : bytes := [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x30; CR; LF; CR; LF].

Theorem shared_required_not_identified :
  WellFormedPlus indep /\ WellFormedPlus v11_only /\
  (forall q rest, Required q = true -> indep (ser q ++ rest) = v11_only (ser q ++ rest) /\ acc (indep (ser q ++ rest)) = true) /\
  (forall k, k < 24 -> oracle_of indep (probe_at k) = oracle_of v11_only (probe_at k)) /\
  UpperRepresented indep /\ UpperRepresented v11_only /\
  LeastUpper indep strict /\ LeastUpper v11_only strict /\
  acc (indep w10) = true /\ acc (v11_only w10) = false.
Proof.
  split; [exact indep_wfplus|split; [exact (DeployDomain.msg_domain_wfplus _ _ indep_wfplus)|]].
  split; [intros q rest R; rewrite v11_service, service_complete by exact R; split; reflexivity|].
  split; [intros k Hk; rewrite indep_probes, v11_probes by exact Hk; reflexivity|].
  destruct (strict_contract_upper indep (indep_contract strict)) as [Ui Li].
  destruct (strict_contract_upper v11_only v11_contract) as [Uv Lv].
  split; [exact Ui|split; [exact Uv|split; [exact Li|split; [exact Lv|]]]].
  split; vm_compute; reflexivity.
Qed.

(** ** BN06–BN07: admissible classes and inference over a class *)

Definition Admissible (H : parser -> Prop) : Prop := forall I, H I -> UpperRepresented I.

Theorem class_inference H I s : Admissible H -> H I -> infer_r (oracle_of I) = IConsistent s ->
  LeastUpper I (InferResult.decode s).
Proof.
  intros A HI E. destruct (least_upper_computed I (A I HI)) as (s' & E' & L).
  rewrite E in E'. injection E' as <-. exact L.
Qed.

(** Admissibility is exactly what inference correctness over a class needs:
    on a class whose members have consistent probe answers, inference is
    correct on every member if and only if the class is admissible. *)
Theorem admissible_iff H : (forall I, H I -> exists s, infer_r (oracle_of I) = IConsistent s) ->
  (Admissible H <-> forall I s, H I -> infer_r (oracle_of I) = IConsistent s -> LeastUpper I (InferResult.decode s)).
Proof.
  intros Cons. split.
  - intros A I s HI E. exact (class_inference H I s A HI E).
  - intros C I HI. destruct (Cons I HI) as (s & E). apply upper_rep_iff_infer. exists s.
    split; [exact E|exact (proj1 (C I s HI E))].
Qed.

(** ** BN08: classes whose membership splits into a source proof and a
    finite observation *)

Definition probe_lowerb (I : parser) (b : Profile) : bool :=
  forallb (fun k => implb (facc b (probe_at k)) (acc (I (probe_at k)))) (seq 0 24).

Lemma probe_lowerb_spec I b : probe_lowerb I b = true <-> ProbeLower I b.
Proof.
  unfold probe_lowerb, ProbeLower. rewrite forallb_forall. split.
  - intros H k Hk F. specialize (H k (proj2 (in_seq 24 0 k) (conj (Nat.le_0_l k) Hk))). rewrite F in H. exact H.
  - intros H k Hk. apply in_seq in Hk. destruct (facc b (probe_at k)) eqn:F; [|reflexivity].
    cbn. exact (H k (proj2 Hk) F).
Qed.

(** The source obligation is the contract; the observation obligation is
    24 runs of the implementation, against the contract bound. *)
Definition HContract (b : Profile) (I : parser) : Prop := Contract all_inputs I b /\ probe_lowerb I b = true.

Theorem hcontract_admissible b : Admissible (HContract b).
Proof. intros I [K P]. exact (proj1 (contract_probe_upper I b K (proj1 (probe_lowerb_spec I b) P))). Qed.

Theorem hcontract_inference b I s : HContract b I -> infer_r (oracle_of I) = IConsistent s ->
  LeastUpper I (InferResult.decode s) /\ acc_equiv (InferResult.decode s) b.
Proof.
  intros [K P] E. pose proof (class_inference _ I s (hcontract_admissible b) (conj K P) E) as L.
  destruct (contract_probe_upper I b K (proj1 (probe_lowerb_spec I b) P)) as (_ & Lb & _).
  split; [exact L|exact (least_upper_unique I _ _ L Lb)].
Qed.

(** With bound [strict] there is nothing to observe. *)
Definition HStrict (I : parser) : Prop := Contract all_inputs I strict.

Theorem hstrict_admissible : Admissible HStrict.
Proof. intros I K. exact (proj1 (strict_contract_upper I K)). Qed.

Theorem fam_member theta : HContract (ptheta theta) (fam theta).
Proof. split; [exact (fam_contract_self theta)|destruct theta; vm_compute; reflexivity]. Qed.

Theorem indep_member : HStrict indep.
Proof. exact (indep_contract strict). Qed.

Theorem get_only_member : HStrict get_only.
Proof. exact (DeployDomain.gate_contract _ _ _ _ (indep_contract strict)). Qed.

Theorem v11_member : HStrict v11_only.
Proof. exact v11_contract. Qed.

(** [no_root] has a source contract with bound [pskip], but fails the
    observation check, and lies in no admissible class. *)
Theorem no_root_excluded : probe_lowerb no_root pskip = false /\ forall H, Admissible H -> ~ H no_root.
Proof.
  split; [vm_compute; reflexivity|].
  intros H A HI. destruct consistency_not_coverage as (_ & _ & _ & _ & N). exact (N (A _ HI)).
Qed.

(** ** BN09: membership from the existing evidence *)

Theorem evidence_member M d b : ContractEvidence.Evidence M d b -> probe_lowerb (ContractEvidence.run_dep M d) b = true ->
  HContract b (ContractEvidence.run_dep M d).
Proof. intros Ev P. split; [exact (ContractEvidence.evidence_contract M d b Ev)|exact P]. Qed.

Theorem mod_member M b :
  ContractEvidence.HeadSound (ContractEvidence.mi_head M) -> ContractEvidence.BodySound (ContractEvidence.mi_body M) ->
  ContractEvidence.HeadBound (ContractEvidence.mi_head M) b -> ContractEvidence.BodyBound (ContractEvidence.mi_body M) b ->
  (forall i, i < 24 -> fld i (ContractEvidence.mi_check M) = true -> fld i b = true) ->
  probe_lowerb (ContractEvidence.mod_run M) b = true -> HContract b (ContractEvidence.mod_run M).
Proof. intros Hh Hb Bh Bb Bc P. split; [exact (ContractEvidence.mod_contract M b Hh Hb Bh Bb Bc)|exact P]. Qed.

(** A deployment domain keeps membership when it lets through the probes
    the bound accepts. *)
Theorem gate_member b D I : HContract b I -> (forall k, k < 24 -> facc b (probe_at k) = true -> D (probe_at k) = true) ->
  HContract b (ContractEvidence.gate D I).
Proof.
  intros [K P] Dp. split; [exact (DeployDomain.gate_contract _ _ _ _ K)|].
  apply probe_lowerb_spec. intros k Hk F. unfold ContractEvidence.gate. rewrite (Dp k Hk F).
  exact (proj1 (probe_lowerb_spec I b) P k Hk F).
Qed.

(** ** BN10: the conditional guarantee *)

(** Inference is correct on every member of an admissible class; for the
    contract classes the least upper is the contract bound and every
    confirmed verdict holds of the implementation. *)
Theorem conditional_guarantee b I :
  HContract b I ->
  exists s, infer_r (oracle_of I) = IConsistent s /\ LeastUpper I (InferResult.decode s) /\
            acc_equiv (InferResult.decode s) b /\ SoundPlus I.
Proof.
  intros [K P]. destruct (contract_probe_upper I b K (proj1 (probe_lowerb_spec I b) P)) as (U & Lb & C).
  destruct (least_upper_computed I U) as (s & E & L). exists s.
  split; [exact E|split; [exact L|split; [exact (least_upper_unique I _ _ L Lb)|]]].
  exact (contract_sound_plus I b b K C (accept_le_refl b)).
Qed.

Corollary evidence_guarantee M d b :
  ContractEvidence.Evidence M d b -> probe_lowerb (ContractEvidence.run_dep M d) b = true ->
  exists s, infer_r (oracle_of (ContractEvidence.run_dep M d)) = IConsistent s /\
    LeastUpper (ContractEvidence.run_dep M d) (InferResult.decode s) /\ acc_equiv (InferResult.decode s) b /\
    SoundPlus (ContractEvidence.run_dep M d).
Proof. intros Ev P. exact (conditional_guarantee b _ (evidence_member M d b Ev P)). Qed.
