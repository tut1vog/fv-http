(** * A family of independent parsers, and what inference can tell apart (BM02–BM09) *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono H1Infer Candidates InferenceValidation InferResult Coverage
  ProfileEquiv BehaviourOrder Approximation BestApprox ParserSpace PrefixSufficient ImplContract IndepParser IndepService.
From FvHttp Require ContractEvidence DeployDomain.
Import ListNotations.

(** ** BM02: the family *)

(** Leading empty lines (CR LF) before the request line are skipped. *)
Fixpoint strip (x : bytes) : bytes :=
  match x with
  | b1 :: ((b2 :: x') as t) => if byte_eqb b1 CR && byte_eqb b2 LF then strip x' else x
  | _ => x
  end.

(** [fam false] is [indep]; [fam true] first skips leading empty lines,
    the choice RFC 9112 §2.2 allows ([skip_leading_empty]). *)
Definition fam (theta : bool) : Coverage.parser := if theta then fun x => indep (strip x) else indep.

Definition pskip : Profile :=
  mkProfile false false false true false false false false false false false false
            false false false false false false false false false false false false.

Definition ptheta (theta : bool) : Profile := if theta then pskip else strict.

(** ** Shape of [strip] *)

Inductive Empties : bytes -> Prop :=
| E0 : Empties []
| E1 e : Empties e -> Empties (CR :: LF :: e).

Lemma strip_shape n : forall x, length x <= n -> exists e, Empties e /\ x = e ++ strip x.
Proof.
  induction n as [|n IH]; intros x L.
  - destruct x; [exists []; split; [constructor|reflexivity]|cbn in L; lia].
  - destruct x as [|b1 [|b2 x']]; try (exists []; split; [constructor|reflexivity]).
    cbn [strip]. destruct (byte_eqb b1 CR) eqn:B1, (byte_eqb b2 LF) eqn:B2; cbn [andb];
      try (exists []; split; [constructor|reflexivity]).
    apply byte_eqb_eq in B1 as ->. apply byte_eqb_eq in B2 as ->.
    destruct (IH x' ltac:(cbn in L; lia)) as (e & He & Ex). exists (CR :: LF :: e). split; [constructor; exact He|].
    cbn. rewrite <- Ex. reflexivity.
Qed.

Lemma strip_empties e y : Empties e -> strip (e ++ y) = strip y.
Proof. induction 1 as [|e _ IH]; [reflexivity|]. exact IH. Qed.

Lemma strip_noncr b z : byte_eqb b CR = false -> strip (b :: z) = b :: z.
Proof. intros H. destruct z as [|b2 z]; [reflexivity|]. cbn [strip]. rewrite H. reflexivity. Qed.

Lemma strip_app n : forall x y, length x <= n -> strip x <> [] -> strip x <> [CR] -> strip (x ++ y) = strip x ++ y.
Proof.
  induction n as [|n IH]; intros x y L N1 N2.
  - destruct x; [exfalso; exact (N1 eq_refl)|cbn in L; lia].
  - destruct x as [|b1 [|b2 x']]; [exfalso; exact (N1 eq_refl)| |].
    + cbn [strip] in N2 |- *. destruct (byte_eqb b1 CR) eqn:B1.
      * apply byte_eqb_eq in B1 as ->. exfalso. exact (N2 eq_refl).
      * destruct y as [|b2 y]; [reflexivity|]. cbn [app strip]. rewrite B1. reflexivity.
    + cbn [app]. cbn [strip] in N1, N2 |- *. destruct (byte_eqb b1 CR && byte_eqb b2 LF).
      * exact (IH x' y ltac:(cbn in L; lia) N1 N2).
      * reflexivity.
Qed.

Lemma indep_nil : indep [] = ONeedMore.
Proof. vm_compute. reflexivity. Qed.

Lemma indep_cr : indep [CR] = ONeedMore.
Proof. vm_compute. reflexivity. Qed.

Lemma decided_strip x : indep (strip x) <> ONeedMore -> strip x <> [] /\ strip x <> [CR].
Proof. intros H. split; intros E; rewrite E in H; [exact (H indep_nil)|exact (H indep_cr)]. Qed.

(** What [indep] accepts starts with a byte other than CR. *)
Lemma indep_first s r rest c : indep s = OAccept r rest c -> exists b z, s = b :: z /\ byte_eqb b CR = false.
Proof.
  unfold indep, head3. destruct (get_line s) as [l x1| |] eqn:G; try discriminate.
  destruct l as [|b l]; [cbn; discriminate|]. intros _.
  destruct (get_line_shape _ _ _ G) as [-> _]. pose proof (get_line_nocr _ _ _ G) as C.
  cbn in C. apply andb_true_iff in C as [C _]. apply negb_true_iff in C.
  exists b, (l ++ CR :: LF :: x1). split; [reflexivity|exact C].
Qed.

(** ** BM05: soundness, and the contract with a recorded choice *)

Lemma mod_record_indep y : ContractEvidence.mod_record indep_mod y = strict.
Proof.
  unfold ContractEvidence.mod_record. cbn [indep_mod ContractEvidence.mi_head ContractEvidence.mi_body ContractEvidence.mi_check].
  destruct (head3 y) as [[[[[m t] [maj minor]] fs] x1]| |]; [|reflexivity..].
  destruct (body3 m minor fs x1) as [[[[b tr] x'] f]| |]; reflexivity.
Qed.

Lemma indep_req x r rest c : indep x = OAccept r rest c -> Req strict x r rest c.
Proof.
  intros E. pose proof (ContractEvidence.mod_req indep_mod indep_head_sound indep_body_sound x r rest c (indep_accepts _ _ _ _ E)) as H.
  rewrite mod_record_indep in H. exact H.
Qed.

Lemma strict_le_pskip : profile_le strict pskip.
Proof. apply le_of_fld. intros i _ H. exact (ContractEvidence.strict_below i pskip H). Qed.

Lemma req_skip x r rest c : Req pskip x r rest c -> Req pskip (CR :: LF :: x) r rest c.
Proof.
  intros H. inversion H; subst. eapply R_intro; [|first [eassumption|reflexivity]..].
  eapply H_skip_empty; [reflexivity|reflexivity|eassumption].
Qed.

Lemma req_empties e x r rest c : Empties e -> Req pskip x r rest c -> Req pskip (e ++ x) r rest c.
Proof. induction 1 as [|e _ IH]; intros H; [exact H|]. exact (req_skip _ _ _ _ (IH H)). Qed.

Theorem fam_req theta x r rest c : fam theta x = OAccept r rest c -> Req (ptheta theta) x r rest c.
Proof.
  destruct theta; cbn [fam ptheta]; [|apply indep_req].
  intros E. destruct (strip_shape (length x) x (le_n _)) as (e & He & Ex).
  pose proof (Req_mono strict pskip strict_le_pskip _ _ _ _ (indep_req _ _ _ _ E)) as H.
  rewrite Ex. exact (req_empties e _ _ _ _ He H).
Qed.

Theorem fam_contract theta b : (forall i, i < 24 -> fld i (ptheta theta) = true -> fld i b = true) ->
  Contract all_inputs (fam theta) b.
Proof.
  intros L. exists (fun _ => ptheta theta). split; [|intros x _; exact L].
  apply ContractEvidence.req_reads. intros x r rest c _ E. exact (fam_req theta x r rest c E).
Qed.

Corollary fam_contract_self theta : Contract all_inputs (fam theta) (ptheta theta).
Proof. apply fam_contract. auto. Qed.

(** ** Structure *)

Theorem fam_stable theta : Stable (fam theta).
Proof.
  destruct theta; [|exact indep_stable]. cbn [fam]. split.
  - intros x y r rest c E. destruct (decided_strip x ltac:(rewrite E; discriminate)) as [N1 N2].
    rewrite (strip_app (length x) x y (le_n _) N1 N2). exact (proj1 indep_stable _ _ _ _ _ E).
  - intros x y s E. destruct (decided_strip x ltac:(rewrite E; discriminate)) as [N1 N2].
    rewrite (strip_app (length x) x y (le_n _) N1 N2). exact (proj2 indep_stable _ _ _ E).
Qed.

Theorem fam_cps theta : ConsumedPrefixSufficient (fam theta).
Proof.
  destruct theta; [|exact indep_cps]. cbn [fam]. intros x r rest c u E Hx.
  destruct (strip_shape (length x) x (le_n _)) as (e & He & Ex).
  destruct (contract_suffix_progress indep strict (indep_contract strict)) as [Su Pr].
  destruct (Su _ _ _ _ E) as [v Ev]. pose proof (Pr _ _ _ _ E) as Lp.
  pose proof (indep_cps _ _ _ _ v E Ev) as Cv.
  assert (Eu : u = e ++ v).
  { apply (app_inv_tail rest). rewrite <- Hx, <- app_assoc, <- Ev. exact Ex. }
  rewrite Eu, (strip_empties e v He).
  destruct (indep_first _ _ _ _ E) as (b & z & Es & Hb).
  destruct v as [|b' v']; [rewrite Ev in Lp; cbn in Lp; lia|].
  rewrite Es in Ev. injection Ev as <- _. rewrite (strip_noncr _ _ Hb). exact Cv.
Qed.

Theorem fam_wfplus theta : WellFormedPlus (fam theta).
Proof.
  destruct (contract_suffix_progress (fam theta) _ (fam_contract_self theta)) as [Su Pr].
  split; [split; [exact Su|split; [exact Pr|exact (fam_stable theta)]]|exact (fam_cps theta)].
Qed.

(** ** BM04: the common functional lower bound *)

Lemma ser_first q : exists b z, ser q = b :: z /\ byte_eqb b CR = false \/ Required q = false.
Proof.
  destruct (Required q) eqn:R; [|exists x00, []; right; reflexivity].
  unfold Required in R. repeat (apply andb_true_iff in R as [R ?]).
  match goal with H : no_crlf (sv_method q) = true |- _ => rename H into Cm end.
  unfold ser. destruct (sv_method q) as [|b m].
  - do 2 eexists. left. split; reflexivity.
  - do 2 eexists. left. split; [reflexivity|]. cbn in Cm. apply andb_true_iff in Cm as [Cb _].
    apply andb_true_iff in Cb as [Cb _]. apply negb_true_iff in Cb. exact Cb.
Qed.

Theorem fam_service theta q rest : Required q = true ->
  fam theta (ser q ++ rest) = OAccept (svc_request q) rest (negb (persistent 1 (sv_fields q))).
Proof.
  intros R. destruct theta; [|exact (service_complete q rest R)]. cbn [fam].
  destruct (ser_first q) as (b & z & [[Es Hb]|F]); [|rewrite R in F; discriminate].
  rewrite Es. cbn [app]. rewrite (strip_noncr _ _ Hb). change (b :: z ++ rest) with ((b :: z) ++ rest). rewrite <- Es. exact (service_complete q rest R).
Qed.

(** ** BM06, BM07: the least upper approximation, and inference *)

Lemma pskip_probes k : k < 24 -> k <> 3 -> pform k pskip = false.
Proof. intros H N. do 24 (destruct k as [|k]; [first [vm_compute; reflexivity|lia]|]). lia. Qed.

Lemma fam_probe3 : oracle_of (fam true) (probe_at 3) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ptheta_probes theta k : k < 24 -> oracle_of (fam theta) (probe_at k) = pform k (ptheta theta).
Proof.
  intros Hk. unfold oracle_of. destruct (acc (fam theta (probe_at k))) eqn:A.
  - rewrite <- (probe_formula k _ Hk). symmetry. exact (contract_accept_cov _ _ (fam_contract_self theta) _ A).
  - destruct theta; cbn [ptheta].
    + destruct (Nat.eq_dec k 3) as [->|N]; [pose proof fam_probe3 as P3; unfold oracle_of in P3; rewrite A in P3; discriminate|].
      symmetry. exact (pskip_probes k Hk N).
    + symmetry. exact (strict_probes k Hk).
Qed.

Theorem fam_cand theta : Cand semA Hall (E_box (oracle_of (fam theta))) (ptheta theta).
Proof. apply cand_box. intros k Hk. symmetry. exact (ptheta_probes theta k Hk). Qed.

Theorem fam_least_upper theta : LeastUpper (fam theta) (ptheta theta).
Proof. apply candidate_upper_is_least; [exact (fam_cand theta)|exact (contract_accept_cov _ _ (fam_contract_self theta))]. Qed.

Theorem fam_upper_rep theta : UpperRepresented (fam theta).
Proof. exists (ptheta theta). split; [exact (fam_cand theta)|exact (contract_accept_cov _ _ (fam_contract_self theta))]. Qed.

Theorem fam_sound_plus theta : SoundPlus (fam theta).
Proof. exact (contract_sound_plus _ _ _ (fam_contract_self theta) (fam_cand theta) (accept_le_refl _)). Qed.

Theorem fam_inferred theta :
  exists s, infer_r (oracle_of (fam theta)) = IConsistent s /\ LeastUpper (fam theta) (InferResult.decode s) /\
            acc_equiv (InferResult.decode s) (ptheta theta).
Proof.
  destruct (least_upper_computed _ (fam_upper_rep theta)) as (s & E & L). exists s.
  split; [exact E|split; [exact L|exact (least_upper_unique _ _ _ L (fam_least_upper theta))]].
Qed.

(** BM06: the least upper approximation of [fam true] is strictly above
    [strict]: the two members have different upper bounds. *)
Theorem fam_nontrivial : ~ acc_equiv (ptheta false) (ptheta true) /\ accept_le (ptheta false) (ptheta true).
Proof.
  split.
  - intros E. specialize (E (probe_at 3)). cbn [ptheta] in E.
    rewrite !probe_formula in E by lia. vm_compute in E. discriminate.
  - cbn [ptheta]. intros x H. exact (facc_mono strict pskip x strict_le_pskip H).
Qed.

(** ** BM08: what the observation interface identifies *)

(** The family is identified by its 24 probe answers: probe 3 tells the
    two members apart. *)
Theorem fam_identify t1 t2 :
  (forall k, k < 24 -> oracle_of (fam t1) (probe_at k) = oracle_of (fam t2) (probe_at k)) -> t1 = t2.
Proof.
  intros H. specialize (H 3 ltac:(lia)). rewrite !ptheta_probes in H by lia.
  destruct t1, t2; vm_compute in H; congruence.
Qed.

(** In general, for two implementations with a represented upper bound,
    equal probe answers is exactly equality of their least upper
    approximations (up to accept equivalence): the observation interface
    identifies the least upper bound and nothing finer. *)
Lemma cand_least I : UpperRepresented I -> exists p, Cand semA Hall (E_box (oracle_of I)) p /\ LeastUpper I p.
Proof. intros (p & C & A). exists p. split; [exact C|exact (candidate_upper_is_least I p C A)]. Qed.

Theorem obs_iff_upper I J u v : UpperRepresented I -> UpperRepresented J -> LeastUpper I u -> LeastUpper J v ->
  ((forall k, k < 24 -> oracle_of I (probe_at k) = oracle_of J (probe_at k)) <-> acc_equiv u v).
Proof.
  intros RI RJ LU LV. destruct (cand_least I RI) as (p & Cp & Lp). destruct (cand_least J RJ) as (q & Cq & Lq).
  pose proof (least_upper_unique I u p LU Lp) as Eu. pose proof (least_upper_unique J v q LV Lq) as Ev.
  pose proof (proj1 (cand_box _ _) Cp) as Bp. pose proof (proj1 (cand_box _ _) Cq) as Bq. split.
  - intros O. assert (Cq' : Cand semA Hall (E_box (oracle_of I)) q).
    { apply cand_box. intros k Hk. rewrite O by exact Hk. exact (Bq k Hk). }
    pose proof (accept_le_antisym _ _ (candidates_equiv I p q Cp Cq') (candidates_equiv I q p Cq' Cp)) as Epq.
    intros x. rewrite Eu, Epq, <- Ev. reflexivity.
  - intros E k Hk. rewrite <- (Bp k Hk), <- (Bq k Hk), <- !probe_formula by exact Hk.
    rewrite <- Eu, <- Ev. exact (E _).
Qed.

(** ** BM09: what it does not identify *)

(** [indep] and [indep] behind a GET-only message domain: both are
    well-formed, both answer every probe the same way, both have least
    upper [strict], and yet they differ on a POST request in [Required]. *)
Definition get_only : parser :=
  ContractEvidence.gate (DeployDomain.msg_domain (fun r => bytes_eqb (req_method r) s_GET_m) indep) indep.

Lemma get_only_probes k : k < 24 -> oracle_of get_only (probe_at k) = false.
Proof.
  intros H. pose proof (indep_probes k H) as P. unfold oracle_of in *. unfold get_only, ContractEvidence.gate.
  destruct (DeployDomain.msg_domain _ indep (probe_at k)); [exact P|reflexivity].
Qed.

Lemma get_only_least_upper : LeastUpper get_only strict.
Proof.
  apply candidate_upper_is_least.
  - apply cand_box. intros k Hk. rewrite get_only_probes by exact Hk. exact (strict_probes k Hk).
  - exact (contract_accept_cov _ _ (DeployDomain.gate_contract _ _ _ _ (indep_contract strict))).
Qed.

Theorem not_identified :
  WellFormedPlus indep /\ WellFormedPlus get_only /\
  (forall k, k < 24 -> oracle_of indep (probe_at k) = oracle_of get_only (probe_at k)) /\
  LeastUpper indep strict /\ LeastUpper get_only strict /\
  Required q_post = true /\ acc (indep (ser q_post)) = true /\ acc (get_only (ser q_post)) = false.
Proof.
  split; [exact indep_wfplus|split; [exact (DeployDomain.msg_domain_wfplus _ _ indep_wfplus)|]].
  split; [intros k Hk; rewrite indep_probes, get_only_probes by exact Hk; reflexivity|].
  split; [exact indep_least_upper|split; [exact get_only_least_upper|]].
  split; [vm_compute; reflexivity|split; vm_compute; reflexivity].
Qed.
