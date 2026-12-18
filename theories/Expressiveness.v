(** * What Profile v1 can express (BQ01–BQ10)

    BP showed that the nginx and HAProxy function models accept inputs no
    profile accepts.  This file states the expressiveness notions for an
    implementation, their hierarchy and where each implication is strict,
    the residual outside the largest profile language, the conditions
    under which a contract premise can hold at all, and an explicit
    result type for inference that keeps "outside the space" apart from
    the other outcomes.  Profile v1 is unchanged.

    - BQ01 [Representable]: some profile is an upper bound.
    - BQ02 [ExactRepresentable]: some profile accepts exactly what the
      implementation accepts.
    - BQ03 [Residual]: what the implementation accepts outside
      [A(lenient)]; [lmax_lenient]: [A(lenient)] is the union of all
      profile languages.
    - BQ04 [rep_iff_lenient], [rep_iff_no_residual]: an upper bound
      exists iff [lenient] is one iff the residual is empty.
    - BQ05 the hierarchy: [exact_ur], [ur_least], [least_rep];
      [rep_least_dec], [rep_least_em]: with decidable upper bounds (or
      excluded middle as a hypothesis) every representable implementation
      has a least upper ([MeetClosure.meet_is_intersection]: meet is
      intersection, so minimal is least, [MeetClosure.minimal_upper_least]).
    - BQ06 strictness: [ur_not_exact] ([get_only]), [least_not_ur]
      ([no_root] has least upper [pskip] and is not UpperRepresented),
      [rep_not_ur], and the non-representable models of BP.
    - BQ07 [residual_refutes_contract], [residual_refutes_accept_bound]:
      one accepted input in the residual, inside the domain, refutes every
      contract on that domain; [hap_vacuous], [ngx_vacuous],
      [hap_d_no_contract], [ngx_d_no_contract].
    - BQ08 audit of the refuted premise: scripts/check-vacuous.py.
    - BQ09 [Scope], [classify]: consistent, conflict in the record,
      conflict with the profile space, insufficient evidence, proved not
      representable; [classify_not_rep], [classify_record_conflict],
      [classify_model_conflict], [classify_insufficient],
      [classify_consistent].
    - BQ10 [expressiveness_matrix]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Mono H1Infer Candidates InferResult Coverage ProfileEquiv BehaviourOrder
  Approximation BestApprox ImplContract IndepParser IndepService IndepFamily UpperEvidence ObsEvidence BlindCompare.
From FvHttp Require MeetClosure ReqFwd InferenceValidation HapReq NgxReq.
Import ListNotations.

(** ** BQ01–BQ04 *)

Definition Representable (I : parser) : Prop := exists p, Upper I p.
Definition ExactRepresentable (I : parser) : Prop := exists p, forall x, acc (I x) = facc p x.
Definition Residual (I : parser) (x : bytes) : Prop := acc (I x) = true /\ facc lenient x = false.

Theorem lmax_lenient x : (exists p, facc p x = true) <-> facc lenient x = true.
Proof.
  split; [intros (p & H); exact (facc_mono p lenient x (profile_le_lenient p) H)|intros H; exists lenient; exact H].
Qed.

Theorem rep_iff_lenient I : Representable I <-> Upper I lenient.
Proof. exact (upper_exists_iff I). Qed.

Theorem rep_iff_no_residual I : Representable I <-> forall x, ~ Residual I x.
Proof.
  rewrite rep_iff_lenient. split.
  - intros U x (A & F). rewrite (U x A) in F. discriminate.
  - intros N x A. destruct (facc lenient x) eqn:F; [reflexivity|]. exfalso. exact (N x (conj A F)).
Qed.

Corollary residual_not_rep I x : acc (I x) = true -> facc lenient x = false -> ~ Representable I.
Proof. intros A F R. exact (proj1 (rep_iff_no_residual I) R x (conj A F)). Qed.

(** ** BQ05: the hierarchy *)

Theorem exact_ur I : ExactRepresentable I -> UpperRepresented I.
Proof.
  intros (p & E). exists p. split.
  - apply cand_box. intros k Hk. unfold oracle_of. rewrite E. exact (eq_sym (probe_formula k p Hk)).
  - intros x A. rewrite <- E. exact A.
Qed.

Theorem ur_least I : UpperRepresented I -> exists u, LeastUpper I u.
Proof. exact (upper_represented_has_least I). Qed.

Theorem least_rep I u : LeastUpper I u -> Representable I.
Proof. intros [U _]. exists u. exact U. Qed.

Theorem rep_least_dec I : Representable I -> (forall p, {Upper I p} + {~ Upper I p}) -> exists u, LeastUpper I u.
Proof. intros R dec. exact (MeetClosure.least_upper_iff_exists I R dec). Qed.


(** With excluded middle as a hypothesis (not an axiom), through the
    Galois form [MeetClosure.galois_em]. *)
Theorem rep_least_em (em : forall P : Prop, P \/ ~ P) I : Representable I <-> exists u, LeastUpper I u.
Proof.
  split; [|intros (u & L); exact (least_rep I u L)].
  intros (p & U). destruct (MeetClosure.galois_em em (oracle_of I) (ex_intro _ p U)) as (a & G).
  exists a. split.
  - apply (proj2 (G a)). intros x; exact (fun H => H).
  - intros q Uq. apply (proj1 (G q)). exact Uq.
Qed.

(** Minimal upper bounds are least: there is no gap between "has a
    minimal element" and "has a least element". *)
Theorem minimal_is_least I u : MinimalUpper I u -> LeastUpper I u.
Proof. exact (MeetClosure.minimal_upper_least I u). Qed.

(** ** BQ06: strictness *)

Lemma ser_q_post_strict : facc strict (ser q_post) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem ur_not_exact : UpperRepresented get_only /\ ~ ExactRepresentable get_only.
Proof.
  destruct (strict_contract_upper get_only get_only_member) as [U L]. split; [exact U|].
  intros Ex. pose proof (exact_ur _ Ex) as U'. destruct Ex as (p & E).
  assert (Up : Upper get_only p) by (intros x A; rewrite <- E; exact A).
  pose proof (proj2 L p Up) as Le. destruct not_identified as (_ & _ & _ & _ & _ & _ & _ & G).
  pose proof (Le _ ser_q_post_strict) as F. rewrite <- E, G in F. discriminate.
Qed.

(** [no_root] has least upper [pskip]: any upper bound [p] meets [pskip]
    in an upper bound, which accepts [w_skip], which [strict] refuses,
    so the meet answers probe 3, and so does [p]. *)
Theorem no_root_least : LeastUpper no_root pskip.
Proof.
  split; [exact no_root_upper|]. intros p Up.
  set (m := meet p pskip).
  assert (Um : Upper no_root m) by exact (MeetClosure.upper_meet_closed_all no_root p pskip Up no_root_upper).
  assert (P3 : facc p (probe_at 3) = true).
  { destruct (facc p (probe_at 3)) eqn:F3; [reflexivity|exfalso].
    assert (Lm : accept_le m strict).
    { apply accept_le_iff_obs. intros k Hk Pk. rewrite <- (probe_formula k m Hk) in Pk.
      unfold m in Pk. rewrite (meet_inter_probes p pskip k Hk) in Pk. apply andb_true_iff in Pk as [Pp Ps].
      destruct (Nat.eq_dec k 3) as [->|N]; [rewrite F3 in Pp; discriminate|].
      rewrite (probe_formula k pskip Hk), (pskip_probes k Hk N) in Ps. discriminate. }
    pose proof (Lm _ (Um _ no_root_w)) as S. rewrite strict_w in S. discriminate. }
  apply accept_le_iff_obs. intros k Hk Pk. destruct (Nat.eq_dec k 3) as [->|N].
  - rewrite <- (probe_formula 3 p Hk). exact P3.
  - rewrite (pskip_probes k Hk N) in Pk. discriminate.
Qed.

Theorem least_not_ur : LeastUpper no_root pskip /\ ~ UpperRepresented no_root.
Proof.
  split; [exact no_root_least|]. destruct consistency_not_coverage as (_ & _ & _ & _ & N). exact N.
Qed.

Corollary rep_not_ur : Representable no_root /\ ~ UpperRepresented no_root.
Proof. split; [exists pskip; exact no_root_upper|exact (proj2 least_not_ur)]. Qed.

(** ** BQ07: when a contract premise can hold *)

Theorem residual_refutes_contract I D x : D x = true -> acc (I x) = true -> facc lenient x = false ->
  forall b, ~ Contract D I b.
Proof.
  intros Dx A F b K. pose proof (contract_accept D I b x K Dx A) as Fb.
  rewrite (facc_mono b lenient x (profile_le_lenient b) Fb) in F. discriminate.
Qed.

Theorem residual_refutes_accept_bound be x : InferenceValidation.oacc be x = true -> facc lenient x = false ->
  forall q, ~ AcceptBound be q.
Proof.
  intros A F q B. unfold InferenceValidation.oacc in A. destruct (be x) as [o|] eqn:E; [|discriminate].
  pose proof (accept_bound_obs be q x o B E) as Fq.
  rewrite (facc_mono q lenient x (profile_le_lenient q) Fq) in F. discriminate.
Qed.

(** The literal bytes of the two source deviations. *)
Definition w_hap : bytes :=
  [x47; x45; x54; SP; x2f; x61; x22; x62; SP; x48; x54; x54; x50; x2f; x31; x2e; x31; CR; LF;
   x48; x6f; x73; x74; x3a; SP; x61; CR; LF; CR; LF].
Definition w_ngx : bytes :=
  [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31; CR; LF;
   x48; x6f; x73; x74; x3a; SP; x61; x25; x7a; x7a; CR; LF; CR; LF].

Lemma w_hap_eq : w_hap = HapReq.w_target. Proof. vm_compute. reflexivity. Qed.
Lemma w_ngx_eq : w_ngx = NgxReq.w_host_pct. Proof. vm_compute. reflexivity. Qed.
Lemma lenient_w_hap : facc lenient w_hap = false. Proof. vm_compute. reflexivity. Qed.
Lemma lenient_w_ngx : facc lenient w_ngx = false. Proof. vm_compute. reflexivity. Qed.

Theorem hap_vacuous : forall q, ~ AcceptBound ReqFwd.be_hap q.
Proof. apply (residual_refutes_accept_bound _ w_hap); [vm_compute; reflexivity|exact lenient_w_hap]. Qed.

Theorem ngx_vacuous : forall q, ~ AcceptBound (ReqFwd.be_ngx NgxReq.lim0) q.
Proof. apply (residual_refutes_accept_bound _ w_ngx); [vm_compute; reflexivity|exact lenient_w_ngx]. Qed.

(** On the BP domain without two consecutive spaces no contract holds
    either: the deviation lies in that domain. *)
Definition no_dsp : bytes -> bool := fun x => negb (dsp x).

Theorem hap_d_no_contract : forall b, ~ Contract no_dsp (set_parser o_hap) b.
Proof.
  apply (residual_refutes_contract _ _ w_hap); [vm_compute; reflexivity|rewrite set_parser_acc; vm_compute; reflexivity|exact lenient_w_hap].
Qed.

Theorem ngx_d_no_contract : forall b, ~ Contract no_dsp (set_parser o_ngx) b.
Proof.
  apply (residual_refutes_contract _ _ w_ngx); [vm_compute; reflexivity|rewrite set_parser_acc; vm_compute; reflexivity|exact lenient_w_ngx].
Qed.

(** ** BQ09: results outside the space *)

(** BR (review of BQ): a conflict inside the record ([SRecordConflict]:
    no implementation explains it) is kept apart from a faithful record
    the profile space cannot explain ([SModelConflict]). *)
Inductive Scope := SConsistent (s : list (option bool)) | SRecordConflict (k : nat) | SModelConflict
                 | SInsufficient (k : nat) | SNotRepresentable (w : bytes).

(** A certificate is a list of inputs; one that the record shows accepted
    and that [lenient] refuses proves the implementation outside the
    space.  Only then is the record handed to [infer_rec]. *)
Definition residual_cert (R : ObsRecord) (w : bytes) : bool :=
  match answer (or_entries R) w with AKnown true => negb (facc lenient w) | _ => false end.

Definition classify (R : ObsRecord) (cert : list bytes) : Scope :=
  match find (residual_cert R) cert with
  | Some w => SNotRepresentable w
  | None =>
    match infer_rec R with
    | RIConflict k => SRecordConflict k
    | RIIncomplete k => SInsufficient k
    | RIResult IConflict => SModelConflict
    | RIResult (IConsistent s) => SConsistent s
    end
  end.

Theorem classify_not_rep R cert w I : classify R cert = SNotRepresentable w -> Faithful (or_entries R) I ->
  In w cert /\ Residual I w /\ ~ Representable I.
Proof.
  unfold classify. destruct (find (residual_cert R) cert) as [v|] eqn:E.
  - intros H. injection H as <-. intros F. destruct (find_some _ _ E) as [Hin C]. unfold residual_cert in C.
    destruct (answer (or_entries R) v) as [[|]| |] eqn:A; try discriminate. apply negb_true_iff in C.
    pose proof (faithful_answer _ I _ true F A) as Acc.
    split; [exact Hin|split; [exact (conj Acc C)|exact (residual_not_rep I v Acc C)]].
  - destruct (infer_rec R) as [|k|[|s]]; discriminate.
Qed.

Theorem classify_record_conflict R cert k : classify R cert = SRecordConflict k ->
  k < 24 /\ forall I, ~ Faithful (or_entries R) I.
Proof.
  unfold classify. destruct (find (residual_cert R) cert); [discriminate|].
  destruct (infer_rec R) as [j|j|[|s]] eqn:E; try discriminate. intros H. injection H as <-.
  exact (infer_rec_conflict R j E).
Qed.

Theorem classify_model_conflict R cert I : classify R cert = SModelConflict -> Faithful (or_entries R) I ->
  infer_r (oracle_of I) = IConflict /\ ~ UpperRepresented I.
Proof.
  unfold classify. destruct (find (residual_cert R) cert); [discriminate|].
  destruct (infer_rec R) as [k|k|[|s]] eqn:E; try discriminate; intros _ F.
  pose proof (infer_rec_sound R I _ F E) as Ei. split; [symmetry; exact Ei|].
  intros U. destruct (proj1 (upper_rep_iff_infer I) U) as (s & Es & _). rewrite Es in Ei. discriminate.
Qed.

Theorem classify_insufficient R cert k : classify R cert = SInsufficient k ->
  k < 24 /\ answer (or_entries R) (probe_at k) = AMissing.
Proof.
  unfold classify. destruct (find (residual_cert R) cert); [discriminate|].
  destruct (infer_rec R) as [j|j|[|s]] eqn:E; try discriminate. intros H. injection H as <-.
  exact (infer_rec_incomplete R j E).
Qed.

(** A consistent result is a candidate only: coverage needs the evidence
    of [UpperEvidence.HContract]. *)
Theorem classify_consistent R cert s I : classify R cert = SConsistent s -> Faithful (or_entries R) I ->
  infer_r (oracle_of I) = IConsistent s /\ ObsConsistent I (InferResult.decode s) /\
  (forall b, HContract b I -> LeastUpper I (InferResult.decode s)).
Proof.
  unfold classify. destruct (find (residual_cert R) cert); [discriminate|].
  destruct (infer_rec R) as [j|j|[|s']] eqn:E; try discriminate. intros H F. injection H as <-.
  pose proof (infer_rec_sound R I _ F E) as Ei. symmetry in Ei.
  split; [exact Ei|split; [exact (infer_consistent_nonempty _ _ Ei)|]].
  intros b M. exact (class_inference _ I s' (hcontract_admissible b) M Ei).
Qed.

(** ** BQ10: the classification on the instances *)

Definition rec_hap_dc : ObsRecord := mkRec (or_id rec_hap_d) (or_entries rec_hap_d ++ [(w_hap, VAccept)]).
Definition rec_ngx_dc : ObsRecord := mkRec (or_id rec_ngx_d) (or_entries rec_ngx_d ++ [(w_ngx, VAccept)]).

Lemma rec_hap_dc_faithful : FaithfulO (or_entries rec_hap_dc) (in_d o_hap).
Proof. apply faithfulO_check. vm_compute. reflexivity. Qed.
Lemma rec_ngx_dc_faithful : FaithfulO (or_entries rec_ngx_dc) (in_d o_ngx).
Proof. apply faithfulO_check. vm_compute. reflexivity. Qed.

Theorem expressiveness_matrix :
  (* exact *)
  ExactRepresentable (spec strict) /\
  (* UpperRepresented, not exact *)
  (UpperRepresented get_only /\ ~ ExactRepresentable get_only) /\
  (forall theta, UpperRepresented (fam theta)) /\
  (* least upper, not UpperRepresented *)
  (LeastUpper no_root pskip /\ ~ UpperRepresented no_root) /\
  (* not representable: the models, on all inputs and on the BP domain *)
  (~ Representable (set_parser o_hap) /\ ~ Representable (set_parser (in_d o_hap))) /\
  (~ Representable (set_parser o_ngx) /\ ~ Representable (set_parser (in_d o_ngx))) /\
  (* the classification of the BP records *)
  (exists s, classify rec_hap_d [] = SConsistent s) /\ classify rec_hap_dc [w_hap] = SNotRepresentable w_hap /\
  (exists s, classify rec_ngx_d [] = SConsistent s) /\ classify rec_ngx_dc [w_ngx] = SNotRepresentable w_ngx /\
  classify rec_hap [] = SModelConflict /\ classify rec_ngx [] = SModelConflict.
Proof.
  split; [exists strict; intros x; reflexivity|].
  split; [exact ur_not_exact|].
  split; [intros theta; exact (proj1 (contract_probe_upper _ _ (fam_contract_self theta)
                                     (proj1 (probe_lowerb_spec _ _) (proj2 (fam_member theta)))))|].
  split; [exact least_not_ur|].
  split; [split; apply (residual_not_rep _ w_hap); try exact lenient_w_hap; rewrite set_parser_acc; vm_compute; reflexivity|].
  split; [split; apply (residual_not_rep _ w_ngx); try exact lenient_w_ngx; rewrite set_parser_acc; vm_compute; reflexivity|].
  split; [eexists; vm_compute; reflexivity|split; [vm_compute; reflexivity|]].
  split; [eexists; vm_compute; reflexivity|split; [vm_compute; reflexivity|]].
  split; vm_compute; reflexivity.
Qed.
