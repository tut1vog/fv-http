(** * Blind inference on fixed model records, compared with source evidence (BP01–BP10)

    - BP01 [RecordInference], [infer_rec]: the only entry from a record to
      a result.  A conflicting probe gives [RIConflict k], a probe with no
      known answer [RIIncomplete k], and only otherwise [RIResult]
      ([infer_rec_result], [infer_rec_sound], [infer_rec_conflict],
      [infer_rec_incomplete], [infer_rec_complete]).
    - BP02 [sufficient_record_oracle], [sufficient_record_infer],
      [observed_guarantee_sufficient]: with a contract, a faithful and
      sufficient record already gives the implementation's inference
      result, without completeness; [contract_needed]: without a contract
      it does not.
    - BP03 [OutcomeFaithful], [StatusFaithful]: faithfulness to the
      outcome (a recorded reject is a refusal, not a wait) and to the
      status; [status_outcome], [outcome_accept]; [outcome_strict],
      [status_strict]: each layer is strictly stronger.
    - BP04, BP07 [FaithfulO], [entries_of], [rec_hap], [rec_ngx],
      [rec_hap_d], [rec_ngx_d], [rec_fam]: frozen literal records of the
      nginx and HAProxy function models (on all inputs and on a domain
      without two consecutive spaces) and of the family [fam]; their
      faithfulness to the models is checked against the models
      ([rec_hap_faithful], ...), and their definitions do not mention the
      models (scripts/check-blind.py, BP09).
    - BP05, BP06 [hap_no_upper], [ngx_no_upper],
      [hap_accept_bound_false], [ngx_accept_bound_false]: the source-level
      deviations [hap_dev_target], [ngx_dev_host_pct] are accepted inputs
      no profile accepts, so no profile is an upper bound and the
      external premise [AcceptBound] of [ImplContract.hap_contract] and
      [ngx_contract] holds for no profile; [hap_profile_overshoot]: the
      source profile record of HAProxy accepts probes 10 and 12, which
      the model refuses.
    - BP08 [blind_fam], [blind_hap], [blind_ngx], [blind_hap_d],
      [blind_ngx_d]: the outcome of each comparison.
    - BP10 [blind_matrix]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main H1Infer Candidates InferResult Coverage ProfileEquiv BehaviourOrder
  Approximation BestApprox ImplContract IndepParser IndepFamily UpperEvidence ObsEvidence.
From FvHttp Require ReqFwd InferenceValidation HapReq HapReqLine NgxReq.
Import ListNotations.

(** ** BP01: the safe entry *)

Inductive RecordInference := RIConflict (k : nat) | RIIncomplete (k : nat) | RIResult (r : InferenceResult).

Definition is_conflict (a : Answer) : bool := match a with AConflict => true | _ => false end.
Definition is_missing (a : Answer) : bool := match a with AMissing => true | _ => false end.

Definition infer_rec (R : ObsRecord) : RecordInference :=
  match find (fun k => is_conflict (answer (or_entries R) (probe_at k))) (seq 0 24) with
  | Some k => RIConflict k
  | None =>
    match find (fun k => is_missing (answer (or_entries R) (probe_at k))) (seq 0 24) with
    | Some k => RIIncomplete k
    | None => RIResult (infer_r (oracle_rec R))
    end
  end.

Lemma find_none_seq f k : find f (seq 0 24) = None -> k < 24 -> f k = false.
Proof. intros E Hk. exact (find_none f _ E k (proj2 (in_seq 24 0 k) (conj (Nat.le_0_l k) Hk))). Qed.

Lemma find_some_seq f k : find f (seq 0 24) = Some k -> k < 24 /\ f k = true.
Proof. intros E. destruct (find_some f _ E) as [H F]. apply in_seq in H. split; [lia|exact F]. Qed.

Theorem infer_rec_result R r : infer_rec R = RIResult r -> complete R = true /\ r = infer_r (oracle_rec R).
Proof.
  unfold infer_rec. destruct (find _ (seq 0 24)) eqn:C; [discriminate|].
  destruct (find (fun k => is_missing _) (seq 0 24)) eqn:M; [discriminate|]. intros E. injection E as <-.
  split; [|reflexivity]. unfold complete. apply forallb_forall. intros k Hk. apply in_seq in Hk.
  pose proof (find_none_seq _ k C ltac:(lia)) as C'. pose proof (find_none_seq _ k M ltac:(lia)) as M'.
  cbn beta in C', M'. destruct (answer _ _); [reflexivity|discriminate|discriminate].
Qed.

Theorem infer_rec_sound R I r : Faithful (or_entries R) I -> infer_rec R = RIResult r -> r = infer_r (oracle_of I).
Proof. intros F E. destruct (infer_rec_result R r E) as [C ->]. exact (record_infer R I F C). Qed.

Theorem infer_rec_conflict R k : infer_rec R = RIConflict k -> k < 24 /\ forall I, ~ Faithful (or_entries R) I.
Proof.
  unfold infer_rec. destruct (find _ (seq 0 24)) as [j|] eqn:C.
  - intros E. injection E as <-. destruct (find_some_seq _ _ C) as [Hk F]. split; [exact Hk|].
    apply (conflict_unfaithful _ (probe_at j)). cbn beta in F. destruct (answer _ _); [discriminate|discriminate|reflexivity].
  - destruct (find (fun k => is_missing _) _); discriminate.
Qed.

Theorem infer_rec_incomplete R k : infer_rec R = RIIncomplete k -> k < 24 /\ answer (or_entries R) (probe_at k) = AMissing.
Proof.
  unfold infer_rec. destruct (find _ (seq 0 24)) eqn:C; [discriminate|].
  destruct (find (fun k => is_missing _) (seq 0 24)) as [j|] eqn:M; [|discriminate]. intros E. injection E as <-.
  destruct (find_some_seq _ _ M) as [Hk F]. split; [exact Hk|]. cbn beta in F.
  destruct (answer _ _); [discriminate|reflexivity|discriminate].
Qed.

Theorem infer_rec_complete R : complete R = true -> infer_rec R = RIResult (infer_r (oracle_rec R)).
Proof.
  intros C. unfold complete in C. rewrite forallb_forall in C. unfold infer_rec.
  assert (H : forall k, k < 24 -> exists b, answer (or_entries R) (probe_at k) = AKnown b).
  { intros k Hk. specialize (C k (proj2 (in_seq 24 0 k) (conj (Nat.le_0_l k) Hk))).
    destruct (answer _ _) as [b| |]; [exists b; reflexivity|discriminate|discriminate]. }
  destruct (find (fun k => is_conflict _) _) as [j|] eqn:Cf.
  { destruct (find_some_seq _ _ Cf) as [Hj F]. destruct (H j Hj) as [b Eb]. cbn beta in F. rewrite Eb in F. discriminate. }
  destruct (find (fun k => is_missing _) _) as [j|] eqn:Mf; [|reflexivity].
  destruct (find_some_seq _ _ Mf) as [Hj F]. destruct (H j Hj) as [b Eb]. cbn beta in F. rewrite Eb in F. discriminate.
Qed.

(** ** BP02: a contract makes a sufficient record enough *)

Theorem sufficient_record_oracle R I b : Contract all_inputs I b -> Faithful (or_entries R) I -> sufficient R b = true ->
  forall k, k < 24 -> oracle_rec R (probe_at k) = oracle_of I (probe_at k).
Proof.
  intros K F S k Hk. unfold sufficient in S. rewrite forallb_forall in S.
  specialize (S k (proj2 (in_seq 24 0 k) (conj (Nat.le_0_l k) Hk))). unfold oracle_rec, oracle_of.
  destruct (facc b (probe_at k)) eqn:Fb.
  - cbn [implb] in S. destruct (answer _ _) as [[|]| |] eqn:A; try discriminate.
    symmetry. exact (faithful_answer _ I _ true F A).
  - destruct (acc (I (probe_at k))) eqn:Ai.
    + rewrite (contract_accept_cov I b K _ Ai) in Fb. discriminate.
    + destruct (answer _ _) as [[|]| |] eqn:A; try reflexivity.
      rewrite (faithful_answer _ I _ true F A) in Ai. discriminate.
Qed.

Theorem sufficient_record_infer R I b : Contract all_inputs I b -> Faithful (or_entries R) I -> sufficient R b = true ->
  infer_r (oracle_rec R) = infer_r (oracle_of I).
Proof. intros K F S. apply infer_r_probes. exact (sufficient_record_oracle R I b K F S). Qed.

Theorem observed_guarantee_sufficient M reg R i b :
  ContractEvidence.Evidence M (dep_of reg i) b -> FaithfulObservation R M reg -> applicable R i = true ->
  sufficient R b = true ->
  exists s, infer_r (oracle_rec R) = IConsistent s /\
    LeastUpper (ContractEvidence.run_dep M (dep_of reg i)) (InferResult.decode s) /\
    acc_equiv (InferResult.decode s) b /\ SoundPlus (ContractEvidence.run_dep M (dep_of reg i)).
Proof.
  intros Ev F A S. destruct (partial_guarantee M reg R i b Ev F A S) as (s & E & L & Q & P).
  exists s. split; [|split; [exact L|split; assumption]].
  pose proof A as A'. apply id_eqb_eq in A'. unfold FaithfulObservation in F. rewrite A' in F.
  rewrite (sufficient_record_infer R _ b (ContractEvidence.evidence_contract M _ b Ev) F S). exact E.
Qed.

(** Without a contract a faithful sufficient record says nothing: the
    empty record is faithful to [fam true] and sufficient for [strict],
    and reads as a different oracle. *)
Theorem contract_needed :
  Faithful [] (fam true) /\ sufficient (mkRec id0 []) strict = true /\
  infer_r (oracle_rec (mkRec id0 [])) <> infer_r (oracle_of (fam true)).
Proof.
  split; [constructor|split; [vm_compute; reflexivity|]].
  intros E. pose proof (f_equal (fun r => match r with IConsistent s => nth 3 s None | IConflict => None end) E) as E3.
  vm_compute in E3. discriminate.
Qed.

(** ** BP03: layers of faithfulness *)

Definition outcome_ok (I : parser) (e : bytes * Verdict) : Prop :=
  match snd e with
  | VAccept => acc (I (fst e)) = true
  | VReject _ => exists s, I (fst e) = OReject s
  | VUnknown | VError => True
  end.

Definition status_ok (I : parser) (e : bytes * Verdict) : Prop :=
  match snd e with
  | VAccept => acc (I (fst e)) = true
  | VReject s => I (fst e) = OReject s
  | VUnknown | VError => True
  end.

Definition OutcomeFaithful (es : list (bytes * Verdict)) (I : parser) : Prop := Forall (outcome_ok I) es.
Definition StatusFaithful (es : list (bytes * Verdict)) (I : parser) : Prop := Forall (status_ok I) es.

Theorem status_outcome es I : StatusFaithful es I -> OutcomeFaithful es I.
Proof.
  apply Forall_impl. intros [x v]. unfold status_ok, outcome_ok. cbn. destruct v; auto. intros E. eexists. exact E.
Qed.

Theorem outcome_accept es I : OutcomeFaithful es I -> Faithful es I.
Proof.
  apply Forall_impl. intros [x v]. unfold outcome_ok, entry_ok. cbn. destruct v; auto. intros (s0 & E). rewrite E. reflexivity.
Qed.

(** A wait recorded as a reject is accept-faithful, not outcome-faithful. *)
Theorem outcome_strict : Faithful [([], VReject 400)] indep /\ ~ OutcomeFaithful [([], VReject 400)] indep.
Proof.
  split; [constructor; [vm_compute; reflexivity|constructor]|].
  intros F. apply Forall_inv in F. destruct F as (s & E). vm_compute in E. discriminate.
Qed.

(** A refusal recorded with another status. *)
Definition w_bad : bytes := [x41; CR; LF].

Theorem status_strict : OutcomeFaithful [(w_bad, VReject 0)] indep /\ ~ StatusFaithful [(w_bad, VReject 0)] indep.
Proof.
  split.
  - constructor; [|constructor]. cbn. eexists. vm_compute. reflexivity.
  - intros F. apply Forall_inv in F. cbn in F. vm_compute in F. discriminate.
Qed.

(** ** BP04, BP07: frozen records *)

(** Faithfulness to an oracle: to the parser accepting exactly its set. *)
Definition FaithfulO (es : list (bytes * Verdict)) (o : bytes -> bool) : Prop := Faithful es (set_parser o).

Lemma faithfulO_check es o : forallb (entry_okb (set_parser o)) es = true -> FaithfulO es o.
Proof. apply faithfulb_spec. Qed.

Lemma oracle_set o x : oracle_of (set_parser o) x = o x.
Proof. apply set_parser_acc. Qed.

Definition entries_of (vs : list Verdict) : list (bytes * Verdict) := combine (map probe_at (seq 0 24)) vs.

Definition vA : Verdict := VAccept.
Definition vJ : Verdict := VReject 400.

(** The verdicts, written out: the inference below reads only these. *)
Definition rec_hap : ObsRecord := mkRec (mkId 0 [] None false 0)
  (entries_of [vA; vA; vA; vA; vA; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vA; vJ; vJ; vJ]).
Definition rec_ngx : ObsRecord := mkRec (mkId 0 [] None false 0)
  (entries_of [vA; vA; vJ; vA; vA; vJ; vJ; vA; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vA; vA; vA; vJ; vJ; vJ; vJ]).
Definition rec_hap_d : ObsRecord := mkRec (mkId 0 [] None false 1)
  (entries_of [vA; vA; vA; vA; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vA; vJ; vJ; vJ]).
Definition rec_ngx_d : ObsRecord := mkRec (mkId 0 [] None false 1)
  (entries_of [vA; vA; vJ; vA; vJ; vJ; vJ; vA; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vJ; vA; vA; vA; vJ; vJ; vJ; vJ]).
Definition rec_fam (theta : bool) : ObsRecord := mkRec (mkId 0 [] None false 0)
  (entries_of (map (fun k => if theta && (k =? 3) then vA else vJ) (seq 0 24)) ++ [([CR; LF], VUnknown)]).

(** The models as oracles, and the domain without two consecutive spaces. *)
Definition o_hap : bytes -> bool := InferenceValidation.oacc ReqFwd.be_hap.
Definition o_ngx : bytes -> bool := InferenceValidation.oacc (ReqFwd.be_ngx NgxReq.lim0).

Fixpoint dsp (x : bytes) : bool :=
  match x with
  | a :: ((b :: _) as t) => (byte_eqb a SP && byte_eqb b SP) || dsp t
  | _ => false
  end.

Definition in_d (o : bytes -> bool) : bytes -> bool := fun x => negb (dsp x) && o x.

Lemma rec_hap_faithful : FaithfulO (or_entries rec_hap) o_hap.
Proof. apply faithfulO_check. vm_compute. reflexivity. Qed.
Lemma rec_ngx_faithful : FaithfulO (or_entries rec_ngx) o_ngx.
Proof. apply faithfulO_check. vm_compute. reflexivity. Qed.
Lemma rec_hap_d_faithful : FaithfulO (or_entries rec_hap_d) (in_d o_hap).
Proof. apply faithfulO_check. vm_compute. reflexivity. Qed.
Lemma rec_ngx_d_faithful : FaithfulO (or_entries rec_ngx_d) (in_d o_ngx).
Proof. apply faithfulO_check. vm_compute. reflexivity. Qed.
Lemma rec_fam_faithful theta : Faithful (or_entries (rec_fam theta)) (fam theta).
Proof. apply faithfulb_spec. destruct theta; vm_compute; reflexivity. Qed.

(** ** BP05, BP06: what the source evidence says *)

Definition UpperO (o : bytes -> bool) (p : Profile) : Prop := forall x, o x = true -> facc p x = true.

Lemma no_profile_facc w : (forall p, ~ exists r rest c, Req p w r rest c) -> forall p, facc p w = false.
Proof.
  intros N p. unfold facc, acc. destruct (spec p w) as [r rest c| |] eqn:E; [|reflexivity|reflexivity].
  exfalso. exact (N p (ex_intro _ r (ex_intro _ rest (ex_intro _ c (spec_accept p w r rest c E))))).
Qed.

Theorem hap_no_upper : o_hap HapReq.w_target = true /\ in_d o_hap HapReq.w_target = true /\
  forall p, ~ UpperO o_hap p /\ ~ UpperO (in_d o_hap) p.
Proof.
  assert (W : o_hap HapReq.w_target = true) by (vm_compute; reflexivity).
  assert (Wd : in_d o_hap HapReq.w_target = true) by (vm_compute; reflexivity).
  split; [exact W|split; [exact Wd|]]. intros p.
  pose proof (no_profile_facc _ (proj2 HapReq.hap_dev_target) p) as F.
  split; intros U; [rewrite (U _ W) in F|rewrite (U _ Wd) in F]; discriminate.
Qed.

Theorem ngx_no_upper : o_ngx NgxReq.w_host_pct = true /\ in_d o_ngx NgxReq.w_host_pct = true /\
  forall p, ~ UpperO o_ngx p /\ ~ UpperO (in_d o_ngx) p.
Proof.
  assert (W : o_ngx NgxReq.w_host_pct = true) by (vm_compute; reflexivity).
  assert (Wd : in_d o_ngx NgxReq.w_host_pct = true) by (vm_compute; reflexivity).
  split; [exact W|split; [exact Wd|]]. intros p.
  pose proof (no_profile_facc _ (proj2 NgxReq.ngx_dev_host_pct) p) as F.
  split; intros U; [rewrite (U _ W) in F|rewrite (U _ Wd) in F]; discriminate.
Qed.

(** The external premise of [ImplContract.hap_contract] and
    [ngx_contract] holds for no profile. *)
Theorem hap_accept_bound_false q : ~ AcceptBound ReqFwd.be_hap q.
Proof.
  intros B. destruct hap_no_upper as (W & _ & N). apply (proj1 (N q)). intros x Hx.
  unfold o_hap, InferenceValidation.oacc in Hx. destruct (ReqFwd.be_hap x) as [o|] eqn:E; [|discriminate].
  exact (accept_bound_obs _ q x o B E).
Qed.

Theorem ngx_accept_bound_false q : ~ AcceptBound (ReqFwd.be_ngx NgxReq.lim0) q.
Proof.
  intros B. destruct ngx_no_upper as (W & _ & N). apply (proj1 (N q)). intros x Hx.
  unfold o_ngx, InferenceValidation.oacc in Hx. destruct (ReqFwd.be_ngx NgxReq.lim0 x) as [o|] eqn:E; [|discriminate].
  exact (accept_bound_obs _ q x o B E).
Qed.

(** The profile record read from the HAProxy source accepts probes 10 (an
    HTTP/1.0 GET with a chunked body, refused by the model's 413 rule)
    and 12 (a bare CR in the request line), which the model refuses. *)
Theorem hap_profile_overshoot :
  facc HapReqLine.hap_profile (probe_at 10) = true /\ o_hap (probe_at 10) = false /\
  facc HapReqLine.hap_profile (probe_at 12) = true /\ o_hap (probe_at 12) = false /\
  ~ Cand semA Hall (InferenceValidation.E_box o_hap) HapReqLine.hap_profile.
Proof.
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]]].
  intros C. pose proof (proj1 (cand_box _ _) C 10 ltac:(lia)) as C10. vm_compute in C10. discriminate.
Qed.

(** ** BP08: the comparisons *)

(** [fam]: the blind result is the source least upper. *)
Theorem blind_fam theta :
  exists s, infer_rec (rec_fam theta) = RIResult (IConsistent s) /\
    LeastUpper (fam theta) (InferResult.decode s) /\ acc_equiv (InferResult.decode s) (ptheta theta).
Proof.
  destruct (fam_inferred theta) as (s & E & L & Q). exists s. split; [|split; assumption].
  rewrite infer_rec_complete by (destruct theta; vm_compute; reflexivity).
  rewrite (record_infer _ _ (rec_fam_faithful theta)) by (destruct theta; vm_compute; reflexivity). rewrite E. reflexivity.
Qed.

(** The models on all inputs: the blind result is a conflict, which is
    right: no profile is even an upper bound. *)
Theorem blind_hap :
  infer_rec rec_hap = RIResult IConflict /\ infer_r o_hap = IConflict /\ (forall p, ~ UpperO o_hap p).
Proof.
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]].
  intros p. exact (proj1 (proj2 (proj2 hap_no_upper) p)).
Qed.

Theorem blind_ngx :
  infer_rec rec_ngx = RIResult IConflict /\ infer_r o_ngx = IConflict /\ (forall p, ~ UpperO o_ngx p).
Proof.
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]].
  intros p. exact (proj1 (proj2 (proj2 ngx_no_upper) p)).
Qed.

(** On the domain without two consecutive spaces the blind result is
    consistent, agrees with the model's own probes, and is wrong: the
    source deviation lies in the domain and no profile covers it. *)
Theorem blind_hap_d :
  exists s, infer_rec rec_hap_d = RIResult (IConsistent s) /\ infer_r (in_d o_hap) = IConsistent s /\
    ~ UpperO (in_d o_hap) (InferResult.decode s).
Proof.
  destruct (infer_r (in_d o_hap)) as [|s] eqn:E; [vm_compute in E; discriminate|].
  exists s. split; [|split; [reflexivity|exact (proj2 (proj2 (proj2 hap_no_upper) _))]].
  rewrite infer_rec_complete by (vm_compute; reflexivity).
  rewrite (record_infer rec_hap_d (set_parser (in_d o_hap)) rec_hap_d_faithful) by (vm_compute; reflexivity).
  f_equal. rewrite <- E. apply infer_r_probes. intros k _. apply oracle_set.
Qed.

Theorem blind_ngx_d :
  exists s, infer_rec rec_ngx_d = RIResult (IConsistent s) /\ infer_r (in_d o_ngx) = IConsistent s /\
    ~ UpperO (in_d o_ngx) (InferResult.decode s).
Proof.
  destruct (infer_r (in_d o_ngx)) as [|s] eqn:E; [vm_compute in E; discriminate|].
  exists s. split; [|split; [reflexivity|exact (proj2 (proj2 (proj2 ngx_no_upper) _))]].
  rewrite infer_rec_complete by (vm_compute; reflexivity).
  rewrite (record_infer rec_ngx_d (set_parser (in_d o_ngx)) rec_ngx_d_faithful) by (vm_compute; reflexivity).
  f_equal. rewrite <- E. apply infer_r_probes. intros k _. apply oracle_set.
Qed.

(** ** BP10: the matrix *)

Theorem blind_matrix :
  (forall theta, exists s, infer_rec (rec_fam theta) = RIResult (IConsistent s) /\
     LeastUpper (fam theta) (InferResult.decode s) /\ acc_equiv (InferResult.decode s) (ptheta theta)) /\
  (infer_rec rec_hap = RIResult IConflict /\ forall p, ~ UpperO o_hap p) /\
  (infer_rec rec_ngx = RIResult IConflict /\ forall p, ~ UpperO o_ngx p) /\
  (exists s, infer_rec rec_hap_d = RIResult (IConsistent s) /\ ~ UpperO (in_d o_hap) (InferResult.decode s)) /\
  (exists s, infer_rec rec_ngx_d = RIResult (IConsistent s) /\ ~ UpperO (in_d o_ngx) (InferResult.decode s)) /\
  (forall q, ~ AcceptBound ReqFwd.be_hap q /\ ~ AcceptBound (ReqFwd.be_ngx NgxReq.lim0) q) /\
  ~ Cand semA Hall (InferenceValidation.E_box o_hap) HapReqLine.hap_profile.
Proof.
  split; [exact blind_fam|].
  split; [destruct blind_hap as (E & _ & N); split; assumption|].
  split; [destruct blind_ngx as (E & _ & N); split; assumption|].
  split; [destruct blind_hap_d as (s & E & _ & N); exists s; split; assumption|].
  split; [destruct blind_ngx_d as (s & E & _ & N); exists s; split; assumption|].
  split; [intros q; split; [exact (hap_accept_bound_false q)|exact (ngx_accept_bound_false q)]|].
  exact (proj2 (proj2 (proj2 (proj2 hap_profile_overshoot)))).
Qed.
