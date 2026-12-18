(** * Profile v2 groundwork: core and residual (BR01–BR10)

    For an implementation [I] and [L = A(lenient)], the largest profile
    language ([Expressiveness.lmax_lenient]):

      Core(I) = A(I) ∩ L,   Residual(I) = A(I) \ L,   A(I) = Core(I) ⊎ Residual(I).

    The core always has a Profile v1 upper bound; the residual is exactly
    what no profile can cover.  An extended upper bound [(P, R)] covers
    [A(I)] by [A(P) ∪ R], with [R] required to lie outside [L]; then the
    obligation splits into a v1 obligation on the core and an obligation
    on the residual alone.  Only acceptance is treated: a byte set [R]
    says nothing about the request read, the rest, the close decision or
    traces, so nothing here yields a [Contract], [SafeLife] or
    [SoundPlus].  Profile v1 is unchanged.

    - BR01 [core], [residual], [core_parser].
    - BR02 [decompose]: [acc (I x) = core I x || residual I x].
    - BR03 [disjoint].
    - BR04 [canonical_unique]: a split of [A(I)] into a part inside [L]
      and a part outside [L] is the canonical one.
    - BR05 [core_representable].
    - BR06 [core_least_dec], [core_least_em]; [least_upper_core]: when
      [I] is representable its least upper is the core's.
    - BR07 [Outside], [ExtendedUpper].
    - BR08 [extended_iff]: with [R] outside [L], [ExtendedUpper I P R]
      iff the core is under [P] and the residual is in [R];
      [outside_needed]: without the side condition the split fails;
      [residual_least]: [residual I] is the least admissible [R];
      [trivial_r_core_empty], [trivial_r_iff]: [R = A(I)] is admissible
      exactly when the core is empty; [outside_top_trivial]: the
      complement of [L] is admissible and covers every implementation.
    - BR09 [conservative_empty], [conservative_no_residual]: with an
      empty [R], or an empty residual, [ExtendedUpper] is [Upper].
    - BR10 [core_residual_matrix]: the HAProxy and nginx models and the
      independent family.

    Also, from the review of BQ: [record_cert], [classify_auto],
    [classify_auto_complete]: every residual certificate already in a
    record is found.  From the review of BR: [core_parser_not_stable]
    ([core_parser] projects the acceptance language only, not the
    streaming behaviour); [record_conflicts], [classify_report]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Mono H1Infer Candidates InferResult Coverage ProfileEquiv BehaviourOrder
  Approximation BestApprox ImplContract IndepParser IndepFamily UpperEvidence ObsEvidence BlindCompare Expressiveness.
From FvHttp Require MeetClosure ContractEvidence ParserSpace.
Import ListNotations.

(** ** BR01–BR04 *)

Definition core (I : parser) (x : bytes) : bool := acc (I x) && facc lenient x.
Definition residual (I : parser) (x : bytes) : bool := acc (I x) && negb (facc lenient x).

Definition core_parser (I : parser) : parser := ContractEvidence.gate (facc lenient) I.

Lemma core_parser_acc I x : acc (core_parser I x) = core I x.
Proof.
  unfold core_parser, ContractEvidence.gate, core. destruct (facc lenient x).
  - rewrite andb_true_r. reflexivity.
  - rewrite andb_false_r. reflexivity.
Qed.

Theorem decompose I x : acc (I x) = core I x || residual I x.
Proof. unfold core, residual. destruct (acc (I x)), (facc lenient x); reflexivity. Qed.

Theorem disjoint I x : core I x && residual I x = false.
Proof. unfold core, residual. destruct (acc (I x)), (facc lenient x); reflexivity. Qed.

Theorem residual_spec I x : residual I x = true <-> Residual I x.
Proof.
  unfold residual, Residual. rewrite andb_true_iff, negb_true_iff. reflexivity.
Qed.

Theorem canonical_unique I (C R : bytes -> bool) :
  (forall x, acc (I x) = C x || R x) ->
  (forall x, C x = true -> facc lenient x = true) -> (forall x, R x = true -> facc lenient x = false) ->
  forall x, C x = core I x /\ R x = residual I x.
Proof.
  intros D Ci Ro x. unfold core, residual. rewrite (D x).
  destruct (C x) eqn:Cx, (R x) eqn:Rx.
  - pose proof (Ci x Cx) as C1. rewrite (Ro x Rx) in C1. discriminate.
  - rewrite (Ci x Cx). split; reflexivity.
  - rewrite (Ro x Rx). split; reflexivity.
  - split; reflexivity.
Qed.

(** ** BR05, BR06 *)

Theorem core_representable I : Representable (core_parser I).
Proof.
  exists lenient. intros x A. rewrite core_parser_acc in A. unfold core in A.
  apply andb_true_iff in A as [_ A]. exact A.
Qed.

Theorem core_least_dec I : (forall p, {Upper (core_parser I) p} + {~ Upper (core_parser I) p}) ->
  exists u, LeastUpper (core_parser I) u.
Proof. intros dec. exact (rep_least_dec _ (core_representable I) dec). Qed.

Theorem core_least_em (em : forall P : Prop, P \/ ~ P) I : exists u, LeastUpper (core_parser I) u.
Proof. exact (proj1 (rep_least_em em (core_parser I)) (core_representable I)). Qed.

Lemma upper_iff_core I p : Upper I p <-> Upper (core_parser I) p /\ forall x, residual I x = false.
Proof.
  split.
  - intros U. split.
    + intros x A. rewrite core_parser_acc in A. unfold core in A. apply andb_true_iff in A as [A _]. exact (U x A).
    + intros x. unfold residual. destruct (acc (I x)) eqn:A; [|reflexivity].
      rewrite (facc_mono p lenient x (profile_le_lenient p) (U x A)). reflexivity.
  - intros [U N] x A. pose proof (decompose I x) as D. rewrite A in D. specialize (N x). rewrite N, orb_false_r in D.
    apply (U x). rewrite core_parser_acc. symmetry. exact D.
Qed.

Theorem least_upper_core I u : Representable I -> (LeastUpper I u <-> LeastUpper (core_parser I) u).
Proof.
  intros R. assert (N : forall x, residual I x = false).
  { intros x. destruct (residual I x) eqn:E; [|reflexivity]. exfalso.
    exact (proj1 (rep_iff_no_residual I) R x (proj1 (residual_spec I x) E)). }
  split; intros [U L]; split.
  - exact (proj1 (proj1 (upper_iff_core I u) U)).
  - intros p Up. apply L. exact (proj2 (upper_iff_core I p) (conj Up N)).
  - exact (proj2 (upper_iff_core I u) (conj U N)).
  - intros p Up. apply L. exact (proj1 (proj1 (upper_iff_core I p) Up)).
Qed.

(** ** BR07–BR09: extended upper bounds *)

Definition Outside (R : bytes -> bool) : Prop := forall x, R x = true -> facc lenient x = false.

Definition ExtendedUpper (I : parser) (p : Profile) (R : bytes -> bool) : Prop :=
  forall x, acc (I x) = true -> facc p x = true \/ R x = true.

Theorem extended_iff I p R : Outside R ->
  (ExtendedUpper I p R <-> Upper (core_parser I) p /\ forall x, residual I x = true -> R x = true).
Proof.
  intros O. split.
  - intros E. split.
    + intros x A. rewrite core_parser_acc in A. unfold core in A. apply andb_true_iff in A as [A Lx].
      destruct (E x A) as [F|Rx]; [exact F|]. rewrite (O x Rx) in Lx. discriminate.
    + intros x Rs. unfold residual in Rs. apply andb_true_iff in Rs as [A Nl]. apply negb_true_iff in Nl.
      destruct (E x A) as [F|Rx]; [|exact Rx].
      rewrite (facc_mono p lenient x (profile_le_lenient p) F) in Nl. discriminate.
  - intros [U Rr] x A. destruct (facc lenient x) eqn:Lx.
    + left. apply U. rewrite core_parser_acc. unfold core. rewrite A, Lx. reflexivity.
    + right. apply Rr. unfold residual. rewrite A, Lx. reflexivity.
Qed.

(** Without [Outside] the split fails: everything in [R] hides the core. *)
Theorem outside_needed :
  ExtendedUpper (spec lenient) strict (fun _ => true) /\ ~ Upper (core_parser (spec lenient)) strict.
Proof.
  split; [intros x _; right; reflexivity|].
  intros U. specialize (U (probe_at 0)). rewrite core_parser_acc in U. unfold core in U.
  assert (E : facc strict (probe_at 0) = true) by (apply U; vm_compute; reflexivity).
  vm_compute in E. discriminate.
Qed.

Theorem residual_outside I : Outside (residual I).
Proof. intros x Rs. unfold residual in Rs. apply andb_true_iff in Rs as [_ N]. apply negb_true_iff. exact N. Qed.

(** The residual itself is the least admissible [R]. *)
Theorem residual_least I p R : Outside R -> ExtendedUpper I p R ->
  ExtendedUpper I p (residual I) /\ forall x, residual I x = true -> R x = true.
Proof.
  intros O E. destruct (proj1 (extended_iff I p R O) E) as [U Rr]. split; [|exact Rr].
  apply (extended_iff I p (residual I) (residual_outside I)). split; [exact U|intros x H; exact H].
Qed.

(** Taking [R = A(I)] is admissible only when the core is empty. *)
Theorem trivial_r_core_empty I : Outside (oracle_of I) -> forall x, core I x = false.
Proof.
  intros O x. unfold core. destruct (acc (I x)) eqn:A; [|reflexivity]. cbn.
  exact (O x A).
Qed.

(** And conversely (review of BR): [R = A(I)] is admissible exactly when the
    core is empty. *)
Theorem trivial_r_iff I : Outside (oracle_of I) <-> forall x, core I x = false.
Proof.
  split; [exact (trivial_r_core_empty I)|].
  intros N x A. specialize (N x). unfold core in N. unfold oracle_of in A. rewrite A in N. exact N.
Qed.

(** The largest admissible [R], the complement of [L], covers every
    implementation with [lenient]: [Outside] alone does not make [R]
    informative (review of BR; BS bounds [R] by finite classes). *)
Definition r_top (x : bytes) : bool := negb (facc lenient x).

Theorem outside_top_trivial : Outside r_top /\ forall I, ExtendedUpper I lenient r_top.
Proof.
  split.
  - intros x H. unfold r_top in H. apply negb_true_iff in H. exact H.
  - intros I x _. unfold r_top. destruct (facc lenient x); [left|right]; reflexivity.
Qed.

Theorem conservative_empty I p : ExtendedUpper I p (fun _ => false) <-> Upper I p.
Proof.
  split.
  - intros E x A. destruct (E x A) as [F|F]; [exact F|discriminate].
  - intros U x A. left. exact (U x A).
Qed.

Theorem conservative_no_residual I p R : Outside R -> (forall x, residual I x = false) ->
  (ExtendedUpper I p R <-> Upper I p).
Proof.
  intros O N. rewrite (extended_iff I p R O), (upper_iff_core I p). split.
  - intros [U _]. split; [exact U|exact N].
  - intros [U _]. split; [exact U|intros x H; rewrite N in H; discriminate].
Qed.

(** [core_parser] is a projection of the acceptance language only: it
    rejects a prefix of an accepted message that is not yet complete, so it
    does not keep [ParserSpace.Stable] (review of BR).  A projection that
    keeps [ONeedMore] is left to BT. *)
Theorem core_parser_not_stable :
  ParserSpace.Stable (spec lenient) /\ ~ ParserSpace.Stable (core_parser (spec lenient)).
Proof.
  split; [exact (ParserSpace.spec_stable lenient)|].
  intros [_ SR]. specialize (SR (firstn 1 (probe_at 0)) (skipn 1 (probe_at 0)) 400).
  rewrite firstn_skipn in SR. unfold core_parser, ContractEvidence.gate in SR.
  assert (E : facc lenient (firstn 1 (probe_at 0)) = false) by (vm_compute; reflexivity).
  rewrite E in SR. specialize (SR eq_refl).
  assert (F : facc lenient (probe_at 0) = true) by (vm_compute; reflexivity).
  rewrite F in SR. vm_compute in SR. discriminate.
Qed.

(** ** Review of BQ: residual certificates already in a record *)

Definition record_cert (R : ObsRecord) : list bytes := filter (residual_cert R) (map fst (or_entries R)).

Definition classify_auto (R : ObsRecord) : Scope := classify R (record_cert R).

Lemma find_none_forall {A} (f : A -> bool) l : find f l = None -> forall a, In a l -> f a = false.
Proof. intros E a H. exact (find_none f l E a H). Qed.

Lemma known_in es x b : In b (known es x) -> In x (map fst es).
Proof.
  intros H. unfold known in H. apply in_flat_map in H as (e & He & Hb).
  destruct (bytes_eqb (fst e) x) eqn:Ex; [|destruct Hb].
  apply bytes_eqb_eq in Ex. rewrite <- Ex. apply in_map. exact He.
Qed.

Lemma answer_known_in es x b : answer es x = AKnown b -> In x (map fst es).
Proof.
  unfold answer. destruct (known es x) as [|c l] eqn:K; [discriminate|]. intros _.
  apply (known_in es x c). rewrite K. left. reflexivity.
Qed.

(** Every residual certificate the record contains is found. *)
Theorem classify_auto_complete R w : answer (or_entries R) w = AKnown true -> facc lenient w = false ->
  exists v, classify_auto R = SNotRepresentable v.
Proof.
  intros A F. unfold classify_auto, classify. destruct (find (residual_cert R) (record_cert R)) as [v|] eqn:E.
  - exists v. reflexivity.
  - exfalso. assert (Hw : In w (record_cert R)).
    { apply filter_In. split; [exact (answer_known_in _ _ _ A)|]. unfold residual_cert. rewrite A, F. reflexivity. }
    pose proof (find_none_forall _ _ E w Hw) as N. apply filter_In in Hw as [_ C]. rewrite C in N. discriminate.
Qed.

Theorem classify_auto_sound R v I : classify_auto R = SNotRepresentable v -> Faithful (or_entries R) I ->
  Residual I v /\ ~ Representable I.
Proof. intros C F. destruct (classify_not_rep R _ v I C F) as (_ & Rs & N). split; assumption. Qed.

(** Record quality next to the classification (review of BR): the inputs
    the record answers both ways.  [classify_auto] reports a residual
    certificate first; [record_conflicts] says whether the record is
    usable at all. *)
Definition is_conflict (a : Answer) : bool := match a with AConflict => true | _ => false end.

Definition record_conflicts (R : ObsRecord) : list bytes :=
  filter (fun x => is_conflict (answer (or_entries R) x)) (map fst (or_entries R)).

Definition classify_report (R : ObsRecord) : Scope * list bytes := (classify_auto R, record_conflicts R).

Theorem record_conflicts_spec R x :
  In x (record_conflicts R) <-> answer (or_entries R) x = AConflict.
Proof.
  unfold record_conflicts. rewrite filter_In. split.
  - intros [_ C]. destruct (answer (or_entries R) x); try discriminate. reflexivity.
  - intros A. split; [|rewrite A; reflexivity].
    revert A. unfold answer. destruct (known (or_entries R) x) as [|c l] eqn:K; [discriminate|]. intros _.
    apply (known_in _ x c). rewrite K. left. reflexivity.
Qed.

Theorem report_unfaithful R : record_conflicts R <> [] -> forall I, ~ Faithful (or_entries R) I.
Proof.
  destruct (record_conflicts R) as [|x l] eqn:E; [contradiction|]. intros _.
  apply (conflict_unfaithful _ x). apply record_conflicts_spec. rewrite E. left. reflexivity.
Qed.

Theorem report_clean R : record_conflicts R = [] -> forall x, answer (or_entries R) x <> AConflict.
Proof.
  intros E x A. apply (proj2 (record_conflicts_spec R x)) in A. rewrite E in A. destruct A.
Qed.

(** ** BR10: instances *)

Lemma hap_core_probe : core (set_parser o_hap) (probe_at 0) = true.
Proof. unfold core. rewrite set_parser_acc. vm_compute. reflexivity. Qed.
Lemma hap_residual_w : residual (set_parser o_hap) w_hap = true.
Proof. unfold residual. rewrite set_parser_acc. vm_compute. reflexivity. Qed.
Lemma ngx_core_probe : core (set_parser o_ngx) (probe_at 0) = true.
Proof. unfold core. rewrite set_parser_acc. vm_compute. reflexivity. Qed.
Lemma ngx_residual_w : residual (set_parser o_ngx) w_ngx = true.
Proof. unfold residual. rewrite set_parser_acc. vm_compute. reflexivity. Qed.

Lemma fam_no_residual theta x : residual (fam theta) x = false.
Proof.
  unfold residual. destruct (acc (fam theta x)) eqn:A; [|reflexivity].
  rewrite (facc_mono _ lenient x (profile_le_lenient _) (contract_accept_cov _ _ (fam_contract_self theta) x A)).
  reflexivity.
Qed.

Theorem core_residual_matrix :
  (* the models: both parts non-empty; extended upper bound with the residual itself *)
  (core (set_parser o_hap) (probe_at 0) = true /\ residual (set_parser o_hap) w_hap = true /\
   ExtendedUpper (set_parser o_hap) lenient (residual (set_parser o_hap)) /\
   Representable (core_parser (set_parser o_hap)) /\ ~ Representable (set_parser o_hap)) /\
  (core (set_parser o_ngx) (probe_at 0) = true /\ residual (set_parser o_ngx) w_ngx = true /\
   ExtendedUpper (set_parser o_ngx) lenient (residual (set_parser o_ngx)) /\
   Representable (core_parser (set_parser o_ngx)) /\ ~ Representable (set_parser o_ngx)) /\
  (* the family: empty residual, the extended bound is the v1 bound *)
  (forall theta R, Outside R -> ExtendedUpper (fam theta) (ptheta theta) R /\
     LeastUpper (core_parser (fam theta)) (ptheta theta)).
Proof.
  assert (Ext : forall I, ExtendedUpper I lenient (residual I)).
  { intros I. apply (extended_iff I lenient _ (residual_outside I)). split.
    - intros x A. rewrite core_parser_acc in A. unfold core in A. apply andb_true_iff in A as [_ A]. exact A.
    - intros x H. exact H. }
  split; [split; [exact hap_core_probe|split; [exact hap_residual_w|split; [exact (Ext _)|split;
          [exact (core_representable _)|]]]]|].
  { intros Rp. apply (proj1 (rep_iff_no_residual _) Rp w_hap). exact (proj1 (residual_spec _ _) hap_residual_w). }
  split; [split; [exact ngx_core_probe|split; [exact ngx_residual_w|split; [exact (Ext _)|split;
          [exact (core_representable _)|]]]]|].
  { intros Rp. apply (proj1 (rep_iff_no_residual _) Rp w_ngx). exact (proj1 (residual_spec _ _) ngx_residual_w). }
  intros theta R O. split.
  - apply (conservative_no_residual _ _ R O (fam_no_residual theta)). exact (contract_accept_cov _ _ (fam_contract_self theta)).
  - apply (least_upper_core _ _ (ex_intro _ _ (contract_accept_cov _ _ (fam_contract_self theta)))). exact (fam_least_upper theta).
Qed.
