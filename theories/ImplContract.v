(** * Implementation contracts: evidence that does not come from observing
    the implementation (BI02–BI09).

    The inference needs two global facts about an implementation [I]:
    an upper bound on what it accepts ([UpperRepresented], BE/BF) and the
    generic part [SemanticCloseCoverage I lenient] (BC/BD).  Neither can be
    confirmed by any finite observation, even over structured
    implementations (BG03, BH06).  This file derives both from facts of
    another kind, each stated per input and per decision point, the form
    that code review, refinement proofs or vendor and configuration
    documentation can establish.

    - BI03: [Deployment]: version, configuration, input domain, size limit
      and close mode; [deploy d I] is [I] behind the limit and the close
      mode.
    - BI05: [ReadsAs D I choice]: on the domain [D], whatever [I] accepts it
      reads as the profile [choice x] reads that input, up to [req_sim], at
      the same boundary, and closes at least when that profile does.  The
      profile may depend on the input: one decision point may take
      different choices on different inputs.
    - BI04: [Bounded D choice b]: on [D], each of the 24 decision points
      takes the lenient choice only where [b] does.
    - BI02: [Contract D I b] := [ReadsAs] and [Bounded] for some choice
      function.  It is not a restatement of the two global facts:
      [reads_generic] derives the generic part from [ReadsAs] alone;
      [contract_accept] the acceptance bound from both;
      [bound_needed]: [ReadsAs] without the bound does not give
      [UpperRepresented] (the BH06 implementation [up u]);
      [reads_needed]: an acceptance bound without [ReadsAs] does not give
      the generic part.
    - BI06: [contract_confirmed]: a contract with bound [b] confirms
      [TraceCoverage I t] for every [t] above [b], with no observation;
      [contract_consistent]: every candidate the observations leave is
      below [b], so [contract_refuted]: an observation can refute a
      contract (decidably, [obs_leb]); [contract_upper_rep],
      [contract_sound_plus]: when the bound is at most the candidate, [I] is
      upper represented and every Confirmed verdict is sound.
      [deploy_contract]: a limit and a close mode keep a contract.
    - BI07: [BoundedOn G]: the bound for a group of decision points;
      [head_points], [body_points]: the decision points of the head and of
      the body; [bounded_compose]: bounds for groups that cover the 24
      points compose; [visible_module]: a module whose source is visible
      and refines a known profile on its points discharges its group.
    - BI08: [BoundaryAgree be q] and [AcceptBound be q] for a back end
      [be] (ReqFwd.v); [backend_contract]: together they make [be] read
      every accepted input exactly as [spec q] does.  [hap_boundary_agree]
      (every [q]) and [ngx_boundary_agree] (every [q] with
      [ngx_agree_profile q]) discharge the first half for the independent
      HAProxy and nginx models from their refinement theorems; the second
      half stays an external premise, refutable by one observation
      ([accept_bound_obs]).
    - BI09: [contract_weaken] (a larger bound), [contract_domain]
      (a smaller domain), [contract_new_version]: a new version or
      configuration whose choices are at most the old ones keeps the old
      evidence; [contract_invalidated]: one whose choices grow can lose it
      ([spec strict] to [spec lenient]: the bound [strict] and the
      confirmed coverage of [strict] are both lost). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun CloseExec ReqFwd HapReq NgxReq H1Infer Candidates
  ObsEquiv InferenceValidation InferResult Coverage ProfileEquiv CloseCoverage ParserSpace PrefixSufficient
  CoverDecomp BehaviourOrder Approximation BestApprox AcceptFilter ConstrainedSilence.
Import ListNotations.

(** ** BI03: the deployment *)

Record Deployment := mkDeployment {
  dep_version : nat;
  dep_config : list (bytes * bytes);
  dep_domain : bytes -> bool;
  dep_limit : option nat;   (** inputs longer than this are refused *)
  dep_close : bool          (** closes after every request *)
}.

Definition limit_wrap (lim : option nat) (I : parser) : parser := fun x =>
  match lim with
  | Some n => if n <? length x then OReject 431 else I x
  | None => I x
  end.

Definition close_wrap (b : bool) (I : parser) : parser := fun x =>
  match I x with
  | OAccept r rest c => OAccept r rest (b || c)
  | o => o
  end.

Definition deploy (d : Deployment) (I : parser) : parser := close_wrap (dep_close d) (limit_wrap (dep_limit d) I).

Definition all_inputs : bytes -> bool := fun _ => true.

(** ** BI05, BI04, BI02: the contract *)

Definition ReadsAs (D : bytes -> bool) (I : parser) (choice : bytes -> Profile) : Prop :=
  forall x r rest c, D x = true -> I x = OAccept r rest c ->
    exists r' c', spec (choice x) x = OAccept r' rest c' /\ req_sim r r' /\ (c' = true -> c = true).

Definition Bounded (D : bytes -> bool) (choice : bytes -> Profile) (b : Profile) : Prop :=
  forall x, D x = true -> forall i, i < 24 -> fld i (choice x) = true -> fld i b = true.

Definition Contract (D : bytes -> bool) (I : parser) (b : Profile) : Prop :=
  exists choice, ReadsAs D I choice /\ Bounded D choice b.

Lemma reads_accept D I f x : ReadsAs D I f -> D x = true -> acc (I x) = true -> facc (f x) x = true.
Proof.
  intros R Dx. unfold acc, facc. destruct (I x) as [r rest c| |] eqn:E; try discriminate. intros _.
  destruct (R x r rest c Dx E) as (r' & c' & E' & _). rewrite E'. reflexivity.
Qed.

Theorem contract_accept D I b x : Contract D I b -> D x = true -> acc (I x) = true -> facc b x = true.
Proof.
  intros (f & R & B) Dx A. apply (facc_mono (f x) b x (le_of_fld _ _ (B x Dx))). exact (reads_accept D I f x R Dx A).
Qed.

Theorem reads_generic I f : ReadsAs all_inputs I f -> SemanticCloseCoverage I lenient.
Proof.
  intros R x r rest c E. destruct (R x r rest c eq_refl E) as (r1 & c1 & E1 & S1 & C1).
  destruct (stricter_close_eq (f x) lenient x r1 rest c1 (profile_le_lenient _) E1) as (r2 & E2 & S2).
  exists r2, c1. split; [exact E2|split; [exact (req_sim_trans _ _ _ S1 S2)|exact C1]].
Qed.

Theorem contract_generic I b : Contract all_inputs I b -> SemanticCloseCoverage I lenient.
Proof. intros (f & R & _). exact (reads_generic I f R). Qed.

Theorem contract_accept_cov I b : Contract all_inputs I b -> AcceptCoverage I b.
Proof. intros K x. exact (contract_accept all_inputs I b x K eq_refl). Qed.

(** ** BI06: what a contract gives *)

Theorem contract_confirmed I b t : Contract all_inputs I b -> accept_le b t -> TraceCoverage I t.
Proof.
  intros K Le. apply trace_decomp. split.
  - apply semantic_close_iff_trace, (contract_generic I b K).
  - intros x A. exact (Le x (contract_accept_cov I b K x A)).
Qed.

Theorem contract_consistent I b q :
  Contract all_inputs I b -> Cand semA Hall (E_box (oracle_of I)) q -> accept_le q b.
Proof.
  intros K Hc. apply accept_le_iff_obs. intros k Hk Hq.
  rewrite (proj1 (cand_box _ q) Hc k Hk) in Hq. rewrite <- (probe_formula k b Hk).
  exact (contract_accept all_inputs I b (probe_at k) K eq_refl Hq).
Qed.

Corollary contract_refuted I b q :
  Cand semA Hall (E_box (oracle_of I)) q -> obs_leb q b = false -> ~ Contract all_inputs I b.
Proof.
  intros Hc E K. pose proof (proj2 (obs_leb_spec q b) (contract_consistent I b q K Hc)) as H. congruence.
Qed.

Theorem contract_upper_rep I b q :
  Contract all_inputs I b -> Cand semA Hall (E_box (oracle_of I)) q -> accept_le b q ->
  UpperRepresented I /\ acc_equiv b q.
Proof.
  intros K Hc Le. split.
  - exists q. split; [exact Hc|]. intros x A. exact (Le x (contract_accept_cov I b K x A)).
  - apply accept_le_antisym; [exact Le|exact (contract_consistent I b q K Hc)].
Qed.

Corollary contract_sound_plus I b q :
  Contract all_inputs I b -> Cand semA Hall (E_box (oracle_of I)) q -> accept_le b q -> SoundPlus I.
Proof.
  intros K Hc Le. apply (sound_plus_iff I (ex_intro _ q Hc)).
  split; [exact (contract_generic I b K)|exact (proj1 (contract_upper_rep I b q K Hc Le))].
Qed.

Theorem deploy_reads d D I f : ReadsAs D I f -> ReadsAs D (deploy d I) f.
Proof.
  intros R x r rest c Dx E. unfold deploy, close_wrap, limit_wrap in E.
  destruct (dep_limit d) as [n|].
  - destruct (n <? length x); [discriminate|].
    destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate. injection E as <- <- <-.
    destruct (R x r0 rest0 c0 Dx Ei) as (r' & c' & E' & S & C). exists r', c'.
    split; [exact E'|split; [exact S|intros H; rewrite (C H), orb_true_r; reflexivity]].
  - destruct (I x) as [r0 rest0 c0| |] eqn:Ei; try discriminate. injection E as <- <- <-.
    destruct (R x r0 rest0 c0 Dx Ei) as (r' & c' & E' & S & C). exists r', c'.
    split; [exact E'|split; [exact S|intros H; rewrite (C H), orb_true_r; reflexivity]].
Qed.

Corollary deploy_contract d D I b : Contract D I b -> Contract D (deploy d I) b.
Proof. intros (f & R & B). exists f. split; [exact (deploy_reads d D I f R)|exact B]. Qed.

(** ** Each half is needed *)

(** [ReadsAs] alone: the BH06 implementation reads every input as [lenient]
    or [strict] does, yet is not upper represented. *)
Theorem bound_needed :
  exists I f, ReadsAs all_inputs I f /\ Contract all_inputs I lenient /\ ~ UpperRepresented I.
Proof.
  set (u := umsg (list_len_sum ([] ++ probes))). pose proof (umsg_fresh []) as F. fold u in F.
  destruct (umsg_lenient (list_len_sum ([] ++ probes))) as (r & c & Lu). fold u in Lu.
  pose proof (umsg_strict (list_len_sum ([] ++ probes))) as Su. fold u in Su.
  set (f := fun x => if pre u x then lenient else strict).
  assert (R : ReadsAs all_inputs (up u) f).
  { intros x r0 rest c0 _ E. unfold up in E. unfold f. destruct (pre u x).
    - exists r0, c0. split; [exact E|split; [apply req_sim_refl|auto]].
    - destruct (pre x u); [discriminate|]. exists r0, c0. split; [exact E|split; [apply req_sim_refl|auto]]. }
  exists (up u), f. split; [exact R|split].
  - exists f. split; [exact R|]. intros x _ i Hi _. do 24 (destruct i as [|i]; [reflexivity|]). lia.
  - apply (up_not_upper u r c Lu Su). intros x Hx. apply F. exact Hx.
Qed.

Lemma semantic_close_boundary I f : SemanticCloseCoverage I f -> BoundaryCoverage I f.
Proof. intros H x r rest c E. destruct (H x r rest c E) as (r' & c' & E' & _). exists r', c'. exact E'. Qed.

(** An acceptance bound alone: Coverage.v's [shifted] accepts exactly what
    [lenient] accepts and leaves a different remainder. *)
Theorem reads_needed : exists I, AcceptCoverage I lenient /\ ~ SemanticCloseCoverage I lenient.
Proof.
  assert (Hx : facc lenient (probe_at 0) = true) by (vm_compute; reflexivity).
  assert (Hc : Covers lenient lenient).
  { apply (proj1 (proj2 (proj2 (proj2 (proj2 (profile_cover_iff lenient lenient)))))). apply accept_le_refl. }
  destruct (acceptance_cannot_decide_semantic lenient lenient (probe_at 0) Hc Hx) as (_ & I2 & _ & A2 & _ & N).
  exists I2. split.
  - intros x H. rewrite <- (A2 x). exact H.
  - intros S. apply N, semantic_close_boundary, S.
Qed.

(** ** BI07: modules *)

Definition BoundedOn (G : list nat) (D : bytes -> bool) (choice : bytes -> Profile) (b : Profile) : Prop :=
  forall x, D x = true -> forall i, In i G -> fld i (choice x) = true -> fld i b = true.

(** Request line, field section and target; framing, chunks, trailers and
    codings. *)
Definition head_points : list nat := [0; 1; 3; 4; 5; 6; 12; 13; 16; 18; 20; 22].
Definition body_points : list nat := [2; 7; 8; 9; 10; 11; 14; 15; 17; 19; 21; 23].

Lemma points_cover i : i < 24 -> In i head_points \/ In i body_points.
Proof. intros H. do 24 (destruct i as [|i]; [cbn; tauto|]). lia. Qed.

Theorem bounded_compose G1 G2 D f b :
  (forall i, i < 24 -> In i G1 \/ In i G2) -> BoundedOn G1 D f b -> BoundedOn G2 D f b -> Bounded D f b.
Proof.
  intros Cv B1 B2 x Dx i Hi. destruct (Cv i Hi) as [H|H]; [exact (B1 x Dx i H)|exact (B2 x Dx i H)].
Qed.

Corollary bounded_head_body D f b :
  BoundedOn head_points D f b -> BoundedOn body_points D f b -> Bounded D f b.
Proof. apply bounded_compose, points_cover. Qed.

Theorem visible_module G D f p b :
  (forall x, D x = true -> forall i, In i G -> fld i (f x) = fld i p) ->
  (forall i, In i G -> fld i p = true -> fld i b = true) -> BoundedOn G D f b.
Proof. intros E Le x Dx i Hi H. apply Le; [exact Hi|]. rewrite <- (E x Dx i Hi). exact H. Qed.

(** ** BI08: back ends *)

Definition BoundaryAgree (be : backend) (q : Profile) : Prop :=
  forall x m t b r rq r' c', be x = Some (m, t, b, r) -> Req q x rq r' c' ->
    req_method rq = m /\ req_target rq = t /\ req_body rq = b /\ r' = r.

Definition AcceptBound (be : backend) (q : Profile) : Prop :=
  forall x m t b r, be x = Some (m, t, b, r) -> exists rq r' c', Req q x rq r' c'.

Theorem backend_contract be q :
  BoundaryAgree be q -> AcceptBound be q -> forall x o, be x = Some o -> be_spec q x = Some o.
Proof.
  intros A B x [[[m t] b] r] H. destruct (B _ _ _ _ _ H) as (rq & r' & c' & HR).
  destruct (A _ _ _ _ _ _ _ _ H HR) as (Em & Et & Eb & ->).
  destruct (spec_complete q _ _ _ _ HR) as (rq2 & c2 & Es & (Sm & St & _ & _ & Sb & _)).
  unfold be_spec. rewrite Es. rewrite <- Sm, <- St, <- Sb, Em, Et, Eb. reflexivity.
Qed.

Theorem accept_bound_obs be q x o : AcceptBound be q -> be x = Some o -> facc q x = true.
Proof.
  intros B H. destruct o as [[[m t] b] r]. destruct (B _ _ _ _ _ H) as (rq & r' & c' & HR).
  destruct (spec_complete q _ _ _ _ HR) as (rq2 & c2 & Es & _). unfold facc. rewrite Es. reflexivity.
Qed.

Theorem hap_boundary_agree q : BoundaryAgree be_hap q.
Proof.
  intros x m t b r rq r' c' H HR. unfold be_hap in H.
  destruct (hap_req x) eqn:E; try discriminate. injection H; intros; subst.
  exact (hap_req_agree q x _ _ _ _ _ _ _ _ rq r' c' E HR).
Qed.

Theorem ngx_boundary_agree lim q : ngx_agree_profile q -> BoundaryAgree (be_ngx lim) q.
Proof.
  intros Hq x m t b r rq r' c' H HR. unfold be_ngx in H.
  destruct (ngx_req lim x) eqn:E; try discriminate. injection H; intros; subst.
  exact (ngx_req_agree lim q x _ _ _ _ _ _ _ rq r' c' Hq E HR).
Qed.

Corollary hap_contract q : AcceptBound be_hap q -> forall x o, be_hap x = Some o -> be_spec q x = Some o.
Proof. apply backend_contract, hap_boundary_agree. Qed.

Corollary ngx_contract lim q :
  ngx_agree_profile q -> AcceptBound (be_ngx lim) q -> forall x o, be_ngx lim x = Some o -> be_spec q x = Some o.
Proof. intros Hq. apply backend_contract, ngx_boundary_agree, Hq. Qed.

(** ** BI09: versions and configurations *)

Theorem contract_weaken D I b b' :
  (forall i, i < 24 -> fld i b = true -> fld i b' = true) -> Contract D I b -> Contract D I b'.
Proof. intros Le (f & R & B). exists f. split; [exact R|]. intros x Dx i Hi H. exact (Le i Hi (B x Dx i Hi H)). Qed.

Theorem contract_domain D D' I b :
  (forall x, D' x = true -> D x = true) -> Contract D I b -> Contract D' I b.
Proof.
  intros S (f & R & B). exists f. split.
  - intros x r rest c Dx E. exact (R x r rest c (S x Dx) E).
  - intros x Dx. exact (B x (S x Dx)).
Qed.

Theorem contract_new_version D I' f f' b :
  ReadsAs D I' f' -> (forall x, D x = true -> forall i, i < 24 -> fld i (f' x) = true -> fld i (f x) = true) ->
  Bounded D f b -> Contract D I' b.
Proof. intros R Le B. exists f'. split; [exact R|]. intros x Dx i Hi H. exact (B x Dx i Hi (Le x Dx i Hi H)). Qed.

Theorem contract_invalidated :
  Contract all_inputs (spec strict) strict /\ ~ Contract all_inputs (spec lenient) strict /\
  TraceCoverage (spec strict) strict /\ ~ TraceCoverage (spec lenient) strict.
Proof.
  assert (K : Contract all_inputs (spec strict) strict).
  { exists (fun _ => strict). split; [|intros x _ i _ H; exact H].
    intros x r rest c _ E. exists r, c. split; [exact E|split; [apply req_sim_refl|auto]]. }
  split; [exact K|split; [|split; [exact (contract_confirmed _ _ _ K (accept_le_refl strict))|]]].
  - intros K'. pose proof (contract_accept all_inputs (spec lenient) strict jreq K' eq_refl lenient_jreq) as H.
    rewrite strict_jreq in H. discriminate.
  - intros T. apply (proj1 (trace_decomp _ _)) in T as [_ A].
    pose proof (A jreq lenient_jreq) as H. rewrite strict_jreq in H. discriminate.
Qed.
