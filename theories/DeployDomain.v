(** * Deployment domains: structure, and analysis versus filtering (BK02, BK03)

    - BK02 [gate_stable_iff]: given a stable [I], [gate D I] is stable
      exactly when [D] meets [GateAccept], [GateRefuse] and [GateStatus];
      [gate_wfplus]: with [GatePrefix] it keeps [WellFormedPlus];
      [gate_contract]: it keeps any contract; [msg_domain_wfplus]: a
      domain decided on the request read keeps every structural property;
      [gate_not_stable]: a domain decided on the raw buffer does not.
    - BK03 [Filters]: the program refuses every input outside [D];
      [filter_lift]: a contract on [D] and a filter give the contract on
      all inputs; [deploy_filter_contract]: the same for a deployment
      without a gate; [run_dep_filters]: [run_dep] filters by
      construction; [analysis_not_runtime]: a contract on the analysis
      domain alone does not give the deployment's contract. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Coverage ParserSpace PrefixSufficient SpRun CloseCoverage ImplContract
  ContractEvidence H1Infer.
Import ListNotations.

(** ** BK02: [gate D] and the structure of a parser *)

Section Gate.
  Variables (D : bytes -> bool) (I : parser).

  (** What stability of [gate D I] needs of [D], given stability of [I]. *)
  Definition GateAccept : Prop :=
    forall x y r rest c, I x = OAccept r rest c -> D x = true -> D (x ++ y) = true.
  Definition GateRefuse : Prop :=
    forall x y, D x = false -> D (x ++ y) = true -> I (x ++ y) = OReject 400.
  Definition GateStatus : Prop :=
    forall x y s, I x = OReject s -> D x = true -> D (x ++ y) = false -> s = 400.
  (** and what the consumed-prefix property needs. *)
  Definition GatePrefix : Prop :=
    forall x r rest c u, I x = OAccept r rest c -> x = u ++ rest -> D x = true -> D u = true.

  Theorem gate_stable_iff : Stable I -> (Stable (gate D I) <-> GateAccept /\ GateRefuse /\ GateStatus).
  Proof.
    intros [SA SR]. split.
    - intros [GA GR]. split; [|split].
      + intros x y r rest c E Dx. assert (G : gate D I x = OAccept r rest c) by (unfold gate; rewrite Dx; exact E).
        pose proof (GA _ y _ _ _ G) as G'. unfold gate in G'. destruct (D (x ++ y)); [reflexivity|discriminate].
      + intros x y Dx Dxy. assert (G : gate D I x = OReject 400) by (unfold gate; rewrite Dx; reflexivity).
        pose proof (GR _ y _ G) as G'. unfold gate in G'. rewrite Dxy in G'. exact G'.
      + intros x y s E Dx Dxy. assert (G : gate D I x = OReject s) by (unfold gate; rewrite Dx; exact E).
        pose proof (GR _ y _ G) as G'. unfold gate in G'. rewrite Dxy in G'. injection G' as ->. reflexivity.
    - intros (GA & GR & GS). split.
      + intros x y r rest c G. unfold gate in G |- *. destruct (D x) eqn:Dx; [|discriminate].
        rewrite (GA x y r rest c G Dx). exact (SA _ _ _ _ _ G).
      + intros x y s G. unfold gate in G |- *. destruct (D x) eqn:Dx.
        * destruct (D (x ++ y)) eqn:Dxy; [exact (SR _ _ _ G)|]. rewrite (GS x y s G Dx Dxy). reflexivity.
        * injection G as <-. destruct (D (x ++ y)) eqn:Dxy; [exact (GR x y Dx Dxy)|reflexivity].
  Qed.

  Theorem gate_wfplus : WellFormedPlus I -> GateAccept -> GateRefuse -> GateStatus -> GatePrefix ->
    WellFormedPlus (gate D I).
  Proof.
    intros [(Su & Pr & St) Cp] GA GR GS GP. split; [split; [|split]|].
    - intros x r rest c G. unfold gate in G. destruct (D x); [exact (Su _ _ _ _ G)|discriminate].
    - intros x r rest c G. unfold gate in G. destruct (D x); [exact (Pr _ _ _ _ G)|discriminate].
    - apply (proj2 (gate_stable_iff St)). auto.
    - intros x r rest c u G Hx. unfold gate in G |- *. destruct (D x) eqn:Dx; [|discriminate].
      rewrite (GP x r rest c u G Hx Dx). exact (Cp _ _ _ _ _ G Hx).
  Qed.

  (** The contract: what [gate D I] accepts, [I] accepts. *)
  Theorem gate_contract E b : Contract E I b -> Contract E (gate D I) b.
  Proof.
    intros (f & R & B). exists f. split; [|exact B].
    intros x r rest c Ex G. unfold gate in G. destruct (D x); [exact (R _ _ _ _ Ex G)|discriminate].
  Qed.
End Gate.

(** A domain decided on the request read (a method allow-list, a target
    prefix, ...) keeps every structural property. *)
Definition msg_domain (P : request -> bool) (I : parser) : bytes -> bool := fun x =>
  match I x with OAccept r _ _ => P r | _ => true end.

Theorem msg_domain_wfplus P I : WellFormedPlus I -> WellFormedPlus (gate (msg_domain P I) I).
Proof.
  intros W. pose proof W as [(Su & Pr & [SA SR]) Cp]. apply gate_wfplus; [exact W|..].
  - intros x y r rest c E Dx. unfold msg_domain in *. rewrite E in Dx. rewrite (SA _ y _ _ _ E). exact Dx.
  - intros x y Dx Dxy. unfold msg_domain in *. destruct (I x) as [r rest c| |] eqn:E; try discriminate.
    rewrite (SA _ y _ _ _ E) in Dxy. rewrite Dx in Dxy. discriminate.
  - intros x y s E _ Dxy. unfold msg_domain in Dxy. rewrite (SR _ y _ E) in Dxy. discriminate.
  - intros x r rest c u E Hx Dx. unfold msg_domain in *. rewrite E in Dx. rewrite (Cp _ _ _ _ _ E Hx). exact Dx.
Qed.

(** A domain decided on the raw buffer does not: a length bound breaks
    accept stability, and its complement breaks refusal stability. *)
Theorem gate_not_stable :
  ~ Stable (gate (fun x => length x <=? length (probe_at 0)) (spec lenient)) /\
  ~ Stable (gate (fun x => length (probe_at 0) <=? length x) (spec lenient)).
Proof.
  destruct (spec lenient (probe_at 0)) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate..].
  split.
  - intros [SA _].
    assert (A : gate (fun x => length x <=? length (probe_at 0)) (spec lenient) (probe_at 0) = OAccept r rest c)
      by (unfold gate; rewrite Nat.leb_refl; exact E).
    pose proof (SA _ [x41] _ _ _ A) as B. unfold gate in B. rewrite length_app in B. cbn [length] in B.
    replace (length (probe_at 0) + 1 <=? length (probe_at 0)) with false in B by (symmetry; apply Nat.leb_gt; lia).
    discriminate.
  - intros [_ SR].
    assert (A : gate (fun x => length (probe_at 0) <=? length x) (spec lenient) [] = OReject 400) by reflexivity.
    pose proof (SR _ (probe_at 0) _ A) as B. unfold gate in B. cbn [app] in B. rewrite Nat.leb_refl, E in B.
    discriminate.
Qed.

(** ** BK03: the domain of an analysis, and a filter at run time *)

(** [Contract D I b] is a statement about inputs in [D] only: it says
    nothing about what [I] does elsewhere.  [Filters D I] is a property
    of the program: it refuses every input outside [D]. *)
Definition Filters (D : bytes -> bool) (I : parser) : Prop := forall x, D x = false -> exists s, I x = OReject s.

Theorem filter_lift D I b : Contract D I b -> Filters D I -> Contract all_inputs I b.
Proof.
  intros (f & R & B) F. exists (fun x => if D x then f x else strict). split.
  - intros x r rest c _ E. destruct (D x) eqn:Dx; [exact (R x r rest c Dx E)|].
    destruct (F x Dx) as [s Es]. rewrite Es in E. discriminate.
  - intros x _ i Hi H. destruct (D x) eqn:Dx; [exact (B x Dx i Hi H)|].
    do 24 (destruct i as [|i]; [discriminate H|]). lia.
Qed.

Theorem gate_filters D I : Filters D (gate D I).
Proof. intros x Dx. exists 400. unfold gate. rewrite Dx. reflexivity. Qed.

(** The analysis domain alone does not give the deployment's contract: on
    the one input outside [D], this parser drops the field section. *)
Definition dom_probe : bytes -> bool := fun x => negb (bytes_eqb x (probe_at 0)).
Definition leaky : parser := fun x => if dom_probe x then spec lenient x else drop_fields (spec lenient) x.

Theorem analysis_not_runtime : Contract dom_probe leaky lenient /\ ~ Contract all_inputs leaky lenient /\ ~ Filters dom_probe leaky.
Proof.
  split; [|split].
  - exists (fun _ => lenient). split; [|intros x _ i _ H; exact H].
    intros x r rest c Dx E. unfold leaky in E. rewrite Dx in E. exists r, c. split; [exact E|split; [apply req_sim_refl|auto]].
  - intros K. apply contract_iff_semantic in K.
    destruct (spec lenient (probe_at 0)) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate..].
    assert (Ef : req_fields r <> []) by (vm_compute in E; injection E as <- _ _; discriminate).
    assert (D : leaky (probe_at 0) =
                OAccept (mkRequest (req_method r) (req_target r) (req_version r) [] (req_body r) (req_trailers r)) rest c)
      by (unfold leaky, dom_probe, drop_fields; rewrite (proj2 (bytes_eqb_eq _ _) eq_refl); cbn [negb]; rewrite E; reflexivity).
    destruct (K _ _ _ _ D) as (r' & c' & E' & (_ & _ & _ & F & _) & _). rewrite E in E'.
    injection E' as <- _. cbn [req_fields] in F. destruct (req_fields r) eqn:Er; [exact (Ef eq_refl)|]. inversion F.
  - intros F. destruct (F (probe_at 0)) as [s Es]; [unfold dom_probe; rewrite (proj2 (bytes_eqb_eq _ _) eq_refl); reflexivity|].
    unfold leaky, dom_probe, drop_fields in Es. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in Es. cbn [negb] in Es.
    destruct (spec lenient (probe_at 0)) eqn:E; [discriminate|vm_compute in E; discriminate..].
Qed.

(** A deployment without a gate: the contract on its domain transfers to
    what it runs only with separate evidence that it filters. *)
Theorem deploy_filter_contract d I b :
  Contract (dep_domain d) I b -> Filters (dep_domain d) (deploy d I) -> Contract all_inputs (deploy d I) b.
Proof.
  intros (f & R & B) F. apply (filter_lift _ _ _ (ex_intro _ f (conj (deploy_reads d _ _ _ R) B)) F).
Qed.

(** [run_dep] filters by construction. *)
Theorem run_dep_filters M d : Filters (dep_domain d) (run_dep M d).
Proof.
  intros x Dx. unfold run_dep, deploy, close_wrap, limit_wrap, gate. rewrite Dx.
  destruct (dep_limit d) as [n|]; [destruct (n <? length x)|]; eexists; reflexivity.
Qed.
