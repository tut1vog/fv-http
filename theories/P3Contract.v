(** * P3-II-C (P332, P337-P340): stateful implementation contracts and incremental refinement

    [P3Stable] separates output, successor and future preservation
    (P333-P336).  Here the implementation contract between a stateful
    implementation [P] and a reference [Q] is stated, lifted to
    incremental observation, related to the structured order of Profile
    v2 and checked to be conservative on the v1/v2 embeddings.

    - P332 [SImplContract P Q]: complete-input refinement up to [TLe]
      ([P3RefineH.ObsLeBy TLe], the level at which P3-II-A keeps v2's
      refinement), together with the weakened stability [FStable],
      [PFStable] of [P3Stable] on every live state of the implementation.
      The reference needs no condition.
    - P337 [VTLe]: [TLe] on views (no rest); [tle_vtle].  [tle_inc_lift]:
      [ObsLeBy TLe P Q] and [FStable] on the live states of [P] give
      inclusion of incremental observations up to [VTLe], on every
      segmentation; [scontract_inc]: so does [SImplContract].
    - P338 [sle_tle]: on readers that make progress, [StructOrder.SLe I M]
      is exactly [ObsLeBy TLe] between the embeddings.
    - P339 [fstable_embedded]: for an embedded reader [FStable] at its one
      state is [ParserSpace.Stable]; [contract_scontract],
      [ext_contract_scontract]: the v1 and v2 contracts of a stable reader
      are [SImplContract]s with the embedded reference.
    - P340 [P3ContractBaseline], [p3_iic_baseline].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ImplContract ResidualDomain
  ParserSpace PrefixSufficient StreamRealize ExtContract StructOrder INVCore P3Core P3Embed P3Refine P3RefineH
  P3Inc P3Stable.
Import ListNotations.

(** ** P332 *)
Definition SImplContract (P Q : HP3) : Prop :=
  ObsLeBy TLe P Q /\ forall s, Live hcont P s -> FStable P s /\ PFStable P s.

(** ** P337: [TLe] on views *)
Definition vacc (v : view) : bool := match v with VAcc _ _ => true | _ => false end.

Inductive VTLe : list view -> list view -> Prop :=
| VTRefuse v v' vs' : vacc v = false -> VTLe [v] (v' :: vs')
| VTClose r r' c' vs' : req_sim r r' -> VTLe [VAcc r true] (VAcc r' c' :: vs')
| VTCont r r' vs vs' : req_sim r r' -> VTLe vs vs' -> VTLe (VAcc r false :: vs) (VAcc r' false :: vs').

Lemma tle_vtle os os' : TLe os os' -> VTLe (map vw os) (map vw os').
Proof.
  induction 1 as [o o' os' A|r rest r' c' os' S|r rest r' os os' S _ IH]; cbn.
  - apply VTRefuse. destruct o; cbn in *; [discriminate|reflexivity|reflexivity].
  - exact (VTClose r r' c' _ S).
  - exact (VTCont r r' _ _ S IH).
Qed.

Theorem tle_inc_lift P Q : (forall s, Live hcont P s -> FStable P s) -> ObsLeBy TLe P Q ->
  forall xs vs, IObs P xs vs -> exists ws, IObs Q xs ws /\ VTLe vs ws.
Proof.
  intros F L xs vs H. destruct (fstable_inc_sound P xs vs F H) as (os & O & ->).
  destruct (L _ _ O) as (os' & O' & T). exists (map vw os'). split; [|exact (tle_vtle _ _ T)].
  apply inc_complete. exists os'. split; [exact O'|reflexivity].
Qed.

Theorem scontract_inc P Q : SImplContract P Q ->
  forall xs vs, IObs P xs vs -> exists ws, IObs Q xs ws /\ VTLe vs ws.
Proof. intros (L & F). apply tle_inc_lift; [intros s Ls; exact (proj1 (F s Ls))|exact L]. Qed.

(** ** P338: the structured order of Profile v2 *)
Theorem sle_tle I M : Progress I -> Progress M ->
  SLe I M <-> ObsLeBy TLe (of_parser I) (of_parser M).
Proof.
  intros PI PM. split.
  - intros S x os H. apply of_parser_obs in H.
    destruct (srefine_conn I M S PM x os H) as (os' & C & T).
    exists os'. split; [apply of_parser_obs; exact C|exact T].
  - intros L x r rest c E. destruct (conn_total I PI x) as (os & C).
    destruct (conn_head _ _ _ C) as (t & Et). rewrite E in Et.
    destruct (L x os (proj2 (of_parser_obs I x os) C)) as (os' & C' & T). apply of_parser_obs in C'.
    destruct (conn_head _ _ _ C') as (t' & ->). subst os.
    inversion T as [o o' os1 A|r1 rest1 r' c' os1 S|r1 rest1 r' os1 os1' S _]; subst.
    + discriminate A.
    + exists r', c'. split; [unfold rel_of; symmetry; assumption|split; [exact S|intros _; reflexivity]].
    + exists r', false. split; [unfold rel_of; symmetry; assumption|split; [exact S|intros D; discriminate D]].
Qed.

(** ** P339: conservativity on the embeddings *)
Theorem fstable_embedded M : FStable (of_parser M) tt <-> Stable M.
Proof.
  split.
  - intros (Fa & Fc & Fr). split.
    + intros x y r rest c E. destruct c.
      * destruct (Fc x y r rest tt E) as ([] & E'). exact E'.
      * destruct (Fa x y r rest tt E) as ([] & E' & _). exact E'.
    + intros x y k E. destruct (Fr x y k tt E) as ([] & E'). exact E'.
  - intros S. apply sstable_fstable. destruct (stable_istable M S) as (Sa & Sr). split.
    + intros x z r rest c [] E. exact (Sa tt x z r rest c tt E).
    + intros x z k [] E. exact (Sr tt x z k tt E).
Qed.

Lemma stable_fstable_all M : Stable M ->
  forall s, Live hcont (of_parser M) s -> FStable (of_parser M) s /\ PFStable (of_parser M) s.
Proof. intros S. exact (istable_live_fstable (of_parser M) (stable_istable M S)). Qed.

Theorem contract_scontract I b : Stable I -> Contract all_inputs I b -> SImplContract (of_parser I) (iota1 b).
Proof. intros S K. exact (conj (contract_tle I b K) (stable_fstable_all I S)). Qed.

Theorem ext_contract_scontract D S Mr I b : Stable I -> WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr ->
  ExtContract D S Mr I b -> SImplContract (of_parser I) (iota2 b D S Mr).
Proof. intros St W C K. exact (conj (ext_contract_tle D S Mr I b W C K) (stable_fstable_all I St)). Qed.

Theorem scontract_embedded_stable M Q : SImplContract (of_parser M) Q -> Stable M.
Proof.
  intros (_ & F). apply fstable_embedded. apply (F tt). apply (RInit _ _ _ _ tt). cbn. constructor.
Qed.

(** ** P340: summary *)
Definition P3ContractBaseline : Prop :=
  (* P3-F02 *)
  (forall P s M, GraphOf P s M -> OutputDet P s) /\
  (GraphOf stuck tt refuse_all /\ ~ Total stuck tt) /\
  (GraphOf fork 0 (fun x => OAccept r0 x false) /\ ~ NextDet fork 0 /\ ~ FutureDet fork 0) /\
  (forall P s, NextDet P s -> FutureDet P s) /\
  (FutureDet twins 0 /\ ~ NextDet twins 0) /\
  (NextDet twoout 0 /\ ~ OutputDet twoout 0) /\
  (* P334-P336 *)
  (forall P s, SStable P s -> FStable P s /\ PFStable P s) /\
  (forall P, IStable P <-> forall s, SStable P s) /\
  (forall P, (forall s, Live hcont P s -> FStable P s) -> forall xs vs, IObs P xs vs <-> VObs P (concat xs) vs) /\
  (forall P, (forall s, Live hcont P s -> PFStable P s) -> forall xs vs, IPObs P xs vs -> VPObs P (concat xs) vs) /\
  ((forall s, FStable drift s) /\ ~ IStable drift /\ (forall xs vs, IObs drift xs vs <-> VObs drift (concat xs) vs)) /\
  ((forall s, OStable early_read s) /\ GraphOf early_read 0 (fun x => OAccept r0 x false) /\
   IObs early_read [[x00]] [VAcc r0 false; VRej 400] /\ ~ VObs early_read [x00] [VAcc r0 false; VRej 400]) /\
  (* P332, P337 *)
  (forall P Q, SImplContract P Q -> forall xs vs, IObs P xs vs -> exists ws, IObs Q xs ws /\ VTLe vs ws) /\
  (* P338 *)
  (forall I M, Progress I -> Progress M -> SLe I M <-> ObsLeBy TLe (of_parser I) (of_parser M)) /\
  (* P339 *)
  (forall M, FStable (of_parser M) tt <-> Stable M) /\
  (forall I b, Stable I -> Contract all_inputs I b -> SImplContract (of_parser I) (iota1 b)) /\
  (forall D S Mr I b, Stable I -> WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr ->
     ExtContract D S Mr I b -> SImplContract (of_parser I) (iota2 b D S Mr)) /\
  (forall M Q, SImplContract (of_parser M) Q -> Stable M).

Theorem p3_iic_baseline : P3ContractBaseline.
Proof.
  split; [exact graph_outputdet|]. split; [exact graph_not_total|].
  split; [exact graph_not_nextdet_futuredet|]. split; [exact nextdet_futuredet|].
  split; [exact futuredet_not_nextdet|]. split; [exact nextdet_not_outputdet|].
  split; [intros P s H; exact (conj (sstable_fstable P s H) (sstable_pfstable P s H))|].
  split; [exact istable_sstable|].
  split; [intros P F xs vs; exact (fstable_inc_iff P xs vs F)|].
  split; [intros P F xs vs; exact (pfstable_inc_psound P xs vs F)|].
  split; [destruct fstable_not_sstable as (A & _ & B & C); exact (conj A (conj B C))|].
  split; [destruct ostable_not_sound as (A & _ & B & C & D); exact (conj A (conj B (conj C D)))|].
  split; [exact scontract_inc|]. split; [exact sle_tle|]. split; [exact fstable_embedded|].
  split; [exact contract_scontract|]. split; [exact ext_contract_scontract|]. exact scontract_embedded_stable.
Qed.
