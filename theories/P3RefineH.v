(** * P3-II-A HTTP instance (P318, P320): refinement of embedded v1/v2 profiles

    - P318 [obsLe_reader]: between embedded readers that make progress,
      [ObsLe] is pointwise equality of the readers, so it is too fine to
      carry Profile v2's own refinements; [contract_not_obsLe]: a v1
      contract (the refuse-all reader under [lenient]) does not give
      [ObsLe].  [ObsLeBy]: inclusion up to a relation on traces;
      [tle_refl_run], [tle_trans], [obsLeBy_tle_refl], [obsLeBy_tle_trans]:
      [TLe] is a preorder on the observations of every HTTP profile;
      [obsLe_tle]: [ObsLe] implies [ObsLeBy TLe]; [contract_tle],
      [ext_contract_tle]: v1 and v2 contracts give [ObsLeBy TLe], the
      level at which v2's refinements are kept.  [of_parser_det],
      [of_parser_extendable]: an embedded reader is deterministic and,
      when it makes progress, every prefix observation extends, so for
      embedded readers event simulation, prefix inclusion and complete
      inclusion coincide ([embedded_refine_iff]).
    - P320 [P3Refinement], [P3RefineEmbed], [p3_iia_baseline]: the
      unified entry.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ImplContract Prefix ResidualDomain
  ParserSpace PrefixSufficient StreamRealize ExtContract INVCore INVEvent P3Core P3Embed P3Refine.
Import ListNotations.

(** ** P318: [ObsLe] between embedded readers *)
Theorem obsLe_reader M M' : Progress M -> Progress M' ->
  ObsLe hcont (of_parser M) (of_parser M') <-> forall x, M x = M' x.
Proof.
  intros P P'. split.
  - intros H. apply obseq_reader; [exact P|exact P'|]. intros x os. split; [apply H|].
    intros O. apply of_parser_obs in O as O'. destruct (conn_total M P x) as (os1 & C1).
    assert (C2 : Conn M' x os1) by (apply of_parser_obs, H, of_parser_obs; exact C1).
    rewrite (conn_det M' x os os1 O' C2). apply of_parser_obs. exact C1.
  - intros E x os O. apply (of_parser_ext M M' E). exact O.
Qed.

Theorem contract_not_obsLe : Contract all_inputs refuse_all lenient /\ ~ ObsLe hcont (of_parser refuse_all) (iota1 lenient).
Proof.
  split.
  - exists (fun _ => lenient). split; [intros x r rest c _ E; discriminate E|intros x _ i _ F; exact F].
  - intros H. assert (O : Obs hcont (of_parser refuse_all) w1 [OReject 503]) by (apply of_parser_obs; exact (CEnd refuse_all w1 eq_refl)).
    apply H, of_parser_obs in O. destruct (conn_head _ _ _ O) as (t & Et). injection Et as Ew _.
    destruct w1_accept as (r & E). rewrite E in Ew. discriminate.
Qed.

(** ** P318: inclusion up to [TLe] *)
Definition ObsLeBy (T : list outcome -> list outcome -> Prop) (P Q : HP3) : Prop :=
  forall x os, Obs hcont P x os -> exists os', Obs hcont Q x os' /\ T os os'.

Lemma tle_refl_run (P : HP3) s x os : Run hcont P s x os -> TLe os os.
Proof.
  induction 1 as [s x o s' _ C|s x o y s' os _ C _ IH].
  - destruct o as [r rest [|]| |]; cbn in C; try discriminate.
    + apply TLClose. apply req_sim_refl.
    + apply TLRefuse. reflexivity.
    + apply TLRefuse. reflexivity.
  - destruct (hcont_some _ _ C) as (r & ->). apply TLCont; [apply req_sim_refl|exact IH].
Qed.

Theorem tle_trans os1 os2 os3 : TLe os1 os2 -> TLe os2 os3 -> TLe os1 os3.
Proof.
  intros H. revert os3. induction H as [o o' os' A|r rest r' c' os' S|r rest r' os os' S _ IH]; intros os3 H2.
  - inversion H2; subst; apply TLRefuse; exact A.
  - inversion H2 as [o1 o1' os1 A1|r1 rest1 r1' c1 os1 S1|r1 rest1 r1' os1 os1' S1 _]; subst.
    + discriminate A1.
    + apply TLClose. exact (req_sim_trans _ _ _ S S1).
    + apply TLClose. exact (req_sim_trans _ _ _ S S1).
  - inversion H2 as [o1 o1' os1 A1|r1 rest1 r1' c1 os1 S1|r1 rest1 r1' os1 os1' S1 T1]; subst;
      [discriminate A1|apply TLCont; [exact (req_sim_trans _ _ _ S S1)|exact (IH _ T1)]].
Qed.

Theorem obsLeBy_tle_refl P : ObsLeBy TLe P P.
Proof. intros x os O. exists os. split; [exact O|]. destruct O as (s & _ & R). exact (tle_refl_run P s x os R). Qed.

Theorem obsLeBy_tle_trans P Q U : ObsLeBy TLe P Q -> ObsLeBy TLe Q U -> ObsLeBy TLe P U.
Proof.
  intros H1 H2 x os O. destruct (H1 x os O) as (os1 & O1 & T1). destruct (H2 x os1 O1) as (os2 & O2 & T2).
  exists os2. split; [exact O2|exact (tle_trans _ _ _ T1 T2)].
Qed.

Theorem obsLe_tle P Q : ObsLe hcont P Q -> ObsLeBy TLe P Q.
Proof.
  intros H x os O. exists os. split; [exact (H x os O)|]. destruct O as (s & _ & R). exact (tle_refl_run P s x os R).
Qed.

Theorem contract_tle I b : Contract all_inputs I b -> ObsLeBy TLe (of_parser I) (iota1 b).
Proof. intros K. exact (contract_conn I b K). Qed.

Theorem ext_contract_tle D S Mr I b : WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr ->
  ExtContract D S Mr I b -> ObsLeBy TLe (of_parser I) (iota2 b D S Mr).
Proof. intros W C K. exact (ext_contract_conn D S Mr I b W C K). Qed.

(** ** P318: simulation, prefix and complete inclusion on embedded readers *)
Theorem of_parser_det M : Det (of_parser M).
Proof. split; [intros [] [] _ _; reflexivity|intros [] x o [] [] _ _; reflexivity]. Qed.

Lemma prun_conn M s x os : Progress M -> PRun hcont (of_parser M) s x os -> exists os', Conn M x (os ++ os').
Proof.
  intros P. induction 1 as [s x|s x o s' St C|s x o y s' os St C _ IH].
  - destruct (conn_total M P x) as (os' & H). exists os'. exact H.
  - exists []. cbn in St. subst o. exact (CEnd M x C).
  - destruct IH as (os' & H). exists os'. cbn in St. subst o. exact (CCont M x y (os ++ os') C H).
Qed.

Theorem of_parser_extendable M : Progress M -> Extendable hcont (of_parser M).
Proof.
  intros P x os (s & _ & R). destruct (prun_conn M s x os P R) as (os' & H). exists os'. apply of_parser_obs. exact H.
Qed.

Theorem embedded_refine_iff M M' : Progress M -> Progress M' ->
  ((exists Rel, VisSim hcont (of_parser M) (of_parser M') Rel) <-> PObsLe hcont (of_parser M) (of_parser M')) /\
  (PObsLe hcont (of_parser M) (of_parser M') <-> ObsLe hcont (of_parser M) (of_parser M')) /\
  (ObsLe hcont (of_parser M) (of_parser M') <-> forall x, M x = M' x).
Proof.
  intros P P'. split; [apply vissim_iff_det; apply of_parser_det|].
  split; [apply pobsLe_iff; apply of_parser_extendable; exact P|exact (obsLe_reader M M' P P')].
Qed.

(** ** P320: the unified entry *)

Definition P3Refinement : Prop :=
  (forall (In Out : Type) (cont : Out -> option In) (P Q : @SP In Out),
     ObsLe cont P Q /\ ObsLe cont Q P <-> ObsEq cont P Q) /\
  (forall (In Out : Type) (cont : Out -> option In) (P Q U : @SP In Out),
     ObsLe cont P Q -> ObsLe cont Q U -> ObsLe cont P U) /\
  (forall (In Out : Type) (cont : Out -> option In) (P Q : @SP In Out), PObsLe cont P Q -> ObsLe cont P Q) /\
  (forall (In Out : Type) (cont : Out -> option In) (P Q : @SP In Out),
     Extendable cont P -> ObsLe cont P Q -> PObsLe cont P Q) /\
  (forall (In Out : Type) (cont : Out -> option In) (P Q : @SP In Out) Rel,
     VisSim cont P Q Rel -> PObsLe cont P Q) /\
  (forall (In Out : Type) (cont : Out -> option In) (P Q : @SP In Out),
     Det Q -> (exists Rel, VisSim cont P Q Rel) <-> PObsLe cont P Q) /\
  ~ ObsLe end_all (says true) (says false) /\
  ~ PObsLe go (says true) (says false) /\ ObsLe go (says true) (says false) /\
  (ObsLe zcont late early /\ forall Rel, ~ VisSim zcont late early Rel).

Definition P3RefineEmbed : Prop :=
  (forall M M', Progress M -> Progress M' -> ObsLe hcont (of_parser M) (of_parser M') <-> forall x, M x = M' x) /\
  (Contract all_inputs refuse_all lenient /\ ~ ObsLe hcont (of_parser refuse_all) (iota1 lenient)) /\
  (forall P Q, ObsLe hcont P Q -> ObsLeBy TLe P Q) /\
  (forall P Q U, ObsLeBy TLe P Q -> ObsLeBy TLe Q U -> ObsLeBy TLe P U) /\
  (forall D S Mr I b, WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr ->
     ExtContract D S Mr I b -> ObsLeBy TLe (of_parser I) (iota2 b D S Mr)).

Theorem p3_refinement_baseline : P3Refinement.
Proof.
  split; [intros In Out cont P Q; apply obsLe_antisym|].
  split; [intros In Out cont P Q U; apply obsLe_trans|].
  split; [intros In Out cont P Q; apply pobsLe_obsLe|].
  split; [intros In Out cont P Q; apply obsLe_pobsLe|].
  split; [intros In Out cont P Q Rel; apply vissim_pobsLe|].
  split; [intros In Out cont P Q; apply vissim_iff_det|].
  destruct fwdsim_not_obsLe as (_ & _ & _ & N1). destruct obsLe_not_pobsLe as (L2 & _ & _ & N2).
  split; [exact N1|split; [exact N2|split; [exact L2|exact obsLe_not_vissim]]].
Qed.

Theorem p3_refine_embed_baseline : P3RefineEmbed.
Proof.
  split; [exact obsLe_reader|]. split; [exact contract_not_obsLe|].
  split; [exact obsLe_tle|]. split; [exact obsLeBy_tle_trans|]. exact ext_contract_tle.
Qed.

Theorem p3_iia_baseline : P3Refinement /\ P3RefineEmbed.
Proof. exact (conj p3_refinement_baseline p3_refine_embed_baseline). Qed.
