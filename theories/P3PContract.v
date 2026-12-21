(** * P3-F03: does the stateful implementation contract carry prefix refinement?

    [P3Contract.SImplContract P Q] is complete-input refinement up to
    [TLe] together with [FStable] and [PFStable] on the live states of
    [P]; [P3Contract.scontract_inc] lifts it to complete incremental
    observations.  [PFStable] makes the prefix observations of one object
    independent of the segmentation; it says nothing about how the prefix
    observations of [P] relate to those of [Q].  The three possibilities
    the review asks about:

    1. The contract alone does not suffice: [spin] accepts forever and
       never completes a run, so it has no complete observation, refines
       anything on complete inputs and is stable; its incremental prefix
       observation "accept" is below no prefix observation of the reader
       that refuses everything ([scontract_not_prefix]).
    2. With extendability of the implementation ([P3Refine.Extendable]:
       every prefix observation extends to a complete one) it suffices
       ([scontract_prefix]); embedded readers that make progress are
       extendable ([P3RefineH.of_parser_extendable]), so the v1/v2
       contracts of stable, progressing readers give incremental prefix
       refinement ([contract_prefix_inc]).
    3. A prefix contract [SImplPContract] (prefix refinement up to the
       prefix order [PTLe], with [PFStable]) gives incremental prefix
       refinement with no further condition ([spcontract_inc]); the
       complete contract with extendability implies it
       ([scontract_spcontract]); the prefix contract does not imply the
       complete one ([spcontract_not_scontract]).

    [PTLe], [PVTLe]: [TLe] (outcomes) and [VTLe] (views) with truncation
    allowed on the left.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ImplContract ResidualDomain
  ParserSpace PrefixSufficient StreamRealize ExtContract INVCore P3Core P3Embed P3Refine P3RefineH
  P3Inc P3Stable P3Contract P3Compose.
Import ListNotations.

(** ** Prefix orders *)
Inductive PTLe : list outcome -> list outcome -> Prop :=
| PTNil os' : PTLe [] os'
| PTRefuse o o' os' : acc o = false -> PTLe [o] (o' :: os')
| PTClose r rest r' c' os' : req_sim r r' -> PTLe [OAccept r rest true] (OAccept r' rest c' :: os')
| PTCont r rest r' os os' : req_sim r r' -> PTLe os os' ->
    PTLe (OAccept r rest false :: os) (OAccept r' rest false :: os').

Inductive PVTLe : list view -> list view -> Prop :=
| PVNil ws : PVTLe [] ws
| PVRefuse v v' ws : vacc v = false -> PVTLe [v] (v' :: ws)
| PVClose r r' c' ws : req_sim r r' -> PVTLe [VAcc r true] (VAcc r' c' :: ws)
| PVCont r r' vs ws : req_sim r r' -> PVTLe vs ws -> PVTLe (VAcc r false :: vs) (VAcc r' false :: ws).

Lemma ptle_pvtle os os' : PTLe os os' -> PVTLe (map vw os) (map vw os').
Proof.
  induction 1 as [os'|o o' os' A|r rest r' c' os' S|r rest r' os os' S _ IH]; cbn.
  - apply PVNil.
  - apply PVRefuse. destruct o; cbn in *; [discriminate|reflexivity|reflexivity].
  - exact (PVClose r r' c' _ S).
  - exact (PVCont r r' _ _ S IH).
Qed.

Lemma tle_prefix_ptle l l' os : TLe (l ++ l') os -> PTLe l os.
Proof.
  revert os. induction l as [|o l IH]; intros os T; [apply PTNil|].
  inversion T as [o1 o' os1 A E1|r rest r' c' os1 S E1|r rest r' os0 os1 S T' E1]; subst.
  - destruct l; [|discriminate]. exact (PTRefuse o o' os1 A).
  - destruct l; [|discriminate]. exact (PTClose r rest r' c' os1 S).
  - exact (PTCont r rest r' l os1 S (IH _ T')).
Qed.

Lemma irun_iprun P c os : IRun P c os -> IPRun P c os.
Proof.
  induction 1 as [c N|c y c' os St _ IH|c o c' os St _ IH].
  - apply IPStop.
  - exact (IPIn P c y c' os St IH).
  - exact (IPOut P c o c' os St IH).
Qed.

(** ** Possibility 2: extendability suffices *)
Theorem scontract_prefix P Q : SImplContract P Q -> Extendable hcont P ->
  forall xs vs, IPObs P xs vs -> exists ws, IPObs Q xs ws /\ PVTLe vs ws.
Proof.
  intros (L & F) E xs vs H.
  destruct (pfstable_inc_psound P xs vs (fun s Ls => proj2 (F s Ls)) H) as (os & O & ->).
  destruct (E _ _ O) as (os1 & O1). destruct (L _ _ O1) as (os2 & O2 & T).
  exists (map vw os2). split.
  - destruct (inc_complete Q xs (map vw os2) (ex_intro _ os2 (conj O2 eq_refl))) as (s & os3 & I & R & Ev).
    exists s, os3. split; [exact I|split; [exact (irun_iprun _ _ _ R)|exact Ev]].
  - exact (ptle_pvtle _ _ (tle_prefix_ptle _ _ _ T)).
Qed.

Theorem contract_prefix_inc I b : Stable I -> Progress I -> Contract all_inputs I b ->
  forall xs vs, IPObs (of_parser I) xs vs -> exists ws, IPObs (iota1 b) xs ws /\ PVTLe vs ws.
Proof.
  intros S Pr K. apply scontract_prefix; [exact (contract_scontract I b S K)|exact (of_parser_extendable I Pr)].
Qed.

Theorem ext_contract_prefix_inc D S Mr I b : Stable I -> Progress I -> WellFormedPlus Mr ->
  Compatible (gamma D S) (spec b) Mr -> ExtContract D S Mr I b ->
  forall xs vs, IPObs (of_parser I) xs vs -> exists ws, IPObs (iota2 b D S Mr) xs ws /\ PVTLe vs ws.
Proof.
  intros St Pr W C K. apply scontract_prefix;
    [exact (ext_contract_scontract D S Mr I b St W C K)|exact (of_parser_extendable I Pr)].
Qed.

(** ** Possibility 1: the contract alone does not suffice *)
Inductive spin_step : unit -> bytes -> outcome -> unit -> Prop :=
| Spin x : spin_step tt x (OAccept r0 x false) tt.

Definition spin : HP3 := {| sp_st := unit; sp_init := fun _ => True; sp_step := spin_step |}.

Lemma spin_no_run s x os : ~ Run hcont spin s x os.
Proof.
  intros R. induction R as [s x o s' St C|s x o y s' os St C _ IH]; [inversion St; subst; discriminate C|exact IH].
Qed.

Lemma spin_sstable s : SStable spin s.
Proof.
  split.
  - intros x z r rest c s1 St. inversion St; subst. constructor.
  - intros x z k s1 St. inversion St.
Qed.

Lemma refuse_iprun c os : IPRun (of_parser refuse_all) c os -> Forall (fun o => o = OReject 503) os.
Proof.
  induction 1 as [c|c y c' os St _ IH|c o c' os St _ IH]; [constructor|exact IH|].
  constructor; [|exact IH].
  inversion St as [|s b t r rest c1 s' Sp|s b t k s' Sp|s b s' Sp]; subst; cbn in Sp; unfold refuse_all in Sp; congruence.
Qed.

Theorem scontract_not_prefix :
  SImplContract spin (of_parser refuse_all) /\
  IPObs spin [[]] [VAcc r0 false] /\
  ~ exists ws, IPObs (of_parser refuse_all) [[]] ws /\ PVTLe [VAcc r0 false] ws.
Proof.
  split; [|split].
  - split.
    + intros x os O. destruct O as (s & _ & R). destruct (spin_no_run s x os R).
    + intros s _. exact (conj (sstable_fstable spin s (spin_sstable s)) (sstable_pfstable spin s (spin_sstable s))).
  - exists tt, [OAccept r0 [] false]. split; [exact I|split; [|reflexivity]].
    eapply IPOut; [exact (I_read spin tt [] [[]] r0 [] false tt (Spin []))|apply IPStop].
  - intros (ws & (s & os & _ & R & ->) & T). apply refuse_iprun in R.
    destruct os as [|o os]; [inversion T|]. inversion R as [|o1 os1 Eo _]; subst.
    cbn in T. inversion T; subst; cbn in *; try discriminate.
Qed.

(** ** Possibility 3: a prefix contract *)
Definition PObsLeBy (P Q : HP3) : Prop :=
  forall x os, PObs hcont P x os -> exists os', PObs hcont Q x os' /\ PTLe os os'.

Definition SImplPContract (P Q : HP3) : Prop :=
  PObsLeBy P Q /\ forall s, Live hcont P s -> PFStable P s.

Theorem spcontract_inc P Q : SImplPContract P Q ->
  forall xs vs, IPObs P xs vs -> exists ws, IPObs Q xs ws /\ PVTLe vs ws.
Proof.
  intros (L & F) xs vs H. destruct (pfstable_inc_psound P xs vs F H) as (os & O & ->).
  destruct (L _ _ O) as (os' & O' & T). exists (map vw os'). split; [|exact (ptle_pvtle _ _ T)].
  apply inc_pcomplete. exists os'. split; [exact O'|reflexivity].
Qed.

Theorem scontract_spcontract P Q : SImplContract P Q -> Extendable hcont P -> SImplPContract P Q.
Proof.
  intros (L & F) E. split; [|intros s Ls; exact (proj2 (F s Ls))].
  intros x os O. destruct (E _ _ O) as (os1 & O1). destruct (L _ _ O1) as (os2 & O2 & T).
  exists os2. split; [exact (obs_pobs hcont Q x os2 O2)|exact (tle_prefix_ptle _ _ _ T)].
Qed.

(** [once] accepts once and then refuses: its prefix observations are
    below those of [spin], its complete observation [accept; refuse] is
    below no complete observation of [spin], which has none. *)
Inductive once_step : nat -> bytes -> outcome -> nat -> Prop :=
| O0 x : once_step 0 x (OAccept r0 x false) 1
| O1 x : once_step 1 x (OReject 400) 1.

Definition once : HP3 := {| sp_st := nat; sp_init := fun s => s = 0; sp_step := once_step |}.

Lemma once_sstable s : SStable once s.
Proof.
  split.
  - intros x z r rest c s1 St. inversion St; subst. constructor.
  - intros x z k s1 St. inversion St; subst. constructor.
Qed.

Lemma spin_prun x n : PRun hcont spin tt x (repeat (OAccept r0 x false) n).
Proof.
  induction n as [|n IH]; [apply PNil|]. cbn.
  exact (PCont hcont spin tt x _ x tt _ (Spin x) eq_refl IH).
Qed.

Theorem spcontract_not_scontract :
  SImplPContract once spin /\ ~ SImplContract once spin.
Proof.
  split.
  - split; [|intros s _; exact (sstable_pfstable once s (once_sstable s))].
    intros x os (s & I & R). cbn in I. subst s.
    inversion R as [s1 x1|s1 x1 o s' St C|s1 x1 o y s' os1 St C R1]; subst.
    + exists []. split; [exists tt; split; [exact I|apply PNil]|apply PTNil].
    + inversion St; subst. discriminate C.
    + inversion St; subst. cbn in C. injection C as <-.
      inversion R1 as [s2 x2|s2 x2 o2 s'' St2 C2|s2 x2 o2 y2 s'' os2 St2 C2 _]; subst.
      * exists [OAccept r0 x false]. split; [exists tt; split; [exact I|exact (spin_prun x 1)]|].
        apply PTCont; [apply req_sim_refl|apply PTNil].
      * inversion St2; subst. exists [OAccept r0 x false; OAccept r0 x false].
        split; [exists tt; split; [exact I|exact (spin_prun x 2)]|].
        apply PTCont; [apply req_sim_refl|]. apply PTRefuse. reflexivity.
      * inversion St2; subst. discriminate C2.
  - intros (L & _).
    assert (O : Obs hcont once [] [OAccept r0 [] false; OReject 400]).
    { exists 0. split; [reflexivity|].
      exact (RunCont hcont once 0 [] _ [] 1 _ (O0 []) eq_refl (RunEnd hcont once 1 [] _ 1 (O1 []) eq_refl)). }
    destruct (L _ _ O) as (os' & (s & _ & R) & _). exact (spin_no_run s [] os' R).
Qed.

(** ** Summary of P3-F03 *)
Definition P3PrefixBaseline : Prop :=
  (SImplContract spin (of_parser refuse_all) /\ IPObs spin [[]] [VAcc r0 false] /\
   ~ exists ws, IPObs (of_parser refuse_all) [[]] ws /\ PVTLe [VAcc r0 false] ws) /\
  (forall P Q, SImplContract P Q -> Extendable hcont P ->
     forall xs vs, IPObs P xs vs -> exists ws, IPObs Q xs ws /\ PVTLe vs ws) /\
  (forall P Q, SImplPContract P Q -> forall xs vs, IPObs P xs vs -> exists ws, IPObs Q xs ws /\ PVTLe vs ws) /\
  (forall P Q, SImplContract P Q -> Extendable hcont P -> SImplPContract P Q) /\
  (SImplPContract once spin /\ ~ SImplContract once spin) /\
  (forall I b, Stable I -> Progress I -> Contract all_inputs I b ->
     forall xs vs, IPObs (of_parser I) xs vs -> exists ws, IPObs (iota1 b) xs ws /\ PVTLe vs ws).

Theorem p3_prefix_baseline : P3PrefixBaseline.
Proof.
  split; [exact scontract_not_prefix|]. split; [exact scontract_prefix|]. split; [exact spcontract_inc|].
  split; [exact scontract_spcontract|]. split; [exact spcontract_not_scontract|]. exact contract_prefix_inc.
Qed.

(** ** P350: P3-III-A in one statement *)
Theorem p3_iiia_baseline : P3PrefixBaseline /\ P3ComposeBaseline.
Proof. exact (conj p3_prefix_baseline p3_compose_baseline). Qed.
