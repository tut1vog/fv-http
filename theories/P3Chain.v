(** * P3-IV-B (P3-135 to P3-139): the PC chain as a Profile 3.0 system

    P3-IV-A ([P3PC]) read one component, the nginx front end, as a P3
    object.  The main line also has the chain: the joint profile
    [PCChain.JStepL] (client, nginx, hop 2, back end) with its events
    [PCChain.obs], the two-component split [PCComp.ParChain], and the
    composition rules [PCComp.subst_both_on], [PCEvid.evidence_par].
    This file reads those as P3 statements.  It re-proves no PC
    obligation and adds no state machine.

    - P3-135, P3-136 [jio], [jio_inj], [jcls], [jclass]: the joint events
      classified.  Inputs: the client's write and abort.  Outputs:
      everything else, each kept apart: hop 1 delivery, nginx's forward
      ([OFwd]), stop, read without commit, close; hop 2 delivery, the
      back end's read with what it has committed ([ORead2]), its close.
      Nothing is merged and close is explicit.
    - P3-136 [fwd_not_commit], [commit_only_read2]: a forward does not
      change the back end's committed requests; only [ORead2] does.  So a
      forward ([OFwd]) is not a back-end commit, and no projection may
      read it as one without an extra argument.
    - P3-136 [front], [front_conforms]: hiding the back end's events in
      the joint profile leaves runs of the nginx component profile
      [PCComp.NStep] (machine-proved, all runs).
    - P3-137 [conforms_on_obind], [oobsleon_proj]: an event-wise
      projection [f] keeps on-domain ordered inclusion, with the same
      domain, when the source classification is injective.
      [sys_front]: a system-level inclusion in the joint profile gives
      the front-end inclusion in [NStep] on the same domain.
    - P3-138 [evid_sys_oobs]: component conformance ([Evidence] for each
      component against its model), the composition contract (the
      implementations synchronise exactly when their labels do,
      [PCEvid.evidence_par]; the environment implies the model domain)
      and observation agreement (the model composition conforms to the
      reference on that domain) give [OObsLeOn] of the composed
      implementation in the reference, on the conjoined environment.
      [agree_iff]: for the models themselves the conclusion is the
      agreement premise, so that premise cannot be dropped.
      [parchain_jprof], [jprof_parchain]: the split [ParChain] and the
      joint profile have the same ordered observations.
    - P3-139 [chain_entry]: the entry for PES: from [OObsLeOn I JProf D],
      every event-wise projection of [I] is included in the same
      projection of the joint profile on [D], and every ordered safety
      property of the joint profile holds of [I] on [D].

    Scope: finite runs, safety, the environment kept as a domain on the
    final state.  The joint profile's back end is any reader [mr2]; the
    channel back (responses) is not in [JStepL].

    Model only.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace INVCore INVEvent
  PCCore PCChain PCComp PCEvid P3Core P3Compose P3System P3ADec P3Ord P3PC.
From FvHttp Require InstH1 ClosePolicy ChainRun.
Import ListNotations.

(** ** P3-137: projections keep on-domain inclusion *)
Section Proj.
  Variables (SC EC SA EA O O' In Out In' Out' : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option O).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop) (oA : EA -> option O).
  Variables (io : O -> In + Out) (io' : O' -> In' + Out') (f : O -> option O').

  Theorem conforms_on_obind D :
    ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA D ->
    ConformsOn SC EC SA EA O' InitC StepC (obind EC O O' oC f) InitA StepA (obind EA O O' oA f) D.
  Proof.
    intros H h c Hh Dc. destruct (H h c Hh Dc) as (h' & a & Ha & E).
    exists h', a. split; [exact Ha|]. rewrite <- !proj_proj, E. reflexivity.
  Qed.

  Theorem oobsleon_proj (D : SC -> Prop) : (forall x y, io x = io y -> x = y) ->
    OObsLeOn (lsp InitC StepC oC io) (lsp InitA StepA oA io) D ->
    OObsLeOn (lsp InitC StepC (obind EC O O' oC f) io') (lsp InitA StepA (obind EA O O' oA f) io') D.
  Proof.
    intros Inj H. apply conforms_oobs. apply conforms_on_obind. eapply oobs_conforms; [exact Inj|exact H].
  Qed.
End Proj.

(** ** P3-135, P3-136: the joint events *)
Definition jio (o : obs) : obs + obs :=
  match o with OWrite _ | OAbort _ _ => inl o | _ => inr o end.

Lemma jio_inj x y : jio x = jio y -> x = y.
Proof. destruct x, y; cbn; intros E; congruence. Qed.

Inductive jcls := KIn | KDlv1 | KFwd | KStop | KMid | KClose1 | KDlv2 | KCommit2 | KClose2.

Definition jclass (o : obs) : jcls :=
  match o with
  | OWrite _ | OAbort _ _ => KIn | ODlv1 _ => KDlv1 | OFwd _ _ => KFwd | OStop _ => KStop | OMid1 _ => KMid
  | OClose1 => KClose1 | ODlv2 _ => KDlv2 | ORead2 _ _ => KCommit2 | OClose2 => KClose2
  end.

Theorem jclass_in o : (exists a, jio o = inl a) <-> jclass o = KIn.
Proof. destruct o; cbn; split; intros H; try discriminate; try (destruct H as (a & H); discriminate H); eexists; reflexivity. Qed.

(** The front-end view of a joint event. *)
Definition front (o : obs) : option nev :=
  match o with
  | OWrite w => Some (NWrite w) | OAbort w k => Some (NAbort w k) | ODlv1 d => Some (NDlv d)
  | OFwd q c => Some (NFwd q c) | OStop q => Some (NStop q) | OMid1 c => Some (NMid c) | OClose1 => Some NClose
  | ODlv2 _ | ORead2 _ _ | OClose2 => None
  end.

Definition fio (e : nev) : nev + nev := match e with NWrite _ | NAbort _ _ => inl e | _ => inr e end.

Lemma fio_inj x y : fio x = fio y -> x = y.
Proof. destruct x, y; cbn; intros E; congruence. Qed.

Section Chain.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Abbreviation JStepLM := (JStepL lim early hostv buffering part mr2).
  Abbreviation NStepM := (NStep lim early hostv).

  Lemma got2_same s w s' :
    CompTrace.Step byte qwrite request qw_bytes_sp qw_ok mr2 s (EWrite qwrite w) s' -> s_got _ _ _ s' = s_got _ _ _ s.
  Proof. intros St. inversion St; subst. reflexivity. Qed.

  (** ** P3-136: a forward is not a back-end commit *)
  Theorem fwd_not_commit S q c S' : JStepLM S (OFwd q c) S' -> s_got _ _ _ (j2 S') = s_got _ _ _ (j2 S).
  Proof.
    intros St. inversion St; subst. cbn.
    match goal with Hw : CompTrace.Step _ _ _ _ _ _ _ (EWrite _ _) _ |- _ => exact (got2_same _ _ _ Hw) end.
  Qed.

  Theorem commit_only_read2 S o S' : JStepLM S o S' -> jclass o <> KCommit2 -> s_got _ _ _ (j2 S') = s_got _ _ _ (j2 S).
  Proof.
    destruct 1; cbn; intros N; try reflexivity.
    - match goal with Hw : CompTrace.Step _ _ _ _ _ _ _ (EWrite _ _) _ |- _ => exact (got2_same _ _ _ Hw) end.
    - inversion H; subst. reflexivity.
    - destruct (N eq_refl).
    - inversion H; subst. reflexivity.
  Qed.

  (** Only a client event adds a client write, only a forward adds a
      hop-2 write, only a back-end read adds a commit. *)
  Ltac steps := repeat match goal with Hs : CompTrace.Step _ _ _ _ _ _ _ _ _ |- _ => inversion Hs; subst; clear Hs end.

  Theorem in_only S o S' : JStepLM S o S' -> jclass o <> KIn -> s_fwd _ _ _ (j1 S') = s_fwd _ _ _ (j1 S).
  Proof. destruct 1; cbn; intros N; try (destruct (N eq_refl)); try reflexivity; steps; reflexivity. Qed.

  Theorem fwd_only S o S' : JStepLM S o S' -> jclass o <> KFwd -> s_fwd _ _ _ (j2 S') = s_fwd _ _ _ (j2 S).
  Proof. destruct 1; cbn; intros N; try (destruct (N eq_refl)); try reflexivity; steps; reflexivity. Qed.

  Lemma jcls_dec (a b : jcls) : {a = b} + {a <> b}.
  Proof. decide equality. Qed.

  Theorem only_class {X} (g : jst -> X) k :
    (forall S o S', JStepLM S o S' -> jclass o <> k -> g S' = g S) ->
    forall h S, HReach jst obs JInit JStepLM h S -> g S <> g jinit -> exists o, In o (evs h) /\ jclass o = k.
  Proof.
    intros Hg. induction 1 as [S I0|h S o S' Hh IH St]; intros N.
    - unfold JInit in I0. subst S. destruct (N eq_refl).
    - rewrite evs_app. destruct (jcls_dec (jclass o) k) as [E|E].
      + exists o. split; [apply in_or_app; right; left; reflexivity|exact E].
      + rewrite (Hg _ _ _ St E) in N. destruct (IH N) as (o' & Hi & Ek).
        exists o'. split; [apply in_or_app; left; exact Hi|exact Ek].
  Qed.

  Theorem jreach_hreach S : JReach lim early hostv buffering part mr2 S -> exists h, HReach jst obs JInit JStepLM h S.
  Proof.
    induction 1 as [|S S' _ (h & H) St]; [exists []; apply HInit; reflexivity|].
    destruct (jstep_jstepl lim early hostv buffering part mr2 S S' St) as (o & L).
    exists (h ++ [(S, o, S')]). exact (HNext _ _ _ _ h S o S' H L).
  Qed.

  (** ** P3-136: the joint profile seen from the front end *)
  Definition RelF (S : jst) (s : st) : Prop := s = j1 S.

  Theorem front_sim : ObsFwdSim st nev jst obs nev SInit NStepM JInit JStepLM (@Some nev) front RelF.
  Proof.
    split.
    - intros S I0. unfold JInit in I0. subst S. exists (init _ _ _). split; reflexivity.
    - intros S s o S' _ E St. unfold RelF in E. subst s.
      destruct St; cbn [j1].
      + exists [NWrite w], s1'. split; [eapply STStep; [apply NSWrite; exact H|apply STRefl]|split; reflexivity].
      + exists [NAbort w k], s1'. split; [eapply STStep; [apply NSAbort; exact H|apply STRefl]|split; reflexivity].
      + exists [NDlv d], s1'. split; [eapply STStep; [apply NSDlv; exact H|apply STRefl]|split; reflexivity].
      + exists [NFwd q (s_bclosed _ _ _ s1')], s1'.
        split; [eapply STStep; [apply NSFwd; assumption|apply STRefl]|split; reflexivity].
      + exists [NStop q], s1''. split; [eapply STStep; [eapply NSStop; eassumption|apply STRefl]|split; reflexivity].
      + exists [NMid (s_bclosed _ _ _ s1')], s1'. split; [eapply STStep; [apply NSMid; assumption|apply STRefl]|split; reflexivity].
      + exists [NClose], s1'. split; [eapply STStep; [apply NSClose; exact H|apply STRefl]|split; reflexivity].
      + exists [], s1. split; [apply STRefl|split; reflexivity].
      + exists [], s1. split; [apply STRefl|split; reflexivity].
      + exists [], s1. split; [apply STRefl|split; reflexivity].
  Qed.

  Theorem front_conforms : Conforms jst obs st nev nev JInit JStepLM front SInit NStepM (@Some nev).
  Proof. exact (conforms_sim _ _ _ _ _ _ _ _ _ _ _ RelF front_sim). Qed.

  (** The joint profile as a P3 object. *)
  Definition JProf := lsp JInit JStepLM (@Some obs) jio.
  Definition NProfF := lsp SInit NStepM (@Some nev) fio.

  Theorem jprof_front : OObsLe (lsp JInit JStepLM front fio) NProfF.
  Proof.
    apply (proj1 (oobsleon_true _ _)). apply conforms_oobs.
    exact (proj1 (conforms_on_all _ _ _ _ _ _ _ _ _ _ _) front_conforms).
  Qed.

  (** ** P3-137: from the system to the front end, same domain *)
  Theorem sys_front {SC EC} (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option obs) (D : SC -> Prop) :
    OObsLeOn (lsp InitC StepC oC jio) JProf D ->
    OObsLeOn (lsp InitC StepC (obind EC obs nev oC front) fio) NProfF D.
  Proof.
    intros H. eapply oobsleon_trans; [exact (oobsleon_proj SC EC jst obs obs nev obs obs nev nev InitC StepC oC JInit JStepLM
      (@Some obs) jio fio front D jio_inj H)|].
    exact jprof_front.
  Qed.

  (** ** P3-138: the split and the joint profile *)
  Theorem parchain_jprof : OObsLe (lsp (ParChainInit) (ParChain lim early hostv buffering part mr2) chain_lab jio) JProf.
  Proof.
    apply (proj1 (oobsleon_true _ _)). apply conforms_oobs.
    exact (proj1 (conforms_on_all _ _ _ _ _ _ _ _ _ _ _) (par_chain_conforms lim early hostv buffering part mr2)).
  Qed.

  Theorem jprof_parchain : OObsLe JProf (lsp (ParChainInit) (ParChain lim early hostv buffering part mr2) chain_lab jio).
  Proof.
    apply (proj1 (oobsleon_true _ _)). apply conforms_oobs.
    exact (proj1 (conforms_on_all _ _ _ _ _ _ _ _ _ _ _) (chain_par_conforms lim early hostv buffering part mr2)).
  Qed.

  (** ** P3-139: the entry for PES *)
  Theorem chain_entry {SC EC O' In' Out'} (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option obs)
      (D : SC -> Prop) (f : obs -> option O') (io' : O' -> In' + Out') :
    OObsLeOn (lsp InitC StepC oC jio) JProf D ->
    OObsLeOn (lsp InitC StepC (obind EC obs O' oC f) io') (lsp JInit JStepLM (obind obs obs O' (@Some obs) f) io') D /\
    (forall Sf, SafeO Sf JProf -> forall h, OObsOn (lsp InitC StepC oC jio) D h -> Sf h).
  Proof.
    intros H. split.
    - exact (oobsleon_proj SC EC jst obs obs O' obs obs In' Out' InitC StepC oC JInit JStepLM (@Some obs) jio io' f D jio_inj H).
    - intros Sf Sa h O1. exact (Sa h (H h O1)).
  Qed.
End Chain.

(** ** P3-139: a non-empty ordered observation of the joint profile

    [ChainRun.chain_run_witness] (main line, ES) is a reachable state of
    the joint system with three client writes, two forwards on hop 2 and
    two back-end commits.  Its labelled history is an ordered
    observation of [JProf] with a client input, a forward and a commit.
    This is a run of the profile, not of an implementation. *)
Abbreviation JProfW := (JProf 1000 ClosePolicy.never ChainRun.hostv_ex true ChainRun.part_ex (InstH1.spec_full_mr strict)).

Theorem jprof_witness : exists h, OObs JProfW h /\
  (exists o, In (jio o) h /\ jclass o = KIn) /\ (exists o, In (jio o) h /\ jclass o = KFwd) /\
  (exists o, In (jio o) h /\ jclass o = KCommit2).
Proof.
  destruct ChainRun.chain_run_witness as (S & R & Ob & _).
  unfold ChainRun.observe in Ob. injection Ob as L1 _ _ L2 L3 _ _ _.
  destruct (jreach_hreach _ _ _ _ _ _ S R) as (hh & H).
  exists (map jio (evs hh)). split.
  - apply (proj2 (oobs_fintrace _ _ _ _ _ _ _ _ _ _)). exists (evs hh). split; [|reflexivity].
    exists hh, S. split; [exact H|apply proj_some].
  - assert (W : forall k (g : jst -> list qwrite + list request),
        (forall S0 o S1, JStepL 1000 ClosePolicy.never ChainRun.hostv_ex true ChainRun.part_ex (InstH1.spec_full_mr strict) S0 o S1 ->
           jclass o <> k -> g S1 = g S0) -> g S <> g jinit -> exists o, In (jio o) (map jio (evs hh)) /\ jclass o = k).
    { intros k g Hg N. destruct (only_class _ _ _ _ _ _ g k Hg hh S H N) as (o & Hi & Ek).
      exists o. split; [apply in_map; exact Hi|exact Ek]. }
    split; [|split].
    + apply (W KIn (fun S0 => inl (s_fwd _ _ _ (j1 S0)))).
      * intros S0 o S1 St N. f_equal. exact (in_only _ _ _ _ _ _ _ _ _ St N).
      * intros E. injection E as E. rewrite E in L1. discriminate L1.
    + apply (W KFwd (fun S0 => inl (s_fwd _ _ _ (j2 S0)))).
      * intros S0 o S1 St N. f_equal. exact (fwd_only _ _ _ _ _ _ _ _ _ St N).
      * intros E. injection E as E. rewrite E in L2. discriminate L2.
    + apply (W KCommit2 (fun S0 => inr (s_got _ _ _ (j2 S0)))).
      * intros S0 o S1 St N. f_equal. exact (commit_only_read2 _ _ _ _ _ _ _ _ _ St N).
      * intros E. injection E as E. rewrite E in L3. discriminate L3.
Qed.

(** ** P3-138: component conformance, composition contract, observation agreement *)
Section Sys.
  Variables (SI1 EI1 SM1 EM1 SI2 EI2 SM2 EM2 : Type).
  Variables (InitI1 : SI1 -> Prop) (StepI1 : SI1 -> EI1 -> SI1 -> Prop) (lab1 : EI1 -> option EM1).
  Variables (InitM1 : SM1 -> Prop) (StepM1 : SM1 -> EM1 -> SM1 -> Prop).
  Variables (pi1 : SI1 -> SM1) (Inv1 Env1 : SI1 -> Prop).
  Variables (InitI2 : SI2 -> Prop) (StepI2 : SI2 -> EI2 -> SI2 -> Prop) (lab2 : EI2 -> option EM2).
  Variables (InitM2 : SM2 -> Prop) (StepM2 : SM2 -> EM2 -> SM2 -> Prop).
  Variables (pi2 : SI2 -> SM2) (Inv2 Env2 : SI2 -> Prop).
  Variables (AloneM1 : EM1 -> Prop) (AloneM2 : EM2 -> Prop) (SyncM : EM1 -> EM2 -> Prop).
  Variables (SR ER O In Out : Type) (InitR : SR -> Prop) (StepR : SR -> ER -> SR -> Prop) (oR : ER -> option O).
  Variables (oM : pev EM1 EM2 -> option O) (io : O -> In + Out) (DM : SM1 * SM2 -> Prop).

  Abbreviation ParI := (Par SI1 EI1 SI2 EI2 StepI1 StepI2
    (AloneI1 EI1 EM1 lab1 AloneM1) (AloneI2 EI2 EM2 lab2 AloneM2) (SyncI EI1 EM1 EI2 EM2 lab1 lab2 SyncM)).
  Abbreviation ParM := (Par SM1 EM1 SM2 EM2 StepM1 StepM2 AloneM1 AloneM2 SyncM).

  Theorem evid_sys_oobs :
    Evidence SI1 EI1 SM1 EM1 InitI1 StepI1 lab1 InitM1 StepM1 pi1 Inv1 Env1 ->
    Evidence SI2 EI2 SM2 EM2 InitI2 StepI2 lab2 InitM2 StepM2 pi2 Inv2 Env2 ->
    (forall x, Env1 (fst x) /\ Env2 (snd x) -> DM (pi1 (fst x), pi2 (snd x))) ->
    ConformsOn (SM1 * SM2) (pev EM1 EM2) SR ER O (ParInit SM1 SM2 InitM1 InitM2) ParM oM InitR StepR oR (fun _ m => DM m) ->
    OObsLeOn (lsp (ParInit SI1 SI2 InitI1 InitI2) ParI (obind (pev EI1 EI2) (pev EM1 EM2) O (lab_par EI1 EM1 EI2 EM2 lab1 lab2) oM) io)
      (lsp InitR StepR oR io) (fun x => Env1 (fst x) /\ Env2 (snd x)).
  Proof.
    intros E1 E2 Hd Ag. apply conforms_oobs.
    pose proof (evidence_par SI1 EI1 SM1 EM1 SI2 EI2 SM2 EM2 InitI1 StepI1 lab1 InitM1 StepM1 pi1 Inv1 Env1
      InitI2 StepI2 lab2 InitM2 StepM2 pi2 Inv2 Env2 AloneM1 AloneM2 SyncM E1 E2) as Ev.
    exact (evidence_to_profile _ _ _ _ _ _ _ _ _ _ _ _ SR ER O InitR StepR oM oR DM Ev Hd Ag).
  Qed.

  (** For the model composition itself the conclusion is the agreement. *)
  Theorem agree_iff : (forall x y, io x = io y -> x = y) ->
    Conforms (SM1 * SM2) (pev EM1 EM2) SR ER O (ParInit SM1 SM2 InitM1 InitM2) ParM oM InitR StepR oR <->
    OObsLeOn (lsp (ParInit SM1 SM2 InitM1 InitM2) ParM oM io) (lsp InitR StepR oR io) (fun _ => True).
  Proof.
    intros Inj. rewrite conforms_on_all. apply (conforms_iff_oobs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True)); exact Inj.
  Qed.
End Sys.

(** ** Summary *)
Definition P3ChainBaseline : Prop :=
  (forall x y, jio x = jio y -> x = y) /\
  (forall lim early hostv buffering part mr2 S q c S',
     JStepL lim early hostv buffering part mr2 S (OFwd q c) S' -> s_got _ _ _ (j2 S') = s_got _ _ _ (j2 S)) /\
  (forall lim early hostv buffering part mr2,
     Conforms jst obs st nev nev JInit (JStepL lim early hostv buffering part mr2) front SInit (NStep lim early hostv) (@Some nev)) /\
  (forall lim early hostv buffering part mr2,
     OObsLe (lsp ParChainInit (ParChain lim early hostv buffering part mr2) chain_lab jio) (JProf lim early hostv buffering part mr2) /\
     OObsLe (JProf lim early hostv buffering part mr2) (lsp ParChainInit (ParChain lim early hostv buffering part mr2) chain_lab jio)).

Theorem p3_chain_baseline : P3ChainBaseline.
Proof.
  split; [exact jio_inj|]. split; [exact fwd_not_commit|]. split; [exact front_conforms|].
  intros. split; [apply parchain_jprof|apply jprof_parchain].
Qed.
