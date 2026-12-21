(** * PC11–PC18: components, their composition, and substitution

    [PCNginx.nginx_conforms] checks the nginx connection machine against
    the joint system [PCChain.JStepL]: nginx, the client and the back end
    in one profile.  Adding a back end, or swapping one, then means
    redoing a joint proof.  This file splits the joint profile into two
    components that meet at one port, and proves that the split changes
    no observed trace; then a component that conforms to its own
    profile can be put in place of that profile inside any composition.

    - PC11 [Port]: a component's interface: [out] is the message an event
      sends to the partner, [inp] the message it takes from the partner,
      an event with neither is local.  [port_alone1], [port_alone2],
      [port_sync]: [PCCore.Par] with these conditions is the composition
      that synchronises a send with the matching receive and nothing
      else.  [port_c_alone], [port_c_sync]: an implementation observed
      into the profile's events inherits the profile's port.
    - PC12 [NStep]: the nginx component alone.  Its state is hop 1; its
      events are the client's write, abort and delivery (inputs from the
      client), nginx's read that commits and forwards ([NFwd], output on
      the port: [nout] is [fwd_of q]), commits and stops, commits nothing,
      and nginx's close.  It does not mention the back end's reader.
    - PC13 [BStep]: the back end with the channel in front of it, for any
      reader [mr2].  Its state is hop 2; [BRecv w] takes [w] from the port
      ([bin]); delivery, read and close are local.
    - PC14 [nout], [bin], [chain_lab]: the only joint event is the
      forward: nginx's [NFwd q c] with the back end's [BRecv
      (fwd_of q)].  Every other event belongs to one component
      ([lab_alone_n], [lab_alone_b]).  The client is an environment of
      the nginx component, not a third component: its events are
      nginx's inputs and nothing else reads them.  The channel is one
      way (nginx to back end); responses are not in [JStepL].
    - PC15 [jstepl_par]: one step of [JStepL] is one step of the
      composition [ParChain] with the same observation, and back.
    - PC16 [fwd_joint], [close1_local], [close2_local], [stop_local]:
      the forward is the synchronised pair and carries exactly
      [fwd_of q]; nginx's close and stop move only nginx, the back end's
      close moves only the back end.
    - PC17 [par_chain_conforms], [chain_par_conforms], [chain_par_traces]:
      the composition and [JStepL] have the same finite observed traces
      (both inclusions).
    - PC18 [subst_l_on], [subst_r], [subst_both_on]: substitution.  A
      component implementation that simulates its profile on a
      step-closed domain of its own states conforms, composed with any
      partner, to the profile composed with that partner, on the runs
      whose final state is in the domain ([par_back_l]: the domain stays
      step-closed in the composition, since the partner's steps do not
      touch it).  On the right, a partner that simulates its profile can
      replace it; both together by [conforms_on_then].

    The left substitution needs [ObsFwdSim] whose profile side is
    observed in full ([@Some]), as in [PCCore.par_sim_l]: a stuttering
    simulation does not compose under products ([P3Compose.fwdsim_product]
    is the counterexample).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace INVCore INVEvent PCCore PCChain.
Import ListNotations.

(** ** PC11, PC14: ports *)
Section Port.
  Variables (E1 E2 M : Type) (out : E1 -> option M) (inp : E2 -> option M).

  Definition PAlone1 (e : E1) : Prop := out e = None.
  Definition PAlone2 (e : E2) : Prop := inp e = None.
  Definition PSync (e1 : E1) (e2 : E2) : Prop := exists m, out e1 = Some m /\ inp e2 = Some m.

  Theorem port_alone1 e : PAlone1 e <-> forall m, out e <> Some m.
  Proof. unfold PAlone1. split; [intros -> m H; discriminate H|intros H; destruct (out e) as [m|]; [destruct (H m eq_refl)|reflexivity]]. Qed.

  Theorem port_alone2 e : PAlone2 e <-> forall m, inp e <> Some m.
  Proof. unfold PAlone2. split; [intros -> m H; discriminate H|intros H; destruct (inp e) as [m|]; [destruct (H m eq_refl)|reflexivity]]. Qed.

  (** A synchronised pair never moves alone, and an event that moves alone
      never synchronises. *)
  Theorem port_sync e1 e2 : PSync e1 e2 -> ~ PAlone1 e1 /\ ~ PAlone2 e2.
  Proof. intros (m & Eo & Ei). unfold PAlone1, PAlone2. rewrite Eo, Ei. split; discriminate. Qed.

  (** An implementation observed into the profile's events through [oC]:
      [PCCore.AloneC] and [PCCore.SyncC] are the port of [oC] then [out]. *)
  Variables (EC : Type) (oC : EC -> option E1).
  Definition cout (e : EC) : option M := match oC e with Some v => out v | None => None end.

  Theorem port_c_alone e : AloneC EC E1 oC PAlone1 e <-> cout e = None.
  Proof. unfold AloneC, cout, PAlone1. destruct (oC e); tauto. Qed.

  Theorem port_c_sync e q : SyncC EC E1 E2 oC PSync e q <-> exists m, cout e = Some m /\ inp q = Some m.
  Proof.
    unfold SyncC, cout, PSync. destruct (oC e); [tauto|]. split; [intros []|intros (m & H & _); discriminate H].
  Qed.
End Port.

(** ** PC12–PC17: the nginx chain as two components *)
Inductive nev :=
| NWrite (w : qwrite) | NAbort (w : qwrite) (k : nat) | NDlv (d : nat)
| NFwd (q : request) (c : bool) | NStop (q : request) | NMid (c : bool) | NClose.

Inductive bev := BRecv (w : qwrite) | BDlv (d : nat) | BRead (got : list request) (c : bool) | BClose.

Definition bin (e : bev) : option qwrite := match e with BRecv w => Some w | _ => None end.

Definition chain_lab (p : pev nev bev) : option obs :=
  match p with
  | PL (NWrite w) => Some (OWrite w)
  | PL (NAbort w k) => Some (OAbort w k)
  | PL (NDlv d) => Some (ODlv1 d)
  | PL (NFwd _ _) => None
  | PL (NStop q) => Some (OStop q)
  | PL (NMid c) => Some (OMid1 c)
  | PL NClose => Some OClose1
  | PR (BRecv _) => None
  | PR (BDlv d) => Some (ODlv2 d)
  | PR (BRead g c) => Some (ORead2 g c)
  | PR BClose => Some OClose2
  | PS (NFwd q c) (BRecv _) => Some (OFwd q c)
  | PS _ _ => None
  end.

Definition SInit (s : st) : Prop := s = init byte qwrite request.

Section NComp.
  (** PC12: nginx alone. *)
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).

  Abbreviation Step1 := (CompTrace.Step byte qwrite request qw_bytes qw_ok (mr1 lim early)).

  Inductive NStep : st -> nev -> st -> Prop :=
  | NSWrite s s' w : Step1 s (EWrite qwrite w) s' -> NStep s (NWrite w) s'
  | NSAbort s s' w k : Step1 s (EAbort qwrite w k) s' -> NStep s (NAbort w k) s'
  | NSDlv s s' d : Step1 s (EDeliver qwrite d) s' -> NStep s (NDlv d) s'
  | NSFwd s s' q : Step1 s (ERead qwrite) s' -> s_got _ _ _ s' = s_got _ _ _ s ++ [q] ->
      ok_of hostv q = true -> NStep s (NFwd q (s_bclosed _ _ _ s')) s'
  | NSStop s s' s'' q : Step1 s (ERead qwrite) s' -> s_got _ _ _ s' = s_got _ _ _ s ++ [q] ->
      ok_of hostv q = false -> Step1 s' (EBClose qwrite) s'' -> NStep s (NStop q) s''
  | NSMid s s' : Step1 s (ERead qwrite) s' -> s_got _ _ _ s' = s_got _ _ _ s -> NStep s (NMid (s_bclosed _ _ _ s')) s'
  | NSClose s s' : Step1 s (EBClose qwrite) s' -> NStep s NClose s'.

  (** What nginx sends on its port. *)
  Definition nout (e : nev) : option qwrite :=
    match e with NFwd q _ => Some (fwd_of hostv buffering part q) | _ => None end.
End NComp.

Section BComp.
  (** PC13: the channel and the back end, for any reader. *)
  Variable mr2 : mreader request byte.
  Abbreviation Step2 := (CompTrace.Step byte qwrite request qw_bytes_sp qw_ok mr2).

  Inductive BStep : st -> bev -> st -> Prop :=
  | BSRecv s s' w : Step2 s (EWrite qwrite w) s' -> BStep s (BRecv w) s'
  | BSDlv s s' d : Step2 s (EDeliver qwrite d) s' -> BStep s (BDlv d) s'
  | BSRead s s' : Step2 s (ERead qwrite) s' -> BStep s (BRead (s_got _ _ _ s') (s_bclosed _ _ _ s')) s'
  | BSClose s s' : Step2 s (EBClose qwrite) s' -> BStep s BClose s'.
End BComp.

Section Chain.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Abbreviation NStepM := (NStep lim early hostv).
  Abbreviation BStepM := (BStep mr2).
  Abbreviation noutM := (nout hostv buffering part).
  Abbreviation JStepLM := (JStepL lim early hostv buffering part mr2).

  Definition ParChain : st * st -> pev nev bev -> st * st -> Prop :=
    Par st nev st bev NStepM BStepM (PAlone1 nev qwrite noutM) (PAlone2 bev qwrite bin) (PSync nev bev qwrite noutM bin).

  Definition ParChainInit : st * st -> Prop := ParInit st st SInit SInit.

  (** PC14: which events belong to whom. *)
  Theorem lab_alone_n e : PAlone1 nev qwrite noutM e <-> forall q c, e <> NFwd q c.
  Proof.
    unfold PAlone1. destruct e; cbn; split; intros H; try discriminate H; try (intros ? ? E; discriminate E); try reflexivity.
    exfalso. exact (H q c eq_refl).
  Qed.

  Theorem lab_alone_b e : PAlone2 bev qwrite bin e <-> forall w, e <> BRecv w.
  Proof.
    unfold PAlone2. destruct e; cbn; split; intros H; try discriminate H; try (intros ? E; discriminate E); try reflexivity.
    exfalso. exact (H w eq_refl).
  Qed.

  Theorem lab_sync e1 e2 : PSync nev bev qwrite noutM bin e1 e2 <->
    exists q c, e1 = NFwd q c /\ e2 = BRecv (fwd_of hostv buffering part q).
  Proof.
    unfold PSync. split.
    - intros (m & E1 & E2). destruct e1; try discriminate E1. destruct e2; try discriminate E2.
      cbn in E1, E2. injection E1 as <-. injection E2 as ->. eauto.
    - intros (q & c & -> & ->). eexists. split; reflexivity.
  Qed.

  (** Every step of the composition is observed. *)
  Lemma par_lab_some x p x' : ParChain x p x' -> exists o, chain_lab p = Some o.
  Proof.
    destruct 1 as [s1 s1' s2 e Al St|s1 s2 s2' e Al St|s1 s1' s2 s2' e1 e2 Sy St1 St2].
    - destruct e; cbn; eauto. unfold PAlone1 in Al. discriminate Al.
    - destruct e; cbn; eauto. unfold PAlone2 in Al. discriminate Al.
    - apply lab_sync in Sy as (q & c & -> & ->). cbn. eauto.
  Qed.

  (** ** PC15: one joint step is one composed step *)
  Theorem jstepl_par s1 s2 o s1' s2' :
    JStepLM (J s1 s2) o (J s1' s2') <-> exists p, ParChain (s1, s2) p (s1', s2') /\ chain_lab p = Some o.
  Proof.
    split.
    - intros H. inversion H; subst.
      + exists (PL (NWrite w)). split; [apply ParL; [reflexivity|apply NSWrite; assumption]|reflexivity].
      + exists (PL (NAbort w k)). split; [apply ParL; [reflexivity|apply NSAbort; assumption]|reflexivity].
      + exists (PL (NDlv d)). split; [apply ParL; [reflexivity|apply NSDlv; assumption]|reflexivity].
      + exists (PS (NFwd q (s_bclosed _ _ _ s1')) (BRecv (fwd_of hostv buffering part q))). split; [|reflexivity].
        apply ParS; [exists (fwd_of hostv buffering part q); split; reflexivity|eapply NSFwd; eassumption|apply BSRecv; assumption].
      + exists (PL (NStop q)). split; [apply ParL; [reflexivity|eapply NSStop; eassumption]|reflexivity].
      + exists (PL (NMid (s_bclosed _ _ _ s1'))). split; [apply ParL; [reflexivity|eapply NSMid; eassumption]|reflexivity].
      + exists (PL NClose). split; [apply ParL; [reflexivity|apply NSClose; assumption]|reflexivity].
      + exists (PR (BDlv d)). split; [apply ParR; [reflexivity|apply BSDlv; assumption]|reflexivity].
      + exists (PR (BRead (s_got _ _ _ s2') (s_bclosed _ _ _ s2'))). split; [apply ParR; [reflexivity|apply BSRead; assumption]|reflexivity].
      + exists (PR BClose). split; [apply ParR; [reflexivity|apply BSClose; assumption]|reflexivity].
    - intros (p & H & L). inversion H as [? ? ? e Al St|? ? ? e Al St|? ? ? ? e1 e2 Sy St1 St2]; subst.
      + destruct St; cbn in L; try discriminate L; injection L as <-.
        * apply JLWrite. assumption.
        * apply JLAbort. assumption.
        * apply JLDlv1. assumption.
        * eapply JLStop; eassumption.
        * eapply JLMid; eassumption.
        * apply JLClose1. assumption.
      + destruct St; cbn in L; try discriminate L; injection L as <-.
        * apply JLDlv2. assumption.
        * apply JLRead2. assumption.
        * apply JLClose2. assumption.
      + apply lab_sync in Sy as (q & c & -> & ->). cbn in L. injection L as <-.
        inversion St1; subst. inversion St2; subst. eapply JLFwd; eassumption.
  Qed.

  (** ** PC16: joint events after the split *)
  Theorem fwd_joint s1 s2 q c s1' s2' :
    JStepLM (J s1 s2) (OFwd q c) (J s1' s2') <->
    NStepM s1 (NFwd q c) s1' /\ BStepM s2 (BRecv (fwd_of hostv buffering part q)) s2'.
  Proof.
    split.
    - intros H. inversion H; subst. split; [eapply NSFwd; eassumption|apply BSRecv; assumption].
    - intros (Hn & Hb). inversion Hn; subst. inversion Hb; subst. eapply JLFwd; eassumption.
  Qed.

  Theorem close1_local s1 s2 s1' s2' : JStepLM (J s1 s2) OClose1 (J s1' s2') <-> NStepM s1 NClose s1' /\ s2' = s2.
  Proof.
    split; [intros H; inversion H; subst; split; [apply NSClose; assumption|reflexivity]|].
    intros (Hn & ->). inversion Hn; subst. apply JLClose1. assumption.
  Qed.

  Theorem stop_local s1 s2 q s1' s2' : JStepLM (J s1 s2) (OStop q) (J s1' s2') <-> NStepM s1 (NStop q) s1' /\ s2' = s2.
  Proof.
    split; [intros H; inversion H; subst; split; [eapply NSStop; eassumption|reflexivity]|].
    intros (Hn & ->). inversion Hn; subst. eapply JLStop; eassumption.
  Qed.

  Theorem close2_local s1 s2 s1' s2' : JStepLM (J s1 s2) OClose2 (J s1' s2') <-> BStepM s2 BClose s2' /\ s1' = s1.
  Proof.
    split; [intros H; inversion H; subst; split; [apply BSClose; assumption|reflexivity]|].
    intros (Hb & ->). inversion Hb; subst. apply JLClose2. assumption.
  Qed.

  (** nginx's own observation of its events. *)
  Definition nobs (e : nev) : obs :=
    match e with
    | NWrite w => OWrite w | NAbort w k => OAbort w k | NDlv d => ODlv1 d | NFwd q c => OFwd q c
    | NStop q => OStop q | NMid c => OMid1 c | NClose => OClose1
    end.

  (** A joint step observed as one of nginx's events is an nginx step on
      hop 1, whatever the back end is. *)
  Theorem jstepl_nstep S e S' : JStepLM S (nobs e) S' -> NStepM (j1 S) e (j1 S').
  Proof.
    destruct S as [s1 s2], S' as [s1' s2']. cbn [j1].
    destruct e; cbn; intros H; inversion H; subst.
    - apply NSWrite. assumption.
    - apply NSAbort. assumption.
    - apply NSDlv. assumption.
    - eapply NSFwd; eassumption.
    - eapply NSStop; eassumption.
    - eapply NSMid; eassumption.
    - apply NSClose. assumption.
  Qed.

  (** The back end's local events, and the same for them. *)
  Definition bobs (e : bev) : option obs :=
    match e with BRecv _ => None | BDlv d => Some (ODlv2 d) | BRead g c => Some (ORead2 g c) | BClose => Some OClose2 end.

  Theorem jstepl_bstep S b o S' : bobs b = Some o -> JStepLM S o S' -> BStepM (j2 S) b (j2 S').
  Proof.
    destruct S as [s1 s2], S' as [s1' s2']. cbn [j2].
    destruct b; cbn; intros E; try discriminate E; injection E as <-; intros H; inversion H; subst.
    - apply BSDlv. assumption.
    - apply BSRead. assumption.
    - apply BSClose. assumption.
  Qed.

  Theorem jstepl_fwd_b S q c S' : JStepLM S (OFwd q c) S' -> BStepM (j2 S) (BRecv (fwd_of hostv buffering part q)) (j2 S').
  Proof. destruct S as [s1 s2], S' as [s1' s2']. intros H. exact (proj2 (proj1 (fwd_joint s1 s2 q c s1' s2') H)). Qed.

  (** ** PC17: the same observed traces *)
  Definition RelPJ (x : st * st) (S : jst) : Prop := S = J (fst x) (snd x).

  Theorem par_chain_sim :
    ObsFwdSim jst obs (st * st) (pev nev bev) obs JInit JStepLM ParChainInit ParChain (@Some obs) chain_lab RelPJ.
  Proof.
    split.
    - intros [s1 s2] (I1 & I2). cbn in I1, I2. unfold SInit in *. subst. exists jinit. split; reflexivity.
    - intros [s1 s2] S p [s1' s2'] _ E St. unfold RelPJ in E. cbn in E. subst S.
      destruct (par_lab_some _ _ _ St) as (o & Lo).
      exists [o], (J s1' s2'). split; [eapply STStep; [apply (proj2 (jstepl_par s1 s2 o s1' s2')); exists p; split; [exact St|exact Lo]|apply STRefl]|].
      split; [reflexivity|]. cbn. rewrite Lo. reflexivity.
  Qed.

  Definition RelJP (S : jst) (x : st * st) : Prop := x = (j1 S, j2 S).

  Theorem chain_par_sim :
    ObsFwdSim (st * st) (pev nev bev) jst obs obs ParChainInit ParChain JInit JStepLM chain_lab (@Some obs) RelJP.
  Proof.
    split.
    - intros S I0. unfold JInit in I0. subst S. exists (init _ _ _, init _ _ _). split; [split; reflexivity|reflexivity].
    - intros [s1 s2] x o [s1' s2'] _ E St. unfold RelJP in E. cbn in E. subst x.
      apply jstepl_par in St as (p & Hp & Lp).
      exists [p], (s1', s2'). split; [eapply STStep; [exact Hp|apply STRefl]|]. split; [reflexivity|]. cbn. rewrite Lp. reflexivity.
  Qed.

  Theorem par_chain_conforms :
    Conforms (st * st) (pev nev bev) jst obs obs ParChainInit ParChain chain_lab JInit JStepLM (@Some obs).
  Proof. exact (conforms_sim _ _ _ _ _ _ _ _ _ _ _ RelPJ par_chain_sim). Qed.

  Theorem chain_par_conforms :
    Conforms jst obs (st * st) (pev nev bev) obs JInit JStepLM (@Some obs) ParChainInit ParChain chain_lab.
  Proof. exact (conforms_sim _ _ _ _ _ _ _ _ _ _ _ RelJP chain_par_sim). Qed.

  Theorem chain_par_traces t :
    FinTrace jst obs obs JInit JStepLM (@Some obs) t <-> FinTrace (st * st) (pev nev bev) obs ParChainInit ParChain chain_lab t.
  Proof. split; [apply chain_par_conforms|apply par_chain_conforms]. Qed.
End Chain.

(** ** PC18: substitution *)
Section Subst.
  Variables (SC EC SA EA SQ EQ : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option EA).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (InitQ : SQ -> Prop) (StepQ : SQ -> EQ -> SQ -> Prop).
  Variables (AloneA : EA -> Prop) (AloneQ : EQ -> Prop) (SyncA : EA -> EQ -> Prop).

  (** A simulation of more steps is a simulation of fewer. *)
  Lemma fwdsim_sub {SX EX SY EY OX : Type} (IX : SX -> Prop) (TX : SX -> EX -> SX -> Prop) (IY : SY -> Prop)
      (TY TY' : SY -> EY -> SY -> Prop) (oX : EX -> option OX) (oY : EY -> option OX) R :
    (forall y e y', TY' y e y' -> TY y e y') ->
    ObsFwdSim SX EX SY EY OX IX TX IY TY oX oY R -> ObsFwdSim SX EX SY EY OX IX TX IY TY' oX oY R.
  Proof. intros Sub (Hi & Hs). split; [exact Hi|intros c a e c' Ha Ra St; exact (Hs c a e c' Ha Ra (Sub _ _ _ St))]. Qed.

  Abbreviation ParC := (Par SC EC SQ EQ StepC StepQ (AloneC EC EA oC AloneA) AloneQ (SyncC EC EA EQ oC SyncA)).
  Abbreviation ParA := (Par SA EA SQ EQ StepA StepQ AloneA AloneQ SyncA).

  (** The partner's steps leave the left state alone, so a step-closed
      domain of the left component stays step-closed. *)
  Lemma par_back_l (DS : SC -> Prop) :
    (forall c e c', StepC c e c' -> DS c' -> DS c) ->
    forall x p x', ParC x p x' -> DS (fst x') -> DS (fst x).
  Proof. intros Back x p x' St. destruct St; cbn; eauto. Qed.

  Theorem subst_l_on (DS : SC -> Prop) Rel :
    (forall c e c', StepC c e c' -> DS c' -> DS c) ->
    ObsFwdSim SA EA SC EC EA InitA StepA InitC (fun c e c' => StepC c e c' /\ DS c') (@Some EA) oC Rel ->
    ConformsOn (SC * SQ) (pev EC EQ) (SA * SQ) (pev EA EQ) (pev EA EQ)
      (ParInit SC SQ InitC InitQ) ParC (par_oC EC EA EQ oC)
      (ParInit SA SQ InitA InitQ) ParA (@Some (pev EA EQ)) (fun _ x => DS (fst x)).
  Proof.
    intros Back Hs.
    apply (conforms_on_sim _ _ _ _ _ _ _ _ _ _ _ (fun x => DS (fst x)) (fun c a => Rel (fst c) (fst a) /\ snd c = snd a)).
    - exact (par_back_l DS Back).
    - pose proof (par_sim_l SC EC SA EA SQ EQ InitC (fun c e c' => StepC c e c' /\ DS c') oC InitA StepA InitQ StepQ
        AloneA AloneQ SyncA Rel Hs) as Hp.
      eapply fwdsim_sub; [|exact Hp].
      intros x p x' (St & Dx). destruct St as [c c' q e Al Sc|c q q' e Al Sq|c c' q q' e eq Sy Sc Sq].
      + apply ParL; [exact Al|split; [exact Sc|exact Dx]].
      + apply ParR; [exact Al|exact Sq].
      + apply ParS; [exact Sy|split; [exact Sc|exact Dx]|exact Sq].
  Qed.

  Theorem subst_l Rel :
    ObsFwdSim SA EA SC EC EA InitA StepA InitC StepC (@Some EA) oC Rel ->
    Conforms (SC * SQ) (pev EC EQ) (SA * SQ) (pev EA EQ) (pev EA EQ)
      (ParInit SC SQ InitC InitQ) ParC (par_oC EC EA EQ oC)
      (ParInit SA SQ InitA InitQ) ParA (@Some (pev EA EQ)).
  Proof.
    intros Hs. exact (conforms_sim _ _ _ _ _ _ _ _ _ _ _ _
      (par_sim_l SC EC SA EA SQ EQ InitC StepC oC InitA StepA InitQ StepQ AloneA AloneQ SyncA Rel Hs)).
  Qed.
End Subst.

Section SubstR.
  Variables (SP EP SC EC SA EA : Type).
  Variables (InitP : SP -> Prop) (StepP : SP -> EP -> SP -> Prop).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option EA).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (AloneP : EP -> Prop) (AloneA : EA -> Prop) (SyncA : EP -> EA -> Prop).

  Theorem subst_r Rel :
    ObsFwdSim SA EA SC EC EA InitA StepA InitC StepC (@Some EA) oC Rel ->
    Conforms (SP * SC) (pev EP EC) (SP * SA) (pev EP EA) (pev EP EA)
      (ParInit SP SC InitP InitC) (Par SP EP SC EC StepP StepC AloneP (AloneCR EC EA oC AloneA) (SyncCR EP EC EA oC SyncA))
      (par_oCR EP EC EA oC)
      (ParInit SP SA InitP InitA) (Par SP EP SA EA StepP StepA AloneP AloneA SyncA) (@Some (pev EP EA)).
  Proof.
    intros Hs. exact (conforms_sim _ _ _ _ _ _ _ _ _ _ _ _
      (par_sim_r SP EP SC EC SA EA InitP StepP InitC StepC oC InitA StepA AloneP AloneA SyncA Rel Hs)).
  Qed.
End SubstR.

(** A domain conformance followed by a conformance. *)
Section Then.
  Variables (S1 E1 S E S2 E2 O : Type).
  Variables (Init1 : S1 -> Prop) (Step1 : S1 -> E1 -> S1 -> Prop) (o1 : E1 -> option E).
  Variables (Init : S -> Prop) (Step : S -> E -> S -> Prop) (o : E -> option O).
  Variables (Init2 : S2 -> Prop) (Step2 : S2 -> E2 -> S2 -> Prop) (o2 : E2 -> option O).

  Theorem conforms_on_then D :
    ConformsOn S1 E1 S E E Init1 Step1 o1 Init Step (@Some E) D ->
    Conforms S E S2 E2 O Init Step o Init2 Step2 o2 ->
    ConformsOn S1 E1 S2 E2 O Init1 Step1 (obind E1 E O o1 o) Init2 Step2 o2 D.
  Proof.
    intros H1 H2 h c Hh Dc. rewrite <- proj_proj. apply H2.
    destruct (H1 h c Hh Dc) as (h' & a & Ha & Ea). exists h', a. split; [exact Ha|]. rewrite <- Ea, proj_some. reflexivity.
  Qed.

  Theorem conforms_then :
    Conforms S1 E1 S E E Init1 Step1 o1 Init Step (@Some E) ->
    Conforms S E S2 E2 O Init Step o Init2 Step2 o2 ->
    Conforms S1 E1 S2 E2 O Init1 Step1 (obind E1 E O o1 o) Init2 Step2 o2.
  Proof. exact (conforms_trans_vis S1 E1 S E S2 E2 O Init1 Step1 o1 Init Step o Init2 Step2 o2). Qed.
End Then.

(** Both sides at once: an implementation [C] of the left profile [A] on
    a domain, an implementation [CB] of the right profile [B]. *)
Section Both.
  Variables (SC EC SA EA SCB ECB SB EB : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option EA).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (InitCB : SCB -> Prop) (StepCB : SCB -> ECB -> SCB -> Prop) (oB : ECB -> option EB).
  Variables (InitB : SB -> Prop) (StepB : SB -> EB -> SB -> Prop).
  Variables (AloneA : EA -> Prop) (AloneB : EB -> Prop) (SyncAB : EA -> EB -> Prop).

  Definition AloneCB : ECB -> Prop := AloneCR ECB EB oB AloneB.
  Definition SyncACB : EA -> ECB -> Prop := SyncCR EA ECB EB oB SyncAB.

  Abbreviation ParCC := (Par SC EC SCB ECB StepC StepCB (AloneC EC EA oC AloneA) AloneCB (SyncC EC EA ECB oC SyncACB)).
  Abbreviation ParAB := (Par SA EA SB EB StepA StepB AloneA AloneB SyncAB).

  Definition both_o (p : pev EC ECB) : option (pev EA EB) :=
    obind (pev EC ECB) (pev EA ECB) (pev EA EB) (par_oC EC EA ECB oC) (par_oCR EA ECB EB oB) p.

  Theorem subst_both_on (DS : SC -> Prop) RelC RelB :
    (forall c e c', StepC c e c' -> DS c' -> DS c) ->
    ObsFwdSim SA EA SC EC EA InitA StepA InitC (fun c e c' => StepC c e c' /\ DS c') (@Some EA) oC RelC ->
    ObsFwdSim SB EB SCB ECB EB InitB StepB InitCB StepCB (@Some EB) oB RelB ->
    ConformsOn (SC * SCB) (pev EC ECB) (SA * SB) (pev EA EB) (pev EA EB)
      (ParInit SC SCB InitC InitCB) ParCC both_o
      (ParInit SA SB InitA InitB) ParAB (@Some (pev EA EB)) (fun _ x => DS (fst x)).
  Proof.
    intros Back HC HB. unfold both_o.
    eapply conforms_on_then.
    - exact (subst_l_on SC EC SA EA SCB ECB InitC StepC oC InitA StepA InitCB StepCB AloneA AloneCB SyncACB DS RelC Back HC).
    - exact (subst_r SA EA SCB ECB SB EB InitA StepA InitCB StepCB oB InitB StepB AloneA AloneB SyncAB RelB HB).
  Qed.
End Both.

(** ** PC18, both sides on a domain

    [subst_both_on] lets only the left implementation need a domain.  A
    back end whose simulation also holds only on a domain of its own
    states uses [subst_both_on2]: the composition conforms on the runs
    whose final state is in both domains.  Each domain is step-closed in
    the composition ([par_back_both]); neither is dropped. *)
Section Both2.
  Variables (SC EC SA EA SCB ECB SB EB : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option EA).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (InitCB : SCB -> Prop) (StepCB : SCB -> ECB -> SCB -> Prop) (oB : ECB -> option EB).
  Variables (InitB : SB -> Prop) (StepB : SB -> EB -> SB -> Prop).
  Variables (AloneA : EA -> Prop) (AloneB : EB -> Prop) (SyncAB : EA -> EB -> Prop).
  Variables (DS : SC -> Prop) (DB : SCB -> Prop).

  Abbreviation ParCC := (Par SC EC SCB ECB StepC StepCB (AloneC EC EA oC AloneA) (AloneCB ECB EB oB AloneB)
                           (SyncC EC EA ECB oC (SyncACB EA ECB EB oB SyncAB))).
  Abbreviation ParAB := (Par SA EA SB EB StepA StepB AloneA AloneB SyncAB).

  Lemma par_back_both :
    (forall c e c', StepC c e c' -> DS c' -> DS c) -> (forall c e c', StepCB c e c' -> DB c' -> DB c) ->
    forall x p x', ParCC x p x' -> DS (fst x') /\ DB (snd x') -> DS (fst x) /\ DB (snd x).
  Proof. intros BS BB x p x' St. destruct St; cbn; intros [? ?]; split; eauto. Qed.

  Lemma par_reach_both a b : Reach (SA * SB) (pev EA EB) (ParInit SA SB InitA InitB) ParAB (a, b) ->
    Reach SA EA InitA StepA a /\ Reach SB EB InitB StepB b.
  Proof.
    intros H. remember (a, b) as x eqn:Ex. revert a b Ex. induction H as [x Ix|x e x' H IH St]; intros a b ->.
    - destruct Ix as [Ia Ib]. split; apply RInit; assumption.
    - inversion St; subst; destruct (IH _ _ eq_refl) as [Ha Hb]; split; try assumption; eapply RNext; eassumption.
  Qed.

  Theorem par_sim_both RelC RelB :
    ObsFwdSim SA EA SC EC EA InitA StepA InitC (fun c e c' => StepC c e c' /\ DS c') (@Some EA) oC RelC ->
    ObsFwdSim SB EB SCB ECB EB InitB StepB InitCB (fun c e c' => StepCB c e c' /\ DB c') (@Some EB) oB RelB ->
    ObsFwdSim (SA * SB) (pev EA EB) (SC * SCB) (pev EC ECB) (pev EA EB)
      (ParInit SA SB InitA InitB) ParAB (ParInit SC SCB InitC InitCB)
      (fun x p x' => ParCC x p x' /\ (DS (fst x') /\ DB (snd x')))
      (@Some (pev EA EB)) (both_o EC EA ECB EB oC oB) (fun x a => RelC (fst x) (fst a) /\ RelB (snd x) (snd a)).
  Proof.
    intros (HiC & HsC) (HiB & HsB). split.
    - intros [c b] (Ic & Ib). destruct (HiC c Ic) as (a & Ia & Ra). destruct (HiB b Ib) as (a2 & Ia2 & Ra2).
      exists (a, a2). split; [split; assumption|split; assumption].
    - intros [c b] [a a2] p [c' b'] Hr (Ra & Rb) (St & Dc & Db). cbn [fst snd] in *.
      destruct (par_reach_both a a2 Hr) as [Ha Ha2].
      inversion St as [? ? ? e Al Sc|? ? ? e Al Sb|? ? ? ? e1 e2 Sy Sc Sb]; subst.
      + destruct (HsC c a e c' Ha Ra (conj Sc Dc)) as (es & a' & Sa & Ra' & Eo). unfold AloneC in Al.
        unfold both_o, obind, par_oC, par_oCR. cbn in Eo. destruct (oC e) as [v|] eqn:Ev.
        * exists [PL v], (a', a2). split; [|split; [split; assumption|unfold both_o, obind, par_oC, par_oCR; cbn; rewrite Ev; reflexivity]].
          eapply STStep; [apply ParL; [exact Al|exact (star_visible SA EA StepA a es a' v Sa Eo)]|apply STRefl].
        * exists [], (a, a2). pose proof (star_silent SA EA StepA a es a' Sa Eo) as ->.
          split; [apply STRefl|split; [split; assumption|unfold both_o, obind, par_oC, par_oCR; cbn; rewrite Ev; reflexivity]].
      + destruct (HsB b a2 e b' Ha2 Rb (conj Sb Db)) as (es & a2' & Sa & Rb' & Eo). unfold AloneCB, AloneCR in Al.
        unfold both_o, obind, par_oC, par_oCR. cbn in Eo. destruct (oB e) as [v|] eqn:Ev.
        * exists [PR v], (a, a2'). split; [|split; [split; assumption|unfold both_o, obind, par_oC, par_oCR; cbn; rewrite Ev; reflexivity]].
          eapply STStep; [apply ParR; [exact Al|exact (star_visible SB EB StepB a2 es a2' v Sa Eo)]|apply STRefl].
        * exists [], (a, a2). pose proof (star_silent SB EB StepB a2 es a2' Sa Eo) as ->.
          split; [apply STRefl|split; [split; assumption|unfold both_o, obind, par_oC, par_oCR; cbn; rewrite Ev; reflexivity]].
      + unfold SyncC, SyncACB, SyncCR in Sy.
        destruct (oC e1) as [v|] eqn:Ev; [|destruct Sy]. destruct (oB e2) as [w|] eqn:Ew; [|destruct Sy].
        destruct (HsC c a e1 c' Ha Ra (conj Sc Dc)) as (es & a' & Sa & Ra' & Eo). cbn in Eo. rewrite Ev in Eo.
        destruct (HsB b a2 e2 b' Ha2 Rb (conj Sb Db)) as (es2 & a2' & Sa2 & Rb' & Eo2). cbn in Eo2. rewrite Ew in Eo2.
        exists [PS v w], (a', a2'). split; [|split; [split; assumption|]].
        * eapply STStep; [apply ParS; [exact Sy|exact (star_visible SA EA StepA a es a' v Sa Eo)
            |exact (star_visible SB EB StepB a2 es2 a2' w Sa2 Eo2)]|apply STRefl].
        * unfold both_o, obind, par_oC, par_oCR. cbn. rewrite Ev, Ew. reflexivity.
  Qed.

  Theorem subst_both_on2 RelC RelB :
    (forall c e c', StepC c e c' -> DS c' -> DS c) -> (forall c e c', StepCB c e c' -> DB c' -> DB c) ->
    ObsFwdSim SA EA SC EC EA InitA StepA InitC (fun c e c' => StepC c e c' /\ DS c') (@Some EA) oC RelC ->
    ObsFwdSim SB EB SCB ECB EB InitB StepB InitCB (fun c e c' => StepCB c e c' /\ DB c') (@Some EB) oB RelB ->
    ConformsOn (SC * SCB) (pev EC ECB) (SA * SB) (pev EA EB) (pev EA EB)
      (ParInit SC SCB InitC InitCB) ParCC (both_o EC EA ECB EB oC oB)
      (ParInit SA SB InitA InitB) ParAB (@Some (pev EA EB)) (fun _ x => DS (fst x) /\ DB (snd x)).
  Proof.
    intros BS BB HC HB.
    apply (conforms_on_sim _ _ _ _ _ _ _ _ _ _ _ (fun x => DS (fst x) /\ DB (snd x)) (fun x a => RelC (fst x) (fst a) /\ RelB (snd x) (snd a))).
    - exact (par_back_both BS BB).
    - exact (par_sim_both RelC RelB HC HB).
  Qed.
End Both2.
