(** * IV978, IV980 (file DeltaStreamJoint): the joint executions of IV-XII-C
      under a streaming run

    Each step of the run that passes a response on while it comes is some
    steps of the smaller run ([RplyStream.steps_down]).  So a history of the
    smaller run goes on under each streaming run ([history_on]).  If the
    history made there is in the domain of [DeltaJoint], a joint execution
    that was chosen before goes on too ([stream_joint]).  Not shown: that it
    always is.

    That execution has the responses that were passed on whole.  A response
    under way is in none of its records before it is complete, although the
    client may have part of it ([DeltaStreamWit.two_ways]); if it is cut it
    never is.  [DeltaStream.no_follower] says why HF-X cannot have it at the
    time.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets RResp5 RField5.
From FvHttp Require SNTarget HFTargetUri HFNegotiate Ambiguity.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdKeeps HapRelay HapRespSrc HapRespObs HccView.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire HccWhose HccEarlyRun HccXSeen NgxOctets HccOctets HccXLook HapSpans NgxSpans.
From FvHttp Require Import XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView.
From FvHapBridge Require HeadStop.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst.
From FvHttp Require Import RHop4 Response XTwo.
From FvHttp Require Sender HFExact.
From IVLife Require Import HccTwoSafe.
From FvHttp Require Import RRole HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops XTwoEx UHfx UHfx2.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
From FvHttp Require Import HFPersist TREnds TRBook QAFrame QAPace.
From IVDelta Require Import DeltaText DeltaLife DeltaCover DeltaTexts DeltaNgx DeltaFollow DeltaUp.
From IVDelta Require DeltaLead.
From IVDelta Require Import DeltaWhose DeltaDuo DeltaDown.
From FvHttp Require QARead.
From IVDelta Require Import DeltaHop DeltaEnds DeltaBoth.
From IVLife Require Import RplyLook NgxShut RplyPlus.
From IVLife Require Import RespEvents HccClient HccInterim.

From IVDelta Require Import DeltaPast DeltaShut DeltaSide DeltaSent.
From IVLife Require Import RplyPart RplyStream.
From IVDelta Require Import DeltaJoint.
Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (cx : HFTargetUri.inbound).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must).
Hypotheses (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).

Local Abbreviation Goes := (Goes K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp).
Local Abbreviation Dom := (Dom K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation JointRel := (JointRel K B qs ck cd sd su).
Local Abbreviation Same_past := (Same_past K).
Local Abbreviation usteps := (under_steps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FSteps := (fsteps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).

(** ** The history goes on *)
Lemma goes_on g M p' : Goes g M -> usteps (g M) p' -> exists g' M', M <= M' /\ Same_past g g' M /\ Goes g' M' /\ g' M' = p'.
Proof.
  intros G U. remember (g M) as p eqn:E. induction U as [p|p p1 p2 U IH St].
  - exists g, M. split; [apply le_n|]. split; [intros k _; reflexivity|]. auto.
  - destruct (IH E) as (g1 & M1 & L & Sp & (G0 & G1) & E1). exists (fun k => if k <=? M1 then g1 k else p2), (S M1).
    assert (Lo : forall k, k <= M1 -> (if k <=? M1 then g1 k else p2) = g1 k) by (intros k Lk; rewrite (proj2 (Nat.leb_le _ _) Lk); reflexivity).
    assert (Hi : (if S M1 <=? M1 then g1 (S M1) else p2) = p2) by (rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r M1)); reflexivity).
    split; [lia|]. split; [intros k Lk; rewrite Lo by lia; apply Sp; exact Lk|]. split; [|exact Hi]. split; [rewrite Lo by lia; exact G0|].
    intros k Lk. destruct (Nat.eq_dec k M1) as [->|N]; [rewrite Hi, Lo by lia; rewrite E1; exact St|rewrite !Lo by lia; apply G1; lia].
Qed.
Theorem history_on g M s s' : Goes g M -> g M = st_p K s -> FSteps s s' -> exists g' M', M <= M' /\ Same_past g g' M /\ Goes g' M' /\ g' M' = st_p K s'.
Proof. intros G E F. apply (goes_on g M _ G). rewrite E. eapply steps_down. exact F. Qed.
(** A streaming run has a history of the smaller one behind it, from the start. *)
Theorem history_there s : FRun s -> exists g M, Goes g M /\ g 0 = plus0 K Kq C B /\ g M = st_p K s.
Proof.
  induction 1 as [|s s' R (g & M & G & E0 & E) St].
  - exists (fun _ => plus0 K Kq C B), 0. split; [split; [constructor|intros k Lk; lia]|auto].
  - assert (F : FSteps s s') by (eapply FSS; [apply FS0|exact St]). destruct (history_on g M s s' G E F) as (g' & M' & L & Sp & G' & E'). exists g', M'. split; [exact G'|]. split; [rewrite (Sp 0 (Nat.le_0_l M)); exact E0|exact E'].
Qed.

(** ** The joint execution goes on with it *)
Theorem stream_joint g M J s s' : Goes g M -> g M = st_p K s -> JointRel g M J -> FSteps s s' ->
  exists g' M', M <= M' /\ Same_past g g' M /\ Goes g' M' /\ g' M' = st_p K s' /\ (Dom g' M' -> exists J', Extends J J' /\ JointRel g' M' J').
Proof.
  intros G E A F. destruct (history_on g M s s' G E F) as (g' & M' & L & Sp & G' & E'). exists g', M'. do 4 (split; [assumption|]). intros D. eapply joint_on; [..|exact A|exact D|exact Sp|exact L]; eassumption.
Qed.
End GEN.
