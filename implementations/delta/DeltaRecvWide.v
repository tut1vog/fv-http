(** * IV1095 (file DeltaRecvWide): the domain of IV-XIV-D2-C1

    [Each]: a run of IV-XIV-D2-A ([DeltaChunkSafe.Cwide]), or a run of
    [DeltaRecv.Rwide]: any number of requests on one kept connection, with
    responses under way and a refusal of HAProxy's own, and what was made,
    what was written, what has come and what was acknowledged are four places.

    - [each_embeds], [each_same]: the domain of before, [DeltaMixWide.Every],
      is a part, with the same deeds.  There all that is made has come;
    - [each_no_desync]: no desync in the sense of SD 2.0, in all of it.
      Nothing is asked of the client.
    What the client reads is not told here; that is [DeltaCliRead].  It is
    still a union: D2-A has responses that end with the connection, and
    these are not behind one another here.  No axiom. *)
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
From IVDelta Require DeltaPartial DeltaReply.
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
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow DeltaFlowOn.
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState DeltaAnyTab DeltaAnyOn DeltaAnyHalf DeltaAnyRefuse.
From IVDelta Require Import DeltaLaid DeltaFactTR DeltaCore DeltaHalf DeltaReuse.
From DMCommon Require Compose.
From DMJoint Require NgxReadsAs.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From FvHttp Require Import H1Ser HSSend HapReqLine HapHeaders HapReq HapFwd.
From HapFV Require Import HapOct HapState HapDemux.
From FvHapBridge Require Import HapHtx HapEmit.
From IVLife Require Import HapOutput.
From IVDelta Require Import DeltaGiveUp DeltaPend DeltaPendTab DeltaAnyRead DeltaAnyRefuse DeltaAnySafe DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead.
From IVDelta Require Import DeltaPend DeltaPendTab DeltaAnyRefuse DeltaAnySafe DeltaChunkRun DeltaChunkSafe.
From IVDelta Require Import DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf DeltaSeqSafe DeltaSeqWide DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe.
From IVDelta Require Import DeltaMixWide DeltaRecv.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)) (HM : HeadMarks (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variable rp : RProfile.
Hypothesis LB : length B <= cap.
Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation old_h := (history_ K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0).
Inductive history_r : Type := OneMore_r (h : nat -> chst K) | Placed (h : nat -> rj K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B).
Definition Each (x : history_r) (M : nat) : Prop := match x with OneMore_r h => Cwide K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M | Placed h => Rwide K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects Cl B h M end.
Definition deeds_r (x : history_r) (M : nat) : TRDesync.deed line_t -> Prop := match x with OneMore_r h => C_deeds K B h M | Placed h => R_deeds K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B h M end.
Definition took_r (x : history_r) (M : nat) : line_t -> nat -> xid -> Prop := match x with OneMore_r h => C_took K B h M | Placed h => DeltaRecv.R_took K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B h M end.
Definition unsent_r (x : history_r) (M : nat) : line_t -> nat -> Prop := match x with OneMore_r h => C_unsent K B h M | Placed h => R_unsent K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B h M end.
(** Where a history of before is now: all has come. *)
Definition here_r (x : old_h) : history_r := match x with OneMore_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => OneMore_r h | Mixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => Placed (fun k => RJ K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B (h k) (full K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B (h k))) end.
Theorem each_embeds x M : Every K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp x M -> Each (here_r x) M.
Proof. destruct x as [h|h]; intros A; [exact A|]. exact (recv_embeds K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KR IR BR CR K0 Expects Cl B LB h M A). Qed.
Theorem each_same x M : (forall d, deeds_r (here_r x) M d <-> deeds_e K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 x M d) /\
  (forall l y n, took_r (here_r x) M l y n <-> took_e K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 x M l y n) /\ forall l y, unsent_r (here_r x) M l y <-> unsent_e K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 x M l y.
Proof. destruct x as [h|h]; (split; [|split]); intros; try reflexivity; [apply recv_deeds|apply recv_took|apply recv_unsent]. Qed.
Theorem each_no_desync x M : Each x M -> ~ TRUnits.Desync_u (deeds_r x M) (took_r x M) (unsent_r x M).
Proof.
  destruct x as [h|h]; intros A.
  - exact (chunk_no_desync K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A).
  - exact (recv_no_desync K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A).
Qed.
End GEN.
