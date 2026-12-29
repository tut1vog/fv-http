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
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow DeltaFlowOn.
From IVDelta Require Import DeltaJoint DeltaFlowJoint.
From IVDelta Require Import DeltaFact.
From FvHttp Require HFExpect.
From IVDelta Require Import DeltaLaid DeltaSeen DeltaFactTR DeltaCore.
From IVDelta Require DeltaFinal.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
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

Local Abbreviation SDom := (SDom K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation str := (str K).
(** ** What a history says and does

    All of it is read from the states of the client, HAProxy and nginx
    ([DeltaSeen.Seen]) up to the moment [M], whatever is still under way. *)
Local Abbreviation seen h M := (Seen_to K B qs h M).
Definition IV_facts (h : nat -> str) (M : nat) : @TRCommon.fact xid line -> Prop := Said (seen h M).
Definition IV_deeds (h : nat -> str) (M : nat) : TRDesync.deed line -> Prop := Did (seen h M).
Definition IV_took (h : nat -> str) (M : nat) : line -> nat -> xid -> Prop := Took_ (seen h M).
Definition IV_unsent (h : nat -> str) (M : nat) : line -> nat -> Prop := Unsent_ (seen h M).
Theorem iv_laid h M : SDom h M -> Laid (seen h M) M.
Proof. intros D. exact (seen_laid K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs cx HS rp DeltaFinal.cd0 DeltaFinal.cu0 DeltaFinal.sd0 DeltaFinal.su0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl hstd h M D). Qed.
(** *** The five clauses, and that with the octets that are taken *)
Theorem iv_core h M : SDom h M -> TRCommon.Core (IV_facts h M).
Proof. intros D. exact (core_of _ _ (iv_laid h M D)). Qed.
Theorem iv_core_units h M : SDom h M -> TRCommon.Core (TRUnits.With_units (IV_facts h M) (IV_took h M) (IV_unsent h M)).
Proof. intros D. exact (core_units _ _ (iv_laid h M D)). Qed.
Theorem iv_backed h M : SDom h M -> TRTwice.Backed (IV_facts h M) (IV_deeds h M).
Proof. intros D. exact (backed_of _ _ (iv_laid h M D)). Qed.
Theorem iv_sourced h M l x n : SDom h M -> IV_took h M l x n -> ~ IV_unsent h M l x.
Proof. intros D. exact (sourced_iv _ _ (iv_laid h M D) l x n). Qed.
(** ** The history has no desync in the sense of SD 2.0 *)
Theorem haproxy_nginx_sd2_no_desync h M : SDom h M -> ~ TRUnits.Desync_u (IV_deeds h M) (IV_took h M) (IV_unsent h M).
Proof. intros D. exact (TRHistMade.five_enough_u _ _ _ _ (iv_backed h M D) (iv_core_units h M D)). Qed.
End GEN.
