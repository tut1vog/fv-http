(** * IV1083 (file DeltaMixWide): the domain of IV-XIV-D2-B2

    [Every]: a run of IV-XIV-D2-A ([DeltaChunkSafe.Cwide], with those of
    IV-XIV-B in it), or a run of [DeltaMixSafe.Mwide]: any number of requests
    on one kept connection, with a length or in chunks, together with
    responses that HAProxy passes on while they come, and with a refusal of
    HAProxy's own.

    - [every_embeds]: the domain of before, [DeltaSeqWide.Either], is a part,
      and its deeds, as they are told now, are the same ([every_same]).  What
      D2-B told when it was closed is compared in [DeltaSeqBefore];
    - [every_no_desync]: no desync in the sense of SD 2.0, in all of it.

    The second case now has what only the first had: a response under way and
    a refusal, and behind a chunked request too.  It is still a union: in
    [Mwide] whatever was written to the client counts as given to it, and in
    the first case the client's side can take it in part, or be lost
    (IV-O460).  No axiom. *)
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
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation E t := (x_e (nx t)).
Local Abbreviation mlog t := (HapBack.b_log (p_back (hp t))).
Local Abbreviation att t := (n_att (t_n K t)).


Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).
Local Abbreviation Here := (Here K cap B).
Local Abbreviation asks_t := (asks_t K).
Local Abbreviation begun := (begun K).
Local Abbreviation made := (made K).
Local Abbreviation text s := (text K s).
Local Abbreviation out_items := (out_items K).
Local Abbreviation last_item := (last_item K).
Local Abbreviation dropped := (dropped K).
Local Abbreviation up_items := (up_items K).
Local Abbreviation no_of := (no_of K).


Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation FStep := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation asks_c := (asks_c K B).
Local Abbreviation front_items := (front_items K).
Local Abbreviation frame_of := (frame_of K).
Local Abbreviation tab_of := (tab_of K B).
Local Abbreviation hs t := (h_s K (t_e K t)).
Local Abbreviation hl t := (h_l K (t_e K t)).
Local Abbreviation seen t := (HapNums.seen K (s_f K (hs t))).

Local Abbreviation Past w := (forall k, HapDemux.d_st K w <> HapState.MHdr k).

Local Abbreviation wire t := (i_wire (x_i (nx t))).

Local Abbreviation Whole := (RplyStream.Whole K).

Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation wst := (wst K).
Local Abbreviation base := (base K).
Local Abbreviation tab_w := (tab_w K B).
Local Abbreviation wrun := (wrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation wstep := (wstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Here_w := (Here_w K cap B).

Local Abbreviation TabFact_g := DeltaPendTab.TabFact_g.
Local Abbreviation now p := (HapFeed.cur K (s_f K (hs (pl_t K p)))).
Local Abbreviation lives t := (j_lives (x_j (nx t))).
Local Abbreviation sent t := (sent_of K (hs t)).

Local Abbreviation chst := (chst K).
Local Abbreviation cstp := (cstp K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation crun_ := (crun_ K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Here_c := (Here_c K cap B).
Local Abbreviation cbase := (cbase K).
Local Abbreviation tab_c := (tab_c K B).
Local Abbreviation way_c := (way_c K).
Local Abbreviation C_run := (C_run K).
Local Abbreviation C_ch := (C_ch K).
Hypothesis LB : length B <= cap.
Local Abbreviation J := (Compose.joint (seq_proxy K Kq C kf cap B) (sq_origin (NgxReadsAs.ocd V Call Disp PCall KR IR BR CR K0 Expects))).
Local Abbreviation Cwide := (Cwide K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Jm := (Compose.joint (mix_proxy K Kq C kf cap B) (sq_origin (NgxReadsAs.ocd V Call Disp PCall KR IR BR CR K0 Expects))).
Local Abbreviation Mwide := (Mwide K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects Cl B).
Local Abbreviation Swide := (Swide K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects Cl B).
Inductive history_ : Type := OneMore_ (h : nat -> chst) | Mixed (h : nat -> Jm).
Definition Every (x : history_) (M : nat) : Prop := match x with OneMore_ h => Cwide h M | Mixed h => Mwide h M end.
Definition deeds_e (x : history_) (M : nat) : TRDesync.deed line_t -> Prop := match x with OneMore_ h => C_deeds K B h M | Mixed h => M_deeds K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B h M end.
Definition took_e (x : history_) (M : nat) : line_t -> nat -> xid -> Prop := match x with OneMore_ h => C_took K B h M | Mixed h => DeltaMixSafe.M_took K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B h M end.
Definition unsent_e (x : history_) (M : nat) : line_t -> nat -> Prop := match x with OneMore_ h => C_unsent K B h M | Mixed h => M_unsent K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B h M end.
(** Where a history of before is now. *)
Local Abbreviation history := (DeltaSeqWide.history K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0).
Local Abbreviation Either := (DeltaSeqWide.Either K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Definition here (x : history) : history_ := match x with OneMore _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => OneMore_ h | Many _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => Mixed (fun k => up K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects B (h k)) end.
Theorem every_embeds x M : Either x M -> Every (here x) M.
Proof. destruct x as [h|h]; intros A; [exact A|]. exact (mix_embeds K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects Cl B h M A). Qed.
Theorem every_same x M : (forall d, deeds_e (here x) M d <-> deeds_of K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 x M d) /\
  (forall l y n, took_e (here x) M l y n <-> took_of K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 x M l y n) /\ forall l y, unsent_e (here x) M l y <-> unsent_of K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 x M l y.
Proof. destruct x as [h|h]; (split; [|split]); intros; try reflexivity; [apply (mix_deeds K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects Cl)|apply (mix_took K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects Cl)|apply (mix_unsent K Kq C kf cap V Call Disp PCall KR IR BR CR K0 Expects Cl)]. Qed.
Theorem every_no_desync x M : Every x M -> ~ TRUnits.Desync_u (deeds_e x M) (took_e x M) (unsent_e x M).
Proof.
  destruct x as [h|h]; intros A.
  - exact (chunk_no_desync K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A).
  - exact (mix_no_desync K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A).
Qed.
End GEN.
