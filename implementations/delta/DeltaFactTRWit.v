(** * IV999 (file DeltaFactTRWit): the two ways of [DeltaFactWit] in the
      facts of SD 2.0

    What [Facts_IV] and [Deeds_IV] have of the response that begins at the
    octet 25 of the connection of the client.  While it is passed on, a part
    of it is claimed.  When it was generated to its end and sent, the whole
    is claimed.  When nginx closed early, it is given up, and at no moment
    the whole is claimed, by HAProxy or by the client.

    No claim is made that a history is safe.  Runs of function models: no
    octet was sent to a real program.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RResp5 RField5.
From FvHttp Require SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose HccCloseWit NgxJoint HapPtr HccJoint HccJointWit.
From IVLife Require HapPartial NgxPartial HapStops.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed HccFeedWit NgxLate NgxLateRun NgxLateNext HccLate HccLateWit.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HccEarlyWit HccEarlyTwo NgxOctets HapNums NgxPlace HapWire HccWhose.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccEarlyRun HccOctets HccXLess HccXSeen.
From FvHttp Require Import HFOctets XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView HFUri HFConnEx Exec.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope nat_scope.

From IVLife Require Import HccXRun HccXLook HccXSafe HccPlainRun.
From IVLife Require Import HccXSafeWit HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst HccTwoSafe.
From FvHttp Require Import XTwo.

From IVLife Require Import HccTwoWit.
From FvHttp Require Import HFContext HFServerRead HFConn HFClientConn HFServerConn HFXRun HFXInst QAFrame QAPace.
From IVLife Require Import NgxShut RplyLook RplyPlus.
From IVDelta Require DeltaTexts DeltaUp DeltaDown DeltaBoth DeltaReply.
From IVLife Require Import RplyPart RplyCli RplyStream.
From IVDelta Require Import DeltaBothWit DeltaReplyWit.
From IVDelta Require DeltaStream.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation cgot t := (HccClient.c_got (t_k unit t)).
Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation ENV2 := (Env2 unit 1024 hd2 QS [] cxh).
Local Abbreviation WAIT := (DeltaTexts.wait_on unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] QS [] cxh rstrict).
Local Abbreviation PAIR := (DeltaBoth.Pair unit hd2 QS).
Local Abbreviation wrote t := (l_W (h_l unit (t_e unit t))).

Local Abbreviation SCENE := (Scene unit 1024 hd2 QS []).
Local Abbreviation Xs := (xstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 true).
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Abbreviation Sst := (Sst unit).
Local Abbreviation Est := (Est unit).
Local Abbreviation had := (had unit hd2).
Local Abbreviation TSTEP := (tstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation St2 f x n := (Est hd2 (Sst f (fst x)) (snd x) th n).
Local Abbreviation PSTEP := (pstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation PLRUN := (plrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation FSTEP := (fstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation FSTEPS := (fsteps unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation FRUN := (frun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
From FvHttp Require Import HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require DeltaDuo DeltaSent DeltaJoint DeltaJointWit.
From IVDelta Require Import DeltaStreamWit DeltaFlow DeltaFlowOn DeltaFlowJoint.
Local Ltac facts := first [eassumption|exact cf_ok|exact cf_quiet|exact cf_init|exact cf_reads|exact cap_ok|exact ok1|exact asks_same|exact NgxHFWitness.calls|exact HapStops.cf_stops|exact (fun i X => X)|exact (fun x X => False_ind _ X)].
Local Abbreviation cp k := (Cur m_post hh true 3 k).
Local Abbreviation Str := (Str unit).
Local Abbreviation the := (text unit).
Local Abbreviation at_t s := (pl_t unit (st_p unit s)).
Local Abbreviation SFOL := (DeltaFlowOn.SFol unit hd2 QS).
Local Abbreviation UFOL := (DeltaSent.UFol unit QS).
Local Abbreviation SDOM := (SDom unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] QS cxh rstrict).
From FvHttp Require Import HXPledge HXReply HXWrite HFXOctets.
From IVDelta Require Import DeltaJoint DeltaFlowWit DeltaFact DeltaFactWit DeltaFactTR.
From FvHttp Require TRCommon TRDesync.
Local Abbreviation FA := (FactAt unit QS).
Local Abbreviation FIV := (Facts_IV unit QS).
Local Abbreviation DIV := (Deeds_IV unit QS).
Local Abbreviation rf := ((Front, HFXOctets.ToClient) : line).
Local Opaque tw.
Section Said.
Variables (ck cd : ccfg) (sd su : scfg) (hr : hrule).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must) (Q1c : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).
Local Abbreviation SJREL := (SJRel unit hd2 QS ck cd sd su hr).
Theorem said_two_ways : exists hw hc Jw Jc, SDOM hw 10 /\ SDOM hc 9 /\ SJREL hw 10 Jw /\ SJREL hc 9 Jc /\
  (FIV hw 10 Jw (TRCommon.Says (TRCommon.Claim (Some (who Front 0)) rf 25 120 TRCommon.Whole true)) /\ DIV hw 10 Jw (TRDesync.Put rf 25 120 TRDesync.Over)) /\
  (FIV hw 10 Jw (TRCommon.Says (TRCommon.Claim (Some (who Front 0)) rf 25 119 TRCommon.Part true)) /\ DIV hw 10 Jw (TRDesync.Put rf 25 119 TRDesync.Open_)) /\
  (FIV hc 9 Jc (TRCommon.Says (TRCommon.Claim (Some (who Front 0)) rf 25 119 TRCommon.Broken true)) /\ DIV hc 9 Jc (TRDesync.Put rf 25 119 TRDesync.Cut)) /\
  (forall c, FIV hc 9 Jc (TRCommon.Says c) -> TRCommon.c_line c = rf -> TRCommon.c_from c = 25 -> TRCommon.c_ext c <> TRCommon.Whole) /\
  (FIV hw 10 Jw (TRCommon.Answers (rf, 25) ((Front, HFXOctets.ToServer), 0)) /\ FIV hc 9 Jc (TRCommon.Answers (rf, 25) ((Front, HFXOctets.ToServer), 0))).
Proof.
  destruct (facts_two_ways ck cd sd su hr P1 P2 Lv Q1c Q2 Lw) as (hw & hc & Jw & Jc & Dw & Dc & Aw & Ac & Lt & Hf & (N1 & (z9 & N2 & L2) & (z10 & N3 & L3) & _) & (E1 & _ & _ & _ & (y9 & E2 & Ly) & E3)).
  assert (L94 : length (firstn 94 tw) = 94) by (rewrite length_firstn, Lt; reflexivity).
  assert (Uw : forall k f, k <= 10 -> FA hw Jw k f -> Upto unit QS hw Jw 10 k f) by (intros k f Lk X; split; assumption). assert (Uc : forall k f, k <= 9 -> FA hc Jc k f -> Upto unit QS hc Jc 9 k f) by (intros k f Lk X; split; assumption).
  assert (N1' : FA hw Jw 10 (FGave Front 1 0 25 tw true)) by (eapply (done_stays unit 1024) with (k := 9); [lia|exact Logic.I|exact N1]).
  exists hw, hc, Jw, Jc. do 4 (split; [assumption|]). split; [|split; [|split; [|split]]].
  - pose proof (S_gave _ _ _ _ _ _ _ _ _ (Uw 10 _ (le_n _) N1') (Uw 10 _ (le_n _) N3) ltac:(lia)) as Q1. pose proof (D_gave _ _ _ _ _ _ _ _ _ (Uw 10 _ (le_n _) N1') (Uw 10 _ (le_n _) N3) ltac:(lia)) as R1. rewrite Lt, L3 in Q1, R1. split; [exact Q1|exact R1].
  - pose proof (S_gave _ _ _ _ _ _ _ _ _ (Uw 9 _ ltac:(lia) N1) (Uw 9 _ ltac:(lia) N2) ltac:(lia)) as Q1. pose proof (D_gave _ _ _ _ _ _ _ _ _ (Uw 9 _ ltac:(lia) N1) (Uw 9 _ ltac:(lia) N2) ltac:(lia)) as R1. rewrite Lt, L2 in Q1, R1. split; [exact Q1|exact R1].
  - pose proof (S_going _ _ _ _ (Uc 9 _ (le_n _) E1) (Uc 9 _ (le_n _) E2) ltac:(cbn [go_at]; lia)) as Q1. pose proof (D_going _ _ _ _ (Uc 9 _ (le_n _) E1) (Uc 9 _ (le_n _) E2) ltac:(cbn [go_at]; lia)) as R1. cbn [go_no go_at go_text go_up go_fin] in Q1, R1. rewrite L94, Ly in Q1, R1. split; [exact Q1|exact R1].
  - intros c Sd El Ef Ew.
    assert (G0 : forall k p i a t fin, k <= 9 -> FA hc Jc k (FGave Front p i a t fin) -> a = 0).
    { intros k p i a t fin Lk X. destruct p as [|p]; [|destruct E3; exists k, (S p), i, a, t, fin; split; [lia|auto]].
      assert (Dv : down_view Jc k = down_state unit hd2 QS (hc k)) by (eapply down_view_is; [..|exact Dc|exact Ac|exact Lk]; facts). inversion X as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | | |p0 i0 a0 t0 f0 N| | | |]; subst. rewrite Dv in N. unfold down_state in N. cbn [v_gave] in N. apply gave_from in N as (_ & x & _ & Q). injection Q as _ -> _ _. reflexivity. }
    destruct (whole_from _ _ Front Sd c eq_refl El Ew) as [(k & p & i & t & fin & Lk & X)|(k & p & i & e & fin & Lk & X)]; rewrite Ef in X.
    + discriminate (G0 _ _ _ _ _ _ Lk X).
    + assert (Y : exists t z, FA hc Jc k (FGave Front p i 25 t fin) /\ e = 25 + length t /\ FA hc Jc k (FCame Front HFXOctets.ToClient z) /\ e <= length z) by (eapply read_gave; [..|exact Dc|exact Ac|exact Lk|exact X]; facts). destruct Y as (t & _ & Y & _). discriminate (G0 _ _ _ _ _ _ Lk Y).
  - split; [eapply S_answer; [exact (Uw 9 _ ltac:(lia) N1)|left; auto]|eapply (S_answer_on _ _ _ _ (Uc 9 _ (le_n _) E1)); left; auto].
Qed.
End Said.
