(** * IV-XI, IV939 (file DeltaChain): a run of IV-X that is covered, and its
    records the other way round

    [chain_covered], on the run of [HccTwoWit.reuse_two]: two requests with the
    same octets on the same two connections, and two responses with the same
    octets.  What IV-X shows of it is what an execution of the delta shows.
    With the forwarding record the other way round ([HccTwoWit.swapped], the
    second observation of [HccTwoFinal.hops_not_chain]) the verdict is
    [TViol], and no execution of the delta is seen so.

    A run of function models.  No axiom. *)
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
From FvHttp Require Import HFConn HFClientConn HFServerConn HFXProxy.
From IVDelta Require Import DeltaTwo DeltaSem DeltaFinal.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Theorem chain_covered : exists t, TRUN t /\ map HC.text (hlog unit (t_e unit t)) = [t_exp; t_exp] /\
  (exists v1 v2, Views1 unit cxh [q_exp; q_exp] [] t v1 /\ HccXSeen.Views unit cxh [] (t_e unit t) v2) /\
  forall v1 v2, Views1 unit cxh [q_exp; q_exp] [] t v1 -> HccXSeen.Views unit cxh [] (t_e unit t) v2 ->
    let o := Ex2 t v1 v2 in
    (exists tr, Pair cxh cd0 cu0 sd0 su0 tr /\ twoV cd0 sd0 (vqD cxh) vrD XOne.External tr = o) /\
    TViol J (swapped o) /\ forall cd cu sd su tr, Pair cxh cd cu sd su tr -> twoV cd sd (vqD cxh) vrD XOne.External tr <> swapped o.
Proof.
  destruct reuse_two as (t & R & E & St & Tx & _ & _ & _ & _ & ((V & _) & _ & Sw)). exists t. split; [exact R|]. split; [exact Tx|]. split; [exact V|].
  intros v1 v2 X1 X2 o. destruct (Sw v1 v2 X1 X2) as (Vi & _). split; [|split; [exact Vi|]].
  - refine (state_cover unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls [q_exp; q_exp] [] cxh HapStops.cf_stops rstrict cd0 cu0 sd0 su0 t v1 v2 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl R E X1 X2 St).
  - intros cd cu sd su tr P Q. pose proof (pair_safe _ _ _ _ _ _ P) as (_ & N & _). rewrite Q in N. exact (N (proj2 Vi)).
Qed.
