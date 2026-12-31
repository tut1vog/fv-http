(** * IV1103 (file DeltaCliWholeWit): the client reads one response whole and
      the next one in part

    The history of [DeltaRecvWit.stops_half_way], read by the client's own
    parser, for any profile ([reads_both]): it has the 43 octets of the first
    response, which is over for it and for HAProxy, and 7 octets of the
    second, which is given up.  Both are entered as the client's deeds, and
    there is no desync.  A run of function models: no octet was sent to a real
    program.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HFXOctets.
From FvHttp Require TRCommon TRDesync TRUnits.
From HapFV Require Import HapOct HapInc HapDemuxSem.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require HapHFWitness NgxHFWitness.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxNormal.
From DMHaproxy Require Import HapProxy.
From DMJoint Require NgxReadsAs PairRun ChunkRun.
From IVDelta Require Import DeltaFact DeltaFactTR DeltaLaid DeltaPend DeltaAnyStage DeltaSeqHap DeltaSeqNgx DeltaSeqJoint DeltaSeqTab DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe.
From IVDelta Require DeltaPendWit DeltaSeqWitHap DeltaSeqWitNgx DeltaMixWitHap DeltaAnyWit DeltaPendTab DeltaTable.
From DMJoint Require PartRead.
From IVLife Require Import RplyPart.
From IVDelta Require DeltaAnySafe DeltaHalf DeltaGiveUp.
From IVLife Require HccClient RplyPlus.
From IVDelta Require Import DeltaMixWit DeltaRecv DeltaRecvWit DeltaRespText DeltaCliText DeltaCliWalk DeltaCliSaid DeltaCliRead DeltaCliWhole DeltaCliReadWit DeltaCliEnv.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module HW := DeltaSeqWitHap.
Module NW := DeltaSeqWitNgx.
Module FW := DeltaMixWitHap.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation top := IVHF.HapHFWitness.top.
Local Abbreviation kf := IVLife.HapServerWit.kf.
Local Abbreviation p_one := DeltaPendWit.p_one.
Local Abbreviation e_now := DeltaPendWit.e_now.
(** The client may write anything at any time. *)
Definition any_ (_ _ _ : bytes) : Prop := True.
Local Abbreviation MixP := (mix_proxy unit top CM kf 1024 p_one).
Local Abbreviation ORG := (sq_origin (DMJoint.NgxReadsAs.ocd gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs)).
Local Abbreviation J := (Compose.joint MixP ORG).
Local Abbreviation Run := (jo_run MixP ORG any_ p_one).
Local Abbreviation Step := (jo_step MixP ORG any_).
Local Abbreviation mk := (@Joint MixP ORG).
Local Abbreviation px j := (@jo_px MixP ORG j).
Local Abbreviation ng j := (@jo_or MixP ORG j).
Local Abbreviation xb j := (hx_b unit (fx_x unit (px j))).
Local Abbreviation down_line := (DeltaFact.Front, HFXOctets.ToClient).
Local Abbreviation Rj := (rj unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation RStep := (rstp unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs any_ p_one).
Local Abbreviation RW := (Rwide unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs any_ p_one).
Local Abbreviation rk := (RJ unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation jof := (rj_j unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation eof := (rj_e unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation FACT := (R_facts unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation DEED := (R_deeds unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation TOOK := (DeltaRecv.R_took unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation UNSENT := (R_unsent unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation TAB := (tab_r unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation made j := (length (fx_out unit (px j))).
Local Abbreviation over j := (p_fend (h_p (xb j))).

Local Abbreviation Two := (HW.d_one ++ FW.d_front).
Local Abbreviation ENV := (Env unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation CDEED := (C_deeds unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation CTOOK := (C_took unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation CUNSENT := (C_unsent unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation COME := (come unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation WDEED := (W_deeds unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation WTOOK := (W_took unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation WUNSENT := (W_unsent unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation WHOLE := (c_whole unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Ltac facts := first [eassumption|exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact first_fits|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => proj1 (NW.s_kept_ok x X))|exact (fun x X => proj2 (NW.s_kept_ok x X))|intros ? ->; exact NW.s_cop_ok].
Lemma first_whole rp h M : COME (h M) = firstn 50 Two -> WHOLE rp asked h M M 0 0 43 true.
Proof.
  intros Ec. destruct one_resp as (v & c & R1 & S1). split; [apply le_n|]. exists 0, m_post, v, (firstn 7 HW.d_one), c. split; [apply W0|]. split; [reflexivity|]. rewrite Ec.
  assert (E : firstn 50 Two = HW.d_one ++ firstn 7 HW.d_one) by (vm_compute; reflexivity). split; [|split; [vm_compute; reflexivity|rewrite S1; reflexivity]]. rewrite E. eapply Resp_mono; [apply rprofile_le_strict|exact (R1 _)].
Qed.
Theorem reads_both rp : exists h M, RW h M /\ ENV asked h M /\
  (WDEED rp asked h M (TRDesync.Got down_line 0 43 true) /\ WDEED rp asked h M (TRDesync.Then_ true (down_line, 0) TRDesync.Ends_) /\ WDEED rp asked h M (TRDesync.Put down_line 0 43 TRDesync.Over)) /\
  (WDEED rp asked h M (TRDesync.Got down_line 43 50 false) /\ WDEED rp asked h M (TRDesync.Used (down_line, 43) (who DeltaFact.Front 1))) /\ ~ TRUnits.Desync_u (WDEED rp asked h M) (WTOOK rp asked h M) (WUNSENT rp asked h M).
Proof.
  destruct (reads_in_part rp) as (h & M & W & En & Ec & Hf & D1 & _). exists h, M. split; [exact W|]. split; [exact En|]. pose proof (first_whole rp h M Ec) as Wh.
  assert (Kp : forall d, CDEED rp asked h M d -> (forall a z e, d <> TRDesync.Put down_line a z e) -> WDEED rp asked h M d).
  { intros d X N. edestruct whole_keeps as [Y|(k & g & z & e & e' & Y & _)]; [..|exact X|exact Y|destruct (N _ _ _ Y)]; facts. }
  split; [|split; [split; apply Kp; try discriminate; [exact D1|]|]].
  - edestruct whole_got as (X1 & X2 & _ & X3); [..|exact Wh|split; [exact X1|split; [exact X2|exact X3]]]; facts.
  - edestruct cli_got as (_ & Y); [..|exact Hf|exact (proj1 (Y 43 ltac:(lia)))]; apply le_n.
  - eapply whole_no_desync; [..|exact W|exact En]; facts.
Qed.
