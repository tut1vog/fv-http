(** * IV1094 (file DeltaCliReadWit): a client that has a response in part

    The history of [DeltaRecvWit.stops_half_way]: HAProxy before nginx, one
    answer whole, and the next one stopped half way.  50 octets have come to
    the client, and the first answer has 43.

    [reads_in_part]: what [DeltaCliRead] asks of the client's side holds in
    this history, for a client that asked with [POST] and then with [GET]; and
    whatever parser that client has, it reads one response, and then has
    seven octets of the answer to its second request, and no more.  So
    it has [Got] them, not whole; HAProxy has [Put] 43 to 70, cut; and there
    is no desync.  So the premises of [cli_no_desync] can be met, and the
    clause for a part that a client has is not empty.  A run of function
    models: no octet was sent to a real program.  No axiom. *)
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
From IVDelta Require Import DeltaMixWit DeltaRecv DeltaRecvWit DeltaRespText DeltaCliText DeltaCliWalk DeltaCliSaid DeltaCliRead DeltaCliEnv.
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
Definition m_post : bytes := [x50; x4f; x53; x54].
Definition m_get : bytes := [x47; x45; x54].
Definition asked : list bytes := [m_post; m_get].
(** The two answers have the same octets, and these are one response. *)
Lemma one_resp : exists v c, (forall y, Response.Resp rstrict false m_post (HW.d_one ++ y) v y c) /\ rsp_status v = 200.
Proof.
  destruct (spec_resp rstrict false m_post HW.d_one) as [v rest c| |] eqn:E; try (vm_compute in E; discriminate E).
  assert (Er : rest = [] /\ rsp_status v = 200) by (vm_compute in E; injection E as <- <- <-; split; reflexivity). destruct Er as (-> & S). exists v, c. split; [|exact S].
  intros y. exact (HccClient.resp_more _ _ _ _ _ _ y (spec_resp_accept _ _ _ _ _ _ _ E)).
Qed.
Lemma two_resp : exists v c, forall y, Response.Resp rstrict false m_get (HW.d_one ++ y) v y c.
Proof.
  destruct (spec_resp rstrict false m_get HW.d_one) as [v rest c| |] eqn:E; try (vm_compute in E; discriminate E).
  assert (rest = []) as -> by (vm_compute in E; injection E as <- <- <-; reflexivity). exists v, c.
  intros y. exact (HccClient.resp_more _ _ _ _ _ _ y (spec_resp_accept _ _ _ _ _ _ _ E)).
Qed.
Theorem half_there rp : Half rp asked (firstn 50 Two) 1 43 50.
Proof.
  destruct one_resp as (v & c & R1 & S1). destruct two_resp as (v2 & c2 & R2). exists 1, m_get. split; [|split; [reflexivity|split; [vm_compute; lia|]]].
  - assert (E : firstn 50 Two = HW.d_one ++ firstn 7 HW.d_one) by (vm_compute; reflexivity). rewrite E.
    pose proof (WS rp asked (HW.d_one ++ firstn 7 HW.d_one) 0 0 0 m_post v (firstn 7 HW.d_one) c (W0 _ _ _) eq_refl) as X. rewrite S1 in X. apply X. eapply Resp_mono; [apply rprofile_le_strict|exact (R1 _)].
  - intros n H. assert (E : firstn (pred (50 - 43)) (skipn 43 (firstn 50 Two)) = firstn 6 HW.d_one) by (vm_compute; reflexivity). rewrite E in H.
    pose proof (RplyPlus.c_end_more rp m_get _ (skipn 6 HW.d_one) n H) as (H1 & L). rewrite firstn_skipn in H1.
    assert (H2 : RplyPlus.c_end rp m_get HW.d_one 43). { exists v2, [], c2. split; [|reflexivity]. eapply Resp_mono; [apply rprofile_le_strict|]. pose proof (R2 []) as Y. rewrite app_nil_r in Y. exact Y. }
    pose proof (RplyPlus.c_end_one rp _ _ _ _ H1 H2) as Q. rewrite Q in L. vm_compute in L. lia.
Qed.
Lemma last_env h M : RW h M -> Last (jof (h M)) -> ENV asked h M.
Proof.
  intros W (L1 & L2 & L3 & L4 & L5 & (n & L6)). eapply env_last; [..|exact W| |]; try first [exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact first_fits|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => proj1 (NW.s_kept_ok x X))|exact (fun x X => proj2 (NW.s_kept_ok x X))|intros ? ->; exact NW.s_cop_ok].
  - split.
    + repeat constructor; intros I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I.
    + intros k i m Ek Em. rewrite L1 in Ek. rewrite L3, L4. destruct k as [|[|k]]; [| |destruct k; discriminate Ek]; injection Ek as <-; injection Em as <-; exists []; vm_compute; reflexivity.
  - split.
    + intros w Iw _ Sw. exfalso. pose proof (in_map wv_src _ _ Iw) as X. rewrite L2, Sw in X. destruct X as [X|[]]. discriminate X.
    + rewrite L6. exact Logic.I.
Qed.
Theorem reads_in_part rp : exists h M, RW h M /\ ENV asked h M /\ COME (h M) = firstn 50 Two /\ Half rp asked (COME (h M)) 1 43 50 /\
  CDEED rp asked h M (TRDesync.Got down_line 43 50 false) /\ CDEED rp asked h M (TRDesync.Put down_line 43 70 TRDesync.Cut) /\ ~ TRUnits.Desync_u (CDEED rp asked h M) (CTOOK rp asked h M) (CUNSENT rp asked h M).
Proof.
  destruct stops_half_way as (h & k & k' & M & _ & _ & W & _ & _ & [Ca (_ & Cd) _] & _ & Ls). exists h, M. pose proof (last_env h M W Ls) as En. destruct Ls as (_ & _ & _ & _ & Eo & _). destruct Ca as (Ee & _).
  assert (Ec : COME (h M) = firstn 50 Two) by (unfold come; rewrite Ee, Eo; reflexivity). pose proof (half_there rp) as Hf. rewrite <- Ec in Hf.
  split; [exact W|]. split; [exact En|]. split; [exact Ec|]. split; [exact Hf|]. split; [|split].
  - eapply cli_got; [apply le_n|exact Hf].
  - apply cli_more. exact Cd.
  - eapply cli_no_desync; [..|exact W|exact En]; first [exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact first_fits|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => proj1 (NW.s_kept_ok x X))|exact (fun x X => proj2 (NW.s_kept_ok x X))|intros ? ->; exact NW.s_cop_ok].
Qed.
