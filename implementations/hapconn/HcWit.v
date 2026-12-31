(** * DELTA-IV-C (file HcWit): two histories in which the whole link is seen

    The theorems of [HcHop] speak of states that can be reached.  Two of
    them, with all that is assumed of the parts filled in:

    - [normal_link]: the client sent a POST in chunks and a GET.  The answer
      to the first is all written, that to the second begun, and there
      HAProxy stopped.  The client read 50 octets of the 83, as RFC 9112
      has it.  The link is on record, there is no desync, and what is used
      for a request is of that request;
    - [head_link] (IV-F43): the client sent a HEAD with a field line that
      HAProxy cannot read.  HAProxy wrote its message for 400, head and
      body.  A client that reads as RFC 9112 has it ends the message behind
      the head ([head_reads]), and these are the marks that it makes.
      There is a desync, of the bound of this response, and of no request;
      what is used for the request is of its own answer.

    A run of function models: no octet was sent to a real program.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders HapReq.
From FvHttp Require HapResp HapFwd PCHapStage.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapCandFns IVHapCand HapNext HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy HapFacts.
From IVDelta Require Import DeltaChunkOut DeltaChunkHead DeltaChunkRead DeltaAnyStage DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqJoint DeltaSeqTab.
From IVDelta Require DeltaPendWit DeltaChunkWit DeltaChunkWitNgx.
From DMHaproxy Require HapNormal.
From IVLife Require Import RplyPart.
From DMJoint Require HapCorr.
From IVDelta Require DeltaAnyWit.
From IVDelta Require Import DeltaMixHap DeltaSeqWitHap.
From DMNginx Require NgxNormal.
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
From IVDelta Require Import DeltaMixWit DeltaRecv DeltaRecvWit DeltaRespText DeltaCliText DeltaCliWalk DeltaCliSaid DeltaCliRead DeltaCliWhole DeltaCliReadWit DeltaCliEnv DeltaOwnText DeltaClose DeltaMixTab.
From Stdlib Require String.
From FvHapBridge Require IVHapCand.
From FvHttp Require PCHapStage.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module HW := DeltaSeqWitHap.
Module NW := DeltaSeqWitNgx.
Module FW := DeltaMixWitHap.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation top := IVHF.HapHFWitness.top.
Local Abbreviation kf := IVLife.HapServerWit.kf.
Local Abbreviation b := String.list_byte_of_string (only parsing).
Local Abbreviation crlf := DeltaPendWit.crlf.
From IVDelta Require Import DeltaOwnWit DeltaClientChunk DeltaClientRow.
From IVDelta Require DeltaClientWit DeltaSeqCut.
From DMSource Require Import EarlyConn.
From DMAttr Require Import ConnUnits ConnBook ConnEngine ConnSafe.
From FvHttp Require Import TRLink TRLinkReal.
From IVHapConn Require Import HcUnits HcRow HcLink HcCli HcHop HcCut.
(** The instance: the parser of [cand_ok], the calls of the shipped nginx. *)
Local Abbreviation at_ T B := (T gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs (@nil Z) NW.Exs B) (only parsing).
Local Abbreviation ORG := (sq_origin (DMJoint.NgxReadsAs.ocd gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs)).
Local Abbreviation MixB B := (mix_proxy unit top CM kf 1024 B).
Local Abbreviation px B j := (@jo_px (MixB B) ORG j).
Local Abbreviation RunB B := (jo_run (MixB B) ORG Any_client B).
Local Abbreviation Desync := (fun B => at_ (Hop_desync unit top CM kf 1024) B).
Local Abbreviation Right := (fun B => at_ (Right_sources unit top CM kf 1024) B).
Local Abbreviation Cut_as := (fun B => at_ (HcCli.Cut_same unit top CM kf 1024) B).
Local Abbreviation Snap := (fun B => at_ (HcCli.cli_snap unit top CM kf 1024) B).
Local Abbreviation Itself := (fun B => at_ (hap_itself unit top CM kf 1024) B).
Local Ltac facts := first [eassumption|exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact DeltaClientWit.cm_tlr|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => proj1 (NW.s_kept_ok x X))|exact (fun x X => proj2 (NW.s_kept_ok x X))|intros ? ->; exact NW.s_cop_ok|(vm_compute; lia)].
(** What the link shows is on record in an execution of the engine. *)
Definition On_link B cl gs lf (j : Compose.joint (MixB B) ORG) : Prop := exists t : list (jev wide (conn_engine turned made_once)), JRun _ _ t /\ On_record _ _ t /\ Registers _ _ t (Itself B cl gs lf j).

(** ** The usual case *)
Local Abbreviation B1 := DeltaPendWit.p_one.
Local Abbreviation Two := (HW.d_one ++ FW.d_front).
Lemma jgoes_run a c : JGoes a c -> RunB B1 a -> RunB B1 c.
Proof. induction 1 as [|c d _ IH S]; intros R; [exact R|]. eapply JoStep; [exact (IH R)|exact S]. Qed.
Definition marks : list kind := msg_k 43 ++ repeat Part 7.
Lemma marks_read rp : Reads_to rp DeltaCliReadWit.asked (firstn 50 Two) marks.
Proof.
  destruct (half_there rp) as (? & ? & _ & Em & _ & No). injection Em as <-. destruct one_resp as (v & c & R1 & S1). assert (E : firstn 50 Two = HW.d_one ++ firstn 7 HW.d_one) by (vm_compute; reflexivity).
  pose proof (R_one rp DeltaCliReadWit.asked (firstn 50 Two) 0 0 0 [] m_post v (firstn 7 HW.d_one) c (R_none _ _ _) eq_refl) as X. rewrite S1 in X.
  assert (H : Response.Resp rp false m_post (skipn 0 (firstn 50 Two)) v (firstn 7 HW.d_one) c) by (rewrite E; eapply Resp_mono; [apply rprofile_le_strict|exact (R1 _)]).
  specialize (X H). refine (RT_part rp _ _ 1 1 43 _ m_get 50 X eq_refl ltac:(vm_compute; lia) _). exact No.
Qed.
Theorem normal_link rp : exists j, RunB B1 j /\ fx_out unit (px B1 j) = Two /\ Reads_to rp DeltaCliReadWit.asked (firstn 50 Two) marks /\
  On_link B1 (map (@length byte) [DeltaClientWit.u_hello; HW.p_two]) marks true j /\ ~ Desync B1 (map (@length byte) [DeltaClientWit.u_hello; HW.p_two]) marks true j /\ Right B1 (map (@length byte) [DeltaClientWit.u_hello; HW.p_two]) marks true j.
Proof.
  destruct the_run as (a & c1 & c2 & n & R & _ & A & A' & _ & _ & (Q1 & Q2 & Q3 & Q4 & Q5) & (I1 & I2 & I3) & _).
  pose proof (jgoes_run _ _ A' (jgoes_run _ _ A R)) as Rj. pose proof (FW.mh_out _ _ _ _ _ _ _ _ Q2) as Eo. pose proof (FW.mh_t _ _ _ _ _ _ _ _ Q2) as Et. exists c2.
  assert (Cu : Cut_as B1 (map (@length byte) [DeltaClientWit.u_hello; HW.p_two]) c2).
  { eapply (row_cut unit) with (v := []); [..|exact Rj| |]; try solve [facts].
    - rewrite Q1, app_nil_r. exact DeltaClientWit.hello_row.
    - rewrite Q1. vm_compute. lia. }
  assert (Lg : length marks <= length (fx_out unit (px B1 c2))) by (rewrite Eo; vm_compute; lia).
  assert (Tl : at_ (Tells unit top CM kf 1024) B1 DeltaCliReadWit.asked c2).
  { split.
    + repeat constructor; intros I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I.
    + intros k i m Ek Em. rewrite I1 in Ek. rewrite Et, I3. destruct k as [|[|k]]; [| |destruct k; discriminate Ek]; injection Ek as <-; injection Em as <-; exists []; vm_compute; reflexivity. }
  assert (Ow : at_ (Own_ok unit top CM kf 1024) B1 DeltaCliReadWit.asked c2).
  { split.
    + intros w Iw _ Sw. exfalso. pose proof (in_map wv_src _ _ Iw) as X. rewrite I2, Sw in X. destruct X as [X|[]]. discriminate X.
    + rewrite Q3. exact Logic.I. }
  split; [exact Rj|]. split; [exact Eo|]. split; [apply marks_read|]. split.
  - edestruct (hop_link unit) as (t & T1 & T2 & T3 & _); [..|exact Rj|exact Cu|exact Lg|exists t; split; [exact T1|split; [exact T2|exact T3]]]; facts.
  - eapply (strict_safe unit) with (rp := rp); [..|exact Rj|exact Cu|exact Lg|exact Tl|exact Ow|exists 50; rewrite Eo; apply marks_read]; facts.
Qed.

(** ** A refused HEAD (IV-F43) *)
Local Abbreviation B2 := DeltaOwnWit.p_one.
Import HW FW.
(** The run of [DeltaOwnWit.refuse_run], and that no request was read to its end. *)
Lemma refused_run : exists f, FGoes f_zero f /\ Mix_shows f B2 [] [] (h400 ++ c400) [] 0 0 /\ fx_tail unit f = TOwn 0 (h400 ++ c400) /\ DeltaSeqCut.reqs unit (fx_x unit f) = [].
Proof.
  pose proof (Go0 (HX unit (start unit (quiet_stages unit top CM) B2) None [])) as R. norm_ R.
  feed_ R ltac:(apply XEnter; reflexivity).
  feed_ R ltac:(eapply (XHeadErr unit (quiet_stages unit top CM) (no_undo unit) 1024 _ 0 0 0 20); [reflexivity|discriminate|split; [change (IVHapCand.cand_head B2 (HrErr 0 20)); unfold IVHapCand.cand_head; rewrite bad_head; exact Logic.I|exact Logic.I]]).
  pose proof (goes_f _ _ R) as F. clear R.
  fgo F ltac:(eapply (FRefuse _ _ _ _ _ _ (h400 ++ c400)); [split; [reflexivity|split; [reflexivity|split; [reflexivity|left; do 2 eexists; reflexivity]]]|discriminate|eapply XBase; [eapply HEnd|reflexivity]|reflexivity]).
  match type of F with FGoes _ ?s => exists s end. split; [exact F|]. split; [split; vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.
Lemma run_state f : FGoes f_zero f -> starts (c_had (h_c (hx_b unit (fx_x unit f)))) B2 -> starts (p_in (h_p (hx_b unit (fx_x unit f)))) [] -> RunB B2 (@Joint (MixB B2) ORG B2 f [] s0).
Proof.
  induction 1 as [|f g A IH S D]; intros Hc Hu; [apply JoInit; [reflexivity|reflexivity|exists []; reflexivity]|]. destruct (f_onward _ _ S) as (O1 & O2).
  assert (Tr : forall a c d : bytes, starts a c -> starts c d -> starts a d) by (intros a c d (y & ->) (z & ->); exists (y ++ z); apply app_assoc_reverse).
  eapply JoStep; [exact (IH (Tr _ _ _ O1 Hc) (Tr _ _ _ O2 Hu))|]. exact (JoProxy (MixB B2) ORG Any_client B2 f [] s0 g (conj S D) Hc Hu).
Qed.
(** The client that sent a HEAD ends the message behind the head. *)
Lemma head_reads rp : Reads_to rp DeltaOwnWit.asked (h400 ++ c400) (msg_k (length h400)).
Proof.
  destruct (head_read rp h400 c400 400 c400 err400) as (v & k & Sv & Rv). pose proof (R_one rp DeltaOwnWit.asked (h400 ++ c400) 0 0 0 [] Response.s_HEAD v c400 k (R_none _ _ _) eq_refl Rv) as X.
  rewrite Sv in X. eapply RT_all. replace (length h400) with (length (h400 ++ c400) - length c400 - 0) by (rewrite length_app; lia). exact X.
Qed.
Local Abbreviation one_ := [length B2].
Local Abbreviation upto_ := (msg_k (length h400)).
Theorem head_link rp : exists j, RunB B2 j /\ fx_out unit (px B2 j) = h400 ++ c400 /\ fx_tail unit (px B2 j) = TOwn 0 (h400 ++ c400) /\ Reads_to rp DeltaOwnWit.asked (h400 ++ c400) upto_ /\
  On_link B2 one_ upto_ false j /\ Desync B2 one_ upto_ false j /\
  (let c := told_as (Snap B2 one_ upto_ false j) in line_desync (ConnRun.px c) (ConnRun.sc c) false /\ ~ line_desync (ConnRun.px c) (ConnRun.sc c) true) /\
  Right B2 one_ upto_ false j.
Proof.
  destruct refused_run as (f & F & V & Et & Er). exists (@Joint (MixB B2) ORG B2 f [] s0). set (j := @Joint (MixB B2) ORG B2 f [] s0).
  assert (Rj : RunB B2 j) by (apply run_state; [exact F|rewrite (mh_had _ _ _ _ _ _ _ _ V); exists []; symmetry; apply app_nil_r|rewrite (mh_in _ _ _ _ _ _ _ _ V); exists []; reflexivity]).
  pose proof (mh_out _ _ _ _ _ _ _ _ V) as Eo.
  assert (Cu : Cut_as B2 one_ j).
  { unfold HcCli.Cut_same. cbn [j jo_px]. rewrite Er. split; [repeat constructor; vm_compute; lia|]. split; [reflexivity|]. intros u [= <-]. vm_compute. lia. }
  assert (Lg : length upto_ <= length (fx_out unit (px B2 j))) by (cbn [j jo_px]; rewrite Eo; vm_compute; lia).
  split; [exact Rj|]. split; [exact Eo|]. split; [exact Et|]. split; [apply head_reads|]. split.
  - edestruct (hop_link unit) as (t & T1 & T2 & T3 & _); [..|exact Rj|exact Cu|exact Lg|exists t; split; [exact T1|split; [exact T2|exact T3]]]; facts.
  - edestruct (head_hop unit) as (D1 & D2 & D3 & D4); [..|exact Rj|exact Cu|exact Lg|exact Et| | | |split; [exact D1|split; [split; [exact D2|exact D3]|exact D4]]]; try solve [facts]; try discriminate.
    cbn [j jo_px]. rewrite (proj1 (length_zero_iff_nil _) (mh_wr _ _ _ _ _ _ _ _ V)). reflexivity.
Qed.
Print Assumptions normal_link.
Print Assumptions head_link.
