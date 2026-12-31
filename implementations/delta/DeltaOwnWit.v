(** * IV1105 (file DeltaOwnWit): a HEAD that is refused for the connection

    The client sends a HEAD whose field line HAProxy cannot read.  HAProxy
    writes its message for 400, with the content ([DeltaOwnText]: it does not
    look at the method there), and closes ([head_refused]).

    - for HAProxy this is one message, of all its octets;
    - for a client that sent a HEAD the response is over behind the head,
      for each profile ([Response], and RFC 9110, 9.3.2);
    - so with the client's reads entered, the two do not agree on where the
      message ends: this history has a desync in the sense of SD 2.0
      ([TRDesync.DM_short]);
    - [DeltaCliSaid.Own_ok] does not hold in it, so that
      [DeltaCliWhole.whole_no_desync] does not speak of it;
    - what is left is the page, and nothing can be read as a response from
      there; HAProxy makes no more for this client.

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
(** A HEAD with a blank between the name of a field and the colon. *)
Definition p_one : bytes := Eval vm_compute in b "HEAD / HTTP/1.1" ++ crlf ++ b "Host : a.example" ++ crlf ++ crlf.
Definition g400 : msg := Msg 400 (String.string_of_list_byte (b "Bad request")) true (String.string_of_list_byte (b "400 Bad request")) (String.string_of_list_byte (b "Your browser sent an invalid request.")).
Definition h400 : bytes := Eval vm_compute in head_ g400.
Definition c400 : bytes := Eval vm_compute in page g400.
Definition asked : list bytes := [Response.s_HEAD].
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

Local Abbreviation ENV := (Env unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation CDEED := (C_deeds unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation CTOOK := (C_took unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation CUNSENT := (C_unsent unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation COME := (come unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation WDEED := (W_deeds unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation WTOOK := (W_took unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation WUNSENT := (W_unsent unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation WHOLE := (c_whole unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Lemma cap_ok : (Z.of_nat 1024 <= 2147483647)%Z. Proof. lia. Qed.
Lemma fits_one : length p_one <= 1024. Proof. vm_compute. lia. Qed.
Local Ltac facts := first [eassumption|exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact fits_one|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => proj1 (NW.s_kept_ok x X))|exact (fun x X => proj2 (NW.s_kept_ok x X))|intros ? ->; exact NW.s_cop_ok].

Lemma bad_head : PCHapStage.head_dec p_one = PCHapStage.HdErr. Proof. vm_compute. reflexivity. Qed.
Lemma err400 : Err_of h400 c400 400. Proof. apply errb_ok. vm_compute. reflexivity. Qed.
Local Abbreviation QM := (quiet_stages unit top CM).
Import HW FW.
Definition f_zero : fx unit := FX unit (HX unit (start unit QM p_one) None []) TNone.
Lemma refuse_run : exists f, FGoes f_zero f /\ Mix_shows f p_one [] [] (h400 ++ c400) [] 0 0 /\ fx_tail unit f = TOwn 0 (h400 ++ c400) /\ p_out (h_p (hx_b unit (fx_x unit f))) = [] /\ p_fend (h_p (hx_b unit (fx_x unit f))) = true.
Proof.
  pose proof (Go0 (HX unit (start unit QM p_one) None [])) as R. norm_ R.
  feed_ R ltac:(apply XEnter; reflexivity).
  feed_ R ltac:(eapply (XHeadErr unit QM (no_undo unit) 1024 _ 0 0 0 20); [reflexivity|discriminate|split; [change (IVHapCand.cand_head p_one (HrErr 0 20)); unfold IVHapCand.cand_head; rewrite bad_head; exact Logic.I|exact Logic.I]]).
  pose proof (goes_f _ _ R) as F. clear R.
  fgo F ltac:(eapply (FRefuse _ _ _ _ _ _ (h400 ++ c400)); [split; [reflexivity|split; [reflexivity|split; [reflexivity|left; do 2 eexists; reflexivity]]]|discriminate|eapply XBase; [eapply HEnd|reflexivity]|reflexivity]).
  match type of F with FGoes _ ?s => exists s end. split; [exact F|]. split; [split; vm_compute; reflexivity|]. repeat split; vm_compute; reflexivity.
Qed.
Lemma run_hist f : FGoes f_zero f -> starts (c_had (h_c (hx_b unit (fx_x unit f)))) p_one -> starts (p_in (h_p (hx_b unit (fx_x unit f)))) [] ->
  exists h M, h M = rk (mk p_one f [] s0) end0 /\ RW h M.
Proof.
  induction 1 as [|f g A IH S D]; intros Hc Hu.
  - exists (fun _ => rk (mk p_one f_zero [] s0) end0), 0. split; [reflexivity|]. split; [apply JoInit; [reflexivity|reflexivity|exists []; reflexivity]|split; cbn; auto; discriminate|intros k L; lia].
  - destruct (f_onward _ _ S) as (O1 & O2). assert (Tr : forall a c d : bytes, starts a c -> starts c d -> starts a d) by (intros a c d (y & ->) (z & ->); exists (y ++ z); apply app_assoc_reverse).
    destruct (IH (Tr _ _ _ O1 Hc) (Tr _ _ _ O2 Hu)) as (h & M & E & [W1 W2 W3]).
    exists (fun k => if k <=? M then h k else rk (mk p_one g [] s0) end0), (Datatypes.S M). assert (N : (Datatypes.S M <=? M) = false) by (apply Nat.leb_gt; lia). split; [rewrite N; reflexivity|]. split; [exact W1|exact W2|].
    intros k L. destruct (Nat.leb_spec k M) as [Lk|]; [|lia]. destruct (Nat.leb_spec (Datatypes.S k) M); [apply W3; lia|]. replace k with M by lia. rewrite E. split; [|apply En0]. apply Jp_prog; [|reflexivity].
    exact (JoProxy MixP ORG any_ p_one f [] s0 g (conj S D) Hc Hu).
Qed.
Local Abbreviation all := (length (h400 ++ c400)).
Theorem head_refused rp : exists h M, RW h M /\ COME (h M) = h400 ++ c400 /\ over (jof (h M)) = true /\ e_shut (eof (h M)) = true /\
  WDEED rp asked h M (TRDesync.Put down_line 0 all TRDesync.Over) /\ WHOLE rp asked h M M 0 0 (length h400) true /\ WDEED rp asked h M (TRDesync.Got down_line 0 (length h400) true) /\ length h400 < all /\
  TRUnits.Desync_u (WDEED rp asked h M) (WTOOK rp asked h M) (WUNSENT rp asked h M) /\ ~ ENV asked h M /\
  ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M) /\ forall m v r k, ~ Response.Resp rp false m c400 v r k.
Proof.
  destruct refuse_run as (f & F & V & Et & Eo & Ef). destruct (run_hist f F) as (h0 & M0 & E0 & [W1 W2 W3]); [rewrite (mh_had _ _ _ _ _ _ _ _ V); exists []; symmetry; apply app_nil_r|rewrite (mh_in _ _ _ _ _ _ _ _ V); exists []; reflexivity|].
  set (last := rk (mk p_one f [] s0) (CE all all 0 true false)). set (h := fun k => if k <=? M0 then h0 k else last).
  assert (N : (Datatypes.S M0 <=? M0) = false) by (apply Nat.leb_gt; lia). assert (El : h (Datatypes.S M0) = last) by (unfold h; rewrite N; reflexivity).
  assert (Eout : fx_out unit f = h400 ++ c400) by exact (mh_out _ _ _ _ _ _ _ _ V).
  assert (W : RW h (Datatypes.S M0)).
  { split; [exact W1|exact W2|]. intros k L. unfold h. destruct (Nat.leb_spec k M0) as [Lk|]; [|lia]. destruct (Nat.leb_spec (Datatypes.S k) M0); [apply W3; lia|]. replace k with M0 by lia. rewrite E0. split; [apply Jp_none; reflexivity|].
    cbn [rj_j rj_e last jo_px]. rewrite Eout, Ef. eapply EnS; [eapply EnS; [eapply EnS; [apply En0|]|]|]; [apply (EvSend _ _ _ _ _ _ all); vm_compute; lia|apply (EvCome _ _ _ _ _ _ all); vm_compute; lia|apply EvShut; reflexivity]. }
  exists h, (Datatypes.S M0). set (M := Datatypes.S M0) in *.
  assert (Ec : COME (h M) = h400 ++ c400) by (rewrite El; unfold come; cbn [rj_j rj_e last jo_px e_got]; rewrite Eout; apply firstn_all).
  assert (Wh : WHOLE rp asked h M M 0 0 (length h400) true).
  { split; [apply le_n|]. destruct (head_read rp h400 c400 400 c400 err400) as (v & k & Sv & Rv). exists 0, Response.s_HEAD, v, c400, k. split; [apply W0|]. split; [reflexivity|]. rewrite Ec. split; [exact Rv|]. split; [rewrite length_app; lia|rewrite Sv; reflexivity]. }
  assert (Gt : WDEED rp asked h M (TRDesync.Got down_line 0 (length h400) true)) by (split; [exact (DW_got _ _ _ _ _ _ _ _ _ Wh)|exact (fun X => X)]).
  assert (Pt : WDEED rp asked h M (TRDesync.Put down_line 0 all TRDesync.Over)).
  { split; [|discriminate]. apply DW_g, DG_old, DeltaGiveUp.DA_did, DeltaHalf.DH_did.
    assert (Tb : tab_e unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one (h M) = TAB (h M)).
    { unfold tab_e, fin_of. rewrite El. cbn [rj_j last jo_px]. rewrite Et. reflexivity. }
    assert (Gv : old (W_facts unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one h M) M (FGave DeltaFact.Front 0 0 0 (h400 ++ c400) true)).
    { split; [apply le_n|]. apply DeltaTable.tgave. rewrite Tb, El. unfold tab_r, tab_m. cbn [rj_j rj_e last jo_px]. rewrite Et. cbn [cut_to ext DeltaTable.r_l tail_items low jo_px tab_s]. rewrite (proj1 (length_zero_iff_nil _) (mh_wr _ _ _ _ _ _ _ _ V)). split; reflexivity. }
    assert (St : old (W_facts unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one h M) M (FSent DeltaFact.Front HFXOctets.ToClient (h400 ++ c400))).
    { split; [apply le_n|]. apply DeltaTable.tsent. rewrite Tb, El. unfold tab_r, tab_m. cbn [rj_j rj_e last jo_px]. rewrite Et. cbn [cut_to ext DeltaTable.r_z tail_text low jo_px tab_s e_sent]. rewrite Eo. symmetry. apply firstn_all. }
    exact (D_gave _ _ _ _ _ _ _ _ _ Gv St ltac:(vm_compute; lia)). }
  split; [exact W|]. split; [exact Ec|]. split; [rewrite El; exact Ef|]. split; [rewrite El; reflexivity|]. split; [exact Pt|]. split; [exact Wh|]. split; [exact Gt|]. assert (Ls : length h400 < all) by (vm_compute; lia). split; [exact Ls|]. split; [|split; [|split]].
  - apply TRUnits.desync_u_is. left. left. exact (TRDesync.DM_short _ _ _ _ _ _ Pt Gt Ls).
  - intros En. destruct (En M (le_n _)) as (_ & _ & X). rewrite El in X. cbn [rj_j last jo_px] in X. rewrite Et in X. destruct (X Response.s_HEAD eq_refl) as (s & _ & S). exact (refused_head h400 c400 400 err400 ltac:(discriminate) s S).
  - eapply recv_no_desync; [..|exact W]; facts.
  - intros m v r k. exact (head_rest rp m _ v r k).
Qed.
