(** * DELTA-F39 (file HcThere): the client's request that a message is for exists

    [DeltaCarryNgx.through_whole] and [through_part] compare what nginx read
    with the client's request number [i], where [i] is what HAProxy's log
    names, and say it of each [q] with [nth_error qs i = Some q].  Taken
    alone, that is true of nothing if there is no such request.  Here:
    - [asked_there]: if HAProxy received no more than the client's messages
      [us], each number that its log names is the number of one of them;
    - [whole_there], [part_there]: so the two theorems hold with the request
      given.  In [part_there] the case apart stays, as it is stated in
      [DeltaCarryRow.Bad_body]: some run of HAProxy on a front part of the
      same octets refused the chunked body of request [i].  It is not said
      that this run did.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads RespAgree.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From FvHttp Require Import RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf.
From IVDelta Require Import DeltaGiveUp DeltaFactTR DeltaCore DeltaHalf DeltaReuse DeltaAnySafe.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnBook ConnUnits ConnReal.
From FvHttp Require TRSpots TRRelay TRLinkReal.
From DMAttr Require Import ConnDuty.
From IVDelta Require Import DeltaRespText DeltaRespPart.
From IVHapConn Require Import HcUnits HcHap HcNgx.
From IVDelta Require Import DeltaCliText DeltaCliRow DeltaCliWalk DeltaCliSaid.
From IVHapConn Require Import HcUp HcGot HcRow HcLink.
From FvHttp Require Import TRLink TRLinkReal.
From DMAttr Require Import ConnSafe ConnEngine.
From IVHapConn Require Import HcCli.
From FvHttp Require Import Response.
From IVLife Require HccClient RplyPlus.
From IVHapConn Require Import HcHop.
From IVDelta Require Import DeltaClientChunk DeltaClientRow.
From IVDelta Require DeltaMethRow.
From IVDelta Require DeltaClientWit.
From IVHapConn Require Import HcHop.
From IVDelta Require Import DeltaClientChunk DeltaClientRow.
From IVHapConn Require Import HcCut.
From IVDelta Require DeltaCarryRow DeltaCarryNgx DeltaCarryText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := (map (@length byte)).

Section UP.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (HT : TlrReads (whole0 K C)).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variables (Cl : bytes -> bytes -> bytes -> Prop) (B : octs).
Hypothesis LB : length B <= cap.
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation Run := (jo_run SeqP (sq_origin cd) Cl B).
Local Abbreviation px j := (@jo_px SeqP (sq_origin cd) j).
Local Abbreviation ng j := (@jo_or SeqP (sq_origin cd) j).
Local Abbreviation log x := (g_for (h_log (hx_b K x))).
Local Abbreviation had x := (c_had (h_c (hx_b K x))).
Theorem asked_there x us qs i : seq_run K Kq C kf cap B x -> Forall2 Cmsg us qs -> starts (had x) (concat us) -> In i (log x) ->
  exists u q, nth_error us i = Some u /\ nth_error qs i = Some q /\ Cmsg u q.
Proof.
  intros R F Pre I. destruct (seq_cut K Kok Kq C kf HT OK QOK IO HR cap Hcap Cl B LB x us qs R F Pre) as (Le & Ec).
  assert (Be : HcGot.Begun_h K x i) by (eapply (got_begun K Kok Kq C kf OK QOK IO cap B LB); [exact R|exact (lo_for _ _ (low_run K Kq C kf cap B LB x R) i I)]).
  destruct (begun_h K Kok Kq C kf OK QOK IO cap B LB x i R Be) as (Li & Lt). rewrite length_map in Li.
  assert (Gs : got_size K x <= length (concat us)).
  { destruct Pre as (z & Ez). rewrite Ez, length_app. unfold got_size. destruct (had_now K x) eqn:N.
    - unfold had_now in N. apply andb_true_iff in N as (_ & N). apply Nat.ltb_lt in N. unfold octs, bytes in *. lia.
    - pose proof (proj2 (ends_sum K Kok Kq C kf OK QOK IO cap B LB x R)). unfold octs, bytes in *. lia. }
  assert (Iu : i < length us).
  { destruct (Nat.lt_ge_cases i (length us)) as [L|L]; [exact L|exfalso]. assert (Ei : length (reqs K x) = length us) by exact (Nat.le_antisymm _ _ Le (Nat.le_trans _ _ _ L Li)). assert (Eq : i = length us) by (apply Nat.le_antisymm; [exact (Nat.le_trans _ _ _ Li Le)|exact L]). rewrite Ec, Ei, Eq in Lt.
    rewrite firstn_firstn, Nat.min_id, firstn_all2 in Lt by (rewrite length_map; apply le_n). rewrite total_len in Lt. lia. }
  destruct (nth_error us i) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia]. clear - F Eu. revert i Eu. induction F as [|a b l l' H _ IH]; intros [|i] E; cbn in E; try discriminate E; [injection E as <-; exists a, b; split; [reflexivity|split; [reflexivity|exact H]]|exact (IH i E)].
Qed.
Variables (us : list bytes) (qs : list request).
Hypothesis Ms : Forall2 Cmsg us qs.
Lemma row_us : Row (concat us) us qs. Proof. split; [exact Ms|exists []; symmetry; apply app_nil_r]. Qed.
Lemma got_us x : starts (had x) (concat us) -> Row_got K (concat us) x. Proof. intros (z & E). exists z. symmetry. exact E. Qed.
Lemma seq_px j : Run j -> seq_run K Kq C kf cap B (px j).
Proof. intros R. exact (proj1 (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ R)). Qed.
(** What nginx accepted as its request [n] is what the client wrote as its
    request [i], and there is such a request. *)
Theorem whole_there j n l : Run j -> starts (had (px j)) (concat us) -> nth_error (D.s_lives (ng j)) n = Some l -> exists i w q u a b,
  nth_error (log (px j)) n = Some i /\ nth_error us i = Some w /\ nth_error qs i = Some q /\ Cmsg w q /\ IsMessage K0 l b u a /\ (exists c, ReqOctets strict u a c) /\ DeltaCarryText.Carries q a.
Proof.
  intros R Pre El. destruct (DeltaCarryNgx.through_whole K Kok Kq C kf OK QOK IO HR HM HT cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ us qs row_us j n l R (got_us _ Pre) El) as (i & u & a & b & Ei & Im & O & Ca).
  destruct (asked_there _ us qs i (seq_px j R) Ms Pre (nth_error_In _ _ Ei)) as (w & q & Ew & Eq & M). exists i, w, q, u, a, b. auto 10.
Qed.
Theorem part_there j sp o k : Run j -> starts (had (px j)) (concat us) -> DMJoint.PartRead.half (ng j) = Some sp -> D.s_cur (ng j) = Some o -> DeltaCarryNgx.Taken (c_ph (D.o_c o)) k -> exists i w q,
  nth_error (log (px j)) (length (D.s_lives (ng j))) = Some i /\ nth_error us i = Some w /\ nth_error qs i = Some q /\ Cmsg w q /\
  (DeltaCarryRow.Bad_body K Kq C kf cap B (concat us) i \/ exists r, req_body q = NgxHF.D.bs k ++ r).
Proof.
  intros R Pre Eh Eo Tk. destruct (DeltaCarryNgx.through_part K Kok Kq C kf OK QOK IO HR HM HT cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ us qs row_us j sp o k R (got_us _ Pre) Eh Eo Tk) as (i & Ei & _ & H).
  destruct (asked_there _ us qs i (seq_px j R) Ms Pre (nth_error_In _ _ Ei)) as (w & q & Ew & Eq & M). exists i, w, q. auto 10.
Qed.
End UP.
Print Assumptions whole_there.
Print Assumptions part_there.
