(** * IV1102 (file DeltaRespWide): what the responses in chunks add

    The steps for a response in chunks are new constructors of the same step
    relations ([DeltaSeqNgx.SqChunked], [DeltaMixHap.FOpenC], [FReadC],
    [FPutC], and [DeltaSeqHap.XPutC] for one that is written at once).  No
    step of before was changed, so each history of before is one of now, and
    the same definitions read the same facts off it.

    What is left to say is that nothing else came with them:

    - [By_length]: nginx has given no response in chunks;
    - [lengths_only]: in such a history HAProxy is at no moment inside a
      response in chunks: of the new steps for one under way none was made;
    - [chunks_new]: the histories of [DeltaRespWit] are not of that kind.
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
From IVDelta Require Import DeltaGiveUp DeltaReuse DeltaAnySafe.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
Local Abbreviation texts := NgxFacts.texts.
From IVDelta Require Import DeltaRespText DeltaMixSafe.
From IVDelta Require DeltaRespWit DeltaRespWitHap.
From DMNginx Require NgxNormal.
Section MIX.

Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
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
Local Abbreviation MixP := (mix_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint MixP (sq_origin cd)).
Local Abbreviation Run := (jo_run MixP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step MixP (sq_origin cd) Cl).

Local Abbreviation px := (@jo_px MixP (sq_origin cd)).
Local Abbreviation ng := (@jo_or MixP (sq_origin cd)).
Definition Chunked_text (t : bytes) : Prop := exists m r o, O.resp_ok r /\ Chk_resp m r o /\ t = ngx_chk r o.
Definition By_length (E : list D.out_ev) : Prop := forall ev, In ev E -> ~ Chunked_text (D.e_text ev).
Lemma by_length_less E y : By_length (E ++ y) -> By_length E.
Proof. intros H ev I. apply H. apply in_or_app. left. exact I. Qed.
Lemma resp_on j j' : Step j j' -> exists y, D.s_resp (ng j') = D.s_resp (ng j) ++ y.
Proof. intros S. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_or]; try (exists []; symmetry; apply app_nil_r). exact (sq_resp _ _ _ _ _ _ _ _ _ _ _ _ H). Qed.
Theorem lengths_only h M k n : Mwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B h M -> By_length (D.s_resp (ng (h M))) -> k <= M -> fx_tail K (px (h k)) = TNow n -> n_c n = None.
Proof.
  intros W By Lk Et. assert (Up : forall k', k <= k' -> k' <= M -> exists y, D.s_resp (ng (h k')) = D.s_resp (ng (h k)) ++ y).
  { intros k' L. induction L as [|k' L IH]; intros Lk'; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (y & Ey). destruct (resp_on _ _ (mq_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W k' Lk')) as (y' & Ey'). exists (y ++ y'). rewrite Ey', Ey, app_assoc. reflexivity. }
  destruct (Up M Lk (le_n _)) as (y & Ey). rewrite Ey in By. apply by_length_less in By.
  pose proof (mw_run K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M W k Lk) as R.
  destruct (now_in K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ n R Et) as (ev & X1 & _ & _ & _ & _ & _ & X). destruct (n_c n) as [c|]; [exfalso|reflexivity].
  destruct (X c eq_refl) as (r & o & _ & Ok & Kr & Tx & _). apply (By ev (nth_error_In _ _ X1)). exists (n_m n), r, o. auto.
Qed.
End MIX.
(** The texts of the witness are in chunks. *)
Theorem chunks_new : ~ By_length [DeltaRespWit.ev_chk].
Proof. intros H. apply (H DeltaRespWit.ev_chk (or_introl eq_refl)). exists DMNginx.NgxNormal.wpost, DMNginx.NgxNormal.wresp, DeltaRespWitHap.o_five. split; [exact DMNginx.NgxNormal.wresp_ok|]. split; [exact (DeltaRespWit.five_resp _ eq_refl)|]. vm_compute. reflexivity. Qed.
