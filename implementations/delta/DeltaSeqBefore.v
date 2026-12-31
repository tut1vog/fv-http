(** * IV1084 (file DeltaSeqBefore): what D2-B told before a place in a chunked
      body was told, and what is new (IV-F39)

    IV-XIV-D2-B as it was closed (PR 1048) told a request that nginx has read
    in part only when nginx was not in a chunked body.  [DeltaSeqSafe.s_part]
    has no such condition any more (IV-O455), so the deeds of a history of
    before are not the same ones.  Here the observation of before is written
    out ([part_b], [B_deeds], [B_took], [B_unsent]) and compared:

    - [part_split]: each fact of before is there still; the new ones are those
      of a place in a chunked body ([In_chunks]);
    - [deeds_split], [took_split]: the only new deeds are readings in part of
      such a request, and the only octets newly taken are those in front of
      that place, by that request;
    - [unsent_same]: the octets that nobody has put are the same;
    - [before_no_desync]: there is no desync by the observation of before;
    - [mixed_split]: the same comparison with the deeds of
      [DeltaMixSafe.Mwide].

    The domain and the facts ([Swide], [S_facts]) are the ones of before.  No
    axiom. *)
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
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixSafe.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
Local Abbreviation texts := NgxFacts.texts.

Section SAFE.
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
Local Abbreviation J := (Compose.joint SeqP (sq_origin cd)).
Local Abbreviation Run := (jo_run SeqP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step SeqP (sq_origin cd) Cl).
Local Abbreviation px := (@jo_px SeqP (sq_origin cd)).
Local Abbreviation ng := (@jo_or SeqP (sq_origin cd)).
Local Abbreviation nt := (@jo_net SeqP (sq_origin cd)).
Local Abbreviation hp j := (h_p (hx_b K (px j))).
Local Abbreviation hg j := (h_log (hx_b K (px j))).
Local Abbreviation bk j := (p_back (hp j)).
Local Abbreviation asks j := (hx_t K (px j)).


(** ** Histories *)
Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Local Abbreviation tab_ := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way_ := (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation TabFact_g := DeltaPendTab.TabFact_g.
Local Abbreviation Swide := (Swide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B).
Local Abbreviation S_facts := (S_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation s_part := (s_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation s_shut := (s_shut K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation S_deeds := (S_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation S_took := (DeltaSeqSafe.S_took K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation S_unsent := (S_unsent K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
(** nginx is in a chunked body, and not. *)
Definition In_body (s : D.st) : Prop := exists o c, D.s_cur s = Some o /\ c_ph (D.o_c o) = PChunk c.
Definition Plain (s : D.st) : Prop := forall o, D.s_cur s = Some o -> match c_ph (D.o_c o) with PChunk _ => False | _ => Logic.True end.
Lemma plain_or s : Plain s \/ In_body s.
Proof. unfold Plain, In_body. destruct (D.s_cur s) as [o|]; [|left; discriminate]. destruct (c_ph (D.o_c o)) as [| | | | | |c|] eqn:E; try (left; intros ? [= <-]; rewrite E; exact Logic.I). right. exists o, c. auto. Qed.
Section TOLD.
Variables (h : nat -> J) (M : nat).
Definition part_b (k : nat) (c : conn) (w : dir) (i a z : nat) : Prop := k <= M /\ c = Back /\ w = ToServer /\ Plain (ng (h k)) /\ i = length (D.s_lives (ng (h k))) /\ PartRead.half (ng (h k)) = Some (a, z).
Definition In_chunks (k i a z : nat) : Prop := s_part h M k Back ToServer i a z /\ In_body (ng (h k)).
Definition B_deeds (d : TRDesync.deed line_t) : Prop := Did_g (S_facts h M) part_b (s_shut h) d /\ ~ Of_client d.
Definition B_took (l : line_t) (x : nat) (n : xid) : Prop := Took_g (S_facts h M) part_b l x n /\ l <> asks_line.
Definition B_unsent (l : line_t) (x : nat) : Prop := TRHistMade.Nowhere B_deeds l x /\ l <> asks_line.

Theorem part_kept k c w i a z : part_b k c w i a z -> s_part h M k c w i a z.
Proof. intros (P1 & P2 & P3 & _ & P4 & P5). repeat split; assumption. Qed.
Theorem part_split k c w i a z : s_part h M k c w i a z <-> part_b k c w i a z \/ c = Back /\ w = ToServer /\ In_chunks k i a z.
Proof.
  split.
  - intros P0. pose proof P0 as (P1 & -> & -> & P4 & P5). destruct (plain_or (ng (h k))) as [Pl|Ch]; [left; repeat split; assumption|right]. split; [reflexivity|]. split; [reflexivity|exact (conj P0 Ch)].
  - intros [P0|(-> & -> & P0 & _)]; [exact (part_kept _ _ _ _ _ _ P0)|exact P0].
Qed.
Theorem deeds_kept d : B_deeds d -> S_deeds h M d.
Proof. intros (D & N). split; [|exact N]. revert D. apply did_g_more; auto. exact part_kept. Qed.
Theorem deeds_split d : S_deeds h M d <-> B_deeds d \/ exists k i a z, In_chunks k i a z /\ d = TRDesync.Got (Back, ToServer) a z false.
Proof.
  split; [|intros [D|(k & i & a & z & (P0 & _) & ->)]; [exact (deeds_kept _ D)|split; [apply DG_old, DA_did; exact (DH_got _ _ _ _ _ _ _ _ P0)|exact (fun X => X)]]].
  intros (D & N). destruct D as [d [d0 [d1 D|k c w i a z P0|k c i a z x P0 R]|c i a e U]|k c i a m u z U Z0|k c i a m u U|k k' i j a m u q W U Sq].
  - left. split; [apply DG_old, DA_did, DH_did; exact D|exact N].
  - apply part_split in P0 as [P0|(-> & -> & P0)]; [left; split; [apply DG_old, DA_did; exact (DH_got _ _ _ _ _ _ _ _ P0)|exact N]|right; eauto 6].
  - destruct P0 as (_ & _ & X & _). discriminate X.
  - left. split; [apply DG_old; exact (DA_up _ _ _ _ _ _ _ U)|exact N].
  - left. split; [exact (DG_put _ _ _ _ _ _ _ _ _ _ U Z0)|exact N].
  - left. split; [exact (DG_asked _ _ _ _ _ _ _ _ _ U)|exact N].
  - left. split; [exact (DG_behalf _ _ _ _ _ _ _ _ _ _ _ W U Sq)|exact N].
Qed.
Theorem took_split l x n : S_took h M l x n <-> B_took l x n \/ exists k i a z, In_chunks k i a z /\ a <= x < z /\ l = (Back, ToServer) /\ n = who Back i.
Proof.
  split.
  - intros (X & N). destruct X as [l x n X|k c w i a z x P0 R]; [left; split; [apply TH_took; exact X|exact N]|].
    apply part_split in P0 as [P0|(-> & -> & P0)]; [left; split; [eapply TH_half; [exact P0|exact R]|exact N]|right; exists k, i, a, z; auto].
  - intros [(X & N)|(k & i & a & z & (P0 & _) & R & -> & ->)]; [|split; [eapply TH_half; [exact P0|exact R]|discriminate]].
    split; [|exact N]. destruct X as [l x n X|k c w i a z x P0 R]; [apply TH_took; exact X|eapply TH_half; [exact (part_kept _ _ _ _ _ _ P0)|exact R]].
Qed.
Theorem unsent_same l x : S_unsent h M l x <-> B_unsent l x.
Proof.
  unfold B_unsent, DeltaSeqSafe.S_unsent, TRHistMade.Nowhere. split; intros (N & Nl); (split; [|exact Nl]); intros a z e D.
  - apply (N a z e). exact (deeds_kept _ D).
  - apply deeds_split in D as [D|(k & i & a0 & z0 & _ & X)]; [exact (N a z e D)|discriminate X].
Qed.
Theorem before_no_desync : Swide h M -> ~ TRUnits.Desync_u B_deeds B_took B_unsent.
Proof.
  intros A D. apply (seq_no_desync K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A). apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is.
  destruct D as [D|(l & x & n & T & U)]; [left; exact (TRDesync.desync_more _ _ deeds_kept D)|right]. exists l, x, n. split; [apply took_split; left; exact T|apply unsent_same; exact U].
Qed.

(** ** And in the runs with responses under way and refusals *)
Local Abbreviation hu := (fun k => up K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (h k)).
Theorem mixed_split : (forall d, M_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B hu M d <-> B_deeds d \/ exists k i a z, In_chunks k i a z /\ d = TRDesync.Got (Back, ToServer) a z false) /\
  (forall l x n, DeltaMixSafe.M_took K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B hu M l x n <-> B_took l x n \/ exists k i a z, In_chunks k i a z /\ a <= x < z /\ l = (Back, ToServer) /\ n = who Back i) /\
  forall l x, M_unsent K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B hu M l x <-> B_unsent l x.
Proof.
  split; [|split]; intros.
  - rewrite (mix_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl). apply deeds_split.
  - rewrite (mix_took K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl). apply took_split.
  - rewrite (mix_unsent K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl). apply unsent_same.
Qed.
End TOLD.
End SAFE.
