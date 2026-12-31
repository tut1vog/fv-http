(** * IV1093 (file DeltaCliEnv): it is enough to ask it of the last state

    [DeltaCliRead.Env] asks [Tells] and [Own_ok] in each state of a history.
    What they speak of only grows: what HAProxy sent on and for whom, and
    what it wrote for the client ([Grew], [grew]).  So if they hold in the
    last state, they held in all states before it ([env_last]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser HFOctets.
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
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe DeltaMixRead DeltaRespText DeltaCliText DeltaCliRow DeltaCliWalk DeltaCliSaid DeltaRecv DeltaCliRead.
From IVLife Require HapRespOut RespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation at_place := HapFwdObs.at_place.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := (map (@length byte)).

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
Local Abbreviation rjs := (rj K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation jof := (rj_j K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation comes := (come K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation Wide := (Rwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B).
Local Abbreviation facts := (R_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation parts := (r_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation shuts := (r_shut_ K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation asks_line := ((Front, ToServer) : conn * dir).
Variable ms : list bytes.
Local Abbreviation J := (Compose.joint (mix_proxy K Kq C kf cap B) (sq_origin cd)).
Local Abbreviation Run := (jo_run (mix_proxy K Kq C kf cap B) (sq_origin cd) Any_client B).
Local Abbreviation Step := (jo_step (mix_proxy K Kq C kf cap B) (sq_origin cd) Any_client).
Local Abbreviation px := (@jo_px (mix_proxy K Kq C kf cap B) (sq_origin cd)).
Local Abbreviation xx j := (fx_x K (px j)).
Record Grew_x (x x' : hx K) : Prop := mkGrewX {
  gx_for : More (g_for (h_log (hx_b K x))) (g_for (h_log (hx_b K x'))); gx_put : More (b_put (p_back (h_p (hx_b K x)))) (b_put (p_back (h_p (hx_b K x')))); gx_t : More (hx_t K x) (hx_t K x');
  gx_wr : More (g_wr (h_log (hx_b K x))) (g_wr (h_log (hx_b K x'))); gx_out : More (p_out (h_p (hx_b K x))) (p_out (h_p (hx_b K x'))) }.
Lemma more_self {T : Type} (l : list T) : More l l. Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma more_two {T : Type} (a b c : list T) : More a b -> More b c -> More a c. Proof. intros (x & ->) (y & ->). exists (x ++ y). symmetry. apply app_assoc. Qed.
Lemma grew_self x : Grew_x x x. Proof. split; apply more_self. Qed.
Lemma grew_two a b c : Grew_x a b -> Grew_x b c -> Grew_x a c.
Proof. intros [A1 A2 A3 A4 A5] [B1 B2 B3 B4 B5]. split; eapply more_two; eassumption. Qed.
Lemma put_more b v b' : bstep b v b' -> More (b_put b) (b_put b').
Proof. intros S. destruct S; cbn [b_put]; first [apply more_self|eexists; reflexivity]. Qed.
Lemma grew_hx x x' : hxstep K Q kf cap x x' -> Grew_x x x'.
Proof.
  intros S. destruct (in_on K Q kf cap _ _ S) as (_ & F & _ & W). pose proof (hx_onward K Kq C kf cap _ _ S) as [O _ _ _ T].
  assert (P : More (b_put (p_back (h_p (hx_b K x)))) (b_put (p_back (h_p (hx_b K x'))))).
  { assert (Bs : forall s s', hstep K Q kf cap s s' -> More (b_put (p_back (h_p s))) (b_put (p_back (h_p s')))).
    { intros s s' X. destruct X; cbn [h_p p_back open_stream with_heap more_back b_put]; try apply more_self; eapply put_more; eassumption. }
    destruct S; cbn [hx_b with_back put_in open_stream h_p p_back b_put]; try (apply Bs; assumption); first [apply more_self|eexists; reflexivity]. }
  split; assumption.
Qed.
Definition Own_stays (j j' : J) : Prop := forall i e, fx_tail K (px j) = TOwn i e -> fx_tail K (px j') = TOwn i e.
Lemma grew_step j j' : Run j -> Step j j' -> Grew_x (xx j) (xx j') /\ Own_stays j j'.
Proof.
  intros R S. split.
  - destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R) as (_ & T & Dm). destruct (low_step K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B _ _ S T Dm) as [Q0|[S1|(j1 & S1 & S2)]].
    + pose proof (f_equal jo_px Q0) as Q1. cbn [low jo_px] in Q1. rewrite Q1. apply grew_self.
    + assert (G : forall a b, jo_step (seq_proxy K Kq C kf cap B) (sq_origin cd) Any_client a b -> Grew_x (jo_px a) (jo_px b)) by (intros a b X; destruct X as [| c p r o p' (X & _) _ _ | |]; cbn [jo_px]; first [apply grew_self|exact (grew_hx _ _ X)]). exact (G _ _ S1).
    + assert (G : forall a b, jo_step (seq_proxy K Kq C kf cap B) (sq_origin cd) Any_client a b -> Grew_x (jo_px a) (jo_px b)) by (intros a b X; destruct X as [| c p r o p' (X & _) _ _ | |]; cbn [jo_px]; first [apply grew_self|exact (grew_hx _ _ X)]). exact (grew_two _ _ _ (G _ _ S1) (G _ _ S2)).
  - intros i e Et. destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_px] in *; auto. destruct H; cbn [fx_tail] in *; congruence.
Qed.
Lemma log_few x : seq_run K Kq C kf cap B x -> length (b_log (p_back (h_p (hx_b K x)))) <= S (length (hx_t K x)).
Proof.
  intros R. destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R) as (_ & [_ _ _ _ _ Pt]). destruct Pt; match goal with X : length (b_log _) = _ |- _ => rewrite X end; match goal with X : len (hx_t K x) = _ |- _ => pose proof (f_equal (@length _) X) as Y end; rewrite ?length_app, ?length_map in Y; rewrite ?length_app in Y; unfold bytes in *; lia.
Qed.
Lemma starts_two a b c : starts a b -> starts b c -> starts a c. Proof. intros (x & ->) (y & ->). exists (x ++ y). symmetry. apply app_assoc. Qed.
Lemma cut_more n a (x y : bytes) : starts (firstn n (skipn a x)) (firstn n (skipn a (x ++ y))).
Proof. rewrite skipn_app, firstn_app. eexists. reflexivity. Qed.
Lemma back_tells j j' : Run j -> Grew_x (xx j) (xx j') -> Tells K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms j' -> Tells K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms j.
Proof.
  intros R [G1 G2 G3 _ _] (T1 & T2). split; [exact T1|]. intros k i m Ek Em. pose proof (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R) as R1. pose proof (log_few _ R1) as Lf. pose proof (HapFacts.pa_len _ _ (pair_seq K Kq C kf cap B _ R1)) as Pl.
  assert (Lk : k < length (g_for (h_log (hx_b K (xx j))))) by (apply nth_error_Some; congruence). destruct G1 as (y1 & E1), G2 as (y2 & E2), G3 as (y3 & E3).
  specialize (T2 k i m). rewrite E1, E2, E3, nth_error_app1 in T2 by exact Lk. specialize (T2 Ek Em). rewrite firstn_app, (proj2 (Nat.sub_0_le k _)) in T2 by lia. rewrite firstn_O, app_nil_r in T2.
  eapply starts_two; [|exact T2]. apply cut_more.
Qed.
Lemma back_own j j' : Run j -> Grew_x (xx j) (xx j') -> Own_stays j j' -> Own_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms j' -> Own_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms j.
Proof.
  intros R [_ _ _ G4 G5] St (T1 & T2). split.
  - intros w Iw Fw Sw. destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R) as (I1 & _). pose proof (kept K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ I1) as [_ Kw]. rewrite Forall_forall in Kw. destruct (Kw w Iw) as (t & Sl & _). cbn [low jo_px] in Sl. destruct G4 as (y4 & E4), G5 as (y5 & E5).
    specialize (T1 w). rewrite E4, E5 in T1. specialize (T1 (in_or_app _ _ _ (or_introl Iw)) Fw Sw). rewrite (slice_place cap Any_client B LB _ _ _ (slice_more _ y5 _ _ Sl)) in T1. rewrite (slice_place cap Any_client B LB _ _ _ Sl). exact T1.
  - destruct (fx_tail K (px j)) as [|n|i e] eqn:Et; try exact Logic.I. rewrite (St _ _ Et) in T2. exact T2.
Qed.
Theorem env_last h M : Rwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B h M -> Tells K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms (jof (h M)) -> Own_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms (jof (h M)) -> Env K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms h M.
Proof.
  intros W T O k Lk. assert (G : forall n k, k + n = M -> Tells K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms (jof (h k)) /\ Own_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms (jof (h k))); [|apply (G (M - k)); lia].
  clear k Lk. induction n as [|n IH]; intros k Ek; [replace k with M by lia; auto|]. destruct (IH (Datatypes.S k) ltac:(lia)) as (T' & O'). destruct (rw_at K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M W k ltac:(lia)) as (R & _).
  destruct (rq_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W k ltac:(lia)) as (P & _). destruct (jpart_mix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P) as [Q0|S]; [rewrite Q0 in T', O'; auto|].
  destruct (grew_step _ _ R S) as (G1 & G2). split; [exact (back_tells _ _ R G1 T')|exact (back_own _ _ R G1 G2 O')].
Qed.
End MIX.
