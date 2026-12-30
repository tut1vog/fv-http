(** * IV1034 (file DeltaAnyOn): from one state to a later one the table only
      goes on, whatever the client wrote

    [on_step]: a step of the streaming run takes the table of its first state
    to one that goes on from it ([DeltaTable.On]).  [on_any]: so for each two
    moments of a history.  The two states only have to be as [Here] has it;
    of the states of the smaller run between them nothing is assumed.  No
    axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets RResp5 RField5.
From FvHttp Require SNTarget HFTargetUri HFNegotiate Ambiguity.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdKeeps HapRelay HapRespSrc HapRespObs HccView.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire HccWhose HccEarlyRun HccXSeen NgxOctets HccOctets HccXLook HapSpans NgxSpans.
From FvHttp Require Import XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView.
From FvHapBridge Require HeadStop.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst.
From FvHttp Require Import RHop4 Response XTwo.
From FvHttp Require Sender HFExact.
From IVLife Require Import HccTwoSafe.
From FvHttp Require Import RRole HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops XTwoEx UHfx UHfx2.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
From FvHttp Require Import HFPersist TREnds TRBook QAFrame QAPace.
From IVDelta Require Import DeltaText DeltaLife DeltaCover DeltaTexts DeltaNgx DeltaFollow DeltaUp.
From IVDelta Require DeltaLead.
From IVDelta Require Import DeltaWhose DeltaDuo DeltaDown.
From FvHttp Require QARead.
From IVDelta Require Import DeltaHop DeltaEnds DeltaBoth.
From IVLife Require Import RplyLook NgxShut RplyPlus.
From IVLife Require Import RespEvents HccClient HccInterim.

From IVDelta Require Import DeltaPast DeltaShut DeltaSide DeltaSent.
From IVLife Require Import RplyPart RplyStream.
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow DeltaFlowOn.
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState DeltaAnyTab.

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)) (HM : HeadMarks (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variable rp : RProfile.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation E t := (x_e (nx t)).
Local Abbreviation mlog t := (HapBack.b_log (p_back (hp t))).
Local Abbreviation att t := (n_att (t_n K t)).


Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).
Local Abbreviation Here := (Here K cap B).
Local Abbreviation asks_t := (asks_t K).
Local Abbreviation begun := (begun K).
Local Abbreviation made := (made K).
Local Abbreviation text s := (text K s).
Local Abbreviation out_items := (out_items K).
Local Abbreviation last_item := (last_item K).
Local Abbreviation dropped := (dropped K).
Local Abbreviation up_items := (up_items K).
Local Abbreviation no_of := (no_of K).


Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation FStep := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation asks_c := (asks_c K B).
Local Abbreviation front_items := (front_items K).
Local Abbreviation frame_of := (frame_of K).
Local Abbreviation tab_of := (tab_of K B).
Local Abbreviation hs t := (h_s K (t_e K t)).
Local Abbreviation hl t := (h_l K (t_e K t)).
Local Abbreviation seen t := (HapNums.seen K (s_f K (hs t))).

Local Abbreviation Past w := (forall k, HapDemux.d_st K w <> HapState.MHdr k).

(** ** The client's side: what HAProxy read stays *)
Lemma recvd_snoc tr v : HapDemux.d_recvd K (tr ++ [v]) = HapDemux.d_recvd K tr ++ HapDemux.dev_recv K v.
Proof. unfold HapDemux.d_recvd. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. reflexivity. Qed.
Lemma had_on s l s' l' : sstep K Qs kf cap s l s' l' -> exists z, had K B s' = had K B s ++ z.
Proof.
  assert (Mv : forall f v y q q', exists z, had K B (Sst K (move K f v y) q') = had K B (Sst K f q) ++ z).
  { intros f v y q q'. unfold had. cbn [s_f move f_kept f_tr]. unfold HapSafe.later_got. rewrite recvd_snoc. exists (HapDemux.dev_recv K v). rewrite <- !app_assoc. reflexivity. }
  intros S. destruct S; try apply Mv; try (exists []; rewrite app_nil_r; reflexivity).
  unfold had. cbn [s_f f_kept f_tr]. unfold HapSafe.later_got. match goal with |- context [HapSafe.Item K _ _ _ ?d _] => exists d end. rewrite flat_map_app. cbn [flat_map HapSafe.i_steps HapSafe.i_idle]. rewrite !app_nil_r, <- !app_assoc. reflexivity.
Qed.
Lemma hap_step t t' : TStep t t' -> (hs t' = hs t /\ hl t' = hl t /\ t_n K t' = t_n K t) \/ sstep K Qs kf cap (hs t) (hl t) (hs t') (hl t') /\ t_n K t' = note (nreq K (s_f K (hs t))) (hp t) (hp t') (t_n K t).
Proof.
  intros S. destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e t_n] in *; auto. destruct S as [c s l r n0 x P0|c s l r n0 s' l' S P3 P4|c s l r n0 x P0|c s l r n0 n' S P3 P4]; cbn [h_s h_l] in *; auto.
  all: left; repeat (split; [reflexivity|]); unfold note; rewrite !Nat.eqb_refl; destruct n; reflexivity.
Qed.
Lemma any_later t t' : TRun t -> later t t' -> TRun t'. Proof. intros R L. eapply trun_later; eassumption. Qed.
Theorem asks_c_on t t' : TRun t -> length B <= cap -> later t t' -> exists y, asks_c t' = asks_c t ++ y.
Proof.
  intros R LB L. induction L as [|t1 t2 L (y & IH) S]; [exists []; symmetry; apply app_nil_r|]. pose proof (any_later _ _ R L) as R1. destruct (hap_step _ _ S) as [(E1 & _)|(St & _)]; [exists y; unfold DeltaAnyTab.asks_c in *; rewrite E1; exact IH|].
  pose proof (any_slog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R1) as Sl. destruct (spans_step K Kq C kf IO cap B LB _ _ _ _ Sl St) as (z & Ez). destruct (had_on _ _ _ _ St) as (h & Eh).
  destruct (asks_c_len K Kok Kq C kf cap OK IO IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R1 LB) as (Ct & _). destruct (spans_run K Kok Kq C kf OK IO cap B LB _ _ Sl) as (_ & X1 & X2 & _ & Ct' & X3). pose proof (all_got K Kq C kf cap B _ _ Sl) as Ag. rewrite Ag in X1, X3.
  exists (y ++ map (at_place (had K B (hs t2))) z). unfold DeltaAnyTab.asks_c in *. rewrite app_assoc, <- IH, Ez, map_app. f_equal. apply map_ext_in. intros sp0 I. rewrite Eh. apply place_app.
  set (e := if HapTaken.is_done K (s_f K (hs t1)) then _ else _) in Ct'. assert (Le : e <= length (had K B (hs t1))) by (unfold e; destruct (HapTaken.is_done _ _); auto). clearbody e. clear - Ct' Le I. revert Ct' I. generalize (HapTaken.taken K (s_f K (hs t1))) 0.
  induction l as [|(b, c) l IH]; intros a Hc I; [destruct I|]. cbn [Contig] in Hc. destruct Hc as (-> & Lc & Hc). destruct I as [<-|I]; [|exact (IH _ Hc I)]. cbn [snd]. enough (c <= e) by lia. clear - Hc. revert c Hc. induction l as [|(x, y) l IH]; intros c Hc; cbn [Contig] in Hc; [lia|]. destruct Hc as (-> & L & Hc). specialize (IH _ Hc). lia.
Qed.

(** ** HAProxy's requests to nginx *)
Lemma step_past x v y : HapDemux.DStep K Qs (HapDemuxSem.no_undo K) cap x v y -> Past (snd x) -> Past (snd y).
Proof.
  intros S N. destruct S; cbn [snd] in *; try exact N; try (exfalso; eapply N; eassumption).
  1: intros k; cbn; destruct (_ =? 0)%N; [destruct (HapState.hflag _ _)|]; congruence.
  all: try match goal with X : HapDemux.BodyCall _ _ _ ?w0 ?t0 _ _ ?w1 |- _ => destruct X as (q' & (Br & _) & _ & _ & (d9 & Ed & _) & _); apply (f_equal (HapDemux.d_st K)) in Ed; cbn in Ed; intros k9; cbn; rewrite Ed; exact (proj2 (flags_const _ (HapDemux.d_view K w0 t0) _ _ N Br) k9) end.
  - intros k; cbn; discriminate.
  - destruct (HapDemux.d_st K w) eqn:D; intros k8; cbn; try congruence. all: exfalso; eapply N; eassumption.
Qed.
Lemma got_on s l s' l' : sstep K Qs kf cap s l s' l' -> p_got (p_of K s) <= p_got (p_of K s').
Proof.
  intros S. unfold p_of. destruct S; cbn [s_q q_p with_stream with_heap took gave p_got]; auto.
  - match goal with |- _ <= p_got ?q => subst q; cbn; lia end.
  - match goal with X : HapPtr.pstep _ _ _ _ _ |- _ => destruct X; cbn; auto end.
Qed.
(** Request [i] was read as far as its header section and handed on. *)
Definition Read_so (t : two_st K) (i : nat) (w : HapDemux.dst K) : Prop := i < p_got (hp t) /\ nth_error (seen t) i = Some w /\ Past w /\ HapState.hflag HapState.F_CHNK (HapDemux.d_flags K w) = false.
Lemma seen_past s l s' l' i w0 : sstep K Qs kf cap s l s' l' -> nth_error (HapNums.seen K (s_f K s)) i = Some w0 -> Past w0 -> exists w1, nth_error (HapNums.seen K (s_f K s')) i = Some w1 /\ Past w1.
Proof.
  intros S Ew N. assert (Mv : forall f v y, HapDemux.DStep K Qs (HapDemuxSem.no_undo K) cap (HapFeed.f_at K f) v y -> nth_error (HapNums.seen K f) i = Some w0 -> exists w1, nth_error (HapNums.seen K (move K f v y)) i = Some w1 /\ Past w1).
  { intros f v y St E. unfold HapNums.seen in *. cbn [move f_kept]. apply nth_snoc in E as [E|(-> & ->)]; [exists w0; split; [exact (nth_old _ _ _ _ E)|exact N]|]. exists (snd y). split; [apply nth_new|]. exact (step_past _ _ _ St N). }
  destruct S; cbn [s_f] in *; try (exists w0; split; [exact Ew|exact N]); try (eapply Mv; eassumption).
  exists w0. split; [|exact N]. unfold HapNums.seen in *. cbn [f_kept HapFeed.cur f_at snd]. rewrite map_app. cbn [map HapSafe.i_end]. exact (nth_old _ _ _ _ Ew).
Qed.
Lemma read_on t t' i w : TRun t -> length B <= cap -> TStep t t' -> Read_so t i w -> exists w', Read_so t' i w' /\ Kept_r K w w'.
Proof.
  intros R LB S (Li & Ew & Pw & Fw). destruct (hap_step _ _ S) as [(E1 & _)|(St & _)]; [exists w; unfold Read_so; rewrite E1; split; [auto|apply kept_refl]|].
  pose proof (any_slog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as Sl. pose proof (got_on _ _ _ _ St) as Lg.
  assert (Bw : Behind K C cap w) by exact (DeltaAnyRead.seen_any K Kok Kq C kf OK QOK IO cap B _ _ LB Sl w (nth_error_In _ _ Ew)).
  destruct (seen_on K Kq C kf cap B _ _ _ _ Sl St i w Li Ew Pw Fw Bw) as (w1 & E1 & Kp). destruct (seen_past _ _ _ _ _ _ St Ew Pw) as (w2 & E2 & P2). rewrite E1 in E2. injection E2 as <-.
  exists w1. split; [|exact Kp]. split; [exact (Nat.lt_le_trans _ _ _ Li Lg)|]. split; [exact E1|]. split; [exact P2|]. destruct Kp as (_ & _ & -> & _). exact Fw.
Qed.
Lemma kept_trans w w1 w2 : Kept_r K w w1 -> Kept_r K w1 w2 -> Kept_r K w w2.
Proof. unfold Kept_r. intros (A1 & A2 & A3 & A4) (-> & -> & -> & ->). exact (conj A1 (conj A2 (conj A3 A4))). Qed.
Lemma read_later t t' i w : TRun t -> length B <= cap -> later t t' -> Read_so t i w -> exists w', Read_so t' i w' /\ Kept_r K w w'.
Proof.
  intros R LB L Rd. induction L as [|t1 t2 L (w1 & Rd1 & K1) S]; [exists w; split; [exact Rd|apply kept_refl]|]. destruct (read_on _ _ _ _ (any_later _ _ R L) LB S Rd1) as (w2 & Rd2 & K2). exists w2. split; [exact Rd2|exact (kept_trans _ _ _ K1 K2)].
Qed.
Lemma att_on t t' : TRun t -> TStep t t' -> (exists y, att t' = att t ++ y) /\ exists y, map fst (mlog t') = map fst (mlog t) ++ y.
Proof.
  intros R S. destruct (hap_step _ _ S) as [(E1 & _ & E3)|(St & En)]; [rewrite E1, E3; split; exists []; symmetry; apply app_nil_r|].
  rewrite En. exact (log_on_any K Kq C kf cap B _ _ _ _ (any_slog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) St _).
Qed.
Lemma att_later t t' : TRun t -> later t t' -> (exists y, att t' = att t ++ y) /\ exists y, map fst (mlog t') = map fst (mlog t) ++ y.
Proof.
  intros R L. induction L as [|t1 t2 L ((y & E) & (z & F)) S]; [split; exists []; symmetry; apply app_nil_r|]. destruct (att_on _ _ (any_later _ _ R L) S) as ((y' & E') & (z' & F')).
  split; [exists (y ++ y'); rewrite E', E, app_assoc; reflexivity|exists (z ++ z'); rewrite F', F, app_assoc; reflexivity].
Qed.
Theorem asks_t_on t t' : TRun t -> later t t' -> Here t -> Here t' -> Same_front (asks_t t) (asks_t t').
Proof.
  intros R L H H'. pose proof (any_later _ _ R L) as R'. destruct (att_later _ _ R L) as ((o & Eo) & (y & Ey)). pose proof (he_cap _ _ _ _ H) as LB.
  pose proof (any_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as Nl. pose proof (any_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R') as Nl'.
  pose proof (any_slog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as Sl. pose proof (any_slog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R') as Sl'.
  unfold DeltaAnyState.asks_t. set (la := mlog t) in *. set (lb := mlog t') in *.
  assert (Le : length la <= length lb) by (apply (f_equal (@length _)) in Ey; rewrite length_app, !length_map in Ey; lia).
  unfold Same_front, bytes in *. exists (skipn (length la) (map (@length _) (map (whole_text (pad_now K (hs t'))) lb))). rewrite <- (firstn_skipn (length la) (map _ (map _ lb))) at 1. f_equal.
  apply (nth_ext _ _ 0 0); [rewrite length_firstn, !length_map; lia|]. intros k Lk. rewrite length_firstn, !length_map in Lk. assert (Lk' : k < length la) by lia. destruct (nth_some _ _ Lk') as (g & Eg). destruct (nth_some lb k ltac:(lia)) as (g' & Eg').
  assert (Ef : fst g' = fst g). { pose proof (map_nth_error fst _ _ Eg) as Q1. apply (nth_old _ y) in Q1. rewrite <- Ey, (map_nth_error fst _ _ Eg') in Q1. congruence. }
  destruct (length_any K Kok Kq C kf OK QOK IO HR HM cap Hcap B _ _ LB Sl (he_settled _ _ _ _ H) _ k g Nl Eg) as (i & w0 & Ei & Li & Ew & Pw & Fw & Bw & Ln).
  destruct (length_any K Kok Kq C kf OK QOK IO HR HM cap Hcap B _ _ LB Sl' (he_settled _ _ _ _ H') _ k g' Nl' Eg') as (i' & w1 & Ei' & _ & Ew' & _ & _ & _ & Ln').
  assert (i' = i) as -> by (apply (nth_old _ o) in Ei; rewrite <- Eo, Ei' in Ei; congruence).
  destruct (read_later _ _ i w0 R LB L (conj Li (conj Ew (conj Pw Fw)))) as (w2 & (_ & E2 & _) & Kp). rewrite Ew' in E2. injection E2 as <-.
  apply nth_error_nth. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lk'), !nth_error_map, Eg'. cbn [option_map]. f_equal.
  symmetry. apply nth_error_nth. rewrite !nth_error_map, Eg. cbn [option_map]. f_equal. rewrite Ln, Ln', Ef. symmetry. exact (room_kept _ _ _ _ Kp).
Qed.

(** ** nginx, and what HAProxy has read and written *)
Local Abbreviation wire t := (i_wire (x_i (nx t))).
Local Abbreviation lives t := (j_lives (x_j (nx t))).
Record Back_on (t t' : two_st K) : Prop := mkBackOn {
  bo_sent : length (sent_of K (hs t)) <= length (sent_of K (hs t')); bo_in : length (p_in (hp t)) <= length (p_in (hp t')); bo_n : nR t <= nR t';
  bo_lives : length (lives t) <= length (lives t'); bo_wire : length (wire t) <= length (wire t');
  bo_shut : closed_n (nx t) = true -> closed_n (nx t') = true /\ length (wire t') = length (wire t);
  bo_out : exists o, p_out (hp t') = p_out (hp t) ++ o; bo_wrote : exists y, wrote t' = wrote t ++ y }.
Lemma back_later t t' : TRun t -> later t t' -> Back_on t t'.
Proof.
  intros R L. induction L as [|t1 t2 L IH S]; [split; auto; exists []; symmetry; apply app_nil_r|]. pose proof (any_later _ _ R L) as R1.
  destruct (DeltaUp.step_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 S) as (A1 & A2 & A3 & A4). destruct (DeltaDown.step_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 S) as ((o & Eo) & (y & Ey) & _).
  destruct (RplyPlus.prog_moves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 S) as (_ & Sh & _). destruct IH as [B1 B2 B3 B4 B5 B6 (o' & Eo') (y' & Ey')].
  assert (X : length (lives t1) <= length (lives t2) /\ length (wire t1) <= length (wire t2)).
  { destruct A4 as [(E1 & _)|O]; [unfold x_j; rewrite E1; auto|]. destruct (one_grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as ((l & El) & _ & (w & Ew) & _). unfold x_j. rewrite El, Ew, !length_app. lia. }
  split; try lia.
  - intros Q. destruct (B6 Q) as (Q1 & Q2). apply closed_is in Q1. destruct (Sh Q1) as (Q3 & Q4). apply closed_is in Q3. split; [exact Q3|]. rewrite Q4. exact Q2.
  - exists (o' ++ o). rewrite Eo, Eo', app_assoc. reflexivity.
  - exists (y' ++ y). rewrite Ey, Ey', app_assoc. reflexivity.
Qed.

(** ** The responses that HAProxy wrote *)
Lemma places_of t : TRun t -> HapRelay.Run 0 (map ev_at (wrote t)) (wr0 t). Proof. intros R. exact (any_places K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R). Qed.
Lemma wrote_eq t t' : TRun t -> later t t' -> p_out (hp t') = p_out (hp t) -> wrote t' = wrote t.
Proof.
  intros R L E1. destruct (bo_wrote _ _ (back_later _ _ R L)) as (y & Ey). pose proof (places_of _ R) as P. pose proof (places_of _ (any_later _ _ R L)) as P'. rewrite E1, Ey in P'. rewrite Ey, (run_same _ _ _ _ P P'). apply app_nil_r.
Qed.
Lemma items_later s s' : FRun s -> later (at_t s) (at_t s') -> exists y, out_items s' = out_items s ++ y.
Proof.
  intros R L. pose proof (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp s R) as Rt. destruct (back_later _ _ Rt L) as [_ _ _ _ _ _ (o & Eo) (y & Ey)]. pose proof (places_of _ Rt) as P.
  unfold DeltaFact.out_items. rewrite Ey, map_app. exists (map (DeltaFact.ev_tx (p_out (hp (at_t s')))) y). f_equal. apply map_ext_in. intros x I. unfold DeltaFact.ev_tx. f_equal. rewrite Eo. apply place_app.
  exact (proj2 (proj2 (run_le _ _ _ P (ev_at x) (in_map ev_at _ _ I)))).
Qed.
Lemma front_le {A : Type} (l y : list A) m m' : m <= m' -> m <= length l -> exists z, firstn m' (l ++ y) = firstn m l ++ z.
Proof.
  intros L L'. exists (skipn m (firstn m' (l ++ y))). rewrite <- (firstn_skipn m (firstn m' (l ++ y))) at 1. f_equal. rewrite firstn_firstn, Nat.min_l by exact L. rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) L'). apply app_nil_r.
Qed.

(** ** One step of the streaming run *)
Section STEP.
Variables s s' : str.
Hypotheses (R : FRun s) (S : FStep s s').
Lemma s_later : later (at_t s) (at_t s').
Proof. eapply usteps_later. eapply step_down. exact S. Qed.
Lemma s_run : FRun s'. Proof. eapply SRS; eassumption. Qed.
Lemma s_out : st_out K s <= st_out K s' /\ st_got K s <= st_got K s' /\ length (text s) <= length (text s').
Proof. destruct (RplyStream.step_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R S) as [(y & E1 & _) (L1 & _) (L2 & _) _ _]. rewrite E1, length_app. lia. Qed.
Lemma made_on : made s <= made s'.
Proof. destruct (bo_wrote _ _ (back_later _ _ (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp s R) s_later)) as (y & Ey). unfold DeltaFlow.made. rewrite Ey. apply started_more. exact (proj1 s_out). Qed.
(** A response that was all passed on when the client was lost stays the last. *)
Lemma under_same p p' c : PRun p -> PStp p p' -> RplyStream.Under K (pl_t K p) (pl_t K p') c -> RplyStream.Cur_ok K p c -> wrote (pl_t K p') = wrote (pl_t K p) /\ the_part K p' c = the_part K p c.
Proof.
  intros Rp Sp U Co. split; [|eapply cur_under; eassumption]. assert (Rt : TRun (pl_t K p)) by (eapply forgets_run; exact Rp).
  destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sp) as [X|E1]; [|rewrite E1; reflexivity]. apply wrote_eq; [exact Rt| |exact (ud_out _ _ _ _ U)]. eapply L_step; [apply L_here|exact X].
Qed.
Lemma drop_on : dropped s = true -> front_items s' = front_items s.
Proof.
  intros Dr. pose proof Dr as Dr0. unfold DeltaFact.dropped in Dr. destruct (st_c K s) as [c|] eqn:Ec; [|discriminate Dr]. pose proof (proj1 (cur_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp s c R Ec)) as Co.
  assert (Rp : PRun (st_p K s)) by (eapply RplyStream.under; exact R). pose proof (front_drop K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R Dr0) as F0.
  assert (Go : st_c K s' = Some c -> st_fate K s' = RplyStream.Lost -> p_out (hp (at_t s')) = p_out (hp (at_t s)) -> wrote (at_t s') = wrote (at_t s) -> the_part K (st_p K s') c = the_part K (st_p K s) c -> front_items s' = front_items s).
  { intros E1 E2 E3 E4 E5. assert (D' : dropped s' = true). { unfold DeltaFact.dropped. rewrite E1, E2. apply andb_true_iff in Dr as (Dr & _). apply andb_true_iff in Dr as (Bg & Wn). rewrite Wn. unfold DeltaFlow.begun in *. rewrite E1, E3. rewrite Ec in Bg. apply Nat.leb_le in Bg. rewrite (proj2 (Nat.leb_le _ _)); [reflexivity|]. exact (Nat.le_trans _ _ _ Bg (proj1 s_out)). }
    rewrite F0, (front_drop K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ s_run D'). unfold DeltaFact.out_items, DeltaFact.last_item, DeltaFlowOn.no_of. rewrite E1, Ec, E3, E4, E5. reflexivity. }
  clear F0 Dr0. destruct S; cbn [Whole st_p st_c st_fate st_out st_got] in *; try discriminate Ec; first [injection Ec as ->|subst o]; try (rewrite andb_false_r in Dr; discriminate Dr); try (apply Go; reflexivity).
  all: try (exfalso; destruct f; rewrite ?andb_false_r in Dr; try discriminate Dr; first [congruence|match goal with Q : _ \/ _ |- _ => destruct Q; discriminate end]).
  2-3: destruct f; rewrite ?andb_false_r in Dr; try discriminate Dr; apply Go; reflexivity.
  destruct f; try (rewrite andb_false_r in Dr; discriminate Dr). destruct (under_same _ _ _ Rp H H0 Co) as (E4 & E5). apply Go; auto. exact (ud_out _ _ _ _ H0).
Qed.
Theorem front_on : exists y, front_items s' = front_items s ++ y.
Proof.
  destruct (dropped s) eqn:Dr; [exists []; rewrite app_nil_r; exact (drop_on Dr)|]. rewrite (front_open K _ Dr). destruct (items_later _ _ R s_later) as (y & Ey). unfold DeltaAnyTab.front_items. rewrite Ey, <- app_assoc.
  apply front_le; [pose proof made_on; lia|]. rewrite out_len. apply made_le.
Qed.
Lemma same_text c c' : st_c K s = Some c -> st_c K s' = Some c' -> p_out (hp (at_t s')) = p_out (hp (at_t s)) -> length (the_part K (st_p K s) c) <= length (the_part K (st_p K s') c').
Proof. intros E1 E2 E3. pose proof (proj2 (proj2 s_out)) as L. rewrite (text_c K _ _ E1), (text_c K _ _ E2), E3 in L. lia. Qed.
Theorem going_on g : going_state K s = Some g -> (exists g', going_state K s' = Some g' /\ go_nth g' = go_nth g /\ go_no g' = go_no g /\ go_at g' = go_at g /\ go_fin g' = go_fin g /\ length (go_text g) <= length (go_text g') /\ (go_up g = true -> go_up g' = true)) \/
  go_up g = false /\ exists x, nth_error (front_items s') (go_nth g) = Some (go_no g, go_fin g, x) /\ length (go_text g) <= length x.
Proof.
  intros G. destruct (going_is K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp s R g G) as (c & Ec & Bg & Dr & -> & Em). cbn [go_nth go_no go_at go_fin go_text go_up].
  pose proof (is_begun K s Bg) as Lb. assert (Rp : PRun (st_p K s)) by (eapply RplyStream.under; exact R). pose proof (sinv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp s R) as Iv.
  pose proof (proj1 (cur_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp s c R Ec)) as Co.
  (* the response goes on *)
  assert (Go : forall c', st_c K s' = Some c' -> dropped s' = false -> p_out (hp (at_t s')) = p_out (hp (at_t s)) -> wrote (at_t s') = wrote (at_t s) -> (st_fate K s <> RplyStream.Runs -> st_fate K s' <> RplyStream.Runs) ->
    exists g', going_state K s' = Some g' /\ go_nth g' = made s /\ go_no g' = no_of s /\ go_at g' = wr0 (at_t s) /\ go_fin g' = true /\ length (the_part K (st_p K s) c) <= length (go_text g') /\ ((match st_fate K s with RplyStream.Runs => false | _ => true end) = true -> go_up g' = true)).
  { intros c' E1 E2 E3 E4 E5. assert (Lb' : wr0 (at_t s') <= st_out K s') by (rewrite E3; exact (Nat.le_trans _ _ _ Lb (proj1 s_out))).
    assert (Bg' : begun s' = true) by (unfold DeltaFlow.begun; rewrite E1; exact (proj2 (Nat.leb_le _ _) Lb')). unfold going_state. rewrite E1, Bg', E2. cbn [andb negb]. eexists. split; [reflexivity|]. cbn [go_nth go_no go_at go_fin go_text go_up].
    split; [rewrite Em, (made_all K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ s_run Lb'), E4; reflexivity|]. split; [unfold DeltaFlowOn.no_of; rewrite E4; reflexivity|]. split; [rewrite E3; reflexivity|]. split; [reflexivity|]. split; [exact (same_text _ _ Ec E1 E3)|].
    intros Q. assert (N : st_fate K s <> RplyStream.Runs) by (intros Q0; rewrite Q0 in Q; discriminate Q). specialize (E5 N). destruct (st_fate K s'); [contradiction|reflexivity..]. }
  assert (Nl : forall c', st_c K s' = Some c' -> st_fate K s' <> RplyStream.Lost -> dropped s' = false) by (intros c' E1 E2; unfold DeltaFact.dropped; rewrite E1; destruct (st_fate K s'); try (apply andb_false_r); contradiction).
  clear G Bg. pose proof s_run as R'. destruct S as [p p' S0|p a m h Rd Oh Lh Wh Sh Ch|p c0 out gt k Lk Fk Lu|p p' c0 out gt f sh ce S0 U0 Lo Lg Sh|p c0 out gt n p' Bd Ck Cp Sh Ch|p c0 out gt n Bd Lk Ef Ll|p c0 out gt Bd Ef Ll|p c0 out gt f Nf|p Sh|p c0 out gt f z Lz Nf|p o out gt f sh z Hf Lz|p c0 out gt f Hf Lz|p o out f Nf];
    cbn [Whole st_p st_c st_fate st_out st_got pl_t] in *; try discriminate Ec; first [injection Ec as ->|subst o].
  - left. apply (Go (moved c k)); try reflexivity; try congruence. eapply Nl; [reflexivity|discriminate].
  - destruct (under_same _ _ _ Rp S0 U0 Co) as (E4 & E5). left. apply (Go c); auto; [|exact (ud_out _ _ _ _ U0)]. unfold DeltaFact.dropped, DeltaFlow.begun in *. cbn [st_c st_fate st_out st_p] in *. rewrite (ud_out _ _ _ _ U0). exact Dr.
  - right. split; [reflexivity|]. destruct Cp as [_ C1 _ C3 _ _ (e & C5 & Fe) _]. pose proof (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R') as Rt'. cbn [Whole st_p] in Rt'.
    assert (Ew : wrote (pl_t K p') = wrote (pl_t K p) ++ [e]) by (unfold evs; rewrite C5, map_app; reflexivity). pose proof (places_of _ (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R)) as P. cbn [st_p] in P. pose proof (places_of _ Rt') as P'.
    assert (Ne : nth_error (wrote (pl_t K p')) (length (wrote (pl_t K p))) = Some e) by (rewrite Ew; apply nth_new).
    assert (Ee : ev_at e = (wr0 (pl_t K p), wr0 (pl_t K p) + length (the_part K p c))).
    { pose proof (out_at K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ _ _ R' Ne) as X. rewrite (out_stop K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ _ R') in X. cbn [Whole st_p] in X. rewrite Ew, firstn_app, firstn_all, Nat.sub_diag in X. cbn [firstn] in X. rewrite app_nil_r, (run_stop _ _ _ P) in X.
      pose proof (run_stop _ _ _ P') as Y. rewrite Ew in Y. rewrite C1, length_app in Y. unfold HccInterim.stop in Y. rewrite fold_left_app in Y. cbn [fold_left] in Y. destruct (ev_at e) as [x1 x2] eqn:Ae. cbn [fst snd] in X, Y. subst x1. f_equal. exact Y. }
    assert (No : ev_no e = length (finals (wrote (pl_t K p)))).
    { pose proof (any_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ Rt') as Nl'. pose proof (proj1 (proj2 (proj2 (proj2 (HapNums.read_places _ _ _ _ _ _ _ _ Nl')))) _ _ Ne) as X. rewrite Ew, firstn_app, firstn_all, Nat.sub_diag in X. cbn [firstn] in X. rewrite app_nil_r in X. exact X. }
    assert (Dr' : dropped (Whole K p') = false) by reflexivity. rewrite (front_open K _ Dr'), Em. exists (the_part K p c). split; [|apply le_n].
    assert (Mk : length (wrote (pl_t K p)) < made (Whole K p')). { unfold DeltaFlow.made. cbn [Whole st_p st_out]. apply (proj2 (started_is _ _ _ _ P' _ _ Ne)). rewrite Ee, C3. exact Lb. }
    rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Mk). unfold DeltaFact.out_items. cbn [Whole st_p]. rewrite (map_nth_error _ _ _ Ne). unfold DeltaFact.ev_tx. rewrite No, Fe, Ee. unfold DeltaFlowOn.no_of. cbn [st_p]. repeat f_equal.
    unfold at_place. cbn [fst snd]. rewrite C1, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. replace (_ + _ - _) with (length (the_part K p c)) by lia. apply firstn_all.
  - left. apply (Go c); try reflexivity; try discriminate. eapply Nl; [reflexivity|discriminate].
  - left. apply (Go c); try reflexivity; try discriminate. eapply Nl; [reflexivity|discriminate].
  - destruct (dropped (Str K p (Some c) out gt RplyStream.Lost true false)) eqn:D'; [|left; apply (Go c); first [reflexivity|exact D'|discriminate]].
    assert (Wn : whole_now c = true) by (unfold DeltaFact.dropped in D'; cbn [st_c] in D'; apply andb_prop in D' as (D' & _); apply andb_prop in D' as (_ & D'); exact D').
    right. assert (Fr : f = RplyStream.Runs).
    { destruct f; [reflexivity| | |contradiction].
      - exfalso. destruct (si_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Iv eq_refl) as (c1 & E1 & E2 & _). cbn [st_c] in E1. injection E1 as <-. unfold DeltaFlowOn.whole_now in Wn. rewrite E2 in Wn. discriminate Wn.
      - exfalso. destruct (si_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Iv eq_refl) as (c1 & n & E1 & E2 & E3 & _). cbn [st_c] in E1. injection E1 as <-. unfold DeltaFlowOn.whole_now in Wn. rewrite E2 in Wn. apply Nat.leb_le in Wn. lia. }
    subst f. split; [reflexivity|]. exists (the_part K p c). split; [|apply le_n]. rewrite (front_drop K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R' D'), Em. unfold DeltaFact.last_item. cbn [st_c st_p].
    change (wrote (pl_t K p)) with (wrote (at_t (Str K p (Some c) out gt RplyStream.Lost true false))). rewrite <- (out_len K). apply nth_new.
  - left. apply (Go c); try reflexivity; auto. unfold DeltaFact.dropped. cbn [st_c st_fate]. destruct f; try (apply andb_false_r). contradiction.
  - left. apply (Go c); try reflexivity; auto.
  - left. apply (Go c); try reflexivity; auto.
  - left. apply (Go c); try reflexivity; auto.
Qed.
Theorem sources_on : Here (at_t s') -> exists y, sources K s' = sources K s ++ y.
Proof.
  intros _. assert (Rp : PRun (st_p K s)) by (eapply RplyStream.under; exact R). pose proof (fun c => cur_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp s c R) as Co.
  destruct S as [p p' S0|p a m h Rd Oh Lh Wh Sh Ch|p c out gt k Lk Fk Lu|p p' c out gt f sh ce S0 U0 Lo Lg Sh|p c out gt n p' Bd Ck Cp Sh Ch|p c out gt n Bd Lk Ef Ll|p c out gt Bd Ef Ll|p c out gt f Nf|p Sh|p c out gt f z Lz Nf|p o out gt f sh z Hf Lz|p c out gt f Hf Lz|p o out f Nf];
    try (exists []; rewrite app_nil_r; reflexivity); unfold sources; cbn [Whole st_p st_c] in *.
  - destruct (DeltaJoint.step_logs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S0) as [(E1 & _)|((_ & (y & E1)) & _)]; rewrite E1; [exists []; symmetry; apply app_nil_r|]. exists [snd y]. rewrite map_app, !app_nil_r. reflexivity.
  - exists [Some (nR (pl_t K p))]. rewrite app_nil_r. reflexivity.
  - assert (Es : wrote (pl_t K p') = wrote (pl_t K p)) by (eapply under_same; [exact Rp|exact S0|exact U0|exact (proj1 (Co c eq_refl))]).
    assert (En : lr (pl_t K p') = lr (pl_t K p)) by (eapply RplyStream.same_reads; [exact Rp|exact S0|exact (ud_pos _ _ _ _ U0)]). rewrite En. exists []. rewrite app_nil_r. f_equal. f_equal.
    destruct (DeltaJoint.step_logs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S0) as [(E1 & _)|((_ & (y & E1)) & _)]; [exact E1|]. exfalso. apply (f_equal (@length _)) in Es. unfold evs in Es. rewrite E1, !length_map, length_app in Es. cbn [length] in Es. rewrite Nat.add_1_r in Es. exact (Nat.neq_succ_diag_l _ Es).
  - destruct Cp as [_ _ _ _ _ (er & C1 & _) (ew & C2 & _) _]. exists []. rewrite C2, map_app, !app_nil_r. reflexivity.
Qed.
End STEP.
(** ** The tables *)
Theorem on_step s s' : FRun s -> FStep s s' -> Here (at_t s) -> Here (at_t s') -> On (tab_of s) (tab_of s').
Proof.
  intros R S H H'. pose proof (s_later _ _ S) as L. pose proof (s_run _ _ R S) as R'. pose proof (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp s R) as Rt. destruct (back_later _ _ Rt L) as [B1 B2 B3 B4 B5 B6 _ _].
  destruct (asks_c_on _ _ Rt (he_cap _ _ _ _ H) L) as (ya & Ea). pose proof (asks_t_on _ _ Rt L H H') as Ab. destruct (s_out _ _ R S) as (O1 & O2 & O3). destruct (RplyStream.step_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R S) as [_ (_ & Sh) _ _ (Sh' & _)].
  pose proof (outs_s K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp s R) as (_ & T1 & _). pose proof (outs_s K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp s' R') as (_ & T1' & _).
  unfold DeltaAnyTab.tab_of. split; cbn [a_us a_z a_n r_l r_z r_shut r_go t_fw t_src].
  - intros [|]; [|exact Ab]. exists (map (@length _) ya). rewrite Ea. apply map_app.
  - intros [|]; [|exact B1]. rewrite Ea, concat_app, length_app. lia.
  - intros [|]; [|exact B4]. rewrite Ea, length_app. lia.
  - intros [|]; [exact (front_on _ _ R S)|]. destruct (DeltaFlowOn.ngx_grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rt L) as (X & Ex). unfold DeltaFact.up_items. rewrite Ex, map_app. eexists. reflexivity.
  - intros [|]; [|split; [exact B5|intros Q; destruct (B6 Q); auto]]. rewrite !length_firstn, !Nat.min_l by assumption. split; [exact O1|]. auto.
  - intros g G. exact (going_on _ _ R S g G).
  - exact (proj1 (att_later _ _ Rt L)).
  - exact (sources_on _ _ R S H').
Qed.
(** A history of the streaming run, of which each state is as [Here] has it. *)
Theorem on_any (h : nat -> str) M : FRun (h 0) -> (forall k, k < M -> FStep (h k) (h (S k))) -> (forall k, k <= M -> Here (at_t (h k))) -> forall k k', k <= k' -> k' <= M -> On (tab_of (h k)) (tab_of (h k')).
Proof.
  intros R0 St H. assert (Rn : forall k, k <= M -> FRun (h k)) by (induction k as [|k IH]; intros Lk; [exact R0|]; eapply SRS; [apply IH; lia|apply St; lia]).
  intros k k' L. induction L as [|k' L IH]; intros Lk; [apply on_refl|]. eapply on_trans; [apply IH; lia|]. apply on_step; [apply Rn; lia|apply St; lia|apply H; lia|apply H; lia].
Qed.
End GEN.
