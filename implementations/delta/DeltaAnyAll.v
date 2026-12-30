(** * IV1038 (file DeltaAnyAll): nothing that HAProxy and nginx did is left
      out of the deeds, whatever the client wrote

    [DeltaAnySafe.any_no_desync] says that there is no desync among
    [Any_deeds].  That says nothing if something is missing there.  Each
    statement here begins at a state of a program, and gives the deed:

    - [all_octet]: an octet on the line, from HAProxy to nginx or in one of
      the two directions of responses, is in a message that was put there; a
      request has its number, a response the place of the request it answers;
    - [all_took], [all_read]: what nginx, and HAProxy, read whole;
    - [all_half]: what they read of the message at hand;
    - [all_behalf]: each request to nginx was forwarded for one that HAProxy
      had read, and which;
    - [all_passed], [all_passing]: each response of HAProxy that is made of
      one of nginx: of which, and for which request;
    - [all_own]: the response with which HAProxy refuses.

    Not there, by the choice of [Any_deeds]: what the client meant by its
    octets, and how it read the responses.  No axiom. *)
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
From IVDelta Require DeltaPartial DeltaReply.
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
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState DeltaAnyTab DeltaAnyOn DeltaAnyHalf DeltaAnyRefuse DeltaAnySafe.
From IVDelta Require Import DeltaLaid DeltaFactTR DeltaCore DeltaHalf DeltaReuse.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.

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

Local Abbreviation wire t := (i_wire (x_i (nx t))).

Local Abbreviation Whole := (RplyStream.Whole K).

Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation wst := (wst K).
Local Abbreviation base := (base K).
Local Abbreviation tab_w := (tab_w K B).
Local Abbreviation wrun := (wrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation wstep := (wstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Here_w := (Here_w K cap B).

Local Abbreviation Any_facts := (Any_facts K B).
Local Abbreviation any_part := (any_part K).
Local Abbreviation Wide := (Wide K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Any_deeds := (Any_deeds K B).
Local Abbreviation Any_took := (Any_took K B).

(** ** What a state has *)
Lemma from_len g : forall n x, length (HapTaken.taken_from K n x g) = length g.
Proof. induction g as [|i g IH]; intros n x; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma asks_c_n t : HapFeed.nreq K (s_f K (h_s K (t_e K t))) <= length (asks_c t).
Proof. unfold DeltaAnyTab.asks_c, HapTaken.taken. rewrite length_map, length_app, from_len. unfold HapFeed.nreq. lia. Qed.
Section ONE.
Variable s : str.
Hypotheses (R : FRun s) (H : Here (at_t s)).
Local Abbreviation t := (at_t s).
Lemma one_run : TRun t. Proof. exact (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp s R). Qed.
Lemma att_low j i : nth_error (att t) j = Some i -> i <= HapFeed.nreq K (s_f K (h_s K (t_e K t))).
Proof.
  intros Ej. destruct (forwarded _ _ _ _ _ _ _ _ (any_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ one_run)) as (Ln & _ & Fw). destruct (nth_some (HapBack.b_log (p_back (p_of K (h_s K (t_e K t))))) j ltac:(rewrite <- Ln; exact (nth_lt _ _ _ Ej))) as (g & Eg).
  destruct (Fw j g Eg) as (i' & Ei & L & _). rewrite Ej in Ei. injection Ei as <-. rewrite HapNums.seen_len in L. lia.
Qed.
Lemma wrote_low p x : nth_error (wrote t) p = Some x -> ev_no x <= HapFeed.nreq K (s_f K (h_s K (t_e K t))).
Proof.
  intros Ep. unfold evs in Ep. rewrite nth_error_map in Ep. match type of Ep with option_map _ ?q = _ => destruct q as [y|] eqn:Ey end; [|discriminate Ep]. injection Ep as <-. destruct (any_src K cap B t H p y Ey) as (x0 & m & ->).
  destruct (whose_any K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ one_run H p x0 m Ey) as (_ & te & _ & _ & At). exact (att_low _ _ At).
Qed.
Lemma cur_low c : st_c K s = Some c -> no_of s <= HapFeed.nreq K (s_f K (h_s K (t_e K t))).
Proof. intros Ec. destruct (cur_open K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp s R H c Ec) as (te & _ & _ & _ & At & _). exact (att_low _ _ At). Qed.
Lemma up_low te : In te (E t) -> t_no te <= length (j_lives (x_j (nx t))).
Proof.
  intros I. destruct (NgxSpans.taken_number V Call Disp PCall KR IR BR CR K0 Expects _ _ te (any_elog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ one_run) I) as [L|(-> & _)]; [exact (Nat.lt_le_incl _ _ L)|apply le_n].
Qed.
Lemma fwd_all j u : nth_error (asks_t t) j = Some u -> exists i, nth_error (att t) j = Some i.
Proof.
  intros Ej. destruct (forwarded _ _ _ _ _ _ _ _ (any_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ one_run)) as (Ln & _). apply nth_some. rewrite Ln, <- (asks_len K t). exact (nth_lt _ _ _ Ej).
Qed.
End ONE.

(** ** From which response, and when *)
Local Abbreviation sources := (sources K).
Local Abbreviation taken := (DeltaFlowJoint.taken K).
Lemma src_step_any s s' : FRun s -> FStep s s' -> sources s' = sources s /\ taken s <= taken s' \/
  (exists x, sources s' = sources s ++ [x] /\ taken s <= taken s' /\ ((forall m, x = Some m -> m < taken s) \/ st_c K s' <> None)).
Proof.
  intros R S. pose proof (s_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ _ R S) as R'. assert (Rp : PRun (st_p K s)) by (eapply RplyStream.under; exact R). pose proof (fun c => cur_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp s c R) as Co.
  destruct S as [p p' S0|p a m h Rd Oh Lh Wh Sh Ch|p c out gt k Lk Fk Lu|p p' c out gt f sh ce S0 U0 Lo Lg Sh|p c out gt n p' Bd Ck Cp Sh Ch|p c out gt n Bd Lk Ef Ll|p c out gt Bd Ef Ll|p c out gt f Nf|p Sh|p c out gt f z Lz Nf|p o out gt f sh z Hf Lz|p c out gt f Hf Lz|p o out f Nf];
    try (left; split; [reflexivity|apply le_n]); unfold DeltaFlowJoint.sources, DeltaFlowJoint.taken; cbn [RplyStream.Whole st_p st_c] in *.
  - destruct (DeltaJoint.step_logs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S0) as [(E1 & X)|((El & (y & Ew)) & _)]; [left; rewrite E1; split; [reflexivity|destruct X as [->|(e & ->)]; rewrite ?length_app; lia]|].
    right. exists (snd y). rewrite Ew, map_app, !app_nil_r, El. split; [reflexivity|]. split; [apply le_n|]. left. intros m Em.
    pose proof (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R') as Rt'. cbn [RplyStream.Whole st_p] in Rt'. assert (Ny : nth_error (lw (pl_t K p')) (length (lw (pl_t K p))) = Some (fst y, Some m)) by (rewrite Ew, <- Em, <- surjective_pairing; apply nth_new).
    destruct (relayed_unfinished _ _ _ _ _ _ _ _ _ _ _ (any_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ Rt') Ny) as (r & Er & _). apply nth_lt in Er. rewrite El in Er. lia.
  - right. eexists. rewrite app_nil_r. split; [reflexivity|]. split; [lia|]. right. discriminate.
  - left. assert (Es : wrote (pl_t K p') = wrote (pl_t K p)) by (eapply under_same; [exact Rp|exact S0|exact U0|exact (proj1 (Co c eq_refl))]).
    assert (En : lr (pl_t K p') = lr (pl_t K p)) by (eapply RplyStream.same_reads; [exact Rp|exact S0|exact (ud_pos _ _ _ _ U0)]). rewrite En. split; [|apply le_n]. f_equal. f_equal.
    destruct (DeltaJoint.step_logs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S0) as [(E1 & _)|((_ & (y & E1)) & _)]; [exact E1|]. exfalso. apply (f_equal (@length _)) in Es. unfold evs in Es. rewrite E1, !length_map, length_app in Es. cbn [length] in Es. rewrite Nat.add_1_r in Es. exact (Nat.neq_succ_diag_l _ Es).
  - left. destruct Cp as [_ _ _ _ _ (er & C1 & _) (ew & C2 & _) _]. rewrite C1, C2, map_app, length_app, app_nil_r. split; [reflexivity|]. cbn. lia.
Qed.
Lemma base_step w w' : wstep w w' -> base w' = base w \/ FStep (base w) (base w').
Proof. intros S. destruct S; cbn [DeltaAnyRefuse.base]; auto. right. apply SWhole. assumption. Qed.
Lemma src_there s p m : FRun s -> Here (at_t s) -> nth_error (sources s) p = Some (Some m) -> m < taken s.
Proof.
  intros R H Ep. unfold DeltaFlowJoint.sources, DeltaFlowJoint.taken in *. destruct (Nat.lt_ge_cases p (length (lw (at_t s)))) as [L|L].
  - rewrite nth_error_app1 in Ep by (rewrite length_map; exact L). destruct (nth_some _ _ L) as ((x & o) & Ex). rewrite (map_nth_error snd _ _ Ex) in Ep. injection Ep as ->. pose proof (proj1 (whose_any K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ (one_run s R) H _ _ _ Ex)). lia.
  - rewrite nth_error_app2 in Ep by (rewrite length_map; exact L). destruct (st_c K s); [|destruct (p - _); discriminate Ep]. destruct (p - _) as [|q]; [|destruct q; discriminate Ep]. injection Ep as <-. lia.
Qed.
(** Each response of HAProxy begins with one of its number, or later. *)
Lemma stands_low (F : nat -> ifact -> Prop) k c i us n : (forall j, j < n -> F k (FTook c j (at_us us j) (at_us us (S j)))) -> i <= n -> exists q, Stands F c i q.
Proof. intros T L. destruct i as [|j]; [exists 0; left; auto|]. exists (at_us us (S j)). right. exists k, j, (at_us us j). split; [reflexivity|]. apply T. lia. Qed.

Section HIST.
Variables (h : nat -> wst) (M : nat).
Hypothesis A : Wide h M.
Local Abbreviation Fs := (Any_facts h M).
Local Abbreviation T k := (tab_w (h k)).
Local Abbreviation Deed := (Any_deeds h M).
Lemma run_k k : k <= M -> wrun (h k). Proof. exact (wd_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M A k). Qed.
Lemma base_k k : k <= M -> FRun (base (h k)). Proof. intros L. exact (proj1 (wrun_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (run_k k L))). Qed.
Lemma here_k k : k <= M -> Here (at_t (base (h k))). Proof. intros L. exact (wd_here K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M A k L). Qed.
Lemma sound_k k : k <= M -> Sound_t (T k). Proof. intros L. exact (sound_w K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp (h k) (run_k k L) (here_k k L)). Qed.
Lemma src_mono i j : i <= j -> j <= M -> (exists y, sources (base (h j)) = sources (base (h i)) ++ y) /\ taken (base (h i)) <= taken (base (h j)).
Proof.
  intros L. induction L as [|j L IH]; intros Lj; [split; [exists []; symmetry; apply app_nil_r|apply le_n]|]. destruct (IH ltac:(lia)) as ((y & Y) & T0). destruct (base_step _ _ (wd_step K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M A j ltac:(lia))) as [->|S]; [eauto|].
  destruct (src_step_any _ _ (base_k j ltac:(lia)) S) as [(-> & T')|(x & -> & T' & _)]; rewrite Y, <- ?app_assoc; (split; [eauto|lia]).
Qed.
Theorem cause_any k p m : k <= M -> nth_error (sources (base (h k))) p = Some (Some m) -> exists rd md, Fs k (FFrom p m rd md).
Proof.
  intros L Ep. destruct (DeltaJoint.first_there cap (fun k => length (sources (base (h k)))) p k (nth_lt _ _ _ Ep)) as (md & Lm & Fm). pose proof Fm as (F1 & F2). cbn beta in F1, F2.
  assert (Em : nth_error (sources (base (h md))) p = Some (Some m)) by (destruct (src_mono md k Lm L) as ((y & Y) & _); rewrite Y, nth_error_app1 in Ep by exact F1; exact Ep).
  destruct (DeltaJoint.first_there cap (fun k => taken (base (h k))) m md (src_there _ _ _ (base_k md ltac:(lia)) (here_k md ltac:(lia)) Em)) as (rd & Lr & Fr). exists rd, md. split; [exact L|]. refine (TF_from _ _ k p (Cause m rd md) _ Lm).
  split; [exact Em|]. cbn [ca_made ca_src ca_read]. split; [lia|]. split; [exact Fm|]. split; [exact Fr|]. destruct (Nat.eq_dec rd md) as [->|N]; [|left; lia]. right. destruct md as [|q]; [left; auto|right]. split; [reflexivity|].
  pose proof (F2 q ltac:(lia)) as Lq. pose proof (proj2 Fr q ltac:(lia)) as Tq. cbn beta in Tq. unfold bases. destruct (base_step _ _ (wd_step K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M A q ltac:(lia))) as [Q|S]; [rewrite Q in F1; lia|].
  destruct (src_step_any _ _ (base_k q ltac:(lia)) S) as [(Q & _)|(x & Q & _ & [X|X])]; [rewrite Q in F1; lia| |exact X]. exfalso. rewrite Q in Em, F1. rewrite length_app in F1. cbn [length] in F1. assert (p = length (sources (base (h q)))) as -> by lia. rewrite nth_new in Em. injection Em as ->. specialize (X m eq_refl). lia.
Qed.

(** ** The deeds *)
Local Abbreviation Decd := (DeltaFlowJoint.Decided K (bases K h) M).
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Lemma deed d : Did Fs d -> match d with TRDesync.Put l _ _ _ => l <> asks_line | TRDesync.Asked q _ => fst q <> asks_line | _ => Logic.True end -> Deed d.
Proof. intros D N. split; [exact (DH_did _ _ _ D)|]. destruct d; cbn in *; auto. Qed.
Lemma sent_k k c w : k <= M -> Fs k (FSent c w (match w with ToServer => a_z (T k) c | ToClient => r_z (T k) c end)).
Proof. intros L. split; [exact L|]. apply (tsent (fun k => T k) Decd k c w). reflexivity. Qed.
Lemma put_k k c i u : k <= M -> nth_error (a_us (T k) c) i = Some u -> at_us (a_us (T k) c) i < length (a_z (T k) c) -> Fs k (FPut c i (at_us (a_us (T k) c) i) (length u)).
Proof. intros L Eu Lo. split; [exact L|]. apply (tput (fun k => T k) Decd). exists u. auto. Qed.
Lemma gave_k k c p i fin t : k <= M -> nth_error (r_l (T k) c) p = Some (i, fin, t) -> Fs k (FGave c p i (at_us (txs (r_l (T k) c)) p) t fin).
Proof. intros L Eu. split; [exact L|]. apply (tgave (fun k => T k) Decd). auto. Qed.
Lemma going_k k g : k <= M -> r_go (T k) = Some g -> Fs k (FGoing g).
Proof. intros L G. split; [exact L|]. apply TF_going. exact G. Qed.
Lemma took_k k c j : k <= M -> j < a_n (T k) c -> Fs k (FTook c j (at_us (a_us (T k) c) j) (at_us (a_us (T k) c) (S j))).
Proof. intros L Lj. split; [exact L|]. apply (TF_view _ _ k c). apply VF_took. exact (took_in _ _ _ Lj). Qed.
Lemma stands_k k c i : k <= M -> i <= a_n (T k) c -> exists q, Stands Fs c i q.
Proof. intros L. exact (stands_low Fs k c i (a_us (T k) c) (a_n (T k) c) (fun j => took_k k c j L)). Qed.
(** The request that a response answers begins the line, or comes after one
    that was read whole. *)
Lemma number_low k c : k <= M -> (forall x, In x (r_l (T k) c) -> fst (fst x) <= a_n (T k) c) /\ (c = Front -> forall g, r_go (T k) = Some g -> go_no g <= a_n (T k) Front).
Proof.
  intros L. pose proof (base_k k L) as R. pose proof (here_k k L) as He. destruct (h k) as [s|p e out got sh ce]; cbn [DeltaAnyRefuse.base DeltaAnyRefuse.tab_w DeltaAnyTab.tab_of r_l r_go a_n] in *.
  - pose proof (asks_c_n (at_t s)) as N. split.
    + intros x I. destruct c.
      * apply In_nth_error in I as (q & Eq). unfold DeltaAnyTab.front_items in Eq. rewrite nth_error_firstn in Eq. destruct (_ <? _); [|discriminate Eq]. apply nth_error_In, in_app_or in Eq as [I|I].
        -- unfold DeltaFact.out_items in I. apply in_map_iff in I as (y & <- & I). apply In_nth_error in I as (j & Ej). exact (Nat.le_trans _ _ _ (wrote_low s R He j y Ej) N).
        -- unfold DeltaFact.last_item in I. destruct (st_c K s) as [cu|] eqn:Ec; [|destruct I]. destruct I as [<-|[]]. exact (Nat.le_trans _ _ _ (cur_low s R He cu Ec) N).
      * unfold DeltaFact.up_items in I. apply in_map_iff in I as (te & <- & I). exact (up_low s R te I).
    + intros _ g G. destruct (going_is K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp s R g G) as (cu & Ec & _ & _ & -> & _). exact (Nat.le_trans _ _ _ (cur_low s R He cu Ec) N).
  - pose proof (asks_c_n (at_t (Whole p))) as N. split; [|discriminate]. intros x I. destruct c.
    + apply In_nth_error in I as (q & Eq). rewrite nth_error_firstn in Eq. destruct (_ <? _); [|discriminate Eq]. apply nth_error_In, in_app_or in Eq as [I|I].
      * unfold DeltaFact.out_items in I. apply in_map_iff in I as (y & <- & I). apply In_nth_error in I as (j & Ej). exact (Nat.le_trans _ _ _ (wrote_low (Whole p) R He j y Ej) N).
      * destruct I as [<-|[]]. exact N.
    + unfold DeltaFact.up_items in I. apply in_map_iff in I as (te & <- & I). exact (up_low (Whole p) R te I).
Qed.
(** An octet on the line.  What was sent, as the program that sent it has it: *)
Definition out_w (w : wst) (l : line_t) : bytes :=
  match l with
  | (Front, ToServer) => []
  | (Back, ToServer) => sent_of K (h_s K (t_e K (at_t (base w))))
  | (Back, ToClient) => i_wire (x_i (nx (at_t (base w))))
  | (Front, ToClient) => match w with W_run _ s => firstn (st_out K s) (text s) | W_ref _ p e out _ _ _ => firstn out (p_out (hp (pl_t K p)) ++ e) end
  end.
Lemma out_tab w c d : (c, d) <> asks_line -> out_w w (c, d) = match d with ToServer => a_z (tab_w w) c | ToClient => r_z (tab_w w) c end.
Proof. destruct w, c, d; try reflexivity; intros N; destruct (N eq_refl). Qed.
Theorem all_octet k c w x : k <= M -> (c, w) <> asks_line -> x < length (out_w (h k) (c, w)) ->
  exists a z e, Deed (TRDesync.Put (c, w) a z e) /\ a <= x < z /\
    match w with ToServer => exists i, Deed (TRDesync.Asked ((c, w), a) (who c i)) | ToClient => exists q, Deed (TRDesync.Made_at ((c, w), a) ((c, ToServer), q)) end.
Proof.
  intros L N Lx. rewrite (out_tab _ _ _ N) in Lx. pose proof (sent_k k c w L) as Z. pose proof (sound_k k L) as S. destruct w.
  - pose proof (so_rz _ S) as (Rb & Rf).
    assert (D : x < length (concat (txs (r_l (T k) c))) \/ length (concat (txs (r_l (T k) c))) <= x) by lia. destruct D as [D|D].
    + destruct (at_find _ _ D) as (p & t & Et & Rg). unfold txs in Et. rewrite nth_error_map in Et. match type of Et with option_map _ ?y = _ => destruct y as [((i & fin) & t0)|] eqn:Ex; [|discriminate Et] end. injection Et as <-.
      pose proof (gave_k k c p i fin t0 L Ex) as G. destruct (stands_k k c i L (proj1 (number_low k c L) _ (nth_error_In _ _ Ex))) as (q & Q).
      eexists _, _, _. split; [apply deed; [eapply D_gave; [exact G|exact Z|exact (Nat.le_lt_trans _ _ _ (proj1 Rg) Lx)]|exact N]|]. split; [split; [exact (proj1 Rg)|apply Nat.min_glb_lt; [exact (proj2 Rg)|exact Lx]]|]. exists q. apply deed; [eapply D_made; [exact G|exact Q]|exact Logic.I].
    + destruct c; [|exfalso; lia]. destruct (r_go (T k)) as [g|] eqn:Eg; [|exfalso; lia]. destruct (so_go _ S g Eg) as (_ & Ea & _). pose proof (going_k k g L Eg) as G.
      destruct (stands_k k Front _ L (proj2 (number_low k Front L) eq_refl g Eg)) as (q & Q). rewrite <- Ea in D, Rf. eexists _, _, _. split; [apply deed; [eapply D_going; [exact G|exact Z|exact (Nat.le_lt_trans _ _ _ D Lx)]|exact N]|]. split; [split; [exact D|apply Nat.min_glb_lt; [exact (Nat.lt_le_trans _ _ _ Lx Rf)|exact Lx]]|].
      exists q. apply deed; [eapply D_made_on; [exact G|exact Q]|exact Logic.I].
  - destruct (so_az _ S c) as (_ & Lu). destruct (at_find _ _ (Nat.lt_le_trans _ _ _ Lx Lu)) as (i & u & Eu & Rg). pose proof (put_k k c i u L Eu (Nat.le_lt_trans _ _ _ (proj1 Rg) Lx)) as P.
    eexists _, _, _. split; [apply deed; [eapply D_put; [exact P|exact Z]|exact N]|]. split; [split; [exact (proj1 Rg)|apply Nat.min_glb_lt; [exact (proj2 Rg)|exact Lx]]|]. exists i. apply deed; [eapply D_asked; exact P|exact N].
Qed.
(** What nginx read whole, and HAProxy. *)
Theorem all_took k i : k <= M -> i < length (j_lives (x_j (nx (at_t (base (h k)))))) -> exists a z, Deed (TRDesync.Got (Back, ToServer) a z true) /\ a < z /\ forall x, a <= x < z -> Any_took h M (Back, ToServer) x (who Back i).
Proof.
  intros L Li. assert (Li' : i < a_n (T k) Back) by (destruct (h k); exact Li). pose proof (took_k k Back i L Li') as F. eexists _, _. split; [apply deed; [eapply D_took; exact F|exact Logic.I]|]. split; [exact (proj1 (ld_took _ _ (any_laid K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A) _ _ _ _ _ F))|].
  intros x R. split; [eapply TH_took, T_took; [exact F|exact R]|discriminate].
Qed.
Lemma read_nth l n p x : p < n -> nth_error l p = Some x -> nth_error (read_ l n) p = Some (fst (fst x), (at_us (txs l) p, at_us (txs l) (S p)), snd (fst x)).
Proof. intros L E0. unfold read_. rewrite nth_error_map, (num_nth (firstn n l) p x); [reflexivity|]. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) L). exact E0. Qed.
Theorem all_read k p : k <= M -> p < nR (at_t (base (h k))) -> exists i a z f, Deed (TRDesync.Got (Back, ToClient) a z true) /\ Deed (TRDesync.Then_ true ((Back, ToClient), a) f) /\ f <> TRDesync.Leaves /\
  forall x, a <= x < z -> Deed (TRDesync.Used ((Back, ToClient), x) (who Back i)) /\ Any_took h M (Back, ToClient) x (who Back i).
Proof.
  intros L Lp. assert (Lp' : p < r_n (T k)) by (destruct (h k); exact Lp). pose proof (proj1 (so_rn _ (sound_k k L))) as Ln. destruct (nth_some _ _ (Nat.lt_le_trans _ _ _ Lp' Ln)) as (((i & fin) & t) & Ex).
  assert (F : Fs k (FRead Back p i (at_us (txs (r_l (T k) Back)) p) (at_us (txs (r_l (T k) Back)) (S p)) fin)) by (split; [exact L|]; apply (TF_view _ _ k Back); apply VF_read; exact (read_nth _ _ _ _ Lp' Ex)).
  assert (Ht : Fs k (FHttp Back)) by (split; [exact L|]; apply (TF_view _ _ k Back); apply VF_http; reflexivity).
  exists i, (at_us (txs (r_l (T k) Back)) p), (at_us (txs (r_l (T k) Back)) (S p)), (if fin then TRDesync.Ends_ else TRDesync.Goes_on). split; [apply deed; [eapply D_read; exact F|exact Logic.I]|].
  split; [apply deed; [destruct fin; [eapply D_read_over; [exact F|exact Ht]|eapply D_read_on; exact F]|exact Logic.I]|]. split; [destruct fin; discriminate|].
  intros x R. split; [apply deed; [eapply D_used; [exact F|exact R]|exact Logic.I]|]. split; [eapply TH_took, T_read; [exact F|exact R]|discriminate].
Qed.
(** What they have of a message that they have not read whole. *)
Theorem all_half k c w i a z : any_part h M k c w i a z -> Deed (TRDesync.Got (c, w) a z false) /\ a < z /\ forall x, a <= x < z -> Any_took h M (c, w) x (who c i) /\ (w = ToClient -> Deed (TRDesync.Used ((c, w), x) (who c i))).
Proof.
  intros P. split; [split; [eapply DH_got; exact P|intros X; exact X]|]. assert (E0 : c = Back /\ a < z).
  { destruct w; [destruct (any_rsp K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A _ _ _ _ _ P) as (s & _ & La & _)|destruct (any_ask K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A _ _ _ _ _ P) as (n & s & _ & _ & La & _)]; (split; [destruct P as (_ & P); inversion P; reflexivity|lia]). }
  destruct E0 as (-> & La). split; [exact La|]. intros x R. split; [split; [eapply TH_half; [exact P|exact R]|discriminate]|]. intros ->. split; [eapply DH_used; [exact P|exact R]|intros X; exact X].
Qed.
(** What HAProxy has read of a response that it passes on, and passed on. *)
Theorem all_framed k f : k <= M -> r_fr (T k) = Some f -> Deed (TRDesync.Got (Back, ToClient) (f_a f) (f_a f + f_l f + f_n f) false) /\
  forall x, f_a f <= x < f_a f + f_l f + f_n f -> Deed (TRDesync.Used ((Back, ToClient), x) (who Back (f_j f))) /\ Any_took h M (Back, ToClient) x (who Back (f_j f)).
Proof.
  intros L Ef. assert (F : Fs k (FFramed (f_m f) (f_j f) (f_a f) (f_l f) (f_b f) (f_n f))) by (split; [exact L|]; apply TF_framed; exact Ef). split; [apply deed; [eapply D_reads; exact F|exact Logic.I]|].
  intros x R. split; [apply deed; [eapply D_uses; [exact F|exact R]|exact Logic.I]|]. split; [eapply TH_took, T_pass; [exact F|exact R]|discriminate].
Qed.
(** Each request to nginx of which an octet was sent: for which of those
    that HAProxy had read. *)
Theorem all_behalf k j u : k <= M -> nth_error (asks_t (at_t (base (h k)))) j = Some u -> at_us (asks_t (at_t (base (h k)))) j < length (sent_of K (h_s K (t_e K (at_t (base (h k)))))) ->
  exists i q, nth_error (att (at_t (base (h k)))) j = Some i /\ Stands Fs Front i q /\ Deed (TRDesync.Behalf ((Back, ToServer), at_us (asks_t (at_t (base (h k)))) j) ((Front, ToServer), q)).
Proof.
  intros L Eu Lo. destruct (fwd_all _ (base_k k L) j u Eu) as (i & Ei). pose proof (att_low _ (base_k k L) j i Ei) as Li. pose proof (asks_c_n (at_t (base (h k)))) as N.
  assert (Cc : a_us (T k) Back = asks_t (at_t (base (h k))) /\ a_z (T k) Back = sent_of K (h_s K (t_e K (at_t (base (h k))))) /\ t_fw (T k) = att (at_t (base (h k))) /\ a_n (T k) Front = length (asks_c (at_t (base (h k))))) by (destruct (h k); auto). destruct Cc as (C1 & C2 & C3 & C4).
  destruct (stands_k k Front i L ltac:(rewrite C4; lia)) as (q & Q). exists i, q. split; [exact Ei|]. split; [exact Q|]. rewrite <- C1 in Eu, Lo |- *. rewrite <- C2 in Lo. rewrite <- C3 in Ei. apply deed; [|exact Logic.I].
  eapply D_behalf; [split; [exact L|]; apply TF_fwd; exact Ei|exact (put_k k Back j u L Eu Lo)|exact Q].
Qed.
(** The [p]-th response of HAProxy, for request [i], from [a] on, when its
    first octet could be sent. *)
Definition At_item (t : tab) (p i a : nat) : Prop := (exists fin x, nth_error (r_l t Front) p = Some (i, fin, x) /\ a = at_us (txs (r_l t Front)) p) \/ exists g, r_go t = Some g /\ go_nth g = p /\ go_no g = i /\ go_at g = a.
Theorem all_passed k p m i a : k <= M -> nth_error (sources (base (h k))) p = Some (Some m) -> At_item (T k) p i a ->
  exists te q, nth_error (E (at_t (base (h k)))) m = Some te /\ Stands Fs Front i q /\ nth_error (att (at_t (base (h k)))) (t_no te) = Some i /\
    Deed (TRDesync.Passed ((Front, ToClient), a) ((Back, ToClient), at_us (txs (up_items (at_t (base (h k))))) m) ((Front, ToServer), q)).
Proof.
  intros L Es It. destruct (cause_any k p m L Es) as (rd & md & F). pose proof (sound_k k L) as S.
  assert (Cc : r_l (T k) Back = up_items (at_t (base (h k))) /\ t_fw (T k) = att (at_t (base (h k)))) by (destruct (h k); auto). destruct Cc as (C1 & C2).
  assert (Lm : m < length (E (at_t (base (h k))))).
  { pose proof (src_there _ _ _ (base_k k L) (here_k k L) Es) as Lt. unfold DeltaFlowJoint.taken in Lt. pose proof (proj1 (read_in K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ (one_run _ (base_k k L)) (here_k k L))) as Ln. destruct (st_c K (base (h k))) as [cu|] eqn:Ec; [|lia].
    destruct (cur_open K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ (base_k k L) (here_k k L) cu Ec) as (te & Et & _). apply nth_lt in Et. lia. }
  destruct (nth_some _ _ Lm) as (te & Et). exists te. pose proof (up_nth K _ _ _ Et) as Eu. rewrite <- C1 in Eu |- *. pose proof (gave_k k Back _ _ _ _ L Eu) as G. pose proof (src_more K B (h k) p (Some m) Es) as Es'.
  assert (Fw : nth_error (t_fw (T k)) (t_no te) = Some i) by (refine (so_from _ S p m i _ _ _ Es' Eu _); destruct It as [(fin & x & Ex & _)|(g & X1 & X2 & X3 & _)]; [left; eauto|right; eauto]).
  assert (Li : i <= a_n (T k) Front) by (destruct (number_low k Front L) as (N1 & N2); destruct It as [(fin & x & Ex & _)|(g & X1 & _ & <- & _)]; [exact (N1 _ (nth_error_In _ _ Ex))|exact (N2 eq_refl g X1)]).
  destruct (stands_k k Front i L Li) as (q & Q). exists q. split; [exact Et|]. split; [exact Q|]. rewrite <- C2. split; [exact Fw|]. apply deed; [|exact Logic.I].
  destruct It as [(fin & x & Ex & ->)|(g & X1 & <- & <- & <-)]; [eapply D_passed; [exact F|exact (gave_k k Front _ _ _ _ L Ex)|exact G|exact Q]|eapply D_passed_on; [exact F|exact (going_k k g L X1)|exact G|exact Q]].
Qed.
(** Each response of HAProxy is made of one of nginx, but for that with
    which it refuses, and that is made of none. *)
Theorem all_sources k p i a : k <= M -> At_item (T k) p i a -> (exists m, nth_error (sources (base (h k))) p = Some (Some m)) \/
  exists q e out got sh ce, h k = W_ref K q e out got sh ce /\ p = length (wrote (pl_t K q)) /\ i = HapFeed.nreq K (s_f K (hs (pl_t K q))) /\ a = wr0 (pl_t K q).
Proof.
  intros L It. pose proof (base_k k L) as R. pose proof (here_k k L) as He. destruct (wrun_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (run_k k L)) as (_ & Ok).
  assert (Lw : p < length (lw (at_t (base (h k)))) -> exists m, nth_error (sources (base (h k))) p = Some (Some m)).
  { intros Lp. destruct (nth_some _ _ Lp) as (y & Ey). destruct (any_src K cap B _ He p y Ey) as (x0 & m & ->). exists m. unfold DeltaFlowJoint.sources. rewrite nth_error_app1 by (rewrite length_map; exact Lp). exact (map_nth_error snd _ _ Ey). }
  assert (Lc : forall cu, st_c K (base (h k)) = Some cu -> p = length (lw (at_t (base (h k)))) -> exists m, nth_error (sources (base (h k))) p = Some (Some m)).
  { intros cu Ec ->. eexists. unfold DeltaFlowJoint.sources. rewrite Ec, nth_error_app2, length_map, Nat.sub_diag by (rewrite length_map; apply le_n). reflexivity. }
  destruct (h k) as [s|q e out got sh ce]; cbn [DeltaAnyRefuse.base] in *.
  - left. destruct It as [(fin & x & Ex & _)|(g & G & <- & _)].
    + cbn [DeltaAnyRefuse.tab_w DeltaAnyTab.tab_of r_l] in Ex. unfold DeltaAnyTab.front_items in Ex. rewrite nth_error_firstn in Ex. destruct (_ <? _); [|discriminate Ex]. destruct (Nat.lt_ge_cases p (length (lw (at_t s)))) as [Lp|Lp]; [exact (Lw Lp)|].
      assert (Lo : length (out_items s) = length (lw (at_t s))) by (rewrite (out_len K); apply length_map). rewrite nth_error_app2, Lo in Ex by (rewrite Lo; exact Lp). unfold DeltaFact.last_item in Ex. destruct (st_c K s) as [cu|] eqn:Ec; [|destruct (p - _); discriminate Ex]. destruct (p - _) as [|z] eqn:Ez; [|destruct z; discriminate Ex]. exact (Lc cu eq_refl ltac:(lia)).
    + destruct (going_is K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp s R g G) as (cu & Ec & _ & _ & -> & Em). apply (Lc cu Ec). cbn [go_nth]. rewrite Em. apply length_map.
  - destruct It as [(fin & x & Ex & Ea)|(g & G & _)]; [|discriminate G]. destruct Ok as (Le & Lo & _). destruct (own_nth K cap B q e out got sh ce Le Lo p _ Ex) as [(y & Ey & _)|(Ep & Q)].
    + left. apply Lw. apply nth_lt in Ey. unfold evs in Ey. rewrite length_map in Ey. exact Ey.
    + right. exists q, e, out, got, sh, ce. split; [reflexivity|]. split; [exact Ep|]. split; [injection Q as -> _ _; reflexivity|]. rewrite Ea, Ep. cbn [DeltaAnyRefuse.tab_w r_l]. unfold txs. rewrite <- firstn_map. unfold at_us. rewrite firstn_firstn.
      apply nth_lt in Ex. cbn [DeltaAnyRefuse.tab_w r_l] in Ex. rewrite length_firstn in Ex. rewrite Nat.min_l by lia. exact (own_all K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp q e R).
Qed.
(** The response with which HAProxy refuses. *)
Theorem all_own k p e out got sh ce : k <= M -> h k = W_ref K p e out got sh ce -> wr0 (pl_t K p) < out -> let a := wr0 (pl_t K p) in
  (exists t, Fs k (FGave Front (length (wrote (pl_t K p))) (HapFeed.nreq K (s_f K (hs (pl_t K p)))) a t true)) /\
  (exists x q, Deed (TRDesync.Put (Front, ToClient) a out x) /\ Deed (TRDesync.Made_at ((Front, ToClient), a) ((Front, ToServer), q)) /\ Stands Fs Front (HapFeed.nreq K (s_f K (hs (pl_t K p)))) q).
Proof.
  intros L Eh Lo a. pose proof (base_k k L) as R. destruct (wrun_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (run_k k L)) as (_ & Ok). rewrite Eh in Ok, R. cbn [DeltaAnyRefuse.Ref_ok DeltaAnyRefuse.base] in Ok, R. destruct Ok as (Le & Lz & _).
  assert (Ex : nth_error (r_l (T k) Front) (length (wrote (pl_t K p))) = Some (own_item K p e)).
  { rewrite Eh. cbn [DeltaAnyRefuse.tab_w r_l]. rewrite nth_error_firstn. assert (Lm : length (wrote (pl_t K p)) < own_made K p out).
    { unfold own_made. rewrite (proj2 (Nat.leb_le _ _)) by lia. assert (X : started (wrote (pl_t K p)) out = length (wrote (pl_t K p))); [|lia]. apply Nat.le_antisymm; [apply started_le|]. destruct (Nat.le_gt_cases (length (wrote (pl_t K p))) (started (wrote (pl_t K p)) out)) as [Q|Q]; [exact Q|exfalso].
      destruct (nth_some _ _ Q) as (y & Ey). pose proof (places_of K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R)) as P. cbn [RplyStream.Whole st_p] in P. pose proof (started_is _ out _ _ P _ y Ey) as X. pose proof (run_from _ _ _ P y (nth_error_In _ _ Ey)). pose proof (run_le _ _ _ P (ev_at y) (in_map ev_at _ _ (nth_error_In _ _ Ey))). lia. }
    rewrite (proj2 (Nat.ltb_lt _ _) Lm). pose proof (out_len K (Whole p)) as Lq. cbn [RplyStream.Whole st_p] in Lq. rewrite <- Lq. apply nth_new. }
  pose proof (gave_k k Front _ _ _ _ L Ex) as G. assert (Ea : at_us (txs (r_l (T k) Front)) (length (wrote (pl_t K p))) = a).
  { apply nth_lt in Ex. rewrite Eh in Ex |- *. cbn [DeltaAnyRefuse.tab_w r_l] in Ex |- *. rewrite length_firstn in Ex. unfold txs. rewrite <- firstn_map. unfold at_us. rewrite firstn_firstn, Nat.min_l by lia. exact (own_all K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp p e R). }
  rewrite Ea in G. destruct (stands_k k Front _ L (proj1 (number_low k Front L) _ (nth_error_In _ _ Ex))) as (q & Q). cbn [fst DeltaAnyRefuse.own_item] in Q. pose proof (sent_k k Front ToClient L) as Z.
  assert (Lz' : length (r_z (T k) Front) = out) by (rewrite Eh; cbn [DeltaAnyRefuse.tab_w r_z]; rewrite length_firstn, own_len_is; lia).
  assert (Em : out = Nat.min (a + length e) (length (r_z (T k) Front))) by (rewrite Lz'; unfold a; lia).
  split; [exists e; exact G|]. exists (done_of (a + length e) (length (r_z (T k) Front)) false), q. split; [rewrite Em at 1; apply deed; [eapply D_gave; [exact G|exact Z|rewrite Lz'; exact Lo]|discriminate]|]. split; [apply deed; [eapply D_made; [exact G|exact Q]|exact Logic.I]|exact Q].
Qed.
(** Once HAProxy refuses it takes up nothing more, so no response of nginx
    is passed on as that response. *)
Lemma ref_stays k j p e out got sh ce : k <= j -> j <= M -> h k = W_ref K p e out got sh ce -> exists p' out' got' sh' ce', h j = W_ref K p' e out' got' sh' ce' /\ hl (pl_t K p') = hl (pl_t K p).
Proof.
  intros L Lj Eh. induction L as [|j L IH]; [eauto 8|]. destruct (IH ltac:(lia)) as (p1 & o1 & g1 & s1 & c1 & E1 & E2). pose proof (wd_step K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M A j ltac:(lia)) as S. rewrite E1 in S. rewrite <- E2.
  inversion S; subst; do 5 eexists; (split; [reflexivity|]); auto.
Qed.
Theorem own_apart k p e out got sh ce m r : k <= M -> h k = W_ref K p e out got sh ce -> wr0 (pl_t K p) < out -> ~ Deed (TRDesync.Passed ((Front, ToClient), wr0 (pl_t K p)) m r).
Proof.
  intros L Eh Lo (D & _). destruct (all_own k p e out got sh ce L Eh Lo) as ((t & G) & _). pose proof (any_laid K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A) as La.
  assert (No : forall k' m0 rd md, ~ Fs k' (FFrom (length (wrote (pl_t K p))) m0 rd md)).
  { intros k' m0 rd md (L' & F). inversion F as [c0 f Vf| |p0 c D0 Lc| |]; subst; [inversion Vf|]. destruct D0 as (D1 & D2 & _). apply nth_lt in D1. unfold bases in D1. destruct (src_mono (ca_made c) M D2 (le_n _)) as ((y & Y) & _). apply (f_equal (@length _)) in Y. rewrite length_app in Y.
    destruct (ref_stays k M p e out got sh ce L (le_n _) Eh) as (p' & o' & g' & s' & c' & E1 & E2). rewrite E1 in Y. cbn [DeltaAnyRefuse.base] in Y. unfold DeltaFlowJoint.sources at 1 in Y. cbn [RplyStream.Whole st_p st_c] in Y. rewrite app_nil_r, length_map, E2 in Y. unfold evs in D1. rewrite length_map in D1. lia. }
  inversion D as [d D'| |]; subst. inversion D'; subst.
  - match goal with H1 : Fs _ (FFrom ?q _ _ _), H2 : Fs _ (FGave Front ?q _ _ _ _) |- _ => pose proof (ld_rsp _ _ La _ _ _ _ _ _ _ _ _ _ _ _ _ G H2) as (Lt & [(Q & _)|O]); [rewrite <- Q in H1; exact (No _ _ _ _ H1)|]; destruct (ld_rsp _ _ La _ _ _ _ _ _ _ _ _ _ _ _ _ H2 G) as (Lt' & _); unfold Order in O; lia end.
  - match goal with H1 : Fs _ (FFrom (go_nth ?g) _ _ _), H2 : Fs _ (FGoing ?g), Q0 : go_at ?g = _ |- _ => pose proof (ld_way _ _ La _ _ _ _ _ _ _ _ H2 G) as (Lt & [(Q & _)|O]); [rewrite <- Q in H1; exact (No _ _ _ _ H1)|]; destruct (ld_rsp _ _ La _ _ _ _ _ _ _ _ _ _ _ _ _ G G) as (Lt' & _); unfold Order in O; rewrite Q0 in O; lia end.
Qed.
End HIST.
End GEN.
