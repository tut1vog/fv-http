(** * IV979 (file DeltaStreamWit): one response passed on in part, and two
      ways to go on from there

    The scene is that of [DeltaReplyWit]: one POST with "Expect:
    100-continue", which nginx answers with 100 (Continue) and a final
    response with two octets of content.  nginx has sent the final response
    but for its last octet; HAProxy has received 143 octets, and passes on
    the head and the first octet of content.
    - [half_way]: that state is reached; the client has the head and one
      octet of content, no response has been read whole, and what came from
      nginx has no end yet;
    - [goes_whole]: from it nginx sends the last octet, HAProxy passes it on,
      and the run is again one of [RplyPlus], with the response in its log
      as read and as written;
    - [goes_cut]: from it nginx closes with the octet unsent.  HAProxy
      passes on what it has and closes; the client sees the end.  What it
      had before it still has, and no reader of the grammar finds a response
      in it;
    - [two_ways]: both, from one state;
    - [followed_not]: at this input no execution of HF-X with something
      generated and not written goes on to both of two next octets
      ([DeltaStream.no_follower]).  The two octets are inputs of the
      functions; they are not two futures of the state in [two_ways].

    Runs of function models: no octet was sent to a real program.  No
    axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RResp5 RField5.
From FvHttp Require SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose HccCloseWit NgxJoint HapPtr HccJoint HccJointWit.
From IVLife Require HapPartial NgxPartial HapStops.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed HccFeedWit NgxLate NgxLateRun NgxLateNext HccLate HccLateWit.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HccEarlyWit HccEarlyTwo NgxOctets HapNums NgxPlace HapWire HccWhose.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccEarlyRun HccOctets HccXLess HccXSeen.
From FvHttp Require Import HFOctets XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView HFUri HFConnEx Exec.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope nat_scope.

From IVLife Require Import HccXRun HccXLook HccXSafe HccPlainRun.
From IVLife Require Import HccXSafeWit HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst HccTwoSafe.
From FvHttp Require Import XTwo.

From IVLife Require Import HccTwoWit.
From FvHttp Require Import HFContext HFServerRead HFConn HFClientConn HFServerConn HFXRun HFXInst QAFrame QAPace.
From IVLife Require Import NgxShut RplyLook RplyPlus.
From IVDelta Require DeltaTexts DeltaUp DeltaDown DeltaBoth DeltaReply.
From IVLife Require Import RplyPart RplyCli RplyStream.
From IVDelta Require Import DeltaBothWit DeltaReplyWit.
From IVDelta Require DeltaStream.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation cgot t := (HccClient.c_got (t_k unit t)).
Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation ENV2 := (Env2 unit 1024 hd2 QS [] cxh).
Local Abbreviation WAIT := (DeltaTexts.wait_on unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] QS [] cxh rstrict).
Local Abbreviation PAIR := (DeltaBoth.Pair unit hd2 QS).
Local Abbreviation wrote t := (l_W (h_l unit (t_e unit t))).

Local Abbreviation SCENE := (Scene unit 1024 hd2 QS []).
Local Abbreviation Xs := (xstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 true).
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Abbreviation Sst := (Sst unit).
Local Abbreviation Est := (Est unit).
Local Abbreviation had := (had unit hd2).
Local Abbreviation TSTEP := (tstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation St2 f x n := (Est hd2 (Sst f (fst x)) (snd x) th n).
Local Abbreviation PSTEP := (pstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation PLRUN := (plrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation FSTEP := (fstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation FSTEPS := (fsteps unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation FRUN := (frun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).

(** ** The final response in two parts *)
Definition f1 : bytes := firstn 118 HccFeedWit.fin1.
Definition f2 : bytes := skipn 118 HccFeedWit.fin1.
Definition w1 : bytes := s100 ++ f1.
Lemma f_split : HccFeedWit.fin1 = f1 ++ f2. Proof. symmetry. apply firstn_skipn. Qed.
Lemma w_split : i2 = w1 ++ f2. Proof. unfold w1. rewrite <- app_assoc, <- f_split. reflexivity. Qed.
Lemma f_some : f1 <> [] /\ f2 <> []. Proof. split; vm_compute; discriminate. Qed.
Section NGX.
Variables (m0 s0 : cst).
Local Abbreviation hn := (head_n s0 m0).
Definition nCut : xst := X (I (NgxJoint.J (Some (HccEarlyWit.ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None f2 true (enc th) f1 []) true w1) EA k2 [FShut].
Lemma part_s : Xs (hn true true HccFeedWit.fin1 [] s100 EA k2) (hn true true f2 f1 w1 EA k2).
Proof.
  pose proof (JSend Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] (Some (HccEarlyWit.ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None f1 f2 (enc th) [] [] (proj1 f_some)) as Y0. rewrite <- f_split in Y0.
  pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ true s100 f1 EA (EBase _ _ _ _ _ _ _ _ _ _ _ _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ Y0)) eq_refl) as Y.
  unfold head_of in Y. cbn [j_cur HccEarlyWit.ob o_sent negb andb app] in Y. rewrite ?app_nil_r in Y.
  refine (XStay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k2 [] Y eq_refl _). do 2 eexists. repeat split.
Qed.
Lemma rest_s : Xs (hn true true f2 f1 w1 EA k2) (hn true true [] HccFeedWit.fin1 i2 EA k2).
Proof.
  pose proof (JSend Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] (Some (HccEarlyWit.ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None f2 [] (enc th) f1 [] (proj2 f_some)) as Y0. rewrite <- f_split, app_nil_r in Y0.
  pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ true w1 f2 EA (EBase _ _ _ _ _ _ _ _ _ _ _ _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ Y0)) f_split) as Y.
  unfold head_of in Y. cbn [j_cur HccEarlyWit.ob o_sent negb andb app] in Y. rewrite ?app_nil_r, <- w_split in Y.
  refine (XStay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k2 [] Y eq_refl _). do 2 eexists. repeat split.
Qed.
Lemma cut_s : Xs (hn true true f2 f1 w1 EA k2) nCut.
Proof.
  exact (XShut _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ k2 [] (one_quiet _ _ true w1 EA (JClose _ _ _ _ _ _ _ _ _ (Some (HccEarlyWit.ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None f2 (enc th) f1 []) eq_refl eq_refl) eq_refl).
Qed.
End NGX.

(** ** HAProxy: with the first part, and with both *)
Definition cs4 : list qcmd := cD ++ [QP (MRecv f1)].
Definition N (k : nat) : qst * lst := get (hgo w1 Y2 (firstn k cs4)).
Definition NF : qst * lst := get (hdo i2 (N 4) (QP (MRecv f2))).
Local Transparent Y2.
Lemma n_steps : hdo w1 Y2 (QP (MRecv s100)) = Some (N 1) /\ hdo w1 (N 1) Q100 = Some (N 2) /\ hdo w1 (N 2) QW = Some (N 3) /\ hdo w1 (N 3) (QP (MRecv f1)) = Some (N 4) /\ hdo i2 (N 4) (QP (MRecv f2)) = Some NF.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma n_puts : Forall Out_ok (qputs Y2 [QP (MRecv s100)]) /\ Forall Out_ok (qputs (N 1) [Q100]) /\ Forall Out_ok (qputs (N 2) [QW]) /\ Forall Out_ok (qputs (N 3) [QP (MRecv f1)]) /\ Forall Out_ok (qputs (N 4) [QP (MRecv f2)]).
Proof. repeat match goal with |- _ /\ _ => split end; match goal with |- Forall _ ?x => assert (X : x = []) by (vm_compute; reflexivity); rewrite X end; constructor. Qed.
Lemma n_logs : forallb (fun y => match snd y with Some _ => true | None => false end) (l_W (snd (N 1)) ++ l_W (snd (N 2)) ++ l_W (snd (N 3)) ++ l_W (snd (N 4)) ++ l_W (snd NF)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma n_same : logs_of (N 1) = logs_of Y2 /\ logs_of (N 2) = logs_of Y2 /\ logs_of (N 3) = logs_of Y2 /\ logs_of (N 4) = logs_of Y2 /\ logs_of NF = logs_of Y2.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma n_got : got_of (N 1) = got_of Y2 /\ got_of (N 2) = got_of Y2 /\ got_of (N 3) = got_of Y2 /\ got_of (N 4) = got_of Y2 /\ got_of NF = got_of Y2.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Definition at_ (x : qst * lst) := q_p (fst x).
Definition hh : ohead := match opens m_post f1 with Some h => h | None => Oh [] 0 [] [] 0 BEnd false end.
Lemma n_at x : x = N 4 \/ x = NF -> reading (at_ x) = Some m_post /\ (exists st, HB.b_cur (p_back (at_ x)) = Some st /\ HB.s_put st <> []) /\ p_bcur (at_ x) = Some 3 /\ (p_fcur (at_ x) = Some 3 /\ p_fsent (at_ x) = false /\ p_fend (at_ x) = false) /\
  (exists rq, p_heap (at_ x) 3 = Some (Strm_obj rq None)) /\ q_ic (fst x) 3 = [] /\ p_pos (at_ x) = 25 /\ p_keep (at_ x) = true /\ p_out (at_ x) = p_out (at_ (N 4)) /\ length (p_out (at_ x)) = 25 /\ length (l_R (snd x)) = 1.
Proof. intros [->| ->]; (split; [vm_compute; reflexivity|]; split; [eexists; split; [vm_compute; reflexivity|vm_compute; discriminate]|]; repeat (split; [vm_compute; first [reflexivity|eexists; reflexivity|repeat split]|]); vm_compute; reflexivity). Qed.
Lemma n_in : p_in (at_ (N 4)) = w1 /\ p_in (at_ NF) = i2 /\ skipn 25 w1 = f1 /\ skipn 25 i2 = HccFeedWit.fin1 /\ length f1 = 118 /\ length HccFeedWit.fin1 = 119. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma hh_at : opens m_post f1 = Some hh /\ opens m_post HccFeedWit.fin1 = Some hh /\ oh_len hh = 117 /\ oh_bound hh = BLen 2 /\ length (content hh f1) = 1 /\ length (content hh HccFeedWit.fin1) = 2. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma f_open : done m_post (firstn 117 f1) = None /\ done m_post (firstn 118 HccFeedWit.fin1) = None /\ done m_post f1 = None. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma hh_writes : Writes hh.
Proof.
  unfold Writes. rewrite (proj1 (proj2 (proj2 (proj2 hh_at)))). intros b Lb. assert (O : Out_ok (value_of m_post (rep true))) by exact (value_out _ _ (rep_ok true)).
  destruct O as [O1 O2 O3 (a & nm & n & b0 & E & L & Nm & Pa & Pb & Bd)]. assert (Ev : oh_vsn hh = rp_vsn (value_of m_post (rep true)) /\ oh_code hh = rp_code (value_of m_post (rep true)) /\ oh_fs hh = rp_fields (value_of m_post (rep true)) /\ length (rp_body (value_of m_post (rep true))) = 2) by (vm_compute; auto). destruct Ev as (V1 & V2 & V3 & V4).
  split; cbn [whole rp_vsn rp_code rp_trail rp_fields rp_body]; [congruence|rewrite V2; exact O2|reflexivity|]. exists a, nm, n, b0. rewrite V3. repeat (split; [assumption|]). right. destruct Bd as [Q|Q]; [rewrite Q in V4; discriminate V4|congruence].
Qed.
Lemma two_digits (b : bytes) : length b = 2 -> exists x y, b = [x; y]. Proof. destruct b as [|x [|y [|]]]; try discriminate. eauto. Qed.
Lemma hh_ok : Head_ok m_post hh.
Proof.
  unfold Head_ok. split; [vm_compute; lia|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [intros []; vm_compute; reflexivity|]. rewrite (proj1 (proj2 (proj2 (proj2 hh_at)))).
  intros ka b Lb. destruct (two_digits b Lb) as (x & y & ->). replace (no_body m_post (oh_code hh)) with false by (vm_compute; reflexivity). split; [destruct ka; vm_compute; discriminate|destruct ka; reflexivity].
Qed.
Local Opaque Y2 N NF.

(** ** The state half way *)
Local Abbreviation cp k := (Cur m_post hh true 3 k).
Definition hl : nat := length (head_text true hh).
Definition T1 : nat := 25 + hl + 1.
Local Abbreviation Tm := (tstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation READY := (Ready unit).
Lemma ready_at t f x n : t_e unit t = St2 f x n -> x = N 4 \/ x = NF -> READY t 3 m_post.
Proof.
  intros Te X. destruct (n_at x X) as (A1 & A2 & A3 & A4 & A5 & A6 & _). split; rewrite ?Te; unfold p_of; cbn [h_s s_q]; assumption.
Qed.
Lemma prog_at t f x n : t_e unit t = St2 f x n -> p_of unit (h_s unit (t_e unit t)) = at_ x. Proof. intros ->. reflexivity. Qed.
Lemma waits_at t f x n : t_e unit t = St2 f x n -> x = N 4 \/ x = NF -> waits (p_of unit (h_s unit (t_e unit t))) = skipn 25 (p_in (at_ x)).
Proof. intros Te X. rewrite (prog_at _ _ _ _ Te). unfold waits. destruct (n_at x X) as (_ & _ & _ & _ & _ & _ & -> & _). reflexivity. Qed.
(** The states are in the domain of IV-X too. *)
Theorem half_env : exists f m0 s0 p t2 t3 tc,
  PLRUN p /\ t_e unit (pl_t unit p) = St2 f (N 4) (head_n s0 m0 true true f2 f1 w1 EA k2) /\ t_k unit (pl_t unit p) = cli0 /\ pl_up unit p = 118 /\ pl_eof unit p = false /\ pl_shut unit p = false /\ pl_ceof unit p = false /\ pl_out unit p <= 25 /\
  (Tm (pl_t unit p) t2 /\ t_e unit t2 = St2 f (N 4) (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2) /\ t_k unit t2 = cli0) /\ (Tm t2 t3 /\ t_e unit t3 = St2 f NF (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2) /\ t_k unit t3 = cli0) /\
  (Tm (pl_t unit p) tc /\ t_e unit tc = St2 f (N 4) (nCut m0 s0) /\ t_k unit tc = cli0) /\
  (ENV2 (pl_t unit p) /\ ENV2 t2 /\ ENV2 t3 /\ ENV2 tc) /\ starts (had (Sst f q0)) hd2.
Proof.
  destruct begin_at as (f & m0 & s0 & Rn & Sc & Hf & Pc & An & Mt & Ct & Sn).
  assert (Gs : forall sn t out wj w E k, NgxPartial.Going (x_j (head_n s0 m0 sn t out wj w E k))) by (intros sn t out wj w E k o Eo _; injection Eo as <-; exact (conj Sn Ct)).
  assert (Gc : NgxPartial.Going (x_j (nCut m0 s0))) by (intros o Eo _; injection Eo as <-; exact (conj Sn Ct)).
  assert (Zz : forall sn t out wj w E k, exists z, enc th = j_got (x_j (head_n s0 m0 sn t out wj w E k)) ++ z) by (intros; exists []; symmetry; apply app_nil_r).
  assert (Zc : exists z, enc th = j_got (x_j (nCut m0 s0)) ++ z) by (exists []; symmetry; apply app_nil_r).
  assert (Hc : starts (had (Sst f q0)) hd2) by (rewrite Hf; apply starts_refl).
  destruct m_at0 as (_ & _ & _ & W0 & _). destruct (unread _ Rn ltac:(split; [exact Sc|exact exp_dom])) as (t0 & T0e & R0 & E0 & K0); [intros x I; cbn [h_l snd] in I; rewrite W0 in I; exact I|].
  destruct (ngx_on t0 _ _ _ _ _ _ E0 T0e (call_s m0 s0) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (u1 & X1 & E1 & T1' & K1).
  destruct (ngx_on u1 _ _ _ _ _ _ E1 T1' (cont_s m0 s0 An) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (u2 & X2 & E2 & T2' & K2).
  destruct (ngx_on u2 _ _ _ _ _ _ E2 T2' (wait_s m0 s0 Pc) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (u3 & X3 & E3 & T3 & K3).
  destruct (ngx_on u3 _ _ _ _ _ _ E3 T3 (made_s m0 s0 Mt) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (u4 & X4 & E4 & T4 & K4).
  destruct (ngx_on u4 _ _ _ _ _ _ E4 T4 (part_s m0 s0) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (v0 & X5 & E5' & T5 & K5).
  destruct n_steps as (A1 & A2 & A3 & A4 & A5). destruct n_puts as (O1 & O2 & O3 & O4 & O5). pose proof n_logs as Lg. rewrite !forallb_app in Lg. repeat rewrite andb_true_iff in Lg. destruct Lg as (L1 & L2 & L3 & L4 & L5).
  destruct n_same as (S1 & S2 & S3 & S4 & S5). destruct n_got as (G1 & G2 & G3 & G4 & G5).
  destruct (hap_on v0 hd2 f Y2 (N 1) _ _ _ E5' T5 A1 O1 Hc S1 G1 L1) as (v1 & Y1' & F1 & V1 & N1).
  destruct (hap_on v1 hd2 f (N 1) (N 2) _ _ _ F1 V1 A2 O2 Hc (eq_trans S2 (eq_sym S1)) (eq_trans G2 (eq_sym G1)) L2) as (v2 & Y2' & F2 & V2' & N2).
  destruct (hap_on v2 hd2 f (N 2) (N 3) _ _ _ F2 V2' A3 O3 Hc (eq_trans S3 (eq_sym S2)) (eq_trans G3 (eq_sym G2)) L3) as (v3 & Y3' & F3 & V3' & N3).
  destruct (hap_on v3 hd2 f (N 3) (N 4) _ _ _ F3 V3' A4 O4 Hc (eq_trans S4 (eq_sym S3)) (eq_trans G4 (eq_sym G3)) L4) as (v4 & Y4' & F4 & V4' & N4').
  destruct (ngx_on v4 _ _ _ _ _ _ F4 V4' (rest_s m0 s0) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (t2 & B1 & H1 & J1 & I1).
  destruct (hap_on t2 hd2 f (N 4) NF _ _ _ H1 J1 A5 O5 Hc (eq_trans S5 (eq_sym S4)) (eq_trans G5 (eq_sym G4)) L5) as (t3 & B2 & H2 & J2 & I2).
  destruct (ngx_on v4 _ _ _ _ _ _ F4 V4' (cut_s m0 s0) Zc eq_refl Gc) as (tc & B3 & H3 & J3 & I3).
  assert (R4 : TRUN v4) by (repeat (first [exact R0|eapply TRS; [|eassumption]])).
  rewrite K0 in K1. rewrite K1 in K2. rewrite K2 in K3. rewrite K3 in K4. rewrite K4 in K5. rewrite K5 in N1. rewrite N1 in N2. rewrite N2 in N3. rewrite N3 in N4'. rewrite N4' in I1, I3. rewrite I1 in I2.
  edestruct refine_run as (p & Rp & Ep); [exact R4|]. pose proof (ahead_w p Rp) as A. destruct p as [t up eof out sh cl ce]. cbn [pl_t] in Ep. subst t.
  destruct (n_at (N 4) (or_introl eq_refl)) as (Q1 & _ & _ & (_ & _ & Q2) & _ & _ & Q3 & _ & _ & Q4 & _). destruct n_in as (I0 & _ & I4 & _ & I5 & _).
  assert (Ew : waits (p_of unit (h_s unit (t_e unit v4))) = f1) by (rewrite (waits_at _ _ _ _ V4' (or_introl eq_refl)), I0; exact I4).
  assert (Es : sh = false) by (destruct sh; [|reflexivity]; destruct (ah_shut _ _ _ _ A eq_refl) as (Q & _); cbn [pl_t] in Q; rewrite (prog_at _ _ _ _ V4'), Q2 in Q; discriminate Q). subst sh.
  assert (Ee : ce = false) by (destruct ce; [|reflexivity]; destruct (ah_ceof _ _ _ _ A eq_refl) as (Q & _); discriminate Q). subst ce.
  assert (Eo : eof = false) by (destruct eof; [|reflexivity]; destruct (ah_eof _ _ _ _ A eq_refl) as ([Q|Q] & _); cbn [pl_t] in Q; rewrite V4' in Q; discriminate Q). subst eof.
  pose proof (ah_up _ _ _ _ A) as Au. pose proof (ah_out _ _ _ _ A) as Ao. cbn [pl_t pl_up pl_out] in Au, Ao. rewrite Ew, I5 in Au. rewrite (prog_at _ _ _ _ V4'), Q4 in Ao.
  assert (Rq : PLRUN (Pl unit v4 118 false out false cl false)).
  { destruct (Nat.eq_dec up 118) as [Eu|Ne]; [rewrite Eu in Rp; exact Rp|]. eapply PLS; [exact Rp|]. apply PLook with (m := m_post); [rewrite (prog_at _ _ _ _ V4'); exact Q1|rewrite Ew, I5; lia|]. rewrite Ew. exact (proj1 f_open). }
  exists f, m0, s0, (Pl unit v4 118 false out false cl false), t2, t3, tc. cbn [pl_t pl_up pl_eof pl_shut pl_ceof pl_out]. repeat (split; [solve [assumption|reflexivity|congruence|lia]|]). split; [auto|]. split; [split; [exact B2|split; [exact J2|congruence]]|split; [split; [exact B3|split; [exact J3|congruence]]|auto]].
Qed.
Theorem half_run : exists f m0 s0 p t2 t3 tc,
  PLRUN p /\ t_e unit (pl_t unit p) = St2 f (N 4) (head_n s0 m0 true true f2 f1 w1 EA k2) /\ t_k unit (pl_t unit p) = cli0 /\ pl_up unit p = 118 /\ pl_eof unit p = false /\ pl_shut unit p = false /\ pl_ceof unit p = false /\ pl_out unit p <= 25 /\
  (Tm (pl_t unit p) t2 /\ t_e unit t2 = St2 f (N 4) (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2) /\ t_k unit t2 = cli0) /\ (Tm t2 t3 /\ t_e unit t3 = St2 f NF (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2) /\ t_k unit t3 = cli0) /\
  (Tm (pl_t unit p) tc /\ t_e unit tc = St2 f (N 4) (nCut m0 s0) /\ t_k unit tc = cli0).
Proof.
  destruct half_env as (f & m0 & s0 & p & t2 & t3 & tc & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & _). exists f, m0, s0, p, t2, t3, tc. auto 12.
Qed.
Local Abbreviation Str := (Str unit).
Local Abbreviation the := (text unit).
Lemma step_at t t' up eof out cl : Tm t t' -> p_pos (p_of unit (h_s unit (t_e unit t'))) = p_pos (p_of unit (h_s unit (t_e unit t))) -> t_k unit t' = t_k unit t -> length (cgot t) <= out ->
  PSTEP (Pl unit t up eof out false cl false) (Pl unit t' up eof out false cl false).
Proof. intros S E1 E2 L. apply pstep_at; [exact S|rewrite E1; reflexivity|rewrite E2; reflexivity|rewrite E2; exact L]. Qed.
Lemma under_at t f x n t' x' n' k : t_e unit t = St2 f x n -> x = N 4 \/ x = NF -> t_e unit t' = St2 f x' n' -> x' = N 4 \/ x' = NF -> Under unit t t' (cp k).
Proof.
  intros Te X Te' X'. destruct (n_at x X) as (_ & _ & _ & _ & _ & _ & A1 & A2 & A3 & _). destruct (n_at x' X') as (_ & _ & _ & _ & _ & _ & B1 & B2 & B3 & _).
  split; [exact (ready_at t' f x' n' Te' X')|..]; rewrite (prog_at _ _ _ _ Te), (prog_at _ _ _ _ Te'); congruence.
Qed.
Lemma part_len1 : length (part true hh f1 1) = hl + 1 /\ length (part true hh HccFeedWit.fin1 1) = hl + 1 /\ length (part true hh HccFeedWit.fin1 2) = hl + 2. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Theorem half_way : exists f m0 s0 p t2 t3 tc, let s := Str p (Some (cp 1)) T1 T1 Runs false false in
  FRUN s /\ PLRUN p /\ pl_up unit p = 118 /\ pl_eof unit p = false /\ pl_shut unit p = false /\ pl_ceof unit p = false /\ pl_out unit p <= 25 /\ t_e unit (pl_t unit p) = St2 f (N 4) (head_n s0 m0 true true f2 f1 w1 EA k2) /\ t_k unit (pl_t unit p) = cli0 /\
  (Tm (pl_t unit p) t2 /\ t_e unit t2 = St2 f (N 4) (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2) /\ t_k unit t2 = cli0) /\ (Tm t2 t3 /\ t_e unit t3 = St2 f NF (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2) /\ t_k unit t3 = cli0) /\
  (Tm (pl_t unit p) tc /\ t_e unit tc = St2 f (N 4) (nCut m0 s0) /\ t_k unit tc = cli0) /\
  length (the s) = T1 /\ length (l_R (h_l unit (t_e unit (pl_t unit p)))) = 1 /\ done m_post (waits (p_of unit (h_s unit (t_e unit (pl_t unit p))))) = None.
Proof.
  destruct half_run as (f & m0 & s0 & p & t2 & t3 & tc & Rp & Tp & Kp & Up & Eo & Sh & Ce & Lo & X2 & X3 & Xc). exists f, m0, s0, p, t2, t3, tc. cbv zeta.
  pose proof (n_at (N 4) (or_introl eq_refl)) as (Q1 & _ & _ & _ & _ & _ & Q3 & Qk & _ & Q4 & Q5). destruct n_in as (I0 & _ & I4 & _ & I5 & _). destruct hh_at as (O1 & _ & O3 & O4 & O5 & _).
  assert (Ew : waits (p_of unit (h_s unit (t_e unit (pl_t unit p)))) = f1) by (rewrite (waits_at _ _ _ _ Tp (or_introl eq_refl)), I0; exact I4).
  assert (Lt : forall k o g, length (the (Str p (Some (cp k)) o g Runs false false)) = 25 + length (part true hh f1 k)).
  { intros k o g. unfold text. cbn [st_p st_c]. unfold the_part. cbn [cu_ka cu_h cu_k]. rewrite length_app, Ew, (prog_at _ _ _ _ Tp), Q4. reflexivity. }
  assert (Eg : length (cgot (pl_t unit p)) = 0) by (rewrite Kp; reflexivity).
  assert (S1 : FSTEP (Whole unit p) (Str p (Some (cp 0)) (pl_out unit p) 0 Runs false false)).
  { pose proof (SOpen unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS p 3 m_post hh (ready_at _ _ _ _ Tp (or_introl eq_refl)) ltac:(rewrite Ew; exact O1) ltac:(rewrite O3, Up; lia) hh_writes Sh Ce) as Q.
    assert (Ka : ka_of unit (pl_t unit p) hh = true) by (unfold ka_of; rewrite O4, (prog_at _ _ _ _ Tp); exact Qk). rewrite Ka, Eg in Q. exact Q. }
  assert (S2 : FSTEP (Str p (Some (cp 0)) (pl_out unit p) 0 Runs false false) (Str p (Some (cp 1)) (pl_out unit p) 0 Runs false false)).
  { apply (SMore unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS p (cp 0) (pl_out unit p) 0 1); cbn [cu_k cu_h]; [lia| |rewrite O3, Up; lia]. unfold fits. rewrite Ew, O4, O5. lia. }
  assert (S3 : FSTEP (Str p (Some (cp 1)) (pl_out unit p) 0 Runs false false) (Str p (Some (cp 1)) T1 0 Runs false false)).
  { apply SSent; [|discriminate]. rewrite Lt, (proj1 part_len1). unfold T1. lia. }
  assert (S4 : FSTEP (Str p (Some (cp 1)) T1 0 Runs false false) (Str p (Some (cp 1)) T1 T1 Runs false false)) by (apply SGot; [right; discriminate|unfold T1; lia]).
  split; [eapply SRS; [eapply SRS; [eapply SRS; [eapply SRS; [eapply waits_too; exact Rp|exact S1]|exact S2]|exact S3]|exact S4]|].
  do 11 (split; [assumption|]). split; [rewrite Lt, (proj1 part_len1); unfold T1; lia|]. split; [rewrite Tp; exact Q5|]. rewrite Ew. exact (proj2 (proj2 f_open)).
Qed.

(** ** nginx closes with an octet unsent *)
Theorem goes_cut f m0 s0 p tc : PLRUN p -> pl_up unit p = 118 -> pl_eof unit p = false -> pl_shut unit p = false -> pl_ceof unit p = false -> pl_out unit p <= 25 -> t_e unit (pl_t unit p) = St2 f (N 4) (head_n s0 m0 true true f2 f1 w1 EA k2) -> t_k unit (pl_t unit p) = cli0 ->
  Tm (pl_t unit p) tc -> t_e unit tc = St2 f (N 4) (nCut m0 s0) -> t_k unit tc = cli0 -> length (the (Str p (Some (cp 1)) T1 T1 Runs false false)) = T1 ->
  exists p', FSTEPS (Str p (Some (cp 1)) T1 T1 Runs false false) (Str p' (Some (cp 1)) T1 T1 Cut true true) /\ PLRUN p' /\ pl_t unit p' = tc /\ the (Str p' (Some (cp 1)) T1 T1 Cut true true) = the (Str p (Some (cp 1)) T1 T1 Runs false false).
Proof.
  intros Rp Up Eo Sh Ce Lo Tp Kp Sc Tc Kc Lt. destruct p as [t up eof out sh cl ce]. cbn [pl_t pl_up pl_eof pl_out pl_shut pl_ceof] in *. subst up eof sh ce.
  pose proof (n_at (N 4) (or_introl eq_refl)) as (_ & _ & _ & _ & _ & _ & Q3 & _). destruct n_in as (I0 & _ & I4 & _ & I5 & _). destruct hh_at as (_ & _ & O3 & O4 & _).
  assert (Ew : waits (p_of unit (h_s unit (t_e unit tc))) = f1) by (rewrite (waits_at _ _ _ _ Tc (or_introl eq_refl)), I0; exact I4).
  set (pa := Pl unit tc 118 false out false cl false). set (pb := Pl unit tc 118 true out false cl false).
  assert (Sa : PSTEP (Pl unit t 118 false out false cl false) pa) by (apply step_at; [exact Sc|rewrite (prog_at _ _ _ _ Tp), (prog_at _ _ _ _ Tc); reflexivity|congruence|rewrite Kp; cbn; lia]).
  assert (Sb : PSTEP pa pb) by (apply PEof; [right; rewrite Tc; reflexivity|rewrite (prog_at _ _ _ _ Tc), I0, Tc; reflexivity]).
  assert (Gc0 : length (cgot tc) <= T1) by (rewrite Kc; cbn; lia). assert (Ot : out <= T1) by (unfold T1; lia).
  assert (F1 : FSTEP (Str (Pl unit t 118 false out false cl false) (Some (cp 1)) T1 T1 Runs false false) (Str pa (Some (cp 1)) T1 T1 Runs false false)).
  { apply SUnder; [exact Sa|exact (under_at _ _ _ _ _ _ _ 1 Tp (or_introl eq_refl) Tc (or_introl eq_refl))|exact Ot|exact Gc0|reflexivity]. }
  assert (F2 : FSTEP (Str pa (Some (cp 1)) T1 T1 Runs false false) (Str pb (Some (cp 1)) T1 T1 Runs false false)).
  { apply SUnder; [exact Sb|exact (under_at _ _ _ _ _ _ _ 1 Tc (or_introl eq_refl) Tc (or_introl eq_refl))|exact Ot|exact Gc0|reflexivity]. }
  assert (F3 : FSTEP (Str pb (Some (cp 1)) T1 T1 Runs false false) (Str pb (Some (cp 1)) T1 T1 Cut false false)).
  { apply SCut with (n := 2); [exact O4|cbn; lia|reflexivity|]. cbn [pl_t pb cu_h cu_k]. rewrite Ew, O3, I5. reflexivity. }
  assert (Et : forall g x y, the (Str pb (Some (cp 1)) T1 T1 g x y) = the (Str (Pl unit t 118 false out false cl false) (Some (cp 1)) T1 T1 Runs false false)).
  { intros g x y. unfold text. cbn [st_p st_c]. unfold the_part. cbn [pl_t pb]. rewrite (prog_at _ _ _ _ Tp), (prog_at _ _ _ _ Tc). reflexivity. }
  assert (F4 : FSTEP (Str pb (Some (cp 1)) T1 T1 Cut false false) (Str pb (Some (cp 1)) T1 T1 Cut true false)) by (apply SShut; [left; reflexivity|rewrite Et; symmetry; exact Lt]).
  assert (F5 : FSTEP (Str pb (Some (cp 1)) T1 T1 Cut true false) (Str pb (Some (cp 1)) T1 T1 Cut true true)) by (apply SCEof; discriminate).
  exists pb. split; [|split; [eapply PLS; [eapply PLS; [exact Rp|exact Sa]|exact Sb]|split; [reflexivity|apply Et]]].
  eapply FSS; [eapply FSS; [eapply FSS; [eapply FSS; [eapply FSS; [apply FS0|exact F1]|exact F2]|exact F3]|exact F4]|exact F5].
Qed.

(** ** nginx sends the last octet *)
Theorem goes_whole f m0 s0 p t2 t3 : PLRUN p -> pl_up unit p = 118 -> pl_eof unit p = false -> pl_shut unit p = false -> pl_ceof unit p = false -> pl_out unit p <= 25 -> t_e unit (pl_t unit p) = St2 f (N 4) (head_n s0 m0 true true f2 f1 w1 EA k2) -> t_k unit (pl_t unit p) = cli0 ->
  Tm (pl_t unit p) t2 -> t_e unit t2 = St2 f (N 4) (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2) -> t_k unit t2 = cli0 -> Tm t2 t3 -> t_e unit t3 = St2 f NF (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2) -> t_k unit t3 = cli0 ->
  exists p', FSTEPS (Str p (Some (cp 1)) T1 T1 Runs false false) (Whole unit p') /\ PLRUN p' /\ length (l_R (h_l unit (t_e unit (pl_t unit p')))) = 2 /\
    (exists e, l_W (h_l unit (t_e unit (pl_t unit p'))) = l_W (snd NF) ++ [(e, Some 1)] /\ ev_fin e = true) /\ length (the (Whole unit p')) = S T1 /\ length (cgot (pl_t unit p')) = T1.
Proof.
  intros Rp Up Eo Sh Ce Lo Tp Kp S2 T2 K2 S3 T3 K3. destruct p as [t up eof out sh cl ce]. cbn [pl_t pl_up pl_eof pl_out pl_shut pl_ceof] in *. subst up eof sh ce.
  pose proof (n_at NF (or_intror eq_refl)) as (Q1 & _ & _ & _ & _ & _ & Q3 & Qk & Qo & Q4 & Q5). pose proof (n_at (N 4) (or_introl eq_refl)) as (_ & _ & _ & _ & _ & _ & Q3' & _). destruct n_in as (_ & I1 & _ & I4 & _ & I5). destruct hh_at as (_ & O1 & O3 & O4 & _ & O5).
  assert (Ew : waits (p_of unit (h_s unit (t_e unit t3))) = HccFeedWit.fin1) by (rewrite (waits_at _ _ _ _ T3 (or_intror eq_refl)), I1; exact I4).
  set (pa := Pl unit t2 118 false out false cl false). set (pb := Pl unit t3 118 false out false cl false). set (pc := Pl unit t3 119 false out false cl false).
  assert (Sa : PSTEP (Pl unit t 118 false out false cl false) pa) by (apply step_at; [exact S2|rewrite (prog_at _ _ _ _ Tp), (prog_at _ _ _ _ T2); reflexivity|congruence|rewrite Kp; cbn; lia]).
  assert (Sb : PSTEP pa pb) by (apply step_at; [exact S3|rewrite (prog_at _ _ _ _ T3), (prog_at _ _ _ _ T2); congruence|congruence|rewrite K2; cbn; lia]).
  assert (Sx : PSTEP pb pc) by (apply PLook with (m := m_post); [rewrite (prog_at _ _ _ _ T3); exact Q1|rewrite Ew, I5; lia|rewrite Ew; exact (proj1 (proj2 f_open))]).
  assert (Rc : PLRUN pc) by (eapply PLS; [eapply PLS; [eapply PLS; [exact Rp|exact Sa]|exact Sb]|exact Sx]).
  assert (G2 : length (cgot t2) <= T1) by (rewrite K2; cbn; lia). assert (G3 : length (cgot t3) <= T1) by (rewrite K3; cbn; lia). assert (Ot : out <= T1) by (unfold T1; lia).
  assert (F1 : FSTEP (Str (Pl unit t 118 false out false cl false) (Some (cp 1)) T1 T1 Runs false false) (Str pa (Some (cp 1)) T1 T1 Runs false false)).
  { apply SUnder; [exact Sa|exact (under_at _ _ _ _ _ _ _ 1 Tp (or_introl eq_refl) T2 (or_introl eq_refl))|exact Ot|exact G2|reflexivity]. }
  assert (F2 : FSTEP (Str pa (Some (cp 1)) T1 T1 Runs false false) (Str pb (Some (cp 1)) T1 T1 Runs false false)).
  { apply SUnder; [exact Sb|exact (under_at _ _ _ _ _ _ _ 1 T2 (or_introl eq_refl) T3 (or_intror eq_refl))|exact Ot|exact G3|reflexivity]. }
  assert (F3 : FSTEP (Str pb (Some (cp 1)) T1 T1 Runs false false) (Str pc (Some (cp 1)) T1 T1 Runs false false)).
  { apply SUnder; [exact Sx|exact (under_at _ _ _ _ _ _ _ 1 T3 (or_intror eq_refl) T3 (or_intror eq_refl))|exact Ot|exact G3|reflexivity]. }
  assert (Fi : fits hh (waits (p_of unit (h_s unit (t_e unit t3)))) 2) by (unfold fits; rewrite Ew, O4, O5; lia).
  assert (F4 : FSTEP (Str pc (Some (cp 1)) T1 T1 Runs false false) (Str pc (Some (cp 2)) T1 T1 Runs false false)).
  { apply (SMore unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS pc (cp 1) T1 T1 2); cbn [cu_k cu_h]; [lia|exact Fi|rewrite O3; cbn; lia]. }
  assert (Oc : Cur_ok unit pc (cp 2)).
  { split; cbn [cu_m cu_h cu_ka cu_a cu_k pl_t pc pl_up]; [exact (ready_at _ _ _ _ T3 (or_intror eq_refl))|rewrite Ew; exact O1|exact Fi|rewrite O3; lia|exact hh_writes|]. unfold ka_of. rewrite O4, (prog_at _ _ _ _ T3). symmetry. exact Qk. }
  assert (Lt : length (p_out (p_of unit (h_s unit (t_e unit t3))) ++ the_part unit pc (cp 2)) = S T1).
  { unfold the_part. cbn [cu_ka cu_h cu_k pl_t pc]. rewrite length_app, Ew, (prog_at _ _ _ _ T3), Q4, (proj2 (proj2 part_len1)). unfold T1. lia. }
  edestruct completes with (p := pc) (c := cp 2) (out := T1) (gt := T1) (n := 2) as (p' & Cp & Sh' & Ce'); [..|exact Rc|exact Oc|exact O4|reflexivity|reflexivity|reflexivity|cbn [pl_out pc pl_t]; rewrite Lt; lia|cbn [pl_t pc]; lia|].
  exists p'. assert (F5 : FSTEP (Str pc (Some (cp 2)) T1 T1 Runs false false) (Whole unit p')) by (eapply SDone; [exact O4|reflexivity|exact Cp|exact Sh'|exact Ce']).
  split; [eapply FSS; [eapply FSS; [eapply FSS; [eapply FSS; [eapply FSS; [apply FS0|exact F1]|exact F2]|exact F3]|exact F4]|exact F5]|]. destruct Cp as [Cs Ct _ _ Cg (e1 & C1 & _) (e2 & C2 & Fe) _].
  split; [eapply under_run; [exact Rc|exact Cs]|]. cbn [pl_t pc] in *. rewrite T3 in C1, C2. cbn [h_l] in C1, C2. split; [rewrite C1, length_app, Q5; reflexivity|]. split; [exists e2; rewrite Q5 in C2; auto|].
  unfold text, Whole. cbn [st_p st_c]. rewrite app_nil_r, Ct. split; [exact Lt|exact Cg].
Qed.

(** ** Both, from one state *)
Theorem two_ways : exists s sw sc, FRUN s /\ FSTEPS s sw /\ FSTEPS s sc /\
  (st_fate unit s = Runs /\ length (the s) = T1 /\ st_out unit s = T1 /\ st_got unit s = T1 /\ length (l_R (h_l unit (t_e unit (pl_t unit (st_p unit s))))) = 1 /\ done m_post (waits (p_of unit (h_s unit (t_e unit (pl_t unit (st_p unit s)))))) = None) /\
  (PLRUN (st_p unit sw) /\ sw = Whole unit (st_p unit sw) /\ length (the sw) = S T1 /\ st_got unit sw = T1 /\ length (l_R (h_l unit (t_e unit (pl_t unit (st_p unit sw))))) = 2 /\ exists y, the sw = the s ++ y) /\
  (st_fate unit sc = Cut /\ st_shut unit sc = true /\ st_ceof unit sc = true /\ the sc = the s /\ st_out unit sc = T1 /\ st_got unit sc = T1 /\ (exists c, st_c unit sc = Some c /\ cu_m c = m_post) /\
   forall rp eof v rest k, ~ Response.Resp rp eof m_post (from_start unit sc) v rest k).
Proof.
  destruct half_way as (f & m0 & s0 & p & t2 & t3 & tc & R & Rp & Up & Eo & Sh & Ce & Lo & Tp & Kp & (S2 & T2 & K2) & (S3 & T3 & K3) & (Sc & Tc & Kc) & Lt & Lr & Dn).
  destruct (goes_cut f m0 s0 p tc Rp Up Eo Sh Ce Lo Tp Kp Sc Tc Kc Lt) as (pc & Fc & Rpc & _ & Ec). destruct (goes_whole f m0 s0 p t2 t3 Rp Up Eo Sh Ce Lo Tp Kp S2 T2 K2 S3 T3 K3) as (pw & Fw & Rpw & Lw & _ & Tw & Gw).
  eexists _, _, _. split; [exact R|]. split; [exact Fw|]. split; [exact Fc|]. split; [cbn [st_fate st_out st_got st_p]; auto 10|].
  assert (Lx : Later unit (Str p (Some (cp 1)) T1 T1 Runs false false) (Whole unit pw)) by (eapply delivered_stays; [exact R|exact Fw]). destruct Lx as [(y & Ey & _) (Lo1 & _) (Lg & _) _ _].
  assert (Rc : FRUN (Str pc (Some (cp 1)) T1 T1 Cut true true)) by (eapply fsteps_run; [exact R|exact Fc]).
  split; [|cbn [st_fate st_shut st_ceof st_out st_got st_c]; repeat (split; [solve [reflexivity|exact Ec|eexists; split; reflexivity]|]); intros rp eof v rest k; eapply cut_told with (c := cp 1); [..|exact Rc|reflexivity|reflexivity|exact hh_ok]].
  cbn [Whole st_p]. split; [exact Rpw|]. split; [reflexivity|]. split; [exact Tw|]. split; [exact Gw|]. split; [exact Lw|exists y; exact Ey].
Qed.

(** ** Two contents that one execution of HF-X does not go on to *)
Theorem followed_not (c : ccfg) (d : scfg) (E : bytes -> list xev) :
  (forall y, y = [] \/ y = [x69] \/ y = [x6f] -> (exists s, XRun c d (E y) s) /\ (exists u, E y = E [] ++ u) /\
    HFXOctets.outs HFXOctets.ToClient (E y) = part true hh (f1 ++ y) (length (content hh (f1 ++ y)))) -> ~ DeltaStream.Unwritten (E []).
Proof. intros H U. exact (DeltaStream.no_follower c d m_post f1 hh true x69 x6f E (proj1 hh_at) ltac:(discriminate) H U). Qed.
