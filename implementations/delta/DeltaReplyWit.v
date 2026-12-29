(** * IV959 (file DeltaReplyWit): a run on which nginx and HAProxy move, with
      its executions, and with the places and moments of [RplyPlus] apart

    One POST with "Expect: 100-continue"; its body stays with the client, so
    no state here is at rest.
    - [both_run], [both_move]: nginx goes from its handler to 100 (Continue)
      and the final response, both generated and written; HAProxy receives,
      reads and relays both; a read fails in nginx and it closes.  Each step
      is one of a program, with the domain at each state, and one pair of
      executions of HF-X goes on over the five states named.  At the end the
      closing of nginx, and HAProxy seeing it, fit as [XsShut] and [XcEnd];
    - [places_apart]: 144 octets written, 25 arrived, 10 looked at, 0
      consumed ([took]), no end seen;
    - [moments_apart]: nginx has closed and HAProxy does not know; then it
      does, by one step of the reader, and the client connection is not
      closed.  No response had said that the connection ends.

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
From IVDelta Require Import DeltaBothWit.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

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

(** ** One step, in the domain *)
Lemma ngx_on t c s l r n n' : ENV2 t -> t_e unit t = Est c s l r n -> Xs n n' -> (exists z, enc r = j_got (x_j n') ++ z) -> lost (x_f n') = 0%Z -> NgxPartial.Going (x_j n') ->
  exists t', TSTEP t t' /\ ENV2 t' /\ t_e unit t' = Est c s l r n' /\ t_k unit t' = t_k unit t.
Proof.
  intros [[Sc Dm] Sr Us] Te S G L Go. destruct t as [e nm k]. cbn [t_e t_k] in *. subst e. eexists. split; [apply TProg, ENgx; [exact S|exact G|exact (reads_all _ _ G L)]|]. cbn [t_e t_k]. split; [|split; reflexivity].
  split; [|exact Sr|exact Us]. split; [|exact Dm]. destruct Sc as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. split; try assumption.
Qed.
Lemma hap_on t c f x x' r n cmd : ENV2 t -> t_e unit t = Est c (Sst f (fst x)) (snd x) r n -> hdo (i_wire (x_i n)) x cmd = Some x' -> Forall Out_ok (qputs x [cmd]) -> starts (had (Sst f q0)) c ->
  HB.b_log (p_back (q_p (fst x'))) = HB.b_log (p_back (q_p (fst x))) -> p_got (q_p (fst x')) = p_got (q_p (fst x)) -> forallb (fun y => match snd y with Some _ => true | None => false end) (l_W (snd x')) = true ->
  exists t', TSTEP t t' /\ ENV2 t' /\ t_e unit t' = Est c (Sst f (fst x')) (snd x') r n /\ t_k unit t' = t_k unit t.
Proof.
  intros [[Sc Dm] Sr Us] Te S O Hc Lg Pg Nn. destruct t as [e nm k]. cbn [t_e t_k] in *. subst e.
  assert (H : Hone c (i_wire (x_i n)) (Sst f (fst x)) (snd x) (Sst f (fst x')) (snd x')).
  { destruct x as [q l], x' as [q' l']. cbn [fst snd] in *. refine (hdo_one _ _ _ _ _ _ _ _ S _ Hc). intros a rq v why -> Ea Er. cbn [qputs] in O. unfold puts_of in O. cbn [fst] in O. rewrite Ea, Er in O. inversion_clear O as [|? ? X _]. exact X. }
  destruct H as (H1 & H2 & H3). eexists. split; [apply TProg, EHap; [exact H1|exact H2|exact H3]|]. cbn [t_e t_k]. split; [|split; reflexivity].
  split; [|exact (none_of _ Nn)|exact Us]. split; [|exact Dm]. destruct Sc as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. split; try assumption.
  - unfold At_hand, p_of in *. cbn [gof g_s h_s s_q s_f t_e] in *. rewrite Pg. exact S7.
  - unfold msgs in *. unfold p_of in *. cbn [gof g_s h_s s_q s_f t_e] in *. rewrite Lg. exact S8.
Qed.

(** ** The state from which both move: HAProxy has written the header section
    on, nginx has read it and called the handler, and nothing was generated *)
Definition head_n (s0 m0 : cst) (sn t : bool) (out : bytes) (wj w : bytes) (E : list tev) (k : ctl) : xst := X (I (NgxJoint.J (Some (HccEarlyWit.ob s0 true true sn true (start_in [] [] fresh0) (Some m0) [])) None out false (enc th) wj []) t w) E k [].
Lemma begin_at : exists f m0 s0, Erun2 (Est hd2 (Sst f (fst Y2)) (snd Y2) th (head_n s0 m0 false false [] [] [] [] c1)) /\ SCENE (gof unit (Est hd2 (Sst f (fst Y2)) (snd Y2) th (head_n s0 m0 false false [] [] [] [] c1))) /\
  (forall q, had (Sst f q) = hd2) /\ (exists c, c_ph s0 = IVNgxCaller.PLen c /\ BSC.l_rest c = 5%Z) /\ Asks100 s0 /\ Meth s0 m_post /\ NgxPartial.Counted s0 /\ NgxLife.scan s0 <> None.
Proof.
  destruct exp_parts as (trA & wA & wB & y1 & y2 & wC & RA & VA & GA & SA & CA & DA & HA & FA & _).
  destruct life_a as (h & k & rq & lh & trn & rk & M1 & Gm & Kr & Rk & Gn & An & Xt & ((c & Pc & Rc & Ct & Sc) & St0) & s1 & M2 & _ & d & Hd & Md). cbv zeta in *.
  destruct head_v as (H1 & H2 & H3 & (Yi & _ & Ys)). destruct at_v as ((N1 & N2 & N3 & N4 & N5) & _).
  set (m0 := IVNgxCaller.St (IVNgxCaller.PClose h k) rq lh trn) in *. set (s0 := IVNgxCaller.St (IVNgxCaller.body_of rq h k) (with_keep rq rk) lh (trn ++ [CaClose])) in *.
  set (f0 := front0 unit (begin unit Q1 false hd2)). set (f := Fr unit (f_from unit f0) (f_kept unit f0) (f_now unit f0) ([] ++ trA) (LOut, wA)).
  assert (Hf : forall q, had (Sst f q) = hd2) by (intros q; unfold f; rewrite (had_more _ _ _ [] trA _ (LOut, begin unit Q1 false hd2)), VA, app_nil_r; vm_compute; reflexivity).
  assert (Hc : starts (had (Sst f q0)) hd2) by (rewrite Hf; apply starts_refl).
  assert (C1 : Hchain hd2 [] (Sst f0 (fst (q0, l0))) (snd (q0, l0)) (Sst f (fst Y2)) (snd Y2)).
  { refine (chain_app _ _ _ _ _ _ _ _ (HCS _ _ _ _ _ _ _ _ (star_chain hd2 f0 [] q0 l0 trA (LOut, wA) N1 RA (starts_refl _) _) _) (hgo_pair hd2 f [] Y1 cC Y2 H2 H3 Hc)).
    - change (starts (had (Sst f q0)) hd2). exact Hc.
    - rewrite H1. change (Hone hd2 [] (Sst f (fst (q0, l0))) (snd (q0, l0)) (Sst f (fst (hread (q0, l0) 3 h_part))) (snd (hread (q0, l0) 3 h_part))). apply read_one; auto. apply starts_refl. }
  assert (Mt : Meth s0 m_post).
  { rewrite <- Md. refine (body_meth _ _ _ _ _ M2 (held_meth _ _ Hd)). exact (enters Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep m0 s0 h k eq_refl (SClose Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep h k rq rk lh trn Kr)). }
  pose proof (to_handler true [] None false [] [] [] [] [] h k rq lh trn rk [] (enc th) c (BFirst IRw [] SI.new_request fresh0 [] eq_refl ltac:(repeat split)) M1 Gm Kr Rk Pc) as S2.
  exists f, m0, s0. split; [|split; [|split; [exact Hf|split; [eauto|auto]]]].
  - eapply go_run; [apply EG0|].
    refine (go_app _ _ _ (go_app _ _ _ (go_chain hd2 _ _ _ _ [] x0 C1) (go_net _ _ _ [] _ th _)) (go_ngx _ _ _ _ _ _ S2 _ _)).
    + unfold sent_of, p_of. cbn [s_q]. unfold sent in Ys. rewrite Ys. apply starts_b_of, starts_refl.
    + exists []. rewrite app_nil_r. reflexivity.
    + apply reads_all; [exists []; rewrite app_nil_r; reflexivity|reflexivity].
  - apply (scene_at hd2 f (fst Y2) (snd Y2) th _ [t_exp]).
    + exists (bd ++ hd2 ++ bd). reflexivity.
    + left. reflexivity.
    + exact FA.
    + left. exact GA.
    + right. auto.
    + Local Transparent Y2. vm_compute. reflexivity. Local Opaque Y2.
    + exact short1.
    + intros o Eo _. injection Eo as <-. exact (conj Sc Ct).
Qed.
(** ** nginx answers: 100 (Continue) first, then the final response *)
Section NGX.
Variables (m0 s0 : cst).
Hypotheses (Pc : exists c, c_ph s0 = IVNgxCaller.PLen c /\ BSC.l_rest c = 5%Z) (An : Asks100 s0) (Mt : Meth s0 m_post).
Local Abbreviation hn := (head_n s0 m0).
Definition k1 : ctl := with_call c1 (Inside Discarded).
Definition k2 : ctl := again_drop k1.
Definition T0 : tev := Tev 0 false s100.
Lemma call_s : Xs (hn false false [] [] [] [] c1) (hn false false [] [] [] [] k1).
Proof. apply (XCall _ _ _ _ _ _ _ _ _ _ _ true (x_i (hn false false [] [] [] [] c1)) [] c1 [] Discarded); reflexivity. Qed.
Lemma cont_s : Xs (hn false false [] [] [] [] k1) (hn false true [] [] s100 [T0] k1).
Proof.
  refine (XStay _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ k1 [] (I1Hundred Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 (i_j (x_i (hn false false [] [] [] [] c1))) [] _ [] eq_refl eq_refl eq_refl eq_refl An) eq_refl _). do 2 eexists. repeat split.
Qed.
Lemma wait_s : Xs (hn false true [] [] s100 [T0] k1) (hn false true [] [] s100 [T0] k2).
Proof. destruct Pc as (c & P & Rc). eapply (XDropAgain _ _ _ _ _ _ _ _ _ _ _ true (x_i (hn false true [] [] s100 [T0] k1))); [reflexivity|unfold to_come; cbn [HccEarlyWit.ob o_req]; rewrite P, Rc; reflexivity|reflexivity]. Qed.
Lemma made_s : Xs (hn false true [] [] s100 [T0] k2) (hn true true HccFeedWit.fin1 [] s100 EA k2).
Proof.
  destruct head_len as (Tx & Nn).
  pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ true s100 [] [T0] (EHead _ _ _ _ _ _ _ _ _ _ 7 s0 true (start_in [] [] fresh0) (Some m0) [] None [] (enc th) [] [] HccFeedWit.fin1 [] m_post (rep true) Mt (rep_ok true) eq_refl ltac:(rewrite app_nil_r; symmetry; exact Tx) Nn) (eq_sym (app_nil_r _))) as Y.
  unfold head_of in Y. cbn [j_cur j_lives j_out o_left o_sent o_rest negb andb length skipn app now] in Y. rewrite ?app_nil_r in Y.
  refine (XStay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k2 [] Y eq_refl _). do 2 eexists. repeat split.
Qed.
Lemma out_s : Xs (hn true true HccFeedWit.fin1 [] s100 EA k2) (hn true true [] HccFeedWit.fin1 (s100 ++ HccFeedWit.fin1) EA k2).
Proof.
  destruct head_len as (Tx & Nn).
  pose proof (JSend Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] (Some (HccEarlyWit.ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None HccFeedWit.fin1 [] (enc th) [] [] Nn) as Y0. rewrite app_nil_r in Y0.
  pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ true s100 HccFeedWit.fin1 EA (EBase _ _ _ _ _ _ _ _ _ _ _ _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ Y0)) eq_refl) as Y.
  unfold head_of in Y. cbn [j_cur HccEarlyWit.ob o_sent negb andb app] in Y. rewrite ?app_nil_r in Y.
  refine (XStay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k2 [] Y eq_refl _). do 2 eexists. repeat split.
Qed.
Lemma fin_s : Xs (hn true true [] HccFeedWit.fin1 (s100 ++ HccFeedWit.fin1) EA k2) (hn true true [] HccFeedWit.fin1 i2 EA kA).
Proof. eapply (XFinResp _ _ _ _ _ _ _ _ _ _ _ true (x_i (hn true true [] HccFeedWit.fin1 (s100 ++ HccFeedWit.fin1) EA k2)) _ k2 []); try reflexivity; discriminate. Qed.
(** Then a read of the body fails, and nginx closes. *)
Lemma gone_s : Xs (hn true true [] HccFeedWit.fin1 i2 EA kA) (hn true true [] HccFeedWit.fin1 i2 EA (gone kA)).
Proof. apply (XGone _ _ _ _ _ _ _ _ _ _ _ true (x_i (hn true true [] HccFeedWit.fin1 i2 EA kA)) EA kA []); [reflexivity|split; [split; reflexivity|right; left; reflexivity]]. Qed.
Lemma drop_s : Xs (hn true true [] HccFeedWit.fin1 i2 EA (gone kA)) (hn true true [] HccFeedWit.fin1 i2 EA (final (gone kA) false false)).
Proof. exact (XFinDrop _ _ _ _ _ _ _ _ _ _ _ true (x_i (hn true true [] HccFeedWit.fin1 i2 EA kA)) EA (gone kA) [] eq_refl eq_refl eq_refl). Qed.
Lemma shut_s : Xs (hn true true [] HccFeedWit.fin1 i2 EA (final (gone kA) false false)) (nC m0 s0).
Proof.
  exact (XShut _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ (final (gone kA) false false) [] (one_quiet _ _ true i2 EA (JClose _ _ _ _ _ _ _ _ _ (Some (HccEarlyWit.ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None [] (enc th) HccFeedWit.fin1 []) eq_refl eq_refl) eq_refl).
Qed.
End NGX.
(** ** The run *)
Definition cs6 : list qcmd := cD ++ cF.
Definition M (k : nat) : qst * lst := get (hgo i2 Y2 (firstn k cs6)).
Local Transparent Y2.
Lemma m_steps : hdo i2 Y2 (QP (MRecv s100)) = Some (M 1) /\ hdo i2 (M 1) Q100 = Some (M 2) /\ hdo i2 (M 2) QW = Some (M 3) /\ hdo i2 (M 3) (QP (MRecv HccFeedWit.fin1)) = Some (M 4) /\ hdo i2 (M 4) (QP MResp) = Some (M 5) /\ hdo i2 (M 5) (QP MPut) = Some (M 6).
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma m_puts : Forall Out_ok (qputs Y2 [QP (MRecv s100)]) /\ Forall Out_ok (qputs (M 1) [Q100]) /\ Forall Out_ok (qputs (M 2) [QW]) /\ Forall Out_ok (qputs (M 3) [QP (MRecv HccFeedWit.fin1)]) /\ Forall Out_ok (qputs (M 4) [QP MResp]) /\ Forall Out_ok (qputs (M 5) [QP MPut]).
Proof.
  repeat match goal with |- _ /\ _ => split end; try (match goal with |- Forall _ ?x => assert (X : x = []) by (vm_compute; reflexivity); rewrite X end; constructor).
  assert (X : qputs (M 5) [QP MPut] = [value_of m_post (rep true)]) by (vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor].
Qed.
Definition logs_of (x : qst * lst) := HB.b_log (p_back (q_p (fst x))).
Lemma m_logs : forallb (fun y => match snd y with Some _ => true | None => false end) (l_W (snd (M 1)) ++ l_W (snd (M 2)) ++ l_W (snd (M 3)) ++ l_W (snd (M 4)) ++ l_W (snd (M 5)) ++ l_W (snd (M 6))) = true. Proof. vm_compute. reflexivity. Qed.
Lemma m_same : logs_of (M 1) = logs_of Y2 /\ logs_of (M 2) = logs_of Y2 /\ logs_of (M 3) = logs_of Y2 /\ logs_of (M 4) = logs_of Y2 /\ logs_of (M 5) = logs_of Y2 /\ logs_of (M 6) = logs_of Y2.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Definition got_of (x : qst * lst) := p_got (q_p (fst x)).
Lemma m_got : got_of (M 1) = got_of Y2 /\ got_of (M 2) = got_of Y2 /\ got_of (M 3) = got_of Y2 /\ got_of (M 4) = got_of Y2 /\ got_of (M 5) = got_of Y2 /\ got_of (M 6) = got_of Y2.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
(** Before; when the 100 has come; at the end. *)
Lemma m_at0 : p_in (q_p (fst Y2)) = [] /\ p_pos (q_p (fst Y2)) = 0 /\ l_R (snd Y2) = [] /\ l_W (snd Y2) = [] /\ sent Y2 = th /\ map (whole_text bd) (logs_of Y2) = [t_exp]. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma m_at1 : p_in (q_p (fst (M 1))) = s100 /\ p_pos (q_p (fst (M 1))) = 0 /\ l_R (snd (M 1)) = [] /\ l_W (snd (M 1)) = [] /\ sent (M 1) = th /\ reading (q_p (fst (M 1))) = Some m_post. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma m_at6 : p_in (q_p (fst (M 6))) = i2 /\ p_pos (q_p (fst (M 6))) = length i2 /\ length (l_R (snd (M 6))) = 2 /\ l_W (snd (M 6)) = W1 /\ sent (M 6) = th. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma m_open : p_fend (q_p (fst (M 6))) = false. Proof. vm_compute. reflexivity. Qed.
Lemma ten_open : done m_post (firstn 9 s100) = None /\ (done m_post (firstn 10 s100) = None /\ took m_post (firstn 10 s100) = Some 0) /\ length s100 = 25 /\ length i2 = 144. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Local Opaque Y2 M.

Local Abbreviation St2 f x n := (Est hd2 (Sst f (fst x)) (snd x) th n).
Theorem both_run : exists f m0 s0 t0 t1 tm t2 t3 a b,
  TRUN t0 /\ ENV2 t0 /\ t_k unit t0 = cli0 /\ t_e unit t0 = St2 f Y2 (head_n s0 m0 false false [] [] [] [] c1) /\
  (WAIT t0 t1 /\ t_k unit t1 = cli0 /\ t_e unit t1 = St2 f Y2 (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA kA)) /\
  (TSTEP t1 tm /\ ENV2 tm /\ t_k unit tm = cli0 /\ t_e unit tm = St2 f (M 1) (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA kA)) /\
  (WAIT tm t2 /\ t_k unit t2 = cli0 /\ t_e unit t2 = St2 f (M 6) (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA kA)) /\
  (TSTEP t2 a /\ ENV2 a /\ t_k unit a = cli0 /\ t_e unit a = St2 f (M 6) (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA (gone kA))) /\
  (TSTEP a b /\ ENV2 b /\ t_k unit b = cli0 /\ t_e unit b = St2 f (M 6) (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA (final (gone kA) false false))) /\
  (TSTEP b t3 /\ ENV2 t3 /\ t_k unit t3 = cli0 /\ t_e unit t3 = St2 f (M 6) (nC m0 s0)).
Proof.
  destruct begin_at as (f & m0 & s0 & Rn & Sc & Hf & Pc & An & Mt & Ct & Sn).
  assert (Gs : forall sn t out wj w E k, NgxPartial.Going (x_j (head_n s0 m0 sn t out wj w E k))) by (intros sn t out wj w E k o Eo _; injection Eo as <-; exact (conj Sn Ct)).
  assert (Gc : NgxPartial.Going (x_j (nC m0 s0))) by (intros o Eo _; injection Eo as <-; exact (conj Sn Ct)).
  assert (Zz : forall sn t out wj w E k, exists z, enc th = j_got (x_j (head_n s0 m0 sn t out wj w E k)) ++ z) by (intros; exists []; symmetry; apply app_nil_r).
  assert (Zc : exists z, enc th = j_got (x_j (nC m0 s0)) ++ z) by (exists []; symmetry; apply app_nil_r).
  assert (Hc : starts (had (Sst f q0)) hd2) by (rewrite Hf; apply starts_refl).
  destruct m_at0 as (_ & _ & _ & W0 & _). destruct (unread _ Rn ltac:(split; [exact Sc|exact exp_dom])) as (t0 & T0e & R0 & E0 & K0); [intros x I; cbn [h_l snd] in I; rewrite W0 in I; exact I|].
  destruct (ngx_on t0 _ _ _ _ _ _ E0 T0e (call_s m0 s0) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (u1 & X1 & E1 & T1 & K1).
  destruct (ngx_on u1 _ _ _ _ _ _ E1 T1 (cont_s m0 s0 An) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (u2 & X2 & E2 & T2' & K2).
  destruct (ngx_on u2 _ _ _ _ _ _ E2 T2' (wait_s m0 s0 Pc) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (u3 & X3 & E3 & T3 & K3).
  destruct (ngx_on u3 _ _ _ _ _ _ E3 T3 (made_s m0 s0 Mt) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (u4 & X4 & E4 & T4 & K4).
  destruct (ngx_on u4 _ _ _ _ _ _ E4 T4 (out_s m0 s0) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (u5 & X5 & E5' & T5 & K5).
  destruct (ngx_on u5 _ _ _ _ _ _ E5' T5 (fin_s m0 s0) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (t1 & X6 & E6 & T6 & K6).
  destruct m_steps as (A1 & A2 & A3 & A4 & A5 & A6). destruct m_puts as (O1 & O2 & O3 & O4 & O5 & O6). pose proof m_logs as Lg. rewrite !forallb_app in Lg. repeat rewrite andb_true_iff in Lg. destruct Lg as (L1 & L2 & L3 & L4 & L5 & L6).
  destruct m_same as (S1 & S2 & S3 & S4 & S5 & S6). destruct m_got as (G1 & G2 & G3 & G4 & G5 & G6).
  destruct (hap_on t1 hd2 f Y2 (M 1) _ _ _ E6 T6 A1 O1 Hc S1 G1 L1) as (tm & Y1' & F1 & V1 & N1).
  destruct (hap_on tm hd2 f (M 1) (M 2) _ _ _ F1 V1 A2 O2 Hc (eq_trans S2 (eq_sym S1)) (eq_trans G2 (eq_sym G1)) L2) as (v2 & Y2' & F2 & V2' & N2).
  destruct (hap_on v2 hd2 f (M 2) (M 3) _ _ _ F2 V2' A3 O3 Hc (eq_trans S3 (eq_sym S2)) (eq_trans G3 (eq_sym G2)) L3) as (v3 & Y3' & F3 & V3' & N3).
  destruct (hap_on v3 hd2 f (M 3) (M 4) _ _ _ F3 V3' A4 O4 Hc (eq_trans S4 (eq_sym S3)) (eq_trans G4 (eq_sym G3)) L4) as (v4 & Y4' & F4 & V4' & N4).
  destruct (hap_on v4 hd2 f (M 4) (M 5) _ _ _ F4 V4' A5 O5 Hc (eq_trans S5 (eq_sym S4)) (eq_trans G5 (eq_sym G4)) L5) as (v5 & Y5' & F5 & V5' & N5).
  destruct (hap_on v5 hd2 f (M 5) (M 6) _ _ _ F5 V5' A6 O6 Hc (eq_trans S6 (eq_sym S5)) (eq_trans G6 (eq_sym G5)) L6) as (t2 & Y6' & F6 & V6' & N6).
  destruct (ngx_on t2 _ _ _ _ _ _ F6 V6' (gone_s m0 s0) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (a & B1 & H1 & J1 & I1).
  destruct (ngx_on a _ _ _ _ _ _ H1 J1 (drop_s m0 s0) (Zz _ _ _ _ _ _ _) eq_refl (Gs _ _ _ _ _ _ _)) as (b & B2 & H2 & J2 & I2).
  destruct (ngx_on b _ _ _ _ _ _ H2 J2 (shut_s m0 s0) Zc eq_refl Gc) as (t3 & B3 & H3 & J3 & I3).
  rewrite K0 in K1. rewrite K1 in K2. rewrite K2 in K3. rewrite K3 in K4. rewrite K4 in K5. rewrite K5 in K6. rewrite K6 in N1. rewrite N1 in N2. rewrite N2 in N3. rewrite N3 in N4. rewrite N4 in N5. rewrite N5 in N6. rewrite N6 in I1. rewrite I1 in I2. rewrite I2 in I3.
  exists f, m0, s0, t0, t1, tm, t2, t3, a, b. do 4 (split; [assumption|]). split; [split; [|auto]|split; [auto|split; [split; [|auto]|auto 10]]].
  - repeat (first [apply DeltaTexts.W_here|eapply DeltaTexts.W_step; [|eassumption|assumption]]).
  - repeat (first [apply DeltaTexts.W_here|eapply DeltaTexts.W_step; [|eassumption|assumption]]).
Qed.
(** ** The executions of HF-X go on with it *)
Section Pairs.
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must) (Q1c : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).
Local Abbreviation Pr := (PAIR ck cd sd su).
Lemma stays_here t f x n : ENV2 t -> t_e unit t = St2 f x n -> logs_of x = logs_of Y2 -> DeltaUp.Stays unit QS t.
Proof.
  intros E Te Lg. apply stays_msg. intros o I. rewrite (otexts_bd t (fst x, snd x) (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E))) in I; [|rewrite Te; split; reflexivity].
  change (HB.b_log (p_back (q_p (fst (fst x, snd x))))) with (logs_of x) in I. rewrite Lg, (proj2 (proj2 (proj2 (proj2 (proj2 m_at0))))) in I. destruct I as [<-|[]]. reflexivity.
Qed.
Lemma leg f x x' n n' t t' gd gu : TRUN t -> ENV2 t -> Pr t gd gu -> WAIT t t' -> t_e unit t = St2 f x n -> t_e unit t' = St2 f x' n' -> t_k unit t' = cli0 -> t_k unit t = cli0 -> logs_of x' = logs_of Y2 ->
  j_lives (x_j n') = [] /\ j_lives (x_j n) = [] /\ NgxFate.working (x_j n') = NgxFate.working (x_j n) -> sent x = th /\ sent x' = th ->
  (x_e n' = x_e n \/ x_e n' = EA) -> (l_W (snd x') = l_W (snd x) \/ l_W (snd x') = W1) -> exists dd du, Pr t' (gd ++ dd) (gu ++ du).
Proof.
  intros R E P W Te Te' K0' K0 Lg (V1 & V2 & Wk) (Se & Se') Xe Wr.
  assert (St' : DeltaUp.Stays unit QS t') by (destruct (DeltaTexts.wait_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R E W) as (_ & E'); exact (stays_here t' f x' n' E' Te' Lg)).
  assert (Bf : DeltaBoth.Both_follow unit hd2 QS t t').
  { split; [exact St'| |].
    - split; rewrite ?Te, ?Te'; cbn [h_n h_s h_l].
      + intros _. unfold nj. cbn [h_n]. rewrite V1, V2. auto.
      + intros _. unfold sent_of, p_of. cbn [s_q]. unfold sent in Se, Se'. rewrite Se, Se'. reflexivity.
      + intros te L Em Fe _. exfalso. destruct Xe as [Q|Q]; rewrite Q in *; [lia|]. injection Em as <-. discriminate Fe.
    - split; rewrite ?Te, ?Te'; cbn [h_c h_s h_l].
      + intros _. unfold DeltaDown.down_count. rewrite Te, Te'. split; reflexivity.
      + intros _. reflexivity.
      + intros y L Em Fe _. exfalso. destruct Wr as [Q|Q]; rewrite Q in *; [lia|]. injection Em as <-. discriminate Fe. }
  destruct (DeltaBoth.two_on unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS cxh HapStops.cf_stops rstrict ck cd sd su P1 P2 Lv Q1c Q2 Lw t t' gd gu R E P W Bf) as (dd & du & P' & _). eauto.
Qed.

(** nginx makes and writes its two responses; HAProxy reads and relays them;
    a read fails in nginx and it closes.  The body of the request is with the
    client all the time, so no state is at rest.  One pair of executions goes
    on through all of it, and at the end the two events of closing fit. *)
Theorem both_move : exists t0 t1 tm t2 t3 gd gu, TRUN t0 /\ ENV2 t0 /\ Pr t0 gd gu /\ gens (erase gu) = [] /\ gens (erase gd) = [] /\
  (forall t, In t [t0; t1; tm; t2; t3] -> h_c unit (t_e unit t) = hd2 /\ j_lives (x_j (h_n unit (t_e unit t))) = [] /\ NgxFate.working (x_j (h_n unit (t_e unit t))) = true) /\
  (WAIT t0 t1 /\ h_s unit (t_e unit t1) = h_s unit (t_e unit t0) /\ i_wire (x_i (h_n unit (t_e unit t1))) = i2) /\                                 (* nginx *)
  (WAIT t1 tm /\ WAIT tm t2 /\ h_n unit (t_e unit t2) = h_n unit (t_e unit t1) /\ length (l_R (h_l unit (t_e unit t2))) = 2 /\ length (wrote t2) = 2) /\     (* HAProxy *)
  (WAIT t2 t3 /\ h_s unit (t_e unit t3) = h_s unit (t_e unit t2) /\ ~ Closed_w (h_n unit (t_e unit t2)) /\ Closed_w (h_n unit (t_e unit t3))) /\          (* nginx *)
  exists d1 u1 dm um d2 u2 d3 u3, Pr t1 (gd ++ d1) (gu ++ u1) /\ Pr tm ((gd ++ d1) ++ dm) ((gu ++ u1) ++ um) /\ Pr t2 (((gd ++ d1) ++ dm) ++ d2) (((gu ++ u1) ++ um) ++ u2) /\
    Pr t3 ((((gd ++ d1) ++ dm) ++ d2) ++ d3) ((((gu ++ u1) ++ um) ++ u2) ++ u3) /\
    exists b, XRun cd su ((erase ((((gu ++ u1) ++ um) ++ u2) ++ u3) ++ [XsShut]) ++ [XcEnd EFin]) b.
Proof.
  destruct both_run as (f & m0 & s0 & t0 & t1 & tm & t2 & t3 & a & b & R0 & E0 & K0 & T0' & (W01 & K1 & T1) & (S1 & Em & Km & Tm) & (Wm2 & K2 & T2') & (Sa & Ea & Ka & Ta) & (Sb & Eb & Kb & Tb) & (Sc & E3 & K3 & T3)).
  destruct (DeltaTexts.wait_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 E0 W01) as (R1 & E1).
  assert (W1m : WAIT t1 tm) by (eapply DeltaTexts.W_step; [apply DeltaTexts.W_here|exact S1|exact Em]). destruct (DeltaTexts.wait_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 E1 W1m) as (Rm & _).
  destruct (DeltaTexts.wait_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rm Em Wm2) as (R2 & E2).
  assert (W23 : WAIT t2 t3) by (eapply DeltaTexts.W_step; [eapply DeltaTexts.W_step; [eapply DeltaTexts.W_step; [apply DeltaTexts.W_here|exact Sa|exact Ea]|exact Sb|exact Eb]|exact Sc|exact E3]).
  pose proof (TRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R2 Sa) Sb) Sc) as R3.
  destruct m_same as (L1 & _ & _ & _ & _ & L6). destruct m_at0 as (_ & _ & _ & W0 & Se0 & Lt0). destruct m_at1 as (_ & _ & _ & Wr1 & Se1 & _). destruct m_at6 as (I6 & _ & Lr6 & W6 & Se6).
  pose proof (stays_here t0 _ _ _ E0 T0' eq_refl) as St0.
  destruct (DeltaBoth.two_start unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS cxh HapStops.cf_stops rstrict ck cd sd su P1 P2 Lv Q1c Q2 Lw t0 R0 E0 St0) as (gd & gu & P0).
  destruct (leg f Y2 Y2 _ _ t0 t1 gd gu R0 E0 P0 W01 T0' T1 K1 K0 eq_refl ltac:(repeat split) ltac:(auto) ltac:(right; reflexivity) ltac:(left; reflexivity)) as (d1 & u1 & P1').
  destruct (leg f Y2 (M 1) _ _ t1 tm _ _ R1 E1 P1' W1m T1 Tm Km K1 L1 ltac:(repeat split) ltac:(auto) ltac:(left; reflexivity) ltac:(left; congruence)) as (dm & um & Pm).
  destruct (leg f (M 1) (M 6) _ _ tm t2 _ _ Rm Em Pm Wm2 Tm T2' K2 Km L6 ltac:(repeat split) ltac:(auto) ltac:(left; reflexivity) ltac:(right; exact W6)) as (d2 & u2 & P2').
  destruct (leg f (M 6) (M 6) _ _ t2 t3 _ _ R2 E2 P2' W23 T2' T3 K3 K2 L6 ltac:(repeat split) ltac:(auto) ltac:(left; reflexivity) ltac:(left; reflexivity)) as (d3 & u3 & P3').
  exists t0, t1, tm, t2, t3, gd, gu. do 3 (split; [assumption|]). pose proof P0 as [Pd Pu].
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - assert (Q : length (gens (erase gu)) = 0).
    { edestruct (DeltaUp.up_shows unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok) as (? & ? & ? & _ & _ & _ & _ & _ & _ & Q & _); [..|exact R0|exact E0|exact Pu|]; try eassumption; try exact ok1; try exact asks_same; try exact NgxHFWitness.calls; try (exact (fun i X => X)); try (exact (fun x X => False_ind _ X)).
      apply (f_equal (@length _)) in Q. rewrite !length_map, T0' in Q. exact Q. }
    destruct (gens (erase gu)); [reflexivity|discriminate Q].
  - assert (Q : length (gens (erase gd)) = 0).
    { edestruct (DeltaDown.down_shows unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok) as (? & ? & ? & _ & _ & _ & _ & _ & _ & Q & _); [..|exact R0|exact E0|exact Pd|]; try eassumption; try exact ok1; try exact asks_same; try exact NgxHFWitness.calls; try exact HapStops.cf_stops; try (exact (fun i X => X)); try (exact (fun x X => False_ind _ X)).
      apply (f_equal (@length _)) in Q. rewrite !length_map, T0' in Q. cbn [h_l] in Q. rewrite W0 in Q. exact Q. }
    destruct (gens (erase gd)); [reflexivity|discriminate Q].
  - intros t [<-|[<-|[<-|[<-|[<-|[]]]]]]; rewrite ?T0', ?T1, ?Tm, ?T2', ?T3; repeat split.
  - split; [exact W01|]. rewrite T0', T1. split; reflexivity.
  - split; [exact W1m|]. split; [exact Wm2|]. rewrite T1, T2'. cbn [h_l h_n]. rewrite Lr6, W6. repeat split.
  - split; [exact W23|]. rewrite T2', T3. split; [reflexivity|]. split; [intros [X|X]; discriminate X|right; reflexivity].
  - exists d1, u1, dm, um, d2, u2, d3, u3. do 4 (split; [assumption|]). pose proof P3' as [_ Pu3].
    edestruct refine_run as (p & Rp & Ep); [exact R3|]. subst t3.
    assert (Cw : Closed_w (h_n unit (t_e unit (pl_t unit p)))) by (rewrite T3; right; reflexivity).
    assert (Rq : exists q, plrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS q /\ pl_t unit q = pl_t unit p /\ pl_eof unit q = true).
    { destruct p as [t up eof out sh cl ce]. cbn [pl_t] in *. destruct eof; [eexists; split; [exact Rp|split; reflexivity]|]. exists (Pl unit t up true out sh cl ce). split; [|split; reflexivity]. eapply PLS; [exact Rp|]. apply PEof; [exact Cw|]. rewrite T3. unfold p_of. cbn [h_s s_q]. rewrite I6. reflexivity. }
    destruct Rq as (q & Rq & Eq & Oq). rewrite <- Eq in *.
    edestruct (DeltaReply.up_shut unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok) as (b0 & _ & _ & X); [..|exact Rq|exact E3|exact Pu3|exact Cw|exact (X Oq)]; try eassumption; try exact ok1; try exact asks_same; try exact NgxHFWitness.calls; try exact HapStops.cf_stops; try (exact (fun i X => X)); try (exact (fun x X => False_ind _ X)).
Qed.
End Pairs.

(** ** Places and moments that differ *)
Local Abbreviation PLRUN := (plrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation PSTEP := (pstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation AHEAD := (Ahead unit rstrict QS).
Local Abbreviation prg t := (p_of unit (h_s unit (t_e unit t))).
Lemma ahead_w p : PLRUN p -> AHEAD p.
Proof. intros R. eapply ahead. exact R. Qed.
(** A step that takes nothing, with the fields as they are. *)
Lemma carry p t' : PLRUN p -> TSTEP (pl_t unit p) t' -> p_pos (prg t') = p_pos (prg (pl_t unit p)) -> t_k unit t' = t_k unit (pl_t unit p) ->
  exists p', PLRUN p' /\ pl_t unit p' = t' /\ pl_up unit p' = pl_up unit p /\ pl_eof unit p' = pl_eof unit p /\ pl_shut unit p' = pl_shut unit p.
Proof.
  intros R S E1 E2. pose proof (ah_out _ _ _ _ (ahead_w p R)) as (L & _). destruct p as [t up eof out sh cl ce]. cbn [pl_t pl_up pl_eof pl_out pl_shut] in *. eexists. split; [|split; [|split; [|split]]].
  - eapply PLS; [exact R|]. apply PStep; [exact S|rewrite E1; lia|rewrite E2; lia|rewrite E2; exact L].
  - reflexivity.
  - cbn [pl_up]. rewrite E1. lia.
  - reflexivity.
  - reflexivity.
Qed.
(** Of the 100 (Continue), 25 octets have come and 10 were looked at; none is
    consumed and no end is seen.  144 octets are written. *)
Theorem places_apart : exists p, PLRUN p /\ ENV2 (pl_t unit p) /\ reading (prg (pl_t unit p)) = Some m_post /\
  p_pos (prg (pl_t unit p)) = 0 /\ pl_up unit p = 10 /\ length (p_in (prg (pl_t unit p))) = 25 /\ length (i_wire (x_i (h_n unit (t_e unit (pl_t unit p))))) = 144 /\ done m_post (firstn (pl_up unit p) (waits (prg (pl_t unit p)))) = None /\
  took m_post (firstn (pl_up unit p) (waits (prg (pl_t unit p)))) = Some 0.
Proof.
  destruct both_run as (f & m0 & s0 & t0 & t1 & tm & t2 & t3 & a & b & R0 & E0 & _ & _ & (W1' & K1 & T1) & (S1 & Em & Km & Tm) & _). destruct (DeltaTexts.wait_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 E0 W1') as (R1 & _).
  edestruct refine_run as (p & Rp & Ep); [exact R1|]. subst t1.
  destruct m_at0 as (I0 & P0 & _). destruct m_at1 as (I1 & Ps1 & _ & _ & _ & Rd). destruct ten_open as (D9 & D10 & L25 & L144).
  assert (U0 : pl_up unit p = 0). { pose proof (ah_up _ _ _ _ (ahead_w p Rp)) as Q. rewrite T1 in Q. unfold waits, p_of in Q. cbn [h_s s_q] in Q. rewrite I0, P0 in Q. cbn in Q. lia. }
  destruct (carry p tm Rp S1) as (p' & Rp' & Ep' & Up' & _); [rewrite T1, Tm; unfold p_of; cbn [h_s s_q]; congruence|congruence|]. subst tm. rewrite U0 in Up'.
  destruct p' as [t up eof out sh cl ce]. cbn [pl_t pl_up] in *. subst up. exists (Pl unit t 10 eof out sh cl ce). cbn [pl_t pl_up].
  assert (Wt : waits (prg t) = s100) by (rewrite Tm; unfold waits, p_of; cbn [h_s s_q]; rewrite I1, Ps1; reflexivity). assert (Rd' : reading (prg t) = Some m_post) by (rewrite Tm; exact Rd).
  split; [eapply PLS; [exact Rp'|]; apply (PLook) with (m := m_post); [exact Rd'|rewrite Wt, L25; lia|rewrite Wt; exact D9]|]. split; [exact Em|]. split; [exact Rd'|].
  split; [rewrite Tm; exact Ps1|]. split; [reflexivity|]. split; [rewrite Tm; unfold p_of; cbn [h_s s_q]; rewrite I1; exact L25|]. split; [rewrite Tm; exact L144|]. rewrite Wt. exact D10.
Qed.
(** nginx closed, though its response had not said so: at first HAProxy does
    not know, then it does, and the client connection is open. *)
Theorem moments_apart : exists p p', PLRUN p /\ PSTEP p p' /\ pl_t unit p' = pl_t unit p /\ ENV2 (pl_t unit p) /\ Closed_w (h_n unit (t_e unit (pl_t unit p))) /\
  pl_eof unit p = false /\ pl_eof unit p' = true /\ pl_shut unit p' = false /\ (forall te, In te (x_e (h_n unit (t_e unit (pl_t unit p)))) -> t_fin te = true -> t_txt te = ngx_text m_post (rep true)) /\ nr_keep (rep true) = true.
Proof.
  destruct both_run as (f & m0 & s0 & t0 & t1 & tm & t2 & t3 & a & b & R0 & E0 & _ & _ & (W1' & K1 & T1) & (S1 & Em & Km & Tm) & (W2 & K2 & T2') & (Sa & _ & Ka & Ta) & (Sb & _ & Kb & Tb) & (Sc & E3 & K3 & T3)).
  destruct (DeltaTexts.wait_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 E0 W1') as (R1 & _). pose proof (TRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 S1) as Rm. destruct (DeltaTexts.wait_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rm Em W2) as (R2 & _).
  edestruct refine_run as (p & Rp & Ep); [exact R2|]. subst t2. pose proof (ahead_w p Rp) as A.
  assert (Eo : pl_eof unit p = false) by (destruct (pl_eof unit p) eqn:Q; [|reflexivity]; destruct (ah_eof _ _ _ _ A Q) as ([X|X] & _); rewrite T2' in X; discriminate X).
  pose proof m_open as Fe.
  assert (Sh : pl_shut unit p = false) by (destruct (pl_shut unit p) eqn:Q; [|reflexivity]; destruct (ah_shut _ _ _ _ A Q) as (X & _); rewrite T2' in X; unfold p_of in X; cbn [h_s s_q] in X; rewrite Fe in X; discriminate X).
  destruct (carry p a Rp Sa) as (q1 & Rq1 & Eq1 & _ & O1 & H1); [rewrite T2', Ta; reflexivity|congruence|]. subst a.
  destruct (carry q1 b Rq1 Sb) as (q2 & Rq2 & Eq2 & _ & O2 & H2); [rewrite Ta, Tb; reflexivity|congruence|]. subst b.
  destruct (carry q2 t3 Rq2 Sc) as (q3 & Rq3 & Eq3 & _ & O3 & H3); [rewrite Tb, T3; reflexivity|congruence|]. subst t3.
  destruct q3 as [t up eof out sh cl ce]. cbn [pl_t pl_eof pl_shut] in *. assert (eof = false) as -> by congruence. assert (sh = false) as -> by congruence. destruct m_at6 as (I6 & _).
  assert (Cw : Closed_w (h_n unit (t_e unit t))) by (rewrite T3; right; reflexivity).
  exists (Pl unit t up false out false cl ce), (Pl unit t up true out false cl ce). cbn [pl_t pl_eof pl_shut]. split; [exact Rq3|]. split; [apply PEof; [exact Cw|rewrite T3; unfold p_of; cbn [h_s s_q]; rewrite I6; reflexivity]|].
  do 6 (split; [first [reflexivity|assumption]|]). split; [|reflexivity]. intros te I Ft. rewrite T3 in I. destruct I as [<-|[<-|[]]]; [discriminate Ft|]. symmetry. exact (proj1 head_len).
Qed.
