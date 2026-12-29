(** * IV989 (file DeltaFlowWit): the two ways of [DeltaStreamWit], as joint
      executions

    The state is that of [DeltaStreamWit.half_way]: HAProxy has passed on
    the head and the first of two octets of content, and the last octet is
    not sent by nginx yet.

    - [two_histories]: two histories in the domain of [DeltaFlowJoint] that
      are the same up to there (moments 0 to 4).  In one nginx sends the last
      octet, HAProxy passes it on and reads the response whole; in the other
      nginx closes, and HAProxy gives the response up.
    - [joint_two_ways]: a joint execution [J] up to there goes on to both.
      In [J] the response is open, with one octet of content.  What HAProxy
      made it from and when is there already, and is the same in both.  In
      the first way the last octet is generated and the response finished
      before all of it is sent; in the second it is given up, the client
      sees the end, and has what it had.

    [DeltaStream.no_follower] stays as it is: it is about executions of HF-X,
    in which a response is generated at once.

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
From FvHttp Require Import HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require DeltaDuo DeltaSent DeltaJoint DeltaJointWit.
From IVDelta Require Import DeltaStreamWit DeltaFlow DeltaFlowOn DeltaFlowJoint.
Local Ltac facts := first [eassumption|exact cf_ok|exact cf_quiet|exact cf_init|exact cf_reads|exact cap_ok|exact ok1|exact asks_same|exact NgxHFWitness.calls|exact HapStops.cf_stops|exact (fun i X => X)|exact (fun x X => False_ind _ X)].
Local Abbreviation cp k := (Cur m_post hh true 3 k).
Local Abbreviation Str := (Str unit).
Local Abbreviation the := (text unit).
Local Abbreviation at_t s := (pl_t unit (st_p unit s)).
Local Abbreviation SFOL := (DeltaFlowOn.SFol unit hd2 QS).
Local Abbreviation UFOL := (DeltaSent.UFol unit QS).
Local Abbreviation SDOM := (SDom unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] QS cxh rstrict).

(** ** HAProxy reads the response whole and writes it *)
Definition NR : qst * lst := get (hdo i2 NF (QP MResp)).
Definition NP : qst * lst := get (hdo i2 NR (QP MPut)).
Local Transparent Y2.
Lemma r_steps : hdo i2 NF (QP MResp) = Some NR /\ hdo i2 NR (QP MPut) = Some NP. Proof. split; vm_compute; reflexivity. Qed.
Lemma r_puts : Forall Out_ok (qputs NF [QP MResp]) /\ Forall Out_ok (qputs NR [QP MPut]).
Proof.
  split; [assert (X : qputs NF [QP MResp] = []) by (vm_compute; reflexivity); rewrite X; constructor|].
  assert (X : qputs NR [QP MPut] = [value_of m_post (rep true)]) by (vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor].
Qed.
Lemma r_logs : forallb (fun y => match snd y with Some _ => true | None => false end) (l_W (snd NR)) = true /\ forallb (fun y => match snd y with Some _ => true | None => false end) (l_W (snd NP)) = true. Proof. split; vm_compute; reflexivity. Qed.
Lemma r_same : logs_of NR = logs_of NF /\ logs_of NP = logs_of NR /\ got_of NR = got_of NF /\ got_of NP = got_of NR. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma r_at : p_pos (at_ NF) = 25 /\ p_pos (at_ NR) = 144 /\ p_pos (at_ NP) = 144 /\ p_out (at_ NR) = p_out (at_ NF) /\ p_out (at_ NP) = p_out (at_ NF) ++ part true hh HccFeedWit.fin1 2 /\ p_in (at_ NP) = p_in (at_ NF) /\ length (p_out (at_ NP)) = 120.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma r_read : (exists e, l_R (snd NP) = l_R (snd NF) ++ [e] /\ ev_fin e = true) /\ (exists e, l_W (snd NP) = l_W (snd NF) ++ [(e, Some (length (l_R (snd NF))))] /\ ev_fin e = true).
Proof. split; eexists; (split; [vm_compute; reflexivity|reflexivity]). Qed.
Lemma sent_all : sent (N 4) = sent Y2 /\ sent NF = sent Y2 /\ sent NR = sent Y2 /\ sent NP = sent Y2. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma t1_is : T1 = 119. Proof. vm_compute. reflexivity. Qed.
Lemma no_all : length (finals (evs (l_W (snd (N 4))))) = 0 /\ length (finals (evs (l_W (snd NF)))) = 0. Proof. split; vm_compute; reflexivity. Qed.
Lemma n_logs : length (l_W (snd (N 4))) = 1 /\ length (l_R (snd (N 4))) = 1. Proof. split; vm_compute; reflexivity. Qed.
Lemma hi_is : content hh f1 = [x68] /\ content hh HccFeedWit.fin1 = [x68; x69]. Proof. split; vm_compute; reflexivity. Qed.
Local Opaque Y2 N NF NR NP.

(** ** No request is whole, so that the domain asks nothing of a step *)
Definition Calm (f : HapFeed.front unit) (w : bool) (t : two_st unit) : Prop := exists x n, t_e unit t = St2 f x n /\ sent x = sent Y2 /\ logs_of x = logs_of Y2 /\ j_lives (x_j n) = [] /\ NgxFate.working (x_j n) = w.
Lemma calm_step f w s s' : TRUN (at_t s) -> ENV2 (at_t s) -> ENV2 (at_t s') -> Calm f w (at_t s) -> Calm f w (at_t s') -> SFOL s s' /\ UFOL (st_p unit s) (st_p unit s').
Proof.
  intros R E E' (x & n & Te & Sx & Lx & Jn & Wn) (x' & n' & Te' & Sx' & Lx' & Jn' & Wn').
  assert (Z : DeltaDuo.u_done (DeltaDown.down_count unit hd2 (at_t s)) = 0) by exact (proj1 (DeltaJointWit.no_answer _ _ _ _ R E Te Jn)).
  assert (Dc : DeltaDuo.u_done (DeltaDown.down_count unit hd2 (at_t s')) = DeltaDuo.u_done (DeltaDown.down_count unit hd2 (at_t s)) /\ DeltaDuo.u_body (DeltaDown.down_count unit hd2 (at_t s')) = DeltaDuo.u_body (DeltaDown.down_count unit hd2 (at_t s))) by (unfold DeltaDown.down_count; rewrite Te, Te'; split; reflexivity).
  assert (Hc : h_c unit (t_e unit (at_t s')) = h_c unit (t_e unit (at_t s))) by (rewrite Te, Te'; reflexivity).
  assert (Sn : sent_of unit (h_s unit (t_e unit (at_t s'))) = sent_of unit (h_s unit (t_e unit (at_t s)))) by (rewrite Te, Te'; unfold sent_of, p_of; cbn [h_s s_q]; unfold sent in Sx, Sx'; congruence).
  assert (Lv : j_lives (nj unit (t_e unit (at_t s'))) = [] /\ j_lives (nj unit (t_e unit (at_t s))) = [] /\ NgxFate.working (nj unit (t_e unit (at_t s'))) = NgxFate.working (nj unit (t_e unit (at_t s)))) by (unfold nj; rewrite Te, Te'; cbn [h_n]; repeat split; congruence). destruct Lv as (L1 & L2 & L3).
  split; split; auto.
  - intros _. rewrite Hc. reflexivity.
  - intros y _ _ _ Q. rewrite (proj1 Dc), Z in Q. lia.
  - left. rewrite Hc. reflexivity.
  - exact (stays_here (at_t s') _ _ _ E' Te' Lx').
  - split; [intros _; rewrite L1, L2; auto|intros _; rewrite Sn; reflexivity|intros te _ _ _ Q; rewrite L1 in Q; cbn in Q; lia].
  - intros _. left. rewrite Sn. reflexivity.
Qed.
Lemma list_dom f w l d : 0 < length l -> (exists p, PLRUN p /\ nth 0 l d = Whole unit p) ->
  (forall k, S k < length l -> FSTEP (nth k l d) (nth (S k) l d) /\ WAIT (at_t (nth k l d)) (at_t (nth (S k) l d))) ->
  (forall k, k < length l -> ENV2 (at_t (nth k l d)) /\ Calm f w (at_t (nth k l d))) -> SDOM (fun k => nth k l d) (pred (length l)).
Proof.
  intros L (p & Rp & E0) St Cm. assert (R : forall k, k < length l -> FRUN (nth k l d)) by (induction k as [|k IH]; intros Lk; [rewrite E0; eapply waits_too; exact Rp|eapply SRS; [apply IH; lia|exact (proj1 (St k Lk))]]).
  assert (X : forall k, S k < length l -> SFOL (nth k l d) (nth (S k) l d) /\ UFOL (st_p unit (nth k l d)) (st_p unit (nth (S k) l d))).
  { intros k Lk. eapply calm_step; [|exact (proj1 (Cm k ltac:(lia)))|exact (proj1 (Cm (S k) Lk))|exact (proj2 (Cm k ltac:(lia)))|exact (proj2 (Cm (S k) Lk))]. eapply forgets_run. eapply RplyStream.under. exact (R k ltac:(lia)). }
  split; [eauto|intros k Lk; exact (proj1 (St k ltac:(lia)))|exact (proj1 (Cm 0 L))|intros k Lk; exact (proj2 (St k ltac:(lia)))| |intros k Lk; exact (proj1 (X k ltac:(lia)))|intros k Lk; exact (proj2 (X k ltac:(lia)))].
  destruct (Cm 0 L) as (E & x & n & Te & _ & Lx & _). exact (stays_here _ _ _ _ E Te Lx).
Qed.

(** ** The two histories *)
Theorem two_histories : exists (hw hc : nat -> str unit), SDOM hw 10 /\ SDOM hc 9 /\ (forall k, k <= 4 -> hc k = hw k) /\
  (* half way *)
  (exists p f m0 s0, hw 4 = Str p (Some (cp 1)) T1 T1 Runs false false /\ hw 0 = Whole unit p /\ hw 1 = Str p (Some (cp 0)) 25 0 Runs false false /\ t_e unit (pl_t unit p) = St2 f (N 4) (head_n s0 m0 true true f2 f1 w1 EA k2)) /\
  begun unit (hw 4) = true /\ flat_map (fun i => marks_of unit (hw i) (hw (S i))) (seq 0 4) = [KStart 0; KMore [x68]] /\
  (* nginx sends the last octet *)
  flat_map (fun i => marks_of unit (hw i) (hw (S i))) (seq 0 9) = [KStart 0; KMore [x68]; KMore [x69]; KDone 0] /\ st_c unit (hw 9) = None /\ st_out unit (hw 9) = 119 /\ st_out unit (hw 10) = 120 /\ length (the (hw 9)) = 120 /\
  (* nginx closes *)
  flat_map (fun i => marks_of unit (hc i) (hc (S i))) (seq 0 9) = [KStart 0; KMore [x68]; KStop 0] /\ begun unit (hc 9) = true /\ st_got unit (hc 9) = 119 /\ st_c unit (hc 9) = Some (cp 1) /\ st_fate unit (hc 9) = Cut /\ st_shut unit (hc 9) = true /\ st_ceof unit (hc 9) = true /\
  (* the programs at the end of each way *)
  (exists p f n, hw 9 = Whole unit p /\ t_e unit (pl_t unit p) = St2 f NP n /\ pl_out unit p = 119 /\ t_k unit (pl_t unit p) = Cli (firstn 119 (p_out (at_ NP))) [] /\ pl_shut unit p = false /\ pl_ceof unit p = false) /\
  (exists p f n, hc 9 = Str p (Some (cp 1)) T1 T1 Cut true true /\ t_e unit (pl_t unit p) = St2 f (N 4) n).
Proof.
  destruct half_env as (f & m0 & s0 & p1 & t2 & t3 & tc & Rp & Tp & Kp & Up & Eo & Sh & Ce & Lo & (S2 & T2 & K2) & (S3 & T3 & K3) & (Sc & Tc & Kc) & (E1 & E2 & E3 & Ec) & Hc).
  destruct p1 as [t up eof out sh cl ce]. cbn [pl_t pl_up pl_eof pl_out pl_shut pl_ceof] in *. subst up eof sh ce.
  pose proof (n_at (N 4) (or_introl eq_refl)) as (Q1 & _ & _ & _ & _ & _ & Q3 & Qk & _ & Q4 & Q5). pose proof (n_at NF (or_intror eq_refl)) as (F1 & _ & _ & _ & _ & _ & F3 & Fk & Fo & F4 & F5).
  destruct n_in as (I0 & I1 & I4 & I4' & I5 & I5'). destruct hh_at as (O1 & O1' & O3 & O4 & O5 & O5'). destruct r_at as (_ & P1 & P2 & P3 & P4 & P5 & P6). pose proof t1_is as Tn. destruct hi_is as (H1 & H2). destruct no_all as (Z1 & Z2).
  assert (Ew : forall t', t_e unit t' = St2 f (N 4) (head_n s0 m0 true true f2 f1 w1 EA k2) \/ t' = t2 \/ t' = tc -> waits (p_of unit (h_s unit (t_e unit t'))) = f1).
  { intros t' [X|[->| ->]]; [rewrite (waits_at _ _ _ _ X (or_introl eq_refl))|rewrite (waits_at _ _ _ _ T2 (or_introl eq_refl))|rewrite (waits_at _ _ _ _ Tc (or_introl eq_refl))]; rewrite I0; exact I4. }
  assert (Ew3 : waits (p_of unit (h_s unit (t_e unit t3))) = HccFeedWit.fin1) by (rewrite (waits_at _ _ _ _ T3 (or_intror eq_refl)), I1; exact I4').
  set (p := Pl unit t 118 false 25 false cl false).
  assert (R : PLRUN p). { unfold p. destruct (Nat.eq_dec out 25) as [->|Ne]; [exact Rp|]. eapply PLS; [exact Rp|]. apply PSent. split; [lia|]. rewrite (prog_at _ _ _ _ Tp), Q4. apply le_n. }
  assert (G0 : length (cgot t) = 0) by (rewrite Kp; reflexivity).
  (* the first four steps *)
  set (a0 := Whole unit p). set (a1 := Str p (Some (cp 0)) 25 0 Runs false false). set (a2 := Str p (Some (cp 1)) 25 0 Runs false false). set (a3 := Str p (Some (cp 1)) T1 0 Runs false false). set (a4 := Str p (Some (cp 1)) T1 T1 Runs false false).
  assert (A1 : FSTEP a0 a1).
  { pose proof (SOpen unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS p 3 m_post hh (ready_at _ _ _ _ Tp (or_introl eq_refl)) ltac:(cbn [pl_t p]; rewrite Ew by auto; exact O1) ltac:(rewrite O3; cbn; lia) hh_writes eq_refl eq_refl) as Q.
    assert (Ka : ka_of unit (pl_t unit p) hh = true) by (unfold ka_of; rewrite O4; cbn [pl_t p]; rewrite (prog_at _ _ _ _ Tp); exact Qk). rewrite Ka in Q. cbn [pl_t p pl_out] in Q. rewrite G0 in Q. exact Q. }
  assert (A2 : FSTEP a1 a2).
  { apply (SMore unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS p (cp 0) 25 0 1); cbn [cu_k cu_h]; [lia| |rewrite O3; cbn; lia]. unfold fits. cbn [pl_t p]. rewrite Ew, O4, O5 by auto. lia. }
  assert (Lt : forall g, length (the (Str p (Some (cp 1)) T1 g Runs false false)) = T1).
  { intros g. unfold text. cbn [st_p st_c]. unfold the_part. cbn [cu_ka cu_h cu_k pl_t p]. rewrite length_app, Ew, (prog_at _ _ _ _ Tp), Q4, (proj1 part_len1) by auto. unfold T1. lia. }
  assert (A3 : FSTEP a2 a3) by (apply SSent; [|discriminate]; change (the (Str p (Some (cp 1)) 25 0 Runs false false)) with (the (Str p (Some (cp 1)) T1 0 Runs false false)); rewrite Lt; lia).
  assert (A4 : FSTEP a3 a4) by (apply SGot; [right; discriminate|lia]).
  (* nginx sends the last octet *)
  destruct r_steps as (B1 & B2). destruct r_puts as (V1 & V2). destruct r_logs as (L1 & L2). destruct r_same as (M1 & M2 & M3 & M4). destruct n_same as (_ & _ & _ & N4' & NF').
  destruct (hap_on t3 hd2 f NF NR _ _ (QP MResp) E3 T3 B1 V1 Hc M1 M3 L1) as (t4 & S4 & E4 & T4 & K4).
  destruct (hap_on t4 hd2 f NR NP _ _ (QP MPut) E4 T4 B2 V2 Hc M2 M4 L2) as (t5 & S5 & E5 & T5 & K5).
  assert (Gz : forall t', t_k unit t' = cli0 -> length (cgot t') = 0) by (intros t' ->; reflexivity).
  set (pa := Pl unit t2 118 false 25 false cl false). set (pb := Pl unit t3 118 false 25 false cl false). set (pc := Pl unit t3 119 false 25 false cl false).
  assert (Sa : PSTEP p pa) by (apply step_at; [exact S2|rewrite (prog_at _ _ _ _ Tp), (prog_at _ _ _ _ T2); reflexivity|congruence|lia]).
  assert (Sb : PSTEP pa pb) by (apply step_at; [exact S3|rewrite (prog_at _ _ _ _ T3), (prog_at _ _ _ _ T2); congruence|congruence|rewrite (Gz t2 K2); lia]).
  assert (Sx : PSTEP pb pc) by (apply PLook with (m := m_post); [rewrite (prog_at _ _ _ _ T3); exact F1|rewrite Ew3, I5'; lia|rewrite Ew3; exact (proj1 (proj2 f_open))]).
  set (a5 := Str pa (Some (cp 1)) T1 T1 Runs false false). set (a6 := Str pb (Some (cp 1)) T1 T1 Runs false false). set (a7 := Str pc (Some (cp 1)) T1 T1 Runs false false). set (a8 := Str pc (Some (cp 2)) T1 T1 Runs false false).
  assert (A5 : FSTEP a4 a5) by (apply SUnder; [exact Sa|exact (under_at _ _ _ _ _ _ _ 1 Tp (or_introl eq_refl) T2 (or_introl eq_refl))|cbn; lia|cbn [pl_t pa]; rewrite (Gz t2 K2); lia|reflexivity]).
  assert (A6 : FSTEP a5 a6) by (apply SUnder; [exact Sb|exact (under_at _ _ _ _ _ _ _ 1 T2 (or_introl eq_refl) T3 (or_intror eq_refl))|cbn; lia|cbn [pl_t pb]; rewrite (Gz t3 K3); lia|reflexivity]).
  assert (A7 : FSTEP a6 a7) by (apply SUnder; [exact Sx|exact (under_at _ _ _ _ _ _ _ 1 T3 (or_intror eq_refl) T3 (or_intror eq_refl))|cbn; lia|cbn [pl_t pc]; rewrite (Gz t3 K3); lia|reflexivity]).
  assert (A8 : FSTEP a7 a8).
  { apply (SMore unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS pc (cp 1) T1 T1 2); cbn [cu_k cu_h]; [lia|unfold fits; cbn [pl_t pc]; rewrite Ew3, O4, O5'; lia|rewrite O3; cbn; lia]. }
  (* HAProxy reads it whole and writes it *)
  assert (K45 : t_k unit t4 = cli0 /\ t_k unit t5 = cli0) by (split; congruence). destruct K45 as (K4' & K5').
  set (p4 := Pl unit t4 0 false 25 false cl false). set (p5 := Pl unit t5 0 false 25 false cl false). set (p6 := Pl unit t5 0 false 119 false cl false).
  set (t7 := HccTwoSeen.T2 unit (t_e unit t5) (t_n unit t5) (Cli (cgot t5 ++ firstn 119 (p_out (at_ NP))) (HccClient.c_log (t_k unit t5)))). set (p7 := Pl unit t7 0 false 119 false cl false). set (p8 := Pl unit t7 0 false 120 false cl false).
  assert (S45 : PSTEP pc p4) by (apply pstep_at; [exact S4|rewrite (prog_at _ _ _ _ T3), (prog_at _ _ _ _ T4), F3, P1; reflexivity|congruence|rewrite (Gz t4 K4'); lia]).
  assert (S55 : PSTEP p4 p5) by (apply pstep_at; [exact S5|rewrite (prog_at _ _ _ _ T4), (prog_at _ _ _ _ T5), P1, P2; reflexivity|congruence|rewrite (Gz t5 K5'); lia]).
  assert (S6 : PSTEP p5 p6) by (apply PSent; rewrite (prog_at _ _ _ _ T5), P6; lia).
  assert (Rv : TSTEP t5 t7).
  { unfold t7. destruct t5 as [e5 n5 k5]. cbn [t_e t_n t_k] in *. apply TRecv. unfold HccFeed.out_of. rewrite K5'. cbn [HccClient.c_got cli0 app]. exists (skipn 119 (p_out (at_ NP))). rewrite firstn_skipn, T5. reflexivity. }
  assert (G7 : length (cgot t7) = 119) by (unfold t7; cbn [t_k HccClient.c_got]; rewrite K5'; cbn [HccClient.c_got cli0 app]; rewrite length_firstn, P6; reflexivity).
  assert (S7 : PSTEP p6 p7) by (apply pstep_at; [exact Rv|reflexivity|unfold t7; cbn [t_k]; rewrite K5'; reflexivity|rewrite G7; lia]).
  assert (T7 : t_e unit t7 = St2 f NP (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2)) by exact T5. assert (E7 : ENV2 t7) by (destruct E5 as [X1 X2 X3]; split; assumption).
  set (a9 := Whole unit p7). set (a10 := Whole unit p8). destruct r_read as ((e1 & Y1 & Y1') & (e2 & Y2' & Y3)).
  assert (Cm : RplyStream.Completes unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS pc (cp 2) T1 T1 p7).
  { split; cbn [pl_t pl_out pl_eof p7 pc cu_h cu_k].
    - eapply USS; [eapply USS; [eapply USS; [eapply USS; [apply US0|exact S45]|exact S55]|exact S6]|exact S7].
    - rewrite (prog_at _ _ _ _ T7), (prog_at _ _ _ _ T3), P4. unfold the_part. cbn [cu_ka cu_h cu_k pl_t pc]. rewrite Ew3. reflexivity.
    - rewrite (prog_at _ _ _ _ T7), (prog_at _ _ _ _ T3), P2, F3, O3. reflexivity.
    - symmetry. exact Tn.
    - rewrite Tn. exact G7.
    - exists e1. rewrite T7, T3. cbn [h_l]. auto.
    - exists e2. rewrite T7, T3. cbn [h_l]. auto.
    - rewrite (prog_at _ _ _ _ T7), (prog_at _ _ _ _ T3), T7, T3. cbn [h_n h_c]. auto. }
  assert (A9 : FSTEP a8 a9) by (eapply SDone; [exact O4|reflexivity|exact Cm|reflexivity|reflexivity]).
  assert (A10 : FSTEP a9 a10) by (apply SWhole, PSent; rewrite (prog_at _ _ _ _ T7), P6; lia).
  (* nginx closes *)
  set (qa := Pl unit tc 118 false 25 false cl false). set (qb := Pl unit tc 118 true 25 false cl false).
  assert (Ta : PSTEP p qa) by (apply step_at; [exact Sc|rewrite (prog_at _ _ _ _ Tp), (prog_at _ _ _ _ Tc); reflexivity|congruence|lia]).
  assert (Tb : PSTEP qa qb) by (apply PEof; [right; rewrite Tc; reflexivity|rewrite (prog_at _ _ _ _ Tc), I0, Tc; reflexivity]).
  set (c5 := Str qa (Some (cp 1)) T1 T1 Runs false false). set (c6 := Str qb (Some (cp 1)) T1 T1 Runs false false). set (c7 := Str qb (Some (cp 1)) T1 T1 Cut false false). set (c8 := Str qb (Some (cp 1)) T1 T1 Cut true false). set (c9 := Str qb (Some (cp 1)) T1 T1 Cut true true).
  assert (C5 : FSTEP a4 c5) by (apply SUnder; [exact Ta|exact (under_at _ _ _ _ _ _ _ 1 Tp (or_introl eq_refl) Tc (or_introl eq_refl))|cbn; lia|cbn [pl_t qa]; rewrite (Gz tc Kc); lia|reflexivity]).
  assert (C6 : FSTEP c5 c6) by (apply SUnder; [exact Tb|exact (under_at _ _ _ _ _ _ _ 1 Tc (or_introl eq_refl) Tc (or_introl eq_refl))|cbn; lia|cbn [pl_t qb]; rewrite (Gz tc Kc); lia|reflexivity]).
  assert (C7 : FSTEP c6 c7) by (apply SCut with (n := 2); [exact O4|cbn; lia|reflexivity|]; cbn [pl_t qb cu_h cu_k]; rewrite Ew, O3, I5 by auto; reflexivity).
  assert (Lc : length (the c7) = T1) by (unfold text; cbn [c7 st_p st_c]; unfold the_part; cbn [cu_ka cu_h cu_k pl_t qb]; rewrite length_app, Ew, (prog_at _ _ _ _ Tc), Q4, (proj1 part_len1) by auto; unfold T1; lia).
  assert (C8 : FSTEP c7 c8) by (apply SShut; [left; reflexivity|symmetry; exact Lc]). assert (C9 : FSTEP c8 c9) by (apply SCEof; discriminate).
  (* the domain *)
  set (w := NgxFate.working (x_j (head_n s0 m0 true true f2 f1 w1 EA k2))). destruct sent_all as (D1 & D2 & D3 & D4).
  assert (Kt : Calm f w t) by (exists (N 4), (head_n s0 m0 true true f2 f1 w1 EA k2); auto). assert (Kt2 : Calm f w t2) by (exists (N 4), (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2); auto).
  assert (Kt3 : Calm f w t3) by (exists NF, (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2); auto). assert (Ktc : Calm f w tc) by (exists (N 4), (nCut m0 s0); auto).
  assert (Kt7 : Calm f w t7) by (exists NP, (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2); split; [exact T7|]; split; [exact D4|]; split; [congruence|auto]).
  assert (Hr : forall t', WAIT t' t') by (intros; apply DeltaTexts.W_here).
  assert (W12 : WAIT t t2) by (eapply DeltaTexts.W_step; [apply Hr|exact S2|exact E2]). assert (W23 : WAIT t2 t3) by (eapply DeltaTexts.W_step; [apply Hr|exact S3|exact E3]). assert (W1c : WAIT t tc) by (eapply DeltaTexts.W_step; [apply Hr|exact Sc|exact Ec]).
  assert (W37 : WAIT t3 t7) by (eapply DeltaTexts.W_step; [eapply DeltaTexts.W_step; [eapply DeltaTexts.W_step; [apply Hr|exact S4|exact E4]|exact S5|exact E5]|exact Rv|exact E7]).
  assert (Dw : SDOM (fun k => nth k [a0; a1; a2; a3; a4; a5; a6; a7; a8; a9; a10] a0) 10).
  { apply (list_dom f w [a0; a1; a2; a3; a4; a5; a6; a7; a8; a9; a10] a0); [cbn; lia|exists p; auto| |].
    - intros k Lk. cbn [length] in Lk. do 10 (destruct k as [|k]; [cbn [nth]; split; [assumption|auto]|]). lia.
    - intros k Lk. cbn [length] in Lk. do 11 (destruct k as [|k]; [cbn [nth]; auto|]). lia. }
  assert (Dc : SDOM (fun k => nth k [a0; a1; a2; a3; a4; c5; c6; c7; c8; c9] a0) 9).
  { apply (list_dom f w [a0; a1; a2; a3; a4; c5; c6; c7; c8; c9] a0); [cbn; lia|exists p; auto| |].
    - intros k Lk. cbn [length] in Lk. do 9 (destruct k as [|k]; [cbn [nth]; split; [assumption|auto]|]). lia.
    - intros k Lk. cbn [length] in Lk. do 10 (destruct k as [|k]; [cbn [nth]; auto|]). lia. }
  (* what is generated *)
  assert (Lt25 : 25 <= T1) by (unfold T1; lia).
  assert (Bg : forall q k o g h x y, length (p_out (p_of unit (h_s unit (t_e unit (pl_t unit q))))) = 25 -> 25 <= o -> begun unit (Str q (Some (cp k)) o g h x y) = true) by (intros q k o g h x y Q Lo'; unfold begun; cbn [st_c st_p st_out]; rewrite Q; apply Nat.leb_le; exact Lo').
  assert (Lo4 : forall t' n', t_e unit t' = St2 f (N 4) n' -> length (p_out (p_of unit (h_s unit (t_e unit t')))) = 25) by (intros t' n' Q; rewrite (prog_at _ _ _ _ Q); exact Q4).
  assert (Lo3 : length (p_out (p_of unit (h_s unit (t_e unit t3)))) = 25) by (rewrite (prog_at _ _ _ _ T3); exact F4).
  assert (B0 : forall k o g h x y, 25 <= o -> begun unit (Str p (Some (cp k)) o g h x y) = true) by (intros; apply Bg; [exact (Lo4 t _ Tp)|assumption]).
  assert (Ba : forall k o g h x y, 25 <= o -> begun unit (Str pa (Some (cp k)) o g h x y) = true) by (intros; apply Bg; [exact (Lo4 t2 _ T2)|assumption]).
  assert (Bb : forall k o g h x y, 25 <= o -> begun unit (Str pb (Some (cp k)) o g h x y) = true) by (intros; apply Bg; [exact Lo3|assumption]).
  assert (Bc : forall k o g h x y, 25 <= o -> begun unit (Str pc (Some (cp k)) o g h x y) = true) by (intros; apply Bg; [exact Lo3|assumption]).
  assert (Bqa : forall k o g h x y, 25 <= o -> begun unit (Str qa (Some (cp k)) o g h x y) = true) by (intros; apply Bg; [exact (Lo4 tc _ Tc)|assumption]).
  assert (Bqb : forall k o g h x y, 25 <= o -> begun unit (Str qb (Some (cp k)) o g h x y) = true) by (intros; apply Bg; [exact (Lo4 tc _ Tc)|assumption]).
  assert (M01 : marks_of unit a0 a1 = [KStart 0]).
  { unfold marks_of. rewrite (shown_a unit a0 eq_refl), (shown_b unit a1 (cp 0) (B0 _ _ _ _ _ _ (le_n _)) eq_refl). unfold no_of. cbn [st_p a1 pl_t p]. rewrite Tp. cbn [h_l]. rewrite Z1. reflexivity. }
  assert (M12 : marks_of unit a1 a2 = [KMore [x68]]).
  { unfold marks_of. rewrite (shown_b unit a1 (cp 0) (B0 _ _ _ _ _ _ (le_n _)) eq_refl), (shown_b unit a2 (cp 1) (B0 _ _ _ _ _ _ (le_n _)) eq_refl). unfold more_of, piece. cbn [cu_k cu_h Nat.eqb st_p a2 pl_t p a1 st_fate closing]. rewrite Ew, H1 by auto. reflexivity. }
  assert (M23 : marks_of unit a2 a3 = []) by (apply still_marks; [unfold a2, a3; rewrite !B0 by lia|..]; reflexivity). assert (M34 : marks_of unit a3 a4 = []) by (apply still_marks; [unfold a3, a4; rewrite !B0 by lia|..]; reflexivity).
  assert (M45 : marks_of unit a4 a5 = []) by (apply still_marks; [unfold a4, a5; rewrite B0, Ba by lia|..]; reflexivity). assert (M56 : marks_of unit a5 a6 = []) by (apply still_marks; [unfold a5, a6; rewrite Bb, Ba by lia|..]; reflexivity).
  assert (M67 : marks_of unit a6 a7 = []) by (apply still_marks; [unfold a6, a7; rewrite Bb, Bc by lia|..]; reflexivity).
  assert (M78 : marks_of unit a7 a8 = [KMore [x69]]).
  { unfold marks_of. rewrite (shown_b unit a7 (cp 1) (Bc _ T1 _ _ _ _ Lt25) eq_refl), (shown_b unit a8 (cp 2) (Bc _ T1 _ _ _ _ Lt25) eq_refl). unfold more_of, piece. cbn [cu_k cu_h Nat.eqb st_p a8 pl_t pc a7 st_fate closing]. rewrite Ew3, H2. reflexivity. }
  assert (M89 : marks_of unit a8 a9 = [KDone 0]).
  { unfold marks_of. rewrite (shown_b unit a8 (cp 2) (Bc _ T1 _ _ _ _ Lt25) eq_refl), (shown_a unit a9 eq_refl). unfold no_of. cbn [st_p a8 pl_t pc]. rewrite T3. cbn [h_l]. rewrite Z2. reflexivity. }
  assert (M90 : marks_of unit a9 a10 = []) by (unfold marks_of; rewrite (shown_a unit a9 eq_refl), (shown_a unit a10 eq_refl); reflexivity).
  assert (Mc5 : marks_of unit a4 c5 = []) by (apply still_marks; [unfold a4, c5; rewrite B0, Bqa by lia|..]; reflexivity). assert (Mc6 : marks_of unit c5 c6 = []) by (apply still_marks; [unfold c6, c5; rewrite Bqb, Bqa by lia|..]; reflexivity).
  assert (Mc7 : marks_of unit c6 c7 = [KStop 0]).
  { unfold marks_of. rewrite (shown_b unit c6 (cp 1) (Bqb _ T1 _ _ _ _ Lt25) eq_refl), (shown_b unit c7 (cp 1) (Bqb _ T1 _ _ _ _ Lt25) eq_refl). unfold more_of, no_of. cbn [cu_k Nat.eqb st_p c6 c7 pl_t qb st_fate closing app]. unfold whole_now. cbn [cu_h cu_k]. rewrite O4, Tc. cbn [h_l]. rewrite Z1. reflexivity. }
  assert (Mc8 : marks_of unit c7 c8 = []) by (apply still_marks; [unfold c7, c8; rewrite !Bqb by lia|..]; reflexivity). assert (Mc9 : marks_of unit c8 c9 = []) by (apply still_marks; [unfold c9, c8; rewrite !Bqb by lia|..]; reflexivity).
  exists (fun k => nth k [a0; a1; a2; a3; a4; a5; a6; a7; a8; a9; a10] a0), (fun k => nth k [a0; a1; a2; a3; a4; c5; c6; c7; c8; c9] a0).
  split; [exact Dw|]. split; [exact Dc|]. split; [intros k Lk; do 5 (destruct k as [|k]; [reflexivity|]); lia|]. split; [exists p, f, m0, s0; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|exact Tp]|].
  cbn [seq flat_map nth]. rewrite M01, M12, M23, M34, M45, M56, M67, M78, M89, Mc5, Mc6, Mc7, Mc8, Mc9.
  split; [unfold a4; apply B0; exact Lt25|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [unfold text, a9, Whole; cbn [st_p st_c]; rewrite app_nil_r; change (length (p_out (p_of unit (h_s unit (t_e unit t7)))) = 120); rewrite (prog_at _ _ _ _ T7); exact P6|]. split; [reflexivity|]. split; [unfold c9; apply Bqb; exact Lt25|]. do 5 (split; [reflexivity|]).
  split; [exists p7, f, (head_n s0 m0 true true [] HccFeedWit.fin1 i2 EA k2); split; [reflexivity|]; split; [exact T7|]; split; [reflexivity|]; split; [cbn [pl_t p7]; unfold t7; cbn [t_k]; rewrite K5'; reflexivity|split; reflexivity]|].
  exists qb, f, (nCut m0 s0). split; [reflexivity|exact Tc].
Qed.

(** ** One joint execution, and its two ways to go on (IV989) *)
From FvHttp Require Import HXPledge HXReply HXWrite HFXOctets.
From IVDelta Require Import DeltaJoint.
Section Joint.
Variables (ck cd : ccfg) (sd su : scfg) (hr : hrule).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must) (Q1c : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).
Local Abbreviation SJREL := (SJRel unit hd2 QS ck cd sd su hr).
Local Abbreviation dn J k := (part_to (sj_client J) k).
Theorem joint_two_ways : exists hw hc J Jw Jc, SDOM hw 10 /\ SDOM hc 9 /\ SJREL hw 4 J /\ SJREL hc 4 J /\ SJREL hw 10 Jw /\ SJREL hc 9 Jc /\ SExtends J Jw /\ SExtends J Jc /\
  (* half way: the client has the head and one octet; the response is open *)
  marks (dn J 4) = [KStart 0; KMore [x68]] /\ (exists b op, GRuns (client_exec ck sd hr J 4) (mkIst b (Open op)) /\ length (op_body op) = 1) /\
  length (ins ToClient (wire (dn J 4))) = 119 /\ outs ToClient (wire (dn J 4)) = ins ToClient (wire (dn J 4)) /\
  (* its cause is there, and it is the second message of nginx; HAProxy has read one *)
  (exists k, nth_error (sj_causes J) 1 = Some k /\ ca_src k = 1 /\ ca_read k = 1 /\ ca_made k = 1 /\ nth_error (sj_causes Jw) 1 = Some k /\ nth_error (sj_causes Jc) 1 = Some k) /\
  (* one way: the last octet comes; it is generated before it is sent *)
  marks (dn Jw 9) = [KStart 0; KMore [x68]; KMore [x69]; KDone 0] /\ length (outs ToClient (wire (dn Jw 9))) = 119 /\ length (outs ToClient (wire (dn Jw 10))) = 120 /\
  (* the other: it is given up; the client sees the end, and has what it had *)
  marks (dn Jc 9) = [KStart 0; KMore [x68]; KStop 0] /\ (exists b op, GRuns (client_exec ck sd hr Jc 9) (mkIst b (HXGrow.Stopped op)) /\ length (op_body op) = 1) /\ (exists b x, GRuns (client_exec ck sd hr Jc 9) (mkIst b x) /\ HFClientConn.c_end (fst b) = EFin) /\
  ins ToClient (wire (dn Jc 9)) = ins ToClient (wire (dn J 4)).
Proof.
  destruct two_histories as (hw & hc & Dw & Dc & Sm & (p & f & m0 & s0 & W4 & W0 & W1' & Tp) & Bg4 & M4 & M9 & N9 & O9 & O10 & L9 & Mc & Bc & G9 & C9 & F9 & Sh9 & Ce9 & _).
  assert (D4 : SDOM hw 4) by (eapply sdom_front; [exact Dw|lia]).
  assert (X : exists J, SJREL hw 4 J) by (eapply sjoint_there; [..|exact D4]; facts). destruct X as (J & A).
  assert (Xw : exists Jw, SExtends J Jw /\ SJREL hw 10 Jw) by (eapply sjoint_on; [..|exact A|exact Dw|intros k _; reflexivity|lia]; facts). destruct Xw as (Jw & Ew & Aw).
  assert (Xc : exists Jc, SExtends J Jc /\ SJREL hc 9 Jc) by (eapply sjoint_on; [..|exact A|exact Dc|exact Sm|lia]; facts). destruct Xc as (Jc & Ec & Ac).
  exists hw, hc, J, Jw, Jc. split; [exact Dw|]. split; [exact Dc|]. split; [exact A|]. split; [eapply sjoint_past; [..|exact Sm|exact A]; first [exact 1024|facts]|]. do 4 (split; [assumption|]).
  assert (H4 : hc 4 = hw 4) by (apply Sm; lia). assert (Dcw : SDOM hc 4) by (eapply sdom_front; [exact Dc|lia]).
  assert (Shw : forall k, k <= 4 -> FShown unit ck sd hr (hw k) (dn J k)) by (intros k Lk; eapply sjoint_shows; [..|exact D4|exact A|exact Lk]; facts).
  assert (Sw : forall k, k <= 10 -> FShown unit ck sd hr (hw k) (dn Jw k)) by (intros k Lk; eapply sjoint_shows; [..|exact Dw|exact Aw|exact Lk]; facts).
  assert (Sc : forall k, k <= 9 -> FShown unit ck sd hr (hc k) (dn Jc k)) by (intros k Lk; eapply sjoint_shows; [..|exact Dc|exact Ac|exact Lk]; facts).
  assert (Lh : forall h M k, SDOM h M -> k <= M -> st_got unit (h k) <= st_out unit (h k) <= length (the (h k))).
  { intros h M k D Lk. assert (Rk : FRUN (h k)) by (eapply sdom_run; [exact D|exact Lk]). assert (Z : length (cgot (at_t (h k))) <= st_got unit (h k) <= st_out unit (h k) /\ st_out unit (h k) <= length (the (h k)) /\ (st_shut unit (h k) = true -> st_c unit (h k) <> None -> st_fate unit (h k) <> RplyStream.Runs) /\ (st_ceof unit (h k) = true -> st_shut unit (h k) = true /\ st_got unit (h k) = st_out unit (h k))) by (eapply outs_s; [..|exact Rk]; facts). lia. }
  assert (G4 : st_got unit (hw 4) = 119 /\ st_out unit (hw 4) = 119) by (rewrite W4, t1_is; split; reflexivity). destruct G4 as (G4 & O4). pose proof (Lh hw 4 4 D4 (le_n _)) as L4. rewrite G4, O4 in L4.
  assert (Mk : forall h M J0 k, SJREL h M J0 -> k <= M -> marks (dn J0 k) = flat_map (fun i => marks_of unit (h i) (h (S i))) (seq 0 k)) by (intros h0 M0 J0 k0 A0 L0; eapply marks_upto; [..|exact A0|exact L0]; first [exact 1024|facts]).
  split; [rewrite (Mk _ _ _ _ A (le_n _)); exact M4|].
  split.
  { assert (Z : (st_fate unit (hw 4) = RplyStream.Runs -> exists b op, GRuns (client_exec ck sd hr J 4) (mkIst b (Open op)) /\ op_num op = length (finals (evs (wrote (at_t (hw 4))))) /\ length (op_body op) = cu_k (cp 1)) /\
      (st_fate unit (hw 4) = RplyStream.Cut -> exists b op, GRuns (client_exec ck sd hr J 4) (mkIst b (HXGrow.Stopped op)) /\ op_num op = length (finals (evs (wrote (at_t (hw 4))))) /\ length (op_body op) = cu_k (cp 1))) by (eapply way_open; [..|exact D4|exact A|apply le_n|rewrite W4; reflexivity|exact Bg4]; facts).
    destruct (proj1 Z) as (b & op & R & _ & Lb); [rewrite W4; reflexivity|]. exists b, op. auto. }
  pose proof (Shw 4 (le_n _)) as F4. split; [rewrite (fw_here _ _ _ _ _ _ F4), length_firstn; lia|]. split; [rewrite (fw_here _ _ _ _ _ _ F4), (fw_sent _ _ _ _ _ _ F4), G4, O4; reflexivity|].
  split.
  { assert (S0' : sources unit (hw 0) = map snd (wrote (pl_t unit p)) /\ taken unit (hw 0) = 1) by (rewrite W0; unfold sources, taken; cbn [Whole st_p st_c]; rewrite app_nil_r, Tp; cbn [h_l]; rewrite (proj2 n_logs); auto).
    assert (S1' : sources unit (hw 1) = map snd (wrote (pl_t unit p)) ++ [Some 1] /\ taken unit (hw 1) = 2) by (rewrite W1'; unfold sources, taken; cbn [st_p st_c]; rewrite Tp; cbn [h_l]; rewrite (proj2 n_logs); auto).
    assert (Lp : length (map snd (wrote (pl_t unit p))) = 1) by (rewrite length_map, Tp; exact (proj1 n_logs)).
    destruct S0' as (S0' & T0'), S1' as (S1' & T1').
    assert (D : Decided unit hw 4 1 (Cause 1 1 1)).
    { unfold Decided. cbn [ca_src ca_read ca_made]. rewrite S1'. split; [rewrite nth_error_app2, Lp by lia; reflexivity|]. split; [lia|].
      split; [split; [rewrite S1', length_app, Lp; cbn; lia|intros i Li; assert (i = 0) as -> by lia; rewrite S0', Lp; lia]|]. split; [split; [rewrite T1'; lia|intros i Li; assert (i = 0) as -> by lia; rewrite T0'; lia]|]. right; right. split; [reflexivity|]. rewrite W1'. discriminate. }
    assert (La : 1 < length (sj_causes J)).
    { rewrite (sr_all _ _ _ _ _ _ _ _ _ _ _ A). assert (Q : length (sources unit (hw 1)) <= length (sources unit (hw 4))) by (eapply src_len; [..|exact D4|lia]; facts). rewrite S1', length_app, Lp in Q. cbn in Q. lia. }
    destruct (nth_error (sj_causes J) 1) as [k|] eqn:Ek; [|apply nth_error_None in Ek; lia]. assert (k = Cause 1 1 1) as -> by (eapply decided_one; [..|exact (sr_cause _ _ _ _ _ _ _ _ _ _ _ A 1 k Ek)|exact D]; first [exact 1024|facts]).
    exists (Cause 1 1 1). do 4 (split; [reflexivity|]). destruct Ew as (_ & _ & z & _ & _ & ->), Ec as (_ & _ & z' & _ & _ & ->). rewrite !nth_error_app1 by exact La. auto. }
  assert (G9' : st_got unit (hw 9) <= 119) by (pose proof (Lh hw 10 9 Dw ltac:(lia)); lia).
  split; [rewrite (Mk hw 10 Jw 9 Aw ltac:(lia)); exact M9|].
  split; [rewrite (fw_sent _ _ _ _ _ _ (Sw 9 ltac:(lia))), length_firstn, O9, L9; reflexivity|].
  split; [rewrite (fw_sent _ _ _ _ _ _ (Sw 10 (le_n _))), length_firstn; pose proof (Lh hw 10 10 Dw (le_n _)); lia|].
  split; [rewrite (Mk _ _ _ _ Ac (le_n _)); exact Mc|].
  split.
  { assert (Z : (st_fate unit (hc 9) = RplyStream.Runs -> exists b op, GRuns (client_exec ck sd hr Jc 9) (mkIst b (Open op)) /\ op_num op = length (finals (evs (wrote (at_t (hc 9))))) /\ length (op_body op) = cu_k (cp 1)) /\
      (st_fate unit (hc 9) = RplyStream.Cut -> exists b op, GRuns (client_exec ck sd hr Jc 9) (mkIst b (HXGrow.Stopped op)) /\ op_num op = length (finals (evs (wrote (at_t (hc 9))))) /\ length (op_body op) = cu_k (cp 1))) by (eapply way_open; [..|exact Dc|exact Ac|apply le_n|exact C9|exact Bc]; facts).
    destruct (proj2 Z F9) as (b & op & R & _ & Lb). exists b, op. auto. }
  pose proof (Sc 9 (le_n _)) as S9. split.
  { destruct (fw_run _ _ _ _ _ _ S9) as (b & x & R & _ & Q). exists b, x. split; [exact (proj1 R)|exact (proj2 Q Ce9)]. }
  rewrite (fw_here _ _ _ _ _ _ S9), (fw_here _ _ _ _ _ _ F4), G9, G4. assert (Tg : exists y, the (hc 9) = the (hc 4) ++ y) by (eapply text_grows; [..|exact Dc|lia]; facts). destruct Tg as (y & ->). rewrite H4, firstn_app. replace (119 - length (the (hw 4))) with 0 by lia. cbn [firstn]. apply app_nil_r.
Qed.
End Joint.
