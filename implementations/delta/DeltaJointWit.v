(** * IV969 (file DeltaJointWit): a joint execution of a run on which both
      programs move, and what is none

    The run of [DeltaReplyWit.both_run], with the fields of [RplyPlus]: one
    POST whose body stays with the client.  nginx answers with 100 (Continue)
    and a final response; HAProxy reads both and generates two responses, 25
    and 95 octets; the kernel takes 10, then 20, then 90 octets of them; a
    read fails in nginx and it closes; and HAProxy sees the end.

    - [joint_moves]: the domain of [DeltaJoint] holds at each step, and one
      joint execution goes on through all of it.  When HAProxy has generated
      both responses it has sent nothing; the second send has octets of both.
      The connection to nginx is closed and seen as closed, the other is open;
      no request is complete, so no state is at rest;
      The first response comes from the first message of nginx, the second from
      the second, each read before.  With the two origins exchanged, with or
      without the moments they were read at, it is no joint execution of this
      run, whatever its events are.  This checks that a joint execution
      cannot change the origins that the given history has.  It does not say
      that SD finds a wrong origin, nor that a run of the programs has one;
    - [moving]: the history alone.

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
From IVDelta Require Import DeltaReplyWit.
From IVDelta Require DeltaDuo DeltaSide DeltaSent DeltaJoint.
From FvHttp Require Import HFXOctets.
From IVDelta Require Import DeltaJoint.
Local Abbreviation St2 f x n := (Est hd2 (Sst f (fst x)) (snd x) th n).

Local Abbreviation PLRUN := (plrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation PSTEP := (pstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation prg t := (p_of unit (h_s unit (t_e unit t))).
Local Abbreviation lw t := (l_W (h_l unit (t_e unit t))).
Local Abbreviation lr t := (l_R (h_l unit (t_e unit t))).
Local Abbreviation nx t := (h_n unit (t_e unit t)).
Local Abbreviation DOM := (Dom unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] QS cxh rstrict).
Local Abbreviation SAME := (Same unit hd2).
Local Abbreviation UNANS := (Unanswered unit hd2).
Local Abbreviation STAYS := (DeltaUp.Stays unit QS).
Local Ltac facts := first [eassumption|exact cf_ok|exact cf_quiet|exact cf_init|exact cf_reads|exact cap_ok|exact ok1|exact asks_same|exact NgxHFWitness.calls|exact HapStops.cf_stops|exact (fun i X => X)|exact (fun x X => False_ind _ X)].

(** ** The request is never whole *)
Lemma outs_are : p_out (q_p (fst Y2)) = [] /\ length (p_out (q_p (fst (M 6)))) = 120 /\ map (fun y => (ev_at (fst y), snd y)) (l_W (snd (M 6))) = [((0, 25), Some 0); ((25, 120), Some 1)] /\ length hd2 < DeltaDuo.U (DeltaDown.asks_of QS) 1.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; try reflexivity. repeat constructor. Qed.
Lemma no_answer t f x n : TRUN t -> ENV2 t -> t_e unit t = St2 f x n -> j_lives (x_j n) = [] -> UNANS t.
Proof.
  intros R E Te L. split; [|rewrite Te; unfold nj; cbn [h_n]; rewrite L; reflexivity].
  assert (X : exists es, DeltaDown.Wrote_as unit QS t es) by (eapply DeltaDown.wrote_there; try eassumption; facts). destruct X as (es & Wa).
  assert (F : DeltaDuo.Fits (DeltaDown.asks_of QS) DeltaUp.head_size es (DeltaDown.down_count unit hd2 t)) by (eapply DeltaDown.fits_d; try eassumption; facts).
  destruct F as [(F1 & _) (_ & F2) _ _ _ _ _]. assert (Es : DeltaDuo.u_sent (DeltaDown.down_count unit hd2 t) = length hd2) by (unfold DeltaDown.down_count; rewrite Te; reflexivity). rewrite Es in F1.
  destruct outs_are as (_ & _ & _ & Lh). destruct (DeltaDuo.u_done (DeltaDown.down_count unit hd2 t)) as [|d]; [reflexivity|exfalso].
  assert (Lm : DeltaDuo.U (DeltaDown.asks_of QS) 1 <= DeltaDuo.U (DeltaDown.asks_of QS) (S d)) by (apply DeltaDuo.at_mono; lia). lia.
Qed.
Lemma same_at t t' f x x' n n' : t_e unit t = St2 f x n -> t_e unit t' = St2 f x' n' -> sent x' = sent x -> t_k unit t' = t_k unit t -> j_lives (x_j n') = j_lives (x_j n) -> NgxFate.working (x_j n') = NgxFate.working (x_j n) -> SAME t t'.
Proof.
  intros Te Te' Se Ek L Wk. split; [rewrite Te, Te'; reflexivity| | | |exact Ek].
  - rewrite Te, Te'. unfold sent_of, p_of. cbn [h_s s_q]. unfold sent in Se. rewrite Se. reflexivity.
  - unfold DeltaDown.down_count. rewrite Te, Te'. split; reflexivity.
  - unfold nj. rewrite Te, Te'. cbn [h_n]. rewrite L, Wk. auto.
Qed.

Lemma asked_grows t t' : WAIT t t' -> DeltaDown.grew (h_c unit (t_e unit t)) (h_c unit (t_e unit t')).
Proof.
  intros W. induction W as [|t1 t2 _ IH St _]; [apply DeltaDown.grew_refl|]. eapply DeltaDown.grew_trans; [exact IH|]. destruct St as [e e' n k St|e n k x St|e n k k' St]; try apply DeltaDown.grew_refl. destruct St; cbn; try apply DeltaDown.grew_refl. eexists. reflexivity.
Qed.

(** ** The history *)
Theorem moving : exists g n k, DOM g (S n) /\ k + 3 <= n /\
  (length (lr (pl_t unit (g 0))) = 0 /\ length (lw (pl_t unit (g 0))) = 0) /\
  (* HAProxy generated two responses and sent nothing; then it sends *)
  (lw (pl_t unit (g k)) = W1 /\ pl_out unit (g k) = 0) /\
  (pl_t unit (g (k + 1)) = pl_t unit (g k) /\ pl_out unit (g (k + 1)) = 10) /\ (pl_t unit (g (k + 2)) = pl_t unit (g k) /\ pl_out unit (g (k + 2)) = 30) /\ (pl_t unit (g (k + 3)) = pl_t unit (g k) /\ pl_out unit (g (k + 3)) = 120) /\
  (* nginx closed; then HAProxy sees it *)
  ~ Closed_w (nx (pl_t unit (g (k + 3)))) /\ Closed_w (nx (pl_t unit (g n))) /\ pl_eof unit (g n) = false /\ pl_eof unit (g (S n)) = true /\ pl_shut unit (g (S n)) = false /\ lw (pl_t unit (g (S n))) = W1 /\
  (* no request was ever whole *)
  forall i, i <= S n -> h_c unit (t_e unit (pl_t unit (g i))) = hd2 /\ j_lives (x_j (nx (pl_t unit (g i)))) = [].
Proof.
  destruct both_run as (f & m0 & s0 & t0 & t1 & tm & t2 & t3 & a & b & R0 & E0 & K0 & T0' & (W01 & K1 & T1) & (S1 & Em & Km & Tm) & (Wm2 & K2 & T2') & (Sa & Ea & Ka & Ta) & (Sb & Eb & Kb & Tb) & (Sc & E3 & K3 & T3)).
  assert (W02 : WAIT t0 t2) by (eapply DeltaTexts.wait_trans; [eapply DeltaTexts.W_step; [exact W01|exact S1|exact Em]|exact Wm2]).
  assert (W23 : WAIT t2 t3) by (eapply DeltaTexts.W_step; [eapply DeltaTexts.W_step; [eapply DeltaTexts.W_step; [apply DeltaTexts.W_here|exact Sa|exact Ea]|exact Sb|exact Eb]|exact Sc|exact E3]).
  destruct (DeltaTexts.wait_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 E0 W02) as (R2 & E2).
  destruct m_same as (_ & _ & _ & _ & _ & L6). destruct m_at0 as (_ & _ & Lr0 & Lw0 & Se0 & _). destruct m_at6 as (I6 & _ & _ & W6 & Se6). destruct outs_are as (O0 & O6 & _).
  assert (St0 : STAYS t0) by exact (stays_here t0 _ _ _ E0 T0' eq_refl). assert (St2' : STAYS t2) by exact (stays_here t2 _ _ _ E2 T2' L6). assert (St3 : STAYS t3) by exact (stays_here t3 _ _ _ E3 T3 L6).
  assert (S02 : SAME t0 t2) by (eapply same_at; [exact T0'|exact T2'|congruence|congruence|reflexivity|reflexivity]). assert (S23 : SAME t2 t3) by (eapply same_at; [exact T2'|exact T3|congruence|congruence|reflexivity|reflexivity]).
  assert (U0 : UNANS t0) by (eapply no_answer; [exact R0|exact E0|exact T0'|reflexivity]). assert (U2 : UNANS t2) by (eapply no_answer; [exact R2|exact E2|exact T2'|reflexivity]).
  assert (St : forall t t', SAME t t' -> h_c unit (t_e unit t) = hd2 -> h_c unit (t_e unit t') = hd2 \/ True) by auto. clear St.
  (* the start *)
  edestruct refine_run as (p0 & Rp & Ep); [exact R0|]. pose proof (ahead_w p0 Rp) as A0.
  assert (Pz : pl_out unit p0 = 0 /\ pl_shut unit p0 = false /\ pl_eof unit p0 = false).
  { split; [pose proof (proj2 (ah_out _ _ _ _ A0)) as Q; rewrite Ep, T0' in Q; unfold p_of in Q; cbn [h_s s_q] in Q; rewrite O0 in Q; cbn in Q; lia|]. split.
    - destruct (pl_shut unit p0) eqn:Q; [|reflexivity]. destruct (ah_shut _ _ _ _ A0 Q) as (X & _). rewrite Ep, T0' in X. vm_compute in X. discriminate X.
    - destruct (pl_eof unit p0) eqn:Q; [|reflexivity]. destruct (ah_eof _ _ _ _ A0 Q) as ([X|X] & _); rewrite Ep, T0' in X; discriminate X. }
  destruct Pz as (Oz & Sz & Ez).
  assert (D0 : DOM (fun _ => p0) 0) by (split; [split; [exact Rp|intros; lia]|intros k _; rewrite Ep; exact E0|rewrite Ep; exact St0|intros; lia|intros; lia]).
  (* nginx and HAProxy *)
  assert (X : exists g' M', 0 <= M' /\ Same_past unit (fun _ => p0) g' 0 /\ DOM g' M' /\ pl_t unit (g' M') = t2 /\ pl_out unit (g' M') = pl_out unit p0 /\ pl_shut unit (g' M') = pl_shut unit p0 /\ pl_eof unit (g' M') = pl_eof unit p0)
    by (eapply calm_on with (M := 0) (g := fun _ => p0); rewrite ?Ep; try eassumption; facts).
  destruct X as (g1 & k & _ & Sp1 & D1 & G1 & O1 & H1 & F1).
  (* three sends *)
  assert (S22 : SAME t2 t2) by (split; auto).
  assert (Send : forall g N z, DOM g N -> pl_t unit (g N) = t2 -> pl_shut unit (g N) = false -> pl_eof unit (g N) = false -> pl_out unit (g N) < z <= 120 ->
    exists g', DOM g' (S N) /\ Same_past unit g g' N /\ pl_t unit (g' (S N)) = t2 /\ pl_out unit (g' (S N)) = z /\ pl_shut unit (g' (S N)) = false /\ pl_eof unit (g' (S N)) = false).
  { intros g N z D Et Sh Eo L. set (q := Pl unit t2 (pl_up unit (g N)) false z false (pl_cli unit (g N)) (pl_ceof unit (g N))).
    assert (Sq : PSTEP (g N) q). { unfold q. destruct (g N) as [t up eof out sh cl ce]. cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof] in *. subst t eof sh. apply PSent. split; [lia|]. rewrite T2'. unfold p_of. cbn [h_s s_q]. rewrite O6. lia. }
    assert (Fo : DeltaSent.DFol unit hd2 QS (g N) q /\ DeltaSent.UFol unit QS (g N) q) by (eapply calm_follows; [..|rewrite Et; exact S22|rewrite Et; exact U2|exact St2']; facts). destruct Fo as (C1' & C2').
    assert (Y : DOM (DeltaPast.upto g N q) (S N) /\ Same_past unit g (DeltaPast.upto g N q) N /\ DeltaPast.upto g N q (S N) = q) by (eapply dom_snoc; [exact D|exact Sq|exact E2|exact C1'|exact C2']).
    destruct Y as (Y1 & Y2' & Y3). exists (DeltaPast.upto g N q). split; [exact Y1|]. split; [exact Y2'|]. rewrite Y3. unfold q. cbn. auto. }
  destruct (Send g1 k 10 D1 G1 ltac:(congruence) ltac:(congruence) ltac:(lia)) as (g2 & D2 & Sp2 & G2 & O2 & H2 & F2).
  destruct (Send g2 (S k) 30 D2 G2 H2 F2 ltac:(lia)) as (g3 & D3 & Sp3 & G3 & O3 & H3 & F3).
  destruct (Send g3 (S (S k)) 120 D3 G3 H3 F3 ltac:(lia)) as (g4 & D4 & Sp4 & G4 & O4 & H4 & F4). clear Send.
  (* nginx closes *)
  assert (X : exists g' M', S (S (S k)) <= M' /\ Same_past unit g4 g' (S (S (S k))) /\ DOM g' M' /\ pl_t unit (g' M') = t3 /\ pl_out unit (g' M') = pl_out unit (g4 (S (S (S k)))) /\ pl_shut unit (g' M') = pl_shut unit (g4 (S (S (S k)))) /\ pl_eof unit (g' M') = pl_eof unit (g4 (S (S (S k)))))
    by (eapply calm_on; rewrite ?G4; try eassumption; facts).
  destruct X as (g5 & n & Ln & Sp5 & D5 & G5 & O5 & H5 & F5).
  (* HAProxy sees it *)
  assert (Cw : Closed_w (nx t3)) by (rewrite T3; right; reflexivity).
  set (q := Pl unit t3 (pl_up unit (g5 n)) true (pl_out unit (g5 n)) false (pl_cli unit (g5 n)) (pl_ceof unit (g5 n))).
  assert (Sq : PSTEP (g5 n) q).
  { unfold q. rewrite H4 in H5. rewrite F4 in F5. destruct (g5 n) as [t up eof out sh cl ce]. cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof] in *. subst t eof sh. apply PEof; [exact Cw|]. rewrite T3. unfold p_of. cbn [h_s s_q h_n]. rewrite I6. reflexivity. }
  assert (S33 : SAME t3 t3) by (split; auto). assert (U3 : UNANS t3) by (destruct U2 as (u1 & u2), S23 as [_ _ (s1 & _) (s2 & _) _]; split; congruence).
  assert (Fo : DeltaSent.DFol unit hd2 QS (g5 n) q /\ DeltaSent.UFol unit QS (g5 n) q) by (eapply calm_follows; [..|rewrite G5; exact S33|rewrite G5; exact U3|exact St3]; facts). destruct Fo as (C1' & C2').
  assert (Y : DOM (DeltaPast.upto g5 n q) (S n) /\ Same_past unit g5 (DeltaPast.upto g5 n q) n /\ DeltaPast.upto g5 n q (S n) = q) by (eapply dom_snoc; [exact D5|exact Sq|exact E3|exact C1'|exact C2']).
  destruct Y as (D6 & Sp6 & G6). set (g := DeltaPast.upto g5 n q) in *. exists g, n, k.
  assert (B4 : forall i, i <= S (S (S k)) -> g i = g4 i) by (intros i Li; rewrite Sp6, Sp5 by lia; reflexivity).
  assert (B3 : forall i, i <= S (S k) -> g i = g3 i) by (intros i Li; rewrite B4, Sp4 by lia; reflexivity). assert (B2 : forall i, i <= S k -> g i = g2 i) by (intros i Li; rewrite B3, Sp3 by lia; reflexivity).
  assert (B1 : forall i, i <= k -> g i = g1 i) by (intros i Li; rewrite B2, Sp2 by lia; reflexivity).
  replace (k + 1) with (S k) by lia. replace (k + 2) with (S (S k)) by lia. replace (k + 3) with (S (S (S k))) by lia. rewrite (B1 k), (B2 (S k)), (B3 (S (S k))), (B4 (S (S (S k)))), G6 by lia. rewrite (Sp6 n) by lia. rewrite G1, G2, G3, G4, G5.
  assert (Z0 : g 0 = p0) by (rewrite B1, Sp1 by lia; reflexivity).
  split; [exact D6|]. split; [lia|]. split; [rewrite Z0, Ep, T0'; cbn [h_l]; rewrite Lr0, Lw0; auto|]. split; [split; [rewrite T2'; exact W6|congruence]|]. do 3 (split; [auto|]).
  split; [rewrite T2'; intros [X|X]; discriminate X|]. split; [exact Cw|]. split; [congruence|]. split; [reflexivity|]. split; [reflexivity|]. split; [unfold q; cbn [pl_t]; rewrite T3; exact W6|].
  (* the request *)
  assert (Sd : forall i, i <= S n -> TRUN (pl_t unit (g i)) /\ ENV2 (pl_t unit (g i))) by (intros i Li; split; [eapply DeltaSent.trun_p; eapply dom_run; [exact D6|exact Li]|destruct D6 as [_ X _ _ _]; exact (X i Li)]).
  assert (Hg : forall i, i < S n -> PSTEP (g i) (g (S i))) by (destruct D6 as [(_ & X) _ _ _ _]; exact X).
  assert (Wi : forall i j, i <= j <= S n -> WAIT (pl_t unit (g i)) (pl_t unit (g j))).
  { intros i j (Li & Lj). induction Li as [|j Li IH]; [apply DeltaTexts.W_here|]. eapply DeltaTexts.wait_trans; [apply IH; lia|]. eapply DeltaSent.step_waits; [exact (Hg j Lj)|exact (proj2 (Sd (S j) ltac:(lia)))]. }
  intros i Li. destruct (Sd 0 ltac:(lia)) as (R9 & E9). assert (T9 : pl_t unit (g (S n)) = t3) by (rewrite G6; reflexivity). assert (T8 : pl_t unit (g 0) = t0) by congruence.
  assert (S03 : SAME (pl_t unit (g 0)) (pl_t unit (g (S n)))) by (rewrite T8, T9; eapply same_at; [exact T0'|exact T3|congruence|congruence|reflexivity|reflexivity]).
  assert (Q : SAME (pl_t unit (g 0)) (pl_t unit (g i)) /\ STAYS (pl_t unit (g i))) by (eapply same_between; [..|exact R9|exact E9|exact (Wi 0 i ltac:(lia))|exact (Wi i (S n) ltac:(lia))|exact S03|rewrite T9; exact St3]; try eassumption; facts).
  destruct Q as ([q1 _ _ (q2 & _) _] & _). rewrite T8, T0' in q1, q2. split.
  - assert (Y : DeltaDown.grew (h_c unit (t_e unit t0)) (h_c unit (t_e unit (pl_t unit (g i))))) by (rewrite <- T8; exact (asked_grows _ _ (Wi 0 i ltac:(lia)))). destruct Y as (y & Y). rewrite Y, T0' in q1 |- *. cbn [h_c] in *. rewrite length_app in q1. destruct y; [apply app_nil_r|cbn in q1; lia].
  - apply length_zero_iff_nil. unfold nj in q2. cbn [h_n] in q2. exact q2.
Qed.

(** ** Its joint execution *)
Section Joint.
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must) (Q1c : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).
Local Abbreviation JREL := (JointRel unit hd2 QS ck cd sd su).
Local Abbreviation dn J i := (upto_k Client J i).
Local Abbreviation up J i := (upto_k Origin J i).
Theorem joint_moves : exists g n k J, DOM g (S n) /\ k + 3 <= n /\ JREL g (S n) J /\
  (* generated, and not sent *)
  (length (lw (pl_t unit (g 0))) = 0 /\ length (lw (pl_t unit (g k))) = 2 /\ outs ToClient (dn J k) = []) /\
  (* one send ends in the first response, the next one in the second *)
  (length (outs ToClient (dn J (k + 1))) = 10 /\ length (gens (dn J (k + 1))) = 1) /\ (length (outs ToClient (dn J (k + 2))) = 30 /\ length (gens (dn J (k + 2))) = 2) /\ length (outs ToClient (dn J (k + 3))) = 120 /\
  (* the ends *)
  ~ DeltaSide.Closes (up J (k + 3)) /\ DeltaSide.Closes (up J n) /\ ~ DeltaSide.Sees (up J n) /\ DeltaSide.Sees (up J (S n)) /\ ~ DeltaSide.Closes (dn J (S n)) /\
  (* the client never sent the end of its request *)
  (forall i, i <= S n -> outs ToServer (dn J i) = hd2) /\
  (* where the two come from *)
  exists r0 m0 r1 m1, j_causes J = [Cause 0 r0 m0; Cause 1 r1 m1] /\ 0 < r0 < m0 /\ m0 <= k /\ 0 < r1 < m1 /\ m1 <= k /\ m0 < m1 /\
    (forall J', JREL g (S n) J' -> j_causes J' = j_causes J) /\ (forall J', j_causes J' = [Cause 1 r0 m0; Cause 0 r1 m1] -> ~ JREL g (S n) J') /\ (forall J', j_causes J' = [Cause 1 r1 m0; Cause 0 r0 m1] -> ~ JREL g (S n) J').
Proof.
  destruct moving as (g & n & k & D & Ln & (Zr & Z2) & (A1 & A2) & (B1 & B2) & (C1 & C2) & (E1 & E2) & F1 & F2 & F3 & F4 & F5 & F6 & F7).
  assert (X : exists J, JREL g (S n) J) by (eapply joint_there; [..|exact D]; facts). destruct X as (J & A). exists g, n, k, J.
  assert (Sh : forall i, i <= S n -> DShown unit ck sd (g i) (dn J i) /\ UShown unit cd su (g i) (up J i)) by (intros i Li; eapply joint_shows; [..|exact D|exact A|exact Li]; facts).
  assert (Ot : forall i, i <= S n -> length (outs ToClient (dn J i)) = pl_out unit (g i)).
  { intros i Li. destruct (Sh i Li) as ([_ -> _ _ _ _ _ _ _] & _). rewrite length_firstn. pose proof (proj2 (ah_out _ _ _ _ (ahead_w (g i) ltac:(eapply dom_run; [exact D|exact Li])))). lia. }
  assert (Gn : forall i, i <= S n -> lw (pl_t unit (g i)) = W1 -> length (gens (dn J i)) = DeltaSent.started (evs W1) (pl_out unit (g i))) by (intros i Li Ew; destruct (Sh i Li) as ([_ _ _ _ -> _ _ _ _] & _); unfold DeltaSent.gen_out; rewrite Ew; reflexivity).
  split; [exact D|]. split; [exact Ln|]. split; [exact A|]. split; [split; [exact Z2|split; [rewrite A1; reflexivity|apply length_zero_iff_nil; rewrite Ot by lia; exact A2]]|].
  split; [rewrite Ot, Gn, B2 by (lia || congruence); split; reflexivity|]. split; [rewrite Ot, Gn, C2 by (lia || congruence); split; reflexivity|]. split; [rewrite Ot by lia; exact E2|].
  split; [rewrite (us_shut _ _ _ _ _ (proj2 (Sh (k + 3) ltac:(lia)))); exact F1|]. split; [rewrite (us_shut _ _ _ _ _ (proj2 (Sh n ltac:(lia)))); exact F2|]. split; [rewrite (us_end _ _ _ _ _ (proj2 (Sh n ltac:(lia)))); congruence|]. split; [rewrite (us_end _ _ _ _ _ (proj2 (Sh (S n) ltac:(lia)))); exact F4|].
  split; [rewrite (ds_shut _ _ _ _ _ (proj1 (Sh (S n) ltac:(lia)))); congruence|]. split; [intros i Li; rewrite (ds_asked _ _ _ _ _ (proj1 (Sh i Li))); exact (proj1 (F7 i Li))|].
  pose proof (dm_hist _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D) as H. pose proof (jr_all _ _ _ _ _ _ _ _ _ _ A) as La. rewrite F6 in La. pose proof (jr_cause _ _ _ _ _ _ _ _ _ _ A) as Ca. destruct (j_causes J) as [|[s0 r0 m0] [|[s1 r1 m1] [|? ?]]] eqn:Ej; try discriminate La.
  pose proof (Ca 0 _ eq_refl) as C0'. pose proof (Ca 1 _ eq_refl) as C1'.
  assert (By : forall p c, Caused unit g (S n) p c -> p < 2 -> ca_made c <= k) by (intros p c Cc Lp; eapply made_by; [..|exact H|exact Cc|lia|rewrite A1; exact Lp]; facts).
  pose proof (By 0 _ C0' ltac:(lia)) as Lm0. pose proof (By 1 _ C1' ltac:(lia)) as Lm1.
  assert (Sr : forall p c, Caused unit g (S n) p c -> ca_made c <= k -> exists x, nth_error W1 p = Some (x, Some (ca_src c))).
  { intros p c ((x & Ex) & _) Lc. exists x. rewrite <- A1. assert (Y : exists y, lw (pl_t unit (g k)) = lw (pl_t unit (g (ca_made c))) ++ y) by (assert (Z : (exists y, lw (pl_t unit (g k)) = lw (pl_t unit (g (ca_made c))) ++ y) /\ exists y, lr (pl_t unit (g k)) = lr (pl_t unit (g (ca_made c))) ++ y) by (eapply logs_mono; [exact H|lia]); exact (proj1 Z)). destruct Y as (y & ->). apply nth_old. exact Ex. }
  destruct (Sr 0 _ C0' Lm0) as (x0 & X0). destruct (Sr 1 _ C1' Lm1) as (x1 & X1). cbn [ca_src] in X0, X1. injection X0 as _ <-. injection X1 as _ <-.
  destruct C0' as (_ & _ & (M0 & _) & (V0 & _) & N0), C1' as (_ & _ & (M1 & M2) & (V1 & _) & N1). cbn [ca_made ca_read] in *.
  assert (Z0 : m0 <> 0) by (intros ->; lia). assert (Z1 : m1 <> 0) by (intros ->; lia).
  assert (Lt : m0 < m1).
  { destruct m1 as [|i]; [congruence|]. pose proof (step_logs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 H i ltac:(lia))) as St.
    assert (Li : 1 <= length (lw (pl_t unit (g i)))) by (destruct St as [(Q & _)|((_ & (y & Q)) & _)]; rewrite Q in M1; [lia|rewrite length_app in M1; cbn in M1; lia]).
    destruct (jr_cause _ _ _ _ _ _ _ _ _ _ A 0 (Cause 0 r0 m0) ltac:(rewrite Ej; reflexivity)) as (_ & _ & (_ & V) & _). cbn [ca_made] in V. destruct (Nat.le_gt_cases m0 i) as [|Q]; [lia|]. specialize (V i Q). lia. }
  assert (Cs : forall J', JREL g (S n) J' -> j_causes J' = [Cause 0 r0 m0; Cause 1 r1 m1]) by (intros J' A'; rewrite <- Ej; symmetry; eapply causes_same; [exact H|exact A|exact A']).
  exists r0, m0, r1, m1. assert (Y0 : r0 <> 0) by (intros ->; lia). assert (Y1 : r1 <> 0) by (intros ->; lia). split; [reflexivity|]. do 4 (split; [lia|]). split; [exact Lt|]. split; [exact Cs|]. split; intros J' E' A'; rewrite (Cs J' A') in E'; discriminate E'.
Qed.
End Joint.
