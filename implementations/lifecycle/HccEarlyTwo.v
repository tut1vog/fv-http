(** * IV826, IV827: a second request answered ahead of its body, and the
      verdict

    [early_two]: a state in which nginx has finished one request and has
    answered the second one with its five octets of body still to come.
    HAProxy has sent both messages and relayed both responses.  The state
    satisfies [HccEarly.EOrder]; the run of nginx is one of [NgxEarly].  It is
    put together from the parts of [HccLateWit.both_wait_at], and is not given
    here as one run of [HccEarly.egrun]; [HccEarlyRun.run_twice] reaches a
    state of the same shape ([Two]) in one.

    [early_two_safe]: for five places of the client in the one output, the
    record with nginx's second read only begun is safe, and the same record
    with the writer's list left out is a gap.  These are observations of one
    state.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5 RField5.
From FvHttp Require HCCv1 SNTarget.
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
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HccEarlyWit.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation Grun := (kgrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 []).
Local Abbreviation Elog := (elog Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100).
Local Abbreviation Ord := (EOrder unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 hd2 []).
Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation READING := (Reading unit top CF kf 1024 QS [] []).
Local Abbreviation Out s := (out_of unit s).
Lemma z6_heads : map HC.text (b_log (p_back (q_p (fst Z6)))) = [t_exp; t_exp].
Proof. rewrite z6_log. vm_compute. reflexivity. Qed.
Theorem early_two : exists g l1 o c,
  Ord g /\ Whole unit 1024 hd2 QS [] g /\ READING (exec_of unit g) [] None (i_j (g_n unit g)) /\ g_e unit g = E5 /\ Out (g_s unit g) = all5 /\ g_l unit g = snd Z6 /\ p_of unit (g_s unit g) = q_p (fst Z6) /\
  early (i_j (g_n unit g)) = true /\ j_lives (i_j (g_n unit g)) = [l1] /\ j_cur (i_j (g_n unit g)) = Some o /\ j_over (i_j (g_n unit g)) = false /\ o_hand o = true /\ o_left o = true /\ c_ph (o_req o) = IVNgxCaller.PLen c /\ BSC.l_rest c = 5%Z /\
  j_got (i_j (g_n unit g)) = enc (th ++ bd) ++ enc th /\ sent_of unit (g_s unit g) = t_exp ++ t_exp.
Proof.
  destruct both_wait_at as (g1 & g2 & g2' & g3 & g4 & g5 & g5' & g & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Ev) & _ & (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _ & _ & A12) & (j & l & En & (bg & s0 & m0 & tb & s2 & d & c & r & -> & Pc & Ib & S2 & Hd & Md & Rc & Go))).
  assert (G5 : Grun g5) by exact (goes_run _ _ (goes_run _ _ R1 R2) (goes_goes _ _ _ (GoS _ _ _ (Go0 _) R3) (goes_goes _ _ _ R4 (goes_goes _ _ _ R5 R6)))).
  assert (G : Grun g) by exact (goes_run _ _ G5 (goes_goes _ _ _ (GoS _ _ _ (Go0 _) R7) R8)).
  pose proof (late_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G5) as [_ L5 _ _ _ _]. pose proof (late_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [O1 _ O3 O4 _ _]. rewrite En, Ev in L5. clear En Ev R1 R2 R3 R4 R5 R6 R7 R8 G5.
  apply late_runs in L5. destruct head_len as (Tx & Nn).
  assert (Mt : Meth s0 m_post) by (rewrite <- Md; exact (body_meth _ _ _ _ Ib S2 (held_meth _ _ Hd))).
  pose proof (ELBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ L5 (EHead _ _ _ _ _ _ _ _ _ _ 7 s0 true bg (Some m0) tb (Some keptT) [] _ fin1 [l] fin1 [] m_post (rep true) Mt (rep_ok true) eq_refl ltac:(rewrite app_nil_r; symmetry; exact Tx) Nn) (eq_sym (app_nil_r _))) as L6.
  unfold head_of in L6. cbn [j_cur j_lives j_out o_left o_sent o_rest negb andb length skipn app now] in L6. rewrite ?app_nil_r in L6.
  pose proof (JSend Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] (Some (Obj 7 s0 true true true [] true bg (Some m0) tb)) (Some keptT) fin1 [] (enc (th ++ bd) ++ enc th) fin1 [l] Nn) as Y. rewrite app_nil_r in Y.
  pose proof (ELBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fin1 _ L6 (EBase _ _ _ _ _ _ _ _ _ _ _ _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ Y)) eq_refl) as L7.
  unfold head_of in L7. cbn [j_cur o_sent negb andb app] in L7. rewrite ?app_nil_r in L7. change (i3 ++ fin1) with i4 in L7.
  match type of L7 with elog _ _ _ _ _ _ _ _ _ _ _ ?n0 ?e0 => change e0 with E5 in L7; set (gg := Gst unit (g_c unit g) (g_s unit g) (g_l unit g) (g_r unit g) n0 E5) end.
  destruct ends_2 as (_ & _ & _ & _ & (Zi & Zo & Zs)).
  exists gg, l. do 2 eexists. split.
  { split; cbn [gg g_c g_s g_l g_r g_n g_e i_wire i_j j_got]; [exact O1|exact L7|exact O3|exact O4| |rewrite A6, Zi; apply starts_refl]. rewrite A2. exists (enc bd). unfold ReqLineStep.zs. rewrite !map_app. reflexivity. }
  split.
  { split; cbn [gg g_c g_s g_l]; auto; [exact plain_qs|apply Nat.leb_le; vm_compute; reflexivity|apply writes_qs; rewrite A1; apply starts_refl|rewrite A7; reflexivity|]. rewrite A6. unfold NgxHF.Short. rewrite z6_log. vm_compute. discriminate. }
  split.
  { split; [apply HapPartial.AhNone; left; reflexivity| |exact (ConnSafe.sers_texts [] ltac:(constructor))|intros w E; discriminate E|].
    - destruct (writes_qs _ (starts_refl _)) as (z & E). exists z. change (exec_of unit gg) with (exec_of unit g). rewrite A12, E. reflexivity.
    - intros o Eo Lo. cbn [gg g_n i_j j_cur] in Eo. injection Eo as <-. exact (Go _ eq_refl eq_refl). }
  split; [reflexivity|]. split; [cbn [gg g_s]; unfold out_of; rewrite A6; exact Zo|]. split; [exact A5|]. split; [exact A6|]. do 6 (split; [reflexivity|]). split; [exact Pc|]. split; [exact Rc|]. split; [reflexivity|].
  cbn [gg g_s]. unfold sent_of. rewrite A6. unfold sent in Zs. rewrite Zs. rewrite app_assoc. vm_compute. reflexivity.
Qed.

(** ** The verdict *)
Definition no_writer (x : @iobs RField5.qview) : @iobs RField5.qview := IObs None (ir x) (ip x) (ig x) (ic x).
(** For each state of this shape, however it was reached. *)
Record Two (g : gst unit) (l1 : life) (o : obj) (c : BSC.lcfg) : Prop := mkTwo {
  tw_order : Ord g; tw_whole : Whole unit 1024 hd2 QS [] g; tw_reading : READING (exec_of unit g) [] None (i_j (g_n unit g));
  tw_events : g_e unit g = E5; tw_out : Out (g_s unit g) = all5; tw_puts : l_W (g_l unit g) = W5; tw_log : map HC.text (b_log (p_back (p_of unit (g_s unit g)))) = [t_exp; t_exp];
  tw_early : early (i_j (g_n unit g)) = true; tw_lives : j_lives (i_j (g_n unit g)) = [l1]; tw_cur : j_cur (i_j (g_n unit g)) = Some o; tw_open : j_over (i_j (g_n unit g)) = false;
  tw_hand : o_hand o = true; tw_left : o_left o = true; tw_ph : c_ph (o_req o) = IVNgxCaller.PLen c; tw_rest : BSC.l_rest c = 5%Z; tw_got : j_got (i_j (g_n unit g)) = enc (th ++ bd) ++ enc th; tw_sent : sent_of unit (g_s unit g) = t_exp ++ t_exp }.
Definition Verdict (g : gst unit) : Prop := forall cd, cd <= 4 -> exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let v x := merge o x fqs Wc Rc Wu Ru b1 b2 (put 0 E5) (length (l_R (g_l unit g))) (l_W (g_l unit g)) cd mc mu in
  HCCv1.WF (v u) /\ HCCv1.Consistent (v u) /\ HCCv1.Safe (v u) /\ length (ir u) = 1 /\ ip u = Some (length t_exp, length t_exp + length th) /\ HCCv1.Gap (v (no_writer u)).
Theorem two_verdict g l1 o c : Two g l1 o c -> Verdict g.
Proof.
  intros [Od Wh Re A1 A2 Ew Zh A5 A6 A7 A8 A9 A10 A11 A12 A13 A14] cd Lc.
  destruct (early_observed unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same QS [] HapStops.cf_stops NgxHFWitness.calls g l1 o [] [] None cxh (firstn (ends5 cd) all5) cd Od Wh A6 A7 A8 A9 A10)
    as (o1 & u & fqs & Wc & Rc & Wu & Ru & b1 & b2 & mc & mu & V1 & V2 & V3 & _ & V5 & _ & V7 & _ & (m1 & m2 & n & N1 & N2 & N3 & _ & N4)).
  - unfold by_length. rewrite A11. exact Logic.I.
  - destruct (b_log (p_back (p_of unit (g_s unit g)))) as [|m1 [|m2 l]]; try discriminate Zh. injection Zh as H1 H2 H3. exists m1, m2, l, []. split; [reflexivity|]. rewrite A14, H1, H2, app_nil_r. reflexivity.
  - exact Re.
  - repeat constructor; vm_compute; reflexivity.
  - rewrite Ew. intros x s Ix. repeat (destruct Ix as [Ix|Ix]; [injection Ix as _ <-; discriminate|]). destruct Ix.
  - rewrite A2. exists (skipn (ends5 cd) all5). symmetry. apply firstn_skipn.
  - rewrite Ew. exact Lc.
  - rewrite Ew. intros p x Lp Ep. do 5 (destruct cd as [|cd]; [do 4 (destruct p as [|p]; [try lia; injection Ep as <-; apply Nat.leb_le; vm_compute; reflexivity|]); destruct p; discriminate Ep|]). lia.
  - rewrite A1 in *. exists o1, u, fqs, Wc, Rc, Wu, Ru, b1, b2, mc, mu. split; [exact V1|]. split; [exact V2|]. split; [apply V3; constructor|]. split; [exact V7|]. split.
    { destruct (b_log (p_back (p_of unit (g_s unit g)))) as [|x1 [|x2 l]]; try discriminate Zh. injection Zh as H1 H2 _. injection N1 as ->. injection N2 as ->. rewrite N3, H1. rewrite H2 in N4. unfold to_come in N4. rewrite A11, A12 in N4.
      assert (Lt : length t_exp = length th + 5) by (vm_compute; reflexivity). do 2 f_equal. lia. }

    assert (Lx : forall (x : @iobs RField5.qview) l c0, Less (obs_ev x l c0) (obs_ev x l c0)) by (intros x l c0; split; try reflexivity; left; auto).
    assert (Le : forall l c0, Less (obs_ev u l c0) (obs_ev (no_writer u) l c0)) by (intros l c0; split; try reflexivity; [right; reflexivity|left; auto]).
    refine (less_Gap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Lx _ _ _) (Le _ _) (no_conn _) (no_conn _) _ V1 V2). right. reflexivity.
Qed.
Theorem early_two_safe : exists g, Ord g /\ early (i_j (g_n unit g)) = true /\ g_e unit g = E5 /\ Out (g_s unit g) = all5 /\ Verdict g.
Proof.
  destruct early_two as (g & l1 & o & c & Od & Wh & Re & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14). exists g. do 4 (split; [assumption|]).
  apply (two_verdict g l1 o c). split; auto; [rewrite A3; exact z6_W|rewrite A4; exact z6_heads].
Qed.
