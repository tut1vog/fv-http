(** * IV881: a request that is read to its end before it is answered

    The other runs of this step ([HccEarlyRun.run_all]) have each response
    ahead of the body of its request.  Here the handler of nginx asks for the
    body, which writes the 100; the client waits for the 100 and sends the
    body then; nginx reads it for the handler ([Processed]), and answers when
    it has the end.  The programs, the contracts and the client's requests
    are those of [run_all], so that the results on its runs hold here too.

    A run of function models: no octet of it was sent to a real program. *)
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
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HccEarlyWit HccEarlyTwo NgxOctets HapNums NgxPlace HapWire HccWhose.
From IVLife Require Import HccEarlyRun.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.



Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation Ds := (DStar unit Q1 (no_undo unit) 1024).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation Xs := (xstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100).
Local Abbreviation Sst := (Sst unit).
Local Abbreviation had := (had unit hd2).
Local Abbreviation Est := (Est unit).
Local Abbreviation Out s := (out_of unit s).
Local Abbreviation SCENE := (Scene unit 1024 hd2 [q_exp; q_exp] []).

(** ** nginx *)
Local Abbreviation E1 := [Tev 0 false s100].
(** The handler waits for the body; the 100 is written. *)
Definition nP (m0 s0 : cst) : xst := X (at_n None (ob s0 true true false true (start_in [] [] fresh0) (Some m0) []) (enc th) [] true s100 []) E1 (k_wait Processed) [].
(** The body read to its end, and the response written. *)
Definition nQ (m0 s1 : cst) (f : list fev) : xst := X (I (J (Some (ob s1 true false true true (start_in [] [] fresh0) (Some m0) [])) None [] false (enc th ++ enc bd) fin1 [life1 [] [] m0 s1]) true i2) EA (ended (k_wait Processed)) f.
Lemma nginx_plain : exists m0 s0 s1 f, xgoes true x0 (nP m0 s0) /\ xgoes true (nP m0 s0) (nQ m0 s1 f) /\ By_way Processed f /\ stands m0 = Z.of_nat (length th) /\ (NgxLife.scan s0 <> None /\ NgxPartial.Counted s0) /\ got (c_ph m0) = enc th /\
  got (c_ph s1) = enc th ++ enc bd /\ exists ou, c_ph s1 = IVNgxCaller.PEnd (EAcc (enc th ++ enc bd) (Z.of_nat (length t_exp)) ou).
Proof.
  destruct life_a as (h & k & rq & lh & trn & rk & M1 & Gm & Kr & Rk & Gn & An & _ & ((c & Pc & Rc & Ct & Sc) & St0) & s1 & M2 & (ou & Es1) & d & Hd & Md). cbv zeta in *.
  set (bg := start_in [] [] fresh0) in *. set (m0 := IVNgxCaller.St (IVNgxCaller.PClose h k) rq lh trn) in *. set (s0 := IVNgxCaller.St (IVNgxCaller.body_of rq h k) (with_keep rq rk) lh (trn ++ [CaClose])) in *.
  assert (Ac : accepted s1) by (do 3 eexists; exact Es1). assert (Gs : got (c_ph s1) = enc th ++ enc bd) by (rewrite Es1; reflexivity).
  pose proof (to_handler true [] None false [] [] [] [] [] h k rq lh trn rk [] (enc th) c ltac:(apply (BFirst _ _ SI.new_request); [reflexivity|repeat split]) M1 Gm Kr Rk Pc) as S2.
  fold bg m0 s0 in S2. cbn [app] in S2. set (o1 := ob s0 true true false true bg (Some m0) []) in *. assert (Tc : (0 < to_come s0)%Z) by (unfold to_come; rewrite Pc, Rc; reflexivity).
  assert (S3 : xgoes true (X (at_n None o1 (enc th) [] false [] []) [] c1 []) (nP m0 s0)).
  { eapply XgS; [eapply XgS; [eapply XgS; [apply Xg0|]|]|].
    - apply (XCall _ _ _ _ _ _ _ _ _ _ _ true (at_n None o1 (enc th) [] false [] []) [] c1 [] Processed); reflexivity.
    - refine (XStay _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ (with_call c1 (Inside Processed)) [] (I1Hundred Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 (J (Some o1) None [] false (enc th) [] []) [] o1 [] eq_refl eq_refl eq_refl eq_refl An) eq_refl _). do 2 eexists. repeat split.
    - eapply (XReadAgain _ _ _ _ _ _ _ _ _ _ _ true (at_n None o1 (enc th) [] true s100 [])); [reflexivity|exact Tc|reflexivity]. }
  assert (Wk : at_work (k_wait Processed)) by (split; [split; reflexivity|right; right; reflexivity]).
  destruct (xbody true false None bg (Some m0) [] [] true s100 [] E1 (k_wait Processed) s0 s1 Wk M2 Ac ltac:(eauto) (enc th) []) as (e & f' & Ge & Bw & G2).
  rewrite Gs, Gn in Ge. apply app_inv_head in Ge. subst e. cbn [app] in G2.
  pose proof (XEnd _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ (k_wait Processed) f' _ _ (one_quiet _ _ true s100 E1 (JBody _ _ _ _ _ _ _ _ _ 7 s1 false [] true bg m0 [] None [] (enc th ++ enc bd) [] [] Ac) eq_refl eq_refl) eq_refl eq_refl eq_refl eq_refl Wk) as S7.
  destruct head_len as (Tx & Nn).
  set (o2 := ob s1 true false false true bg (Some m0) []) in *. set (o3 := ob s1 true false true true bg (Some m0) []). set (l1 := life1 [] [] m0 s1).
  assert (S8 : Xs true (X (I (J (Some o2) None [] false (enc th ++ enc bd) [] [l1]) true s100) E1 (ended (k_wait Processed)) f') (X (I (J (Some o3) None fin1 false (enc th ++ enc bd) [] [l1]) true s100) EA (ended (k_wait Processed)) f')).
  { pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ true s100 [] E1 (EBase _ _ _ _ _ _ _ _ _ _ _ _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ (JHead Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] 7 s1 true bg (Some m0) [] None [] (enc th ++ enc bd) [] [l1] fin1 [] d (rep true) Hd (rep_ok true) eq_refl ltac:(rewrite app_nil_r, Md; symmetry; exact Tx) Nn))) eq_refl) as X.
    refine (XStay _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ (ended (k_wait Processed)) f' X eq_refl _). do 2 eexists. repeat split. }
  assert (S9 : Xs true (X (I (J (Some o3) None fin1 false (enc th ++ enc bd) [] [l1]) true s100) EA (ended (k_wait Processed)) f') (nQ m0 s1 f')).
  { pose proof (JSend Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] (Some o3) None fin1 [] (enc th ++ enc bd) [] [l1] Nn) as Y. rewrite app_nil_r in Y.
    pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ true s100 fin1 EA (EBase _ _ _ _ _ _ _ _ _ _ _ _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ Y)) eq_refl) as X.
    refine (XStay _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ (ended (k_wait Processed)) f' X eq_refl _). do 2 eexists. repeat split. }
  exists m0, s0, s1, f'. split; [exact (xgoes_app _ _ _ _ S2 S3)|]. split; [exact (XgS _ _ _ _ (XgS _ _ _ _ (XgS _ _ _ _ G2 S7) S8) S9)|]. split; [exact Bw|]. split; [exact St0|]. split; [split; assumption|]. split; [exact Gm|]. split; [exact Gs|]. exists ou. exact Es1.
Qed.

(** ** The run *)
Local Transparent Y1 Y2 Y3 Y4 Y5 Y6.
Lemma plain_logs : map (whole_text bd) (b_log (p_back (q_p (fst Y3)))) = [t_exp] /\ map (whole_text bd) (b_log (p_back (q_p (fst Y6)))) = [t_exp].
Proof. split; vm_compute; reflexivity. Qed.
Local Opaque Y1 Y2 Y3 Y4 Y5 Y6.
Theorem run_plain : exists p q l,
  Erun2 p /\ go p q /\
  (* the 100 is with the client, nothing of the body was sent, and there is no response *)
  (h_c unit p = hd2 /\ h_r unit p = th /\ Out (h_s unit p) = s100 /\ x_e (h_n unit p) = E1 /\ x_f (h_n unit p) = [] /\ j_lives (x_j (h_n unit p)) = [] /\ Hap_at p Y3 /\ SCENE (gof unit p)) /\
  (* the body was read for the handler, each octet of it, and the response is with the client *)
  (h_c unit q = hd2 ++ bd /\ h_r unit q = th ++ bd /\ Out (h_s unit q) = s100 ++ out1 /\ early (x_j (h_n unit q)) = false /\ x_e (h_n unit q) = EA /\ j_lives (x_j (h_n unit q)) = [l] /\ j_over (x_j (h_n unit q)) = false /\
    (forall h r, Went h 0 r (x_f (h_n unit q)) <-> h = Processed /\ (Z.of_nat (length th) <= r < Z.of_nat (length t_exp))%Z) /\ Hap_at q Y6 /\ SCENE (gof unit q)).
Proof.
  destruct exp_parts as (trA & wA & wB & y1 & y2 & wC & RA & VA & GA & SA & CA & DA & HA & FA & StB & DB & HB' & Y1' & H1' & Y2' & H2' & Y3' & HC' & DC & FC).
  destruct run_1 as (R1 & R2 & R3 & R4). destruct puts_1 as (P1 & P2 & P3 & P4). destruct ends_1 as ((_ & _ & T2) & (I3 & O3 & T3) & I4 & (I5 & O5 & T5) & (I6 & O6 & T6)). destruct at_1 as ((N1 & N2 & N3 & N4 & N5) & (K1 & K2 & K3 & K4) & _). destruct states_eq as (Q1' & Q4' & _).
  destruct nginx_plain as (m0 & s0 & s1 & f & G1 & G2 & Bw & Sm & (Sc & Ct) & Gm & Gs & ou & Es1). destruct plain_logs as (Lg3 & Lg6).
  set (b0 := begin unit Q1 false hd2). set (f0 := front0 unit b0). set (f3 := Fr unit b0 [] b0 ([] ++ trA) (LOut, wA)).
  assert (Hf0 : forall q, had (Sst f0 q) = hd2) by (intros q; vm_compute; reflexivity).
  assert (Hf3 : forall q, had (Sst f3 q) = hd2) by (intros q; unfold f3; rewrite (had_more _ _ _ [] trA _ (LOut, b0)), VA, app_nil_r; exact (Hf0 q)).
  assert (Hc3 : starts (had (Sst f3 q0)) hd2) by (rewrite Hf3; apply starts_refl).
  assert (W0 : starts (p_in (q_p q0)) []) by (exists []; reflexivity).
  assert (C1 : Hchain hd2 [] (Sst f0 q0) l0 (Sst f3 (fst Y2)) (snd Y2)).
  { refine (chain_app _ _ _ _ _ _ _ _ (HCS _ _ _ _ _ _ _ _ (star_chain hd2 f0 [] q0 l0 trA (LOut, wA) N1 RA W0 _) _) (hgo_pair hd2 f3 [] Y1 cC Y2 R1 P1 Hc3)).
    - change (starts (had (Sst f3 q0)) hd2). exact Hc3.
    - rewrite Q1'. change (Hone hd2 [] (Sst f3 (fst (q0, l0))) (snd (q0, l0)) (Sst f3 (fst (hread (q0, l0) 3 h_part))) (snd (hread (q0, l0) 3 h_part))). apply read_one; auto. }
  set (p := Est hd2 (Sst f3 (fst Y3)) (snd Y3) th (nP m0 s0)).
  assert (A1 : go (Est hd2 (Sst f0 q0) l0 [] x0) p).
  { refine (go_app _ _ _ (go_app _ _ _ (go_chain hd2 _ _ _ _ [] x0 C1) (go_net _ _ _ [] _ th _)) (go_app _ _ _ (go_ngx _ _ _ _ _ _ G1 _ _) (go_chain _ _ _ _ _ _ (nP m0 s0) (hgo_pair hd2 f3 s100 Y2 cD Y3 R2 P2 Hc3)))).
    - unfold sent_of, p_of. cbn [s_q]. unfold sent in T2. rewrite T2. apply starts_b_of, starts_refl.
    - exists []. symmetry. apply app_nil_r.
    - apply reads_all; [exists []; symmetry; apply app_nil_r|reflexivity]. }
  assert (Rp : Erun2 p) by (refine (go_run _ _ _ A1); apply EG0).
  (* the body through HAProxy *)
  set (f4 := move unit f3 (HapDemux.DFwd unit bd bd) (LOut, wB)). set (f5 := move unit f4 (DEnter unit) y1). set (f6 := move unit f5 (DDone unit) y2). set (f7 := move unit f6 (DReturn unit) (LOut, wC)).
  assert (Hf4 : forall q, had (Sst f4 q) = hd2 ++ bd) by (intros q; unfold f4, move; rewrite (had_more _ _ _ _ _ _ (LOut, wA)); change (had (Sst f3 q) ++ d_recvd unit [HapDemux.DFwd unit bd bd] = hd2 ++ bd); rewrite Hf3; reflexivity).
  assert (Hf5 : forall q, had (Sst f5 q) = hd2 ++ bd) by (intros q; unfold f5, move; rewrite (had_more _ _ _ _ _ _ (LOut, wB)); change (had (Sst f4 q) ++ [] = hd2 ++ bd); rewrite Hf4; apply app_nil_r).
  assert (Hf6 : forall q, had (Sst f6 q) = hd2 ++ bd) by (intros q; unfold f6, move; rewrite (had_more _ _ _ _ _ _ y1); change (had (Sst f5 q) ++ [] = hd2 ++ bd); rewrite Hf5; apply app_nil_r).
  assert (Hf7 : forall q, had (Sst f7 q) = hd2 ++ bd) by (intros q; unfold f7, move; rewrite (had_more _ _ _ _ _ _ y2); change (had (Sst f6 q) ++ [] = hd2 ++ bd); rewrite Hf6; apply app_nil_r).
  assert (Hc7 : starts (had (Sst f7 q0)) (hd2 ++ bd)) by (rewrite Hf7; apply starts_refl).
  assert (I3' : starts (p_in (q_p (fst Y3))) s100) by (rewrite I3; apply starts_refl). assert (I4' : starts (p_in (q_p (fst Y4))) s100) by (rewrite I4; apply starts_refl).
  assert (D1 : Hone (hd2 ++ bd) s100 (Sst f3 (fst Y3)) (snd Y3) (Sst f4 (fst Y4)) (snd Y4)).
  { rewrite Q4'. refine (more_one _ _ f3 Y3 _ (LOut, wB) bd h_part h_exp 3 I3' _ K1 StB HA HB' _ ltac:(discriminate) K2 K3 _); [rewrite Hf4; apply starts_refl|change (cur unit f3) with wA; cbn [snd]; rewrite DB, DA; reflexivity|intros X; rewrite X in K4; discriminate K4]. }
  assert (D2 : Hone (hd2 ++ bd) s100 (Sst f4 (fst Y4)) (snd Y4) (Sst f5 (fst Y4)) (snd Y4)).
  { refine (same_one _ _ f4 (fst Y4) (snd Y4) _ y1 I4' _ Y1' (eq_trans H1' (eq_sym HB'))). change (starts (had (Sst f5 (fst Y4))) (hd2 ++ bd)). rewrite Hf5. apply starts_refl. }
  assert (D3 : Hone (hd2 ++ bd) s100 (Sst f5 (fst Y4)) (snd Y4) (Sst f6 (fst Y4)) (snd Y4)).
  { refine (same_one _ _ f5 (fst Y4) (snd Y4) _ y2 I4' _ Y2' (eq_trans H2' (eq_sym H1'))). change (starts (had (Sst f6 (fst Y4))) (hd2 ++ bd)). rewrite Hf6. apply starts_refl. }
  assert (D4 : Hone (hd2 ++ bd) s100 (Sst f6 (fst Y4)) (snd Y4) (Sst f7 (fst Y4)) (snd Y4)).
  { refine (same_one _ _ f6 (fst Y4) (snd Y4) _ (LOut, wC) I4' _ Y3' (eq_trans HC' (eq_sym H2'))). change (starts (had (Sst f7 (fst Y4))) (hd2 ++ bd)). rewrite Hf7. apply starts_refl. }
  assert (C2 : Hchain (hd2 ++ bd) s100 (Sst f3 (fst Y3)) (snd Y3) (Sst f7 (fst Y5)) (snd Y5)).
  { refine (chain_app _ _ _ _ _ _ _ _ _ (hgo_pair (hd2 ++ bd) f7 s100 Y4 cE Y5 R3 P3 Hc7)). eapply HCS; [|exact D4]. eapply HCS; [|exact D3]. eapply HCS; [|exact D2]. eapply HCS; [apply HC0|exact D1]. }
  set (nq := nQ m0 s1 f) in *. set (q := Est (hd2 ++ bd) (Sst f7 (fst Y6)) (snd Y6) (th ++ bd) nq).
  assert (Gz : exists z, enc (th ++ bd) = (enc th ++ enc bd) ++ z) by (exists []; rewrite app_nil_r; unfold ReqLineStep.zs; apply map_app).
  assert (S1c : starts (hd2 ++ bd) all_c) by (exists (hd2 ++ bd); unfold all_c; rewrite <- !app_assoc; reflexivity).
  assert (A2 : go p q).
  { refine (go_app _ _ _ (go_client _ _ _ _ _ bd S1c) (go_app _ _ _ (go_chain _ _ _ _ _ _ (nP m0 s0) C2) (go_app _ _ _ (go_net _ _ _ _ _ bd _) (go_app _ _ _ (go_ngx _ _ _ _ _ _ G2 Gz (reads_all _ nq Gz (way_lost _ _ Bw))) (go_chain _ _ _ _ _ _ nq (hgo_pair (hd2 ++ bd) f7 i2 Y5 cB Y6 R4 P4 Hc7)))))).
    unfold sent_of, p_of. cbn [s_q]. unfold sent in T5. rewrite T5. apply starts_b_of, starts_refl. }
  exists p, q, (life1 [] [] m0 s1). split; [exact Rp|]. split; [exact A2|]. split.
  - do 2 (split; [reflexivity|]). split; [exact O3|]. do 3 (split; [reflexivity|]). split; [split; reflexivity|].
    refine (scene_at hd2 f3 (fst Y3) _ _ _ [t_exp] _ (or_introl eq_refl) FA (or_introl GA) (or_intror (conj SA (conj HA CA))) Lg3 short1 _); [exists (bd ++ hd2 ++ bd); reflexivity|]. intros o Eo _. injection Eo as <-. split; assumption.
  - do 2 (split; [reflexivity|]). split; [exact O6|]. do 4 (split; [reflexivity|]). split.
    + destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (go_run _ _ Rp A2)) as (_ & Xb). change (h_n unit q) with nq in Xb.
      destruct (fate_past Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same nq 0 _ Xb eq_refl) as (h1 & Be & X1 & X2).
      assert (Le : stands (l_end (life1 [] [] m0 s1)) = Z.of_nat (length t_exp)) by (unfold life1; cbn [l_end]; unfold stands; rewrite Es1; reflexivity). rewrite Le in Be. rewrite <- Be in *. change (stands (l_at (life1 [] [] m0 s1))) with (stands m0) in *. rewrite Sm in *.
      change (x_f nq) with f in X1, X2. change (x_f (h_n unit q)) with f.
      assert (Wd : forall h' r, Went h' 0 r f -> h' = Processed) by (intros h' r (a & b & Ip & _); exact (proj1 (Forall_forall _ _) Bw _ Ip)).
      intros h' r. split; [intros Wt; split; [exact (Wd _ _ Wt)|exact (proj2 (X2 _ _ Wt))]|]. intros (-> & Q). pose proof (X1 r Q) as Wt. rewrite <- (Wd _ _ Wt) at 1. exact Wt.
    + split; [split; reflexivity|]. destruct DC as (_ & _ & Dn & Bk & _).
      refine (scene_at (hd2 ++ bd) f7 (fst Y6) _ _ _ [t_exp] S1c (or_introl eq_refl) FC (or_intror Bk) (or_introl Dn) Lg6 short1 _). intros o Eo Lo. injection Eo as <-. discriminate Lo.
Qed.
