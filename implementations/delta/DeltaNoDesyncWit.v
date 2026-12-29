(** * IV1009 (file DeltaNoDesyncWit): the deeds of seven kinds of execution

    - [reused_deeds]: two requests on one connection; 100 (Continue) before
      each final response; two final responses with the same octets, each for
      its own request; the rest of a request that nginx answered early is
      read and dropped, and the connection is used again;
    - [early_deeds]: a final response that the client has read while nginx
      has not read its request whole;
    - [stream_deeds]: a response that HAProxy is passing on, and from there
      the two ways: nginx sends the rest, or closes before the end.

    Each names the deeds, so that the extraction is seen to keep them, and
    each history is one of [haproxy_nginx_sd2_no_desync].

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
From FvHttp Require Import HXPledge HXReply HXWrite HFXOctets.
From IVDelta Require Import DeltaJoint DeltaFlowWit DeltaFact DeltaFactWit DeltaFactTR.
From FvHttp Require TRCommon TRDesync.
Local Abbreviation FA := (FactAt unit QS).
Local Abbreviation rf := ((Front, HFXOctets.ToClient) : line).
From IVDelta Require Import DeltaLaid DeltaSeen DeltaCore DeltaHalf DeltaNoDesync.
From IVDelta Require DeltaPartial.
From IVDelta Require DeltaFinal.
From FvHttp Require TRUnits.
Local Abbreviation SEEN := (Seen unit hd2 QS).
Local Abbreviation DEEDS := (IV_deeds unit hd2 QS rstrict).
Local Abbreviation TOOK := (IV_took unit hd2 QS rstrict).
Local Abbreviation UNSENT := (IV_unsent unit hd2 QS rstrict).
Local Abbreviation fq := ((Front, HFXOctets.ToServer) : line).
Local Abbreviation br := ((Back, HFXOctets.ToClient) : line).
Local Abbreviation bq := ((Back, HFXOctets.ToServer) : line).
Local Abbreviation LX := (length t_exp).

(** ** A state in which nothing is on the way, as a history

    A history of the domain may begin at any state that the programs reach
    and at which no response is being passed on. *)
Lemma still_dom t : TRUN t -> ENV2 t -> DeltaUp.Stays unit QS t -> exists p, pl_t unit p = t /\ PLRUN p /\ SDOM (fun _ => Whole unit p) 0.
Proof.
  intros R E S. assert (X : exists p, PLRUN p /\ pl_t unit p = t) by (eapply refine_run; [..|exact R]; facts). destruct X as (p & Rp & <-). exists p. split; [reflexivity|]. split; [exact Rp|].
  split; [eauto|intros k L; lia|exact E|intros k L; lia|exact S|intros k L; lia|intros k L; lia].
Qed.
(** The client reads all that HAProxy wrote. *)
Lemma all_read t : TRUN t -> ENV2 t -> DeltaUp.Stays unit QS t -> t_k unit t = cli0 -> exists t', t_e unit t' = t_e unit t /\ TRUN t' /\ ENV2 t' /\ DeltaUp.Stays unit QS t' /\ c_evs (t_k unit t') = evs (wrote t).
Proof.
  intros R E S K0. assert (Q : Reads_on DeltaFinal.cd0 DeltaFinal.cd0 DeltaFinal.sd0 DeltaFinal.sd0 t) by (apply wit_reads; first [reflexivity|assumption]). destruct Q as (gd & gu & _ & Q). destruct (Q _ (le_n _)) as (k & dd & du & W & Ev & _).
  exists (HccTwoSeen.T2 unit (t_e unit t) (t_n unit t) k). assert (X : TRUN (HccTwoSeen.T2 unit (t_e unit t) (t_n unit t) k) /\ ENV2 (HccTwoSeen.T2 unit (t_e unit t) (t_n unit t) k)) by (eapply DeltaTexts.wait_run; [exact R|exact E|exact W]).
  split; [reflexivity|]. split; [exact (proj1 X)|]. split; [exact (proj2 X)|]. split; [exact S|]. change (c_evs k = evs (wrote t)). rewrite Ev. apply firstn_all2. unfold evs. rewrite length_map. apply le_n.
Qed.
Theorem reused_there : exists t, TRUN t /\ ENV2 t /\ DeltaUp.Stays unit QS t /\ c_evs (t_k unit t) = evs W5 /\ Hap_at (t_e unit t) U6 /\ x_e (h_n unit (t_e unit t)) = E5 /\ length (j_lives (x_j (h_n unit (t_e unit t)))) = 2 /\ h_c unit (t_e unit t) = all_c.
Proof.
  destruct run_all as (a & b & c & d & e & l1 & o & cc & (Ra & G1 & G2 & G3 & G4 & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (f & l2 & o2 & G5 & Hc & _ & Pf & _ & _ & Hf5 & Jl & _ & _ & _ & _ & _ & Sf) & _).
  pose proof (go_run _ _ (go_run _ _ (go_run _ _ (go_run _ _ (go_run _ _ Ra G1) G2) G3) G4) G5) as Rf.
  assert (Lf : l_W (h_l unit f) = W5) by (rewrite (proj2 Pf); exact u6_W). assert (Nf : forall x, ~ In (x, None) (l_W (h_l unit f))) by (rewrite Lf; apply none_of; reflexivity).
  destruct (unread f Rf ltac:(split; [exact Sf|exact exp_dom]) Nf) as (t & <- & Rt & Et & K0).
  destruct (all_read t Rt Et) as (t' & Te & R' & E' & S' & Lg); [|exact K0|].
  { apply stays_msg. intros o0 I. rewrite (otexts_bd t _ Sf Pf) in I. exact (texts_u6 o0 I). }
  exists t'. rewrite Te. do 3 (split; [assumption|]). split; [rewrite Lg, Lf; reflexivity|]. split; [exact Pf|]. split; [exact Hf5|]. split; [rewrite Jl; reflexivity|exact Hc].
Qed.
Theorem early_there : exists t, TRUN t /\ ENV2 t /\ DeltaUp.Stays unit QS t /\ c_evs (t_k unit t) = evs HccTwoWit.W1 /\ Hap_at (t_e unit t) V2 /\ x_e (h_n unit (t_e unit t)) = EA /\ length (j_lives (x_j (h_n unit (t_e unit t)))) = 0 /\ h_c unit (t_e unit t) = hd2 /\ NgxPartial.ngx_ip (x_j (h_n unit (t_e unit t))) = Some (0, 81).
Proof.
  destruct run_all as (a & b & c & d & e & l1 & o & cc & (Ra & _ & _ & _ & _ & (Ha1 & _ & _ & Ha4 & Ha5 & _ & Ha7) & _) & (Pa & _) & Ia & _ & _ & (_ & Sa & _) & _).
  assert (La : l_W (h_l unit a) = HccTwoWit.W1) by (rewrite (proj2 Pa); vm_compute; reflexivity). assert (Na : forall x, ~ In (x, None) (l_W (h_l unit a))) by (rewrite La; apply none_of; reflexivity).
  destruct (unread a Ra ltac:(split; [exact Sa|exact exp_dom]) Na) as (t & <- & Rt & Et & K0).
  destruct (all_read t Rt Et) as (t' & Te & R' & E' & S' & Lg); [|exact K0|].
  { apply stays_msg. intros o0 I. rewrite (otexts_bd t _ Sa Pa) in I. exact (texts_v2 o0 I). }
  exists t'. rewrite Te. do 3 (split; [assumption|]). split; [rewrite Lg, La; reflexivity|]. split; [exact Pa|]. split; [exact Ha5|]. split; [rewrite Ha7; reflexivity|]. split; [exact Ha1|]. rewrite Ia. vm_compute. reflexivity.
Qed.

(** ** What the views of such a state have *)
Definition down_of (x : qst * lst) (l : list wev) : list (nat * bool * bytes) := map (ev_tx (p_out (at_ x))) (evs l).
Definition up_of (l : list tev) : list (nat * bool * bytes) := map (fun te => (t_no te, t_fin te, t_txt te)) l.
Section Still.
Variables (p : plus unit) (x : qst * lst) (l : list wev) (ev : list tev) (n : nat).
Let t := pl_t unit p.
Let h := (fun _ : nat => Whole unit p).
Hypotheses (Rp : PLRUN p) (Dh : SDOM h 0) (Lg : c_evs (t_k unit t) = evs l) (Hx : Hap_at (t_e unit t) x) (Lw : l_W (snd x) = l) (Eu : x_e (h_n unit (t_e unit t)) = ev) (Jl : length (j_lives (x_j (h_n unit (t_e unit t)))) = n)
  (Ls : at_us (txs (down_of x l)) (length l) = length (p_out (at_ x))).
Lemma still_run : FRUN (Whole unit p). Proof. eapply waits_too. exact Rp. Qed.
Lemma still_out : out_items unit (Whole unit p) = down_of x l.
Proof. unfold out_items, down_of. cbn [Whole st_p]. change (pl_t unit p) with t. rewrite (proj1 Hx), (proj2 Hx), Lw. reflexivity. Qed.
Lemma still_len : length (c_log (t_k unit t)) = length l.
Proof. assert (X : length (c_evs (t_k unit t)) = length (evs l)) by (rewrite Lg; reflexivity). unfold evs in X. rewrite length_map in X. unfold c_evs in X. rewrite length_map in X. exact X. Qed.
Lemma still_joint : exists J, SJRel unit hd2 QS DeltaFinal.cd0 DeltaFinal.cu0 DeltaFinal.sd0 DeltaFinal.su0 hstd h 0 J.
Proof. eapply sjoint_there; [..|exact Dh]; first [facts|reflexivity]. Qed.
(** All that HAProxy wrote was sent and has come. *)
Lemma still_sent : st_out unit (Whole unit p) = length (p_out (at_ x)) /\ length (text unit (Whole unit p)) = length (p_out (at_ x)) /\ length l <= DeltaFlow.made unit (Whole unit p).
Proof.
  destruct still_joint as (J & A). assert (Q : length (c_log (t_k unit (at_t (h 0)))) <= DeltaFlow.made unit (h 0) /\ at_us (txs (out_items unit (h 0))) (length (c_log (t_k unit (at_t (h 0))))) <= st_got unit (h 0)) by (eapply down_got; [..|exact Dh|exact A|apply le_n]; first [facts|reflexivity]).
  destruct Q as (Q1 & Q2). change (at_t (h 0)) with t in Q1, Q2. rewrite still_len in Q1, Q2. change (h 0) with (Whole unit p) in Q1, Q2. rewrite still_out, Ls in Q2.
  assert (Z : length (cgot (at_t (Whole unit p))) <= st_got unit (Whole unit p) <= st_out unit (Whole unit p) /\ st_out unit (Whole unit p) <= length (the (Whole unit p)) /\ (st_shut unit (Whole unit p) = true -> st_c unit (Whole unit p) <> None -> st_fate unit (Whole unit p) <> RplyStream.Runs) /\ (st_ceof unit (Whole unit p) = true -> st_shut unit (Whole unit p) = true /\ st_got unit (Whole unit p) = st_out unit (Whole unit p))) by (eapply outs_s; [..|exact still_run]; facts).
  assert (T : length (text unit (Whole unit p)) = length (p_out (at_ x))) by (unfold text; cbn [Whole st_p st_c]; rewrite app_nil_r; change (pl_t unit p) with t; rewrite (proj1 Hx); reflexivity). unfold bytes in *. split; [lia|]. split; [exact T|exact Q1].
Qed.
Lemma still_front f : ViewFact Front (down_state unit hd2 QS (Whole unit p)) f -> SEEN h 0 0 f. Proof. exact (SE_view unit hd2 QS h 0 0 Front f). Qed.
Lemma still_back f : ViewFact Back (up_state unit QS (Whole unit p)) f -> SEEN h 0 0 f. Proof. exact (SE_view unit hd2 QS h 0 0 Back f). Qed.
Lemma still_gave q i fin tx : nth_error (down_of x l) q = Some (i, fin, tx) -> SEEN h 0 0 (FGave Front q i (at_us (txs (down_of x l)) q) tx fin).
Proof.
  intros E. apply still_front, VF_gave. unfold down_state. cbn [v_gave]. unfold last_item. cbn [Whole st_c]. rewrite app_nil_r. fold (Whole unit p). change (Str p None (pl_out unit p) (length (cgot (pl_t unit p))) RplyStream.Runs (pl_shut unit p) (pl_ceof unit p)) with (Whole unit p).
  rewrite still_out. refine (gave_nth _ _ q (i, fin, tx) _ E). destruct still_sent as (_ & _ & Q). pose proof (nth_lt _ _ _ E) as Lq. unfold down_of, evs in Lq. rewrite !length_map in Lq. exact (Nat.lt_le_trans _ _ _ Lq (Nat.le_trans _ _ _ Q (Nat.le_add_r _ _))).
Qed.
Lemma still_read q i fin tx : nth_error (down_of x l) q = Some (i, fin, tx) -> SEEN h 0 0 (FRead Front q i (at_us (txs (down_of x l)) q) (at_us (txs (down_of x l)) (S q)) fin).
Proof.
  intros E. apply still_front, VF_read. unfold down_state. cbn [v_read]. rewrite still_out. cbn [Whole st_p]. change (pl_t unit p) with t. rewrite still_len. refine (read_nth _ _ q (i, fin, tx) _ E). pose proof (nth_lt _ _ _ E) as Lq. unfold down_of, evs in Lq. rewrite !length_map in Lq. exact Lq.
Qed.
Lemma still_gave_up q i fin tx : nth_error (up_of ev) q = Some (i, fin, tx) -> SEEN h 0 0 (FGave Back q i (at_us (txs (up_of ev)) q) tx fin).
Proof.
  intros E. apply still_back, VF_gave. unfold up_state, up_items. cbn [v_gave Whole st_p]. change (pl_t unit p) with t. rewrite Eu. exact (gave_nth (up_of ev) _ q (i, fin, tx) (nth_lt _ _ _ E) E).
Qed.
Lemma still_front_sent : exists z, SEEN h 0 0 (FSent Front HFXOctets.ToClient z) /\ length z = length (p_out (at_ x)).
Proof. eexists. split; [apply still_front, VF_rsp|]. unfold down_state. cbn [v_rsp]. destruct still_sent as (Q1 & Q2 & _). rewrite Q1, <- Q2, List.firstn_all. reflexivity. Qed.
Lemma still_put i a k : In (i, a, k) (put_ (map ser QS) (length (h_c unit (t_e unit t)))) -> SEEN h 0 0 (FPut Front i a k).
Proof. intros I. apply still_front, VF_put. exact I. Qed.
Lemma still_put_up i a k : In (i, a, k) (put_ (DeltaTexts.otexts unit QS t) (length (sent x))) -> SEEN h 0 0 (FPut Back i a k).
Proof. intros I. apply still_back, VF_put. unfold up_state. cbn [v_put Whole st_p]. change (pl_t unit p) with t. unfold sent_of. rewrite (proj1 Hx). exact I. Qed.
Lemma still_took_up i : i < n -> SEEN h 0 0 (FTook Back i (at_us (DeltaTexts.otexts unit QS t) i) (at_us (DeltaTexts.otexts unit QS t) (S i))).
Proof. intros I. apply still_back, VF_took. unfold up_state. cbn [v_took Whole st_p]. change (pl_t unit p) with t. apply took_in. exact (eq_ind_r (fun m => i < m) I Jl). Qed.
Lemma still_cause q m : nth_error (map snd l) q = Some (Some m) -> exists rd md, SEEN h 0 0 (FFrom q m rd md).
Proof.
  intros E. destruct still_joint as (J & A). eapply cause_seen; [..|exact Dh|exact A|apply le_n|]; try facts; try reflexivity. unfold DeltaFlowJoint.sources. cbn [h Whole st_c st_p]. rewrite app_nil_r. change (pl_t unit p) with t. rewrite (proj2 Hx), Lw. exact E.
Qed.
(** The request that a response is for, by the place where it begins. *)
Lemma still_asked q i a tx fin : SEEN h 0 0 (FGave Front q i a tx fin) -> Stands (Seen_to unit hd2 QS h 0) Front i (at_us (map ser QS) i).
Proof.
  intros G. assert (X : (forall p i a t fin, SEEN h 0 0 (FGave Front p i a t fin) -> Asked_of unit hd2 QS h 0 0 Front i) /\ (forall g, SEEN h 0 0 (FGoing g) -> Asked_of unit hd2 QS h 0 0 Front (go_no g))) by (eapply asked_seen with (ck := DeltaFinal.cd0) (cd := DeltaFinal.cd0) (sd := DeltaFinal.sd0) (su := DeltaFinal.sd0) (hr := hstd); [..|exact Dh|apply le_n]; first [facts|reflexivity]).
  destruct (proj1 X _ _ _ _ _ G) as [->|(j & a0 & e & -> & T)]; [left; split; reflexivity|]. right. exists 0, j, a0. split; [reflexivity|]. split; [apply le_n|]. inversion T as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | |i0 a1 e0 I| | | | |]; subst. cbn [down_state v_took] in I. apply (took_from 1024) in I as (_ & Q1 & Q2). subst e. subst a0. exact T.
Qed.
End Still.

(** ** Two requests on one connection, with 100 (Continue), final responses
       ahead of the bodies, two equal responses, and the bodies discarded

    The client has read four responses.  The two final ones have the same
    octets; each is given for its own request. *)
Lemma u6_items : down_of U6 W5 = [(0, false, firstn 25 (p_out (at_ U6))); (0, true, at_place (p_out (at_ U6)) (25, 120)); (1, false, at_place (p_out (at_ U6)) (120, 145)); (1, true, at_place (p_out (at_ U6)) (25, 120))]. Proof. vm_compute. reflexivity. Qed.
Lemma u6_at : (at_us (txs (down_of U6 W5)) 0 = 0 /\ at_us (txs (down_of U6 W5)) 1 = 25 /\ at_us (txs (down_of U6 W5)) 2 = 120 /\ at_us (txs (down_of U6 W5)) 3 = 145 /\ at_us (txs (down_of U6 W5)) 4 = 240) /\ length (p_out (at_ U6)) = 240 /\ length (at_place (p_out (at_ U6)) (25, 120)) = 95 /\ length (firstn 25 (p_out (at_ U6))) = 25.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma e5_at : (at_us (txs (up_of E5)) 1 = 25 /\ at_us (txs (up_of E5)) 3 = 169) /\ map (fun y => (fst y)) (up_of E5) = [(0, false); (0, true); (1, false); (1, true)]. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma q_at : at_us (map ser QS) 0 = 0 /\ at_us (map ser QS) 1 = 83 /\ put_ (map ser QS) (length all_c) = [(0, 0, 83); (1, 83, 83)]. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma o_at : at_us [t_exp; t_exp] 0 = 0 /\ at_us [t_exp; t_exp] 1 = 86 /\ at_us [t_exp; t_exp] 2 = 172 /\ put_ [t_exp; t_exp] (length (sent U6)) = [(0, 0, 86); (1, 86, 86)]. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma w5_src : map snd W5 = [Some 0; Some 1; Some 2; Some 3] /\ length W5 = 4. Proof. split; reflexivity. Qed.
Lemma up_texts t : TRUN t -> ENV2 t -> Hap_at (t_e unit t) U6 -> DeltaTexts.otexts unit QS t = [t_exp; t_exp].
Proof. intros R [E0 _ _] P. rewrite (otexts_bd t _ (en_scene _ _ _ _ _ _ _ E0) P). exact u6_log. Qed.
Local Opaque U6 W5 E5 all_c down_of up_of at_us t_exp.
Theorem reused_deeds : exists h, SDOM h 0 /\ ~ TRUnits.Desync_u (DEEDS h 0) (TOOK h 0) (UNSENT h 0) /\
  (* 100 (Continue): it is not the last response of its request *)
  DEEDS h 0 (TRDesync.Put rf 0 25 TRDesync.Over) /\ DEEDS h 0 (TRDesync.Got rf 0 25 true) /\ DEEDS h 0 (TRDesync.Then_ true (rf, 0) TRDesync.Goes_on) /\ DEEDS h 0 (TRDesync.Then_ true (rf, 25) TRDesync.Ends_) /\
  (* two responses with the same octets, for two requests, from two responses of nginx *)
  (exists tx, length tx = 95 /\ SEEN h 0 0 (FGave Front 1 0 25 tx true) /\ SEEN h 0 0 (FGave Front 3 1 145 tx true)) /\
  (DEEDS h 0 (TRDesync.Put rf 25 120 TRDesync.Over) /\ DEEDS h 0 (TRDesync.Got rf 25 120 true) /\ DEEDS h 0 (TRDesync.Made_at (rf, 25) (fq, 0)) /\ DEEDS h 0 (TRDesync.Passed (rf, 25) (br, 25) (fq, 0))) /\
  (DEEDS h 0 (TRDesync.Put rf 145 240 TRDesync.Over) /\ DEEDS h 0 (TRDesync.Got rf 145 240 true) /\ DEEDS h 0 (TRDesync.Made_at (rf, 145) (fq, 83)) /\ DEEDS h 0 (TRDesync.Passed (rf, 145) (br, 169) (fq, 83))) /\
  (* nginx took the first request to its last octet and dropped its content; the next one begins there *)
  DEEDS h 0 (TRDesync.Got bq 0 86 true) /\ (forall o, o < 86 -> TOOK h 0 bq o (who Back 0)) /\ DEEDS h 0 (TRDesync.Asked (bq, 86) (who Back 1)) /\ DEEDS h 0 (TRDesync.Got bq 86 172 true) /\ (forall o, 86 <= o < 172 -> TOOK h 0 bq o (who Back 1)) /\
  (exists q, DEEDS h 0 (TRDesync.Behalf (bq, 86) (fq, q))).
Proof.
  destruct reused_there as (t & R & E & S & Lg & Hx & Eu & Jl & Hc). destruct (still_dom t R E S) as (p & Pt & Rp & D). subst t.
  destruct u6_at as ((A0 & A1 & A2 & A3 & A4) & L240 & L95 & L25).  destruct e5_at as ((B1 & B3) & Bn). destruct q_at as (C0 & C1 & C2). destruct o_at as (O0 & O1 & O2 & O3). pose proof (up_texts _ R E Hx) as Ot.
  assert (Ls : at_us (txs (down_of U6 W5)) (length W5) = length (p_out (at_ U6))) by (rewrite L240, (proj2 w5_src); exact A4).
  set (h := fun _ : nat => Whole unit p) in *. set (tx := at_place (p_out (at_ U6)) (25, 120)) in *. pose proof u6_items as It. fold tx in It.
  assert (G : forall q i fin y, nth_error (down_of U6 W5) q = Some (i, fin, y) -> SEEN h 0 0 (FGave Front q i (at_us (txs (down_of U6 W5)) q) y fin)) by (intros; eapply still_gave; eassumption || exact u6_W).
  assert (Rd : forall q i fin y, nth_error (down_of U6 W5) q = Some (i, fin, y) -> SEEN h 0 0 (FRead Front q i (at_us (txs (down_of U6 W5)) q) (at_us (txs (down_of U6 W5)) (Datatypes.S q)) fin)) by (intros; eapply still_read; eassumption || exact u6_W).
  assert (Gu : forall q i fin, nth_error (map (fun y => fst y) (up_of E5)) q = Some (i, fin) -> exists y, SEEN h 0 0 (FGave Back q i (at_us (txs (up_of E5)) q) y fin)).
  { intros q i fin Q. rewrite nth_error_map in Q. destruct (nth_error (up_of E5) q) as [[(i0 & f0) y]|] eqn:Eq; [|discriminate Q]. injection Q as -> ->. exists y. eapply still_gave_up; eassumption. }
  assert (Zs : exists z, SEEN h 0 0 (FSent Front HFXOctets.ToClient z) /\ length z = 240) by (rewrite <- L240; eapply still_front_sent; eassumption || exact u6_W). destruct Zs as (z & Zs & Lz).
  assert (Ca : forall q m, nth_error (map snd W5) q = Some (Some m) -> exists rd md, SEEN h 0 0 (FFrom q m rd md)) by (intros; eapply still_cause; eassumption || exact u6_W).
  assert (St : forall q i a y fin, SEEN h 0 0 (FGave Front q i a y fin) -> Stands (Seen_to unit hd2 QS h 0) Front i (at_us (map ser QS) i)) by exact (still_asked p U6 W5 D Lg u6_W Ls).
  assert (U : forall f, SEEN h 0 0 f -> Seen_to unit hd2 QS h 0 0 f) by (intros f X; split; [apply le_n|exact X]).
  pose proof (G 0 0 false _ ltac:(rewrite It; reflexivity)) as G0. pose proof (G 1 0 true _ ltac:(rewrite It; reflexivity)) as G1. pose proof (G 3 1 true _ ltac:(rewrite It; reflexivity)) as G3. rewrite A0 in G0. rewrite A1 in G1. rewrite A3 in G3.
  pose proof (Rd 0 0 false _ ltac:(rewrite It; reflexivity)) as R0. pose proof (Rd 1 0 true _ ltac:(rewrite It; reflexivity)) as R1. pose proof (Rd 3 1 true _ ltac:(rewrite It; reflexivity)) as R3. rewrite A0, A1 in R0. rewrite A1, A2 in R1. rewrite A3, A4 in R3.
  destruct (Gu 1 0 true ltac:(rewrite Bn; reflexivity)) as (y1 & V1). destruct (Gu 3 1 true ltac:(rewrite Bn; reflexivity)) as (y3 & V3). rewrite B1 in V1. rewrite B3 in V3.
  destruct (Ca 1 1 ltac:(rewrite (proj1 w5_src); reflexivity)) as (rd1 & md1 & F1). destruct (Ca 3 3 ltac:(rewrite (proj1 w5_src); reflexivity)) as (rd3 & md3 & F3). pose proof (St _ _ _ _ _ G1) as S1. pose proof (St _ _ _ _ _ G3) as S3. rewrite C0 in S1. rewrite C1 in S3.
  assert (T0 : SEEN h 0 0 (FTook Back 0 0 86)) by (pose proof (still_took_up p _ Jl 0 ltac:(lia)) as X; rewrite Ot, O0, O1 in X; exact X). assert (T1' : SEEN h 0 0 (FTook Back 1 86 172)) by (pose proof (still_took_up p _ Jl 1 ltac:(lia)) as X; rewrite Ot, O1, O2 in X; exact X).
  assert (Pu : SEEN h 0 0 (FPut Back 1 86 86)) by (eapply still_put_up; [exact Hx|]; rewrite Ot, O3; right; left; reflexivity).
  assert (Mn : forall a b, a <= b -> (Nat.min a b = a /\ done_of a b false = TRDesync.Over)) by (intros a b L; split; [apply Nat.min_l; exact L|unfold done_of; rewrite (proj2 (Nat.leb_le _ _) L); reflexivity]).
  assert (Put_ : forall q i a y fin, SEEN h 0 0 (FGave Front q i a y fin) -> length y > 0 -> a + length y <= 240 -> DEEDS h 0 (TRDesync.Put rf a (a + length y) TRDesync.Over)).
  { intros q i a y fin X Ly La. pose proof (D_gave _ _ _ _ _ _ _ _ _ (U _ X) (U _ Zs) ltac:(rewrite Lz; lia)) as Y. rewrite Lz in Y. destruct (Mn _ _ La) as (M1 & M2). rewrite M1, M2 in Y. exact (DH_did _ _ _ Y). }
  exists h. split; [exact D|]. split; [eapply haproxy_nginx_sd2_no_desync; [..|exact D]; facts|].
  split; [pose proof (Put_ _ _ _ _ _ G0) as X; rewrite L25 in X; exact (X ltac:(lia) ltac:(lia))|]. split; [eapply DH_did, D_read; apply U; exact R0|]. split; [eapply DH_did, D_read_on; apply U; exact R0|].
  split; [eapply DH_did, D_read_over; apply U; [exact R1|apply http_seen]|]. split; [exists tx; auto|].
  split; [split; [pose proof (Put_ _ _ _ _ _ G1) as X; rewrite L95 in X; exact (X ltac:(lia) ltac:(lia))|]; split; [eapply DH_did, D_read; apply U; exact R1|]; split; [eapply DH_did, D_made; [apply U; exact G1|exact S1]|eapply DH_did, D_passed; [apply U; exact F1|apply U; exact G1|apply U; exact V1|exact S1]]|].
  split; [split; [pose proof (Put_ _ _ _ _ _ G3) as X; rewrite L95 in X; exact (X ltac:(lia) ltac:(lia))|]; split; [eapply DH_did, D_read; apply U; exact R3|]; split; [eapply DH_did, D_made; [apply U; exact G3|exact S3]|eapply DH_did, D_passed; [apply U; exact F3|apply U; exact G3|apply U; exact V3|exact S3]]|].
  split; [eapply DH_did, D_took; apply U; exact T0|]. split; [intros o Lo; eapply TH_took, T_took; [apply U; exact T0|lia]|]. split; [eapply DH_did, D_asked; apply U; exact Pu|]. split; [eapply DH_did, D_took; apply U; exact T1'|]. split; [intros o Lo; eapply TH_took, T_took; [apply U; exact T1'|exact Lo]|].
  assert (X : exists i, SEEN h 0 0 (FFwd i 1) /\ forall q, Stands (Seen_to unit hd2 QS h 0) Front i q -> DEEDS h 0 (TRDesync.Behalf (bq, 86) (fq, q))) by (eapply deeds_behalf with (n := 86); [..|exact D|apply le_n|exact Pu]; facts). destruct X as (i & Fw & X).
  assert (Li : i < 2) by (inversion Fw as [c1 f1 Vf|g0 G'|p0 c0 Dc Lc|i0 j0 Q|c0 Ec|w0 Ew]; subst; [inversion Vf|]; destruct Q as (_ & q & g & a' & Eq & _); exact (nth_lt _ _ _ Eq)). destruct i as [|[|i]]; [exists 0; apply X; left; split; reflexivity|exists 83; apply X; exact S3|lia].
Qed.

(** ** A final response before the content of its request has come

    HAProxy and the client have the whole response.  nginx has not read the
    request whole, because its content is still with the client. *)
Local Transparent W1 E5 down_of up_of at_us t_exp.
Lemma v2_items : exists y0 y1, down_of V2 HccTwoWit.W1 = [(0, false, y0); (0, true, y1)] /\ length y1 = 95. Proof. do 2 eexists. split; vm_compute; reflexivity. Qed.
Lemma v2_at : at_us (txs (down_of V2 HccTwoWit.W1)) 1 = 25 /\ at_us (txs (down_of V2 HccTwoWit.W1)) 2 = 120 /\ length (p_out (at_ V2)) = 120 /\ length HccTwoWit.W1 = 2 /\ l_W (snd V2) = HccTwoWit.W1 /\ map snd HccTwoWit.W1 = [Some 0; Some 1]. Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Lemma ea_at : at_us (txs (up_of EA)) 1 = 25 /\ exists y, nth_error (up_of EA) 1 = Some (0, true, y). Proof. split; [vm_compute; reflexivity|eexists; vm_compute; reflexivity]. Qed.
Lemma e_at : put_ [t_exp] (length (sent V2)) = [(0, 0, 86)] /\ length (sent V2) = 81. Proof. split; vm_compute; reflexivity. Qed.
Lemma v2_log : map (whole_text bd) (HB.b_log (p_back (q_p (fst V2)))) = [t_exp]. Proof. vm_compute. reflexivity. Qed.
Local Opaque V2 W1 EA down_of up_of at_us t_exp.
Theorem early_deeds : exists h, SDOM h 0 /\ ~ TRUnits.Desync_u (DEEDS h 0) (TOOK h 0) (UNSENT h 0) /\
  (DEEDS h 0 (TRDesync.Put rf 25 120 TRDesync.Over) /\ DEEDS h 0 (TRDesync.Got rf 25 120 true) /\ DEEDS h 0 (TRDesync.Made_at (rf, 25) (fq, 0)) /\ DEEDS h 0 (TRDesync.Passed (rf, 25) (br, 25) (fq, 0))) /\
  (* nginx has read the header section of the request, and takes it for the
     first part of a message; it has read no request whole *)
  DEEDS h 0 (TRDesync.Put bq 0 81 TRDesync.Open_) /\ DEEDS h 0 (TRDesync.Got bq 0 81 false) /\ (forall o, o < 81 -> TOOK h 0 bq o (who Back 0)) /\ (forall a z, ~ DEEDS h 0 (TRDesync.Got bq a z true)) /\ UNSENT h 0 bq 81.
Proof.
  destruct early_there as (t & R & E & S & Lg & Hx & Eu & Jl & Hc & Ip). destruct (still_dom t R E S) as (p & Pt & Rp & D). subst t.
  destruct v2_items as (y0 & y1 & It & Ly). destruct v2_at as (A1 & A2 & L120 & Lw & Wx & Ws). destruct ea_at as (B1 & y & By). destruct e_at as (O3 & O4). destruct q_at as (C0 & _).
  assert (Ot : DeltaTexts.otexts unit QS (pl_t unit p) = [t_exp]) by (rewrite (otexts_bd _ _ (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E)) Hx); exact v2_log).
  assert (Ls : at_us (txs (down_of V2 HccTwoWit.W1)) (length HccTwoWit.W1) = length (p_out (at_ V2))) by (rewrite L120, Lw; exact A2).
  set (h := fun _ : nat => Whole unit p) in *. assert (U : forall f, SEEN h 0 0 f -> Seen_to unit hd2 QS h 0 0 f) by (intros f X; split; [apply le_n|exact X]).
  assert (G1 : SEEN h 0 0 (FGave Front 1 0 25 y1 true)) by (assert (X : SEEN h 0 0 (FGave Front 1 0 (at_us (txs (down_of V2 HccTwoWit.W1)) 1) y1 true)) by (eapply still_gave; first [eassumption|rewrite It; reflexivity]); rewrite A1 in X; exact X).
  assert (R1 : SEEN h 0 0 (FRead Front 1 0 25 120 true)) by (pose proof (still_read p V2 HccTwoWit.W1 Lg Hx Wx 1 0 true y1 ltac:(rewrite It; reflexivity)) as X; rewrite A1, A2 in X; exact X).
  assert (V1 : SEEN h 0 0 (FGave Back 1 0 25 y true)) by (pose proof (still_gave_up p EA Eu 1 0 true y By) as X; rewrite B1 in X; exact X).
  assert (Zs : exists z, SEEN h 0 0 (FSent Front HFXOctets.ToClient z) /\ length z = 120) by (rewrite <- L120; eapply still_front_sent; eassumption). destruct Zs as (z & Zs & Lz).
  assert (Ca : exists rd md, SEEN h 0 0 (FFrom 1 1 rd md)) by (eapply still_cause; first [eassumption|rewrite Ws; reflexivity]). destruct Ca as (rd & md & F1).
  pose proof (still_asked p V2 HccTwoWit.W1 D Lg Wx Ls _ _ _ _ _ G1) as S1. rewrite C0 in S1.
  assert (Pu : SEEN h 0 0 (FPut Back 0 0 86)) by (eapply still_put_up; [exact Hx|]; rewrite Ot, O3; left; reflexivity).
  assert (Zb : SEEN h 0 0 (FSent Back HFXOctets.ToServer (sent V2))) by (pose proof (still_back p _ (VF_ask Back (up_state unit QS (Whole unit p)))) as X; unfold up_state in X; cbn [v_ask Whole st_p] in X; unfold sent_of in X; rewrite (proj1 Hx) in X; exact X).
  assert (Nt : forall k i a e, ~ Seen_to unit hd2 QS h 0 k (FTook Back i a e)).
  { intros k i a e (_ & T). inversion T as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | |i0 a1 e0 I| | | | |]; subst. cbn [up_state v_took] in I. apply (took_from 1024) in I as (I & _). assert (I' : i < length (j_lives (x_j (h_n unit (t_e unit (pl_t unit p)))))) by exact I. rewrite Jl in I'. inversion I'. }
  exists h. split; [exact D|]. split; [eapply haproxy_nginx_sd2_no_desync; [..|exact D]; facts|].
  split; [split; [|split; [eapply DH_did, D_read; apply U; exact R1|split; [eapply DH_did, D_made; [apply U; exact G1|exact S1]|eapply DH_did, D_passed; [apply U; exact F1|apply U; exact G1|apply U; exact V1|exact S1]]]]|].
  { pose proof (D_gave _ _ _ _ _ _ _ _ _ (U _ G1) (U _ Zs) ltac:(rewrite Lz; lia)) as Y. rewrite Lz, Ly in Y. exact (DH_did _ _ _ Y). }
  split; [pose proof (D_put _ _ _ _ _ _ _ (U _ Pu) (U _ Zb)) as Y; rewrite O4 in Y; exact (DH_did _ _ _ Y)|].
  assert (H : DeltaPartial.Halfway unit QS rstrict (h 0) Back HFXOctets.ToServer 0 0 81) by (pose proof (DeltaPartial.HW_ngx_ask unit QS rstrict (h 0) _ Ip) as X; cbn [fst snd] in X; change (x_j (h_n unit (t_e unit (at_t (h 0))))) with (x_j (h_n unit (t_e unit (pl_t unit p)))) in X; rewrite Jl in X; exact X).
  destruct (deeds_halfway unit hd2 QS rstrict h 0 0 _ _ _ _ _ (le_n _) H) as (H1 & H2 & _). split; [exact H1|]. split; [intros o Lo; apply H2; lia|]. split.
  - intros a e Y. inversion Y as [d0 Y'| |]; subst. inversion Y'; subst; match goal with T : Seen_to _ _ _ _ _ _ (FTook Back _ _ _) |- _ => exact (Nt _ _ _ _ T) end.
  - eapply unsent_is; [..|exact D|]; [facts..|]. change (length (sent_of unit (h_s unit (t_e unit (pl_t unit p)))) <= 81). unfold sent_of. rewrite (proj1 Hx). change (length (sent V2) <= 81). rewrite O4. apply le_n.
Qed.

(** ** A response that is being passed on, and nginx closing before its end

    The two ways of [DeltaFactWit.facts_two_ways], with the extraction of
    [DeltaNoDesync].  While the response is under way, what HAProxy took of
    it is a part of a message; when nginx closes, the message is cut, and at
    no moment the client has it whole. *)
Local Transparent tw.
Theorem stream_deeds : exists hw hc, SDOM hw 10 /\ SDOM hc 9 /\ ~ TRUnits.Desync_u (DEEDS hw 10) (TOOK hw 10) (UNSENT hw 10) /\ ~ TRUnits.Desync_u (DEEDS hc 9) (TOOK hc 9) (UNSENT hc 9) /\
  (* under way, in both *)
  (forall h M, h = hw /\ M = 10 \/ h = hc /\ M = 9 -> DEEDS h M (TRDesync.Got br 25 143 false) /\ (forall o, 25 <= o < 143 -> DEEDS h M (TRDesync.Used (br, o) (who Back 0)) /\ TOOK h M br o (who Back 0)) /\
    DEEDS h M (TRDesync.Made_at (rf, 25) (fq, 0)) /\ DEEDS h M (TRDesync.Passed (rf, 25) (br, 25) (fq, 0))) /\
  (* nginx sends the rest *)
  (DEEDS hw 10 (TRDesync.Put rf 25 119 TRDesync.Open_) /\ DEEDS hw 10 (TRDesync.Put rf 25 120 TRDesync.Over)) /\
  (* nginx closes *)
  (DEEDS hc 9 (TRDesync.Put rf 25 119 TRDesync.Cut) /\ forall e, ~ DEEDS hc 9 (TRDesync.Got rf 25 e true)).
Proof.
  destruct (facts_two_ways DeltaFinal.cd0 DeltaFinal.cu0 DeltaFinal.sd0 DeltaFinal.su0 hstd eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as (hw & hc & Jw & Jc & Dw & Dc & Aw & Ac & Lt & Hf & (N1 & (z9 & N2 & L2) & (z10 & N3 & L3) & _) & (E1 & _ & _ & _ & (y9 & E2 & Ly) & E3)).
  assert (L94 : length (firstn 94 tw) = 94) by (rewrite length_firstn, Lt; reflexivity).
  assert (Sw : forall k f, k <= 10 -> FA hw Jw k f <-> SEEN hw 10 k f) by (intros k f L; symmetry; eapply seen_is; [..|exact Dw|exact Aw|exact L]; first [facts|reflexivity]).
  assert (Sc : forall k f, k <= 9 -> FA hc Jc k f <-> SEEN hc 9 k f) by (intros k f L; symmetry; eapply seen_is; [..|exact Dc|exact Ac|exact L]; first [facts|reflexivity]).
  assert (Uw : forall k f, k <= 10 -> FA hw Jw k f -> Seen_to unit hd2 QS hw 10 k f) by (intros k f L X; split; [exact L|apply Sw; assumption]). assert (Uc : forall k f, k <= 9 -> FA hc Jc k f -> Seen_to unit hd2 QS hc 9 k f) by (intros k f L X; split; [exact L|apply Sc; assumption]).
  assert (Lw : Laid (Seen_to unit hd2 QS hw 10) 10) by (eapply iv_laid; [..|exact Dw]; facts). assert (Lc : Laid (Seen_to unit hd2 QS hc 9) 9) by (eapply iv_laid; [..|exact Dc]; facts).
  exists hw, hc. split; [exact Dw|]. split; [exact Dc|]. split; [eapply haproxy_nginx_sd2_no_desync; [..|exact Dw]; facts|]. split; [eapply haproxy_nginx_sd2_no_desync; [..|exact Dc]; facts|].
  split.
  { intros h M Q. assert (X : exists J, 4 <= M /\ (h = hw /\ J = Jw \/ h = hc /\ J = Jc) /\ (forall k f, k <= M -> FA h J k f -> Seen_to unit hd2 QS h M k f) /\ Laid (Seen_to unit hd2 QS h M) M).
    { destruct Q as [(-> & ->)|(-> & ->)]; [exists Jw|exists Jc]; (split; [lia|]); (split; [auto|]); split; assumption. }
    destruct X as (J & L4 & Q' & U & La). destruct (Hf h J Q') as (F1 & F2 & (rd & md & _ & F3) & _). apply (U _ _ L4) in F1, F2, F3. destruct (ld_framed _ _ La _ _ _ _ _ _ _ F2) as (_ & t & Gb & _).
    split; [exact (DH_did _ _ _ (D_reads _ _ _ _ _ _ _ _ F2))|]. split; [intros o Lo; split; [exact (DH_did _ _ _ (D_uses _ _ _ _ _ _ _ _ _ F2 Lo))|exact (TH_took _ _ _ _ _ (T_pass _ _ _ _ _ _ _ _ _ F2 Lo))]|]. split; [apply DH_did; eapply (D_made_on _ _ _ _ F1); left; split; reflexivity|].
    apply DH_did; eapply (D_passed_on _ _ _ _ _ _ _ _ _ _ _ _ _ F3 F1 Gb). left. split; reflexivity. }
  assert (N1' : FA hw Jw 10 (FGave Front 1 0 25 tw true)) by (eapply (done_stays unit 1024) with (k := 9); [lia|exact Logic.I|exact N1]).
  split; [split|].
  - pose proof (D_gave _ _ _ _ _ _ _ _ _ (Uw 9 _ ltac:(lia) N1) (Uw 9 _ ltac:(lia) N2) ltac:(lia)) as X. rewrite Lt, L2 in X. exact (DH_did _ _ _ X).
  - pose proof (D_gave _ _ _ _ _ _ _ _ _ (Uw 10 _ (le_n _) N1') (Uw 10 _ (le_n _) N3) ltac:(lia)) as X. rewrite Lt, L3 in X. exact (DH_did _ _ _ X).
  - split; [pose proof (D_going _ _ _ _ (Uc 9 _ (le_n _) E1) (Uc 9 _ (le_n _) E2) ltac:(cbn [go_at]; lia)) as X; cbn [go_no go_at go_text go_up go_fin] in X; rewrite L94, Ly in X; exact (DH_did _ _ _ X)|].
    intros e X. assert (Y : exists k p i t fin, Seen_to unit hd2 QS hc 9 k (FGave Front p i 25 t fin)).
    { inversion X as [d0 X'| |]; subst. inversion X'; subst. match goal with T : Seen_to _ _ _ _ _ ?k (FRead _ ?p ?i _ _ ?fin) |- _ => destruct (ld_read _ _ Lc _ _ _ _ _ _ _ T) as (t & Y & _); exists k, p, i, t, fin; exact Y end. }
    destruct Y as (k & p & i & t & fin & (Lk & Y)). apply (Sc k _ Lk) in Y. pose proof (conj Lk Y) as Y'.
    destruct (ld_way _ _ Lc _ _ _ _ _ _ _ _ (Uc 9 _ (le_n _) E1) (Uc k _ Lk Y)) as (_ & Z). cbn [go_nth go_no go_at go_fin go_text go_up] in Z. destruct Z as [(_ & _ & _ & _ & _ & Z)|Z]; [discriminate Z|]. unfold Order in Z. rewrite L94 in Z.
    destruct (ld_rsp _ _ Lc _ _ _ _ _ _ _ _ _ _ _ _ _ (Uc k _ Lk Y) (Uc k _ Lk Y)) as (Pt & _). lia.
Qed.
