(** * IV841 to IV844: one run of client, HAProxy and nginx with two requests,
      each answered ahead of its body

    The client sends two POSTs with "Expect: 100-continue" on one connection,
    and may send its octets at any time ([Sends2]).  [run_twice] is one run of
    [HccEarly.egrun] with these states, in this order:

    - [a]: nginx has answered the first request; its body was not sent;
    - [b] (IV842): the body came through HAProxy, and nginx discarded each
      octet of it, with no other response;
    - [c]: the connection goes on;
    - [d] (IV844): the second request object has read its header section, and
      the second request is answered, ahead of its body.  Its octets begin at
      the place of the connection where the first message ends;
    - [e] (IV841): HAProxy has written the second body on, and it has not
      reached nginx.  HAProxy has relayed both responses.

    [e] has the shape [HccEarlyTwo.Two] of the state of [early_two]: that
    shape is met in a run, and the verdict there is one for a state of a run
    ([run_safe]).

    [run_all] has the same run with more said of each state, and two more
    states: [f], in which the second body has been discarded too, and [g],
    from [a], in which a read of the body failed and nginx closed (IV843).

    [lingers]: a third end of the first request, with a handler that calls the
    body reader: the response is out, the request is finished with its body
    unread, and nginx closes with the lingering close.  The octets of the body
    come after that, are read by it and dropped, and no request has them
    (IV845, IV847).

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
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
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


(** ** HAProxy: each response before the body of its request *)
Local Transparent V5.
Definition U1 := hread V5 3 h_part.
Definition U2 := get (hgo i2 U1 cC).
Definition U3 := get (hgo i4 U2 cD).
Definition U4 := get (hgo i4 U3 cF).
Definition U5 := hmore U4 h_exp bd.
Definition U6 := get (hgo i4 U5 cE).
Local Ltac all_vm := repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity.
Lemma run_u : hgo i2 U1 cC = Some U2 /\ hgo i4 U2 cD = Some U3 /\ hgo i4 U3 cF = Some U4 /\ hgo i4 U5 cE = Some U6. Proof. all_vm. Qed.
Local Ltac none_put := match goal with |- Forall _ ?x => assert (X : x = []) by (vm_compute; reflexivity); rewrite X; constructor end.
Local Ltac one_put := match goal with |- Forall _ ?x => assert (X : x = [value_of m_post (rep true)]) by (vm_compute; reflexivity); rewrite X; constructor; [exact (value_out _ _ (rep_ok true))|constructor] end.
Lemma puts_u : Forall Out_ok (qputs U1 cC) /\ Forall Out_ok (qputs U2 cD) /\ Forall Out_ok (qputs U3 cF) /\ Forall Out_ok (qputs U5 cE).
Proof. split; [none_put|]. split; [none_put|]. split; [one_put|none_put]. Qed.
Lemma ends_u : Ends U2 i2 outA ((th ++ bd) ++ th) /\ Ends U4 i4 (outA ++ outA) ((th ++ bd) ++ th) /\ p_in (q_p (fst U5)) = i4 /\ Ends U6 i4 (outA ++ outA) (((th ++ bd) ++ th) ++ bd). Proof. unfold Ends. all_vm. Qed.
Lemma at_u : busy U4 2. Proof. unfold busy. all_vm. Qed.
Lemma u6_W : l_W (snd U6) = W5. Proof. vm_compute. reflexivity. Qed.
Lemma u4_W : l_W (snd U4) = W5. Proof. vm_compute. reflexivity. Qed.
Lemma u4_log : map (whole_text bd) (b_log (p_back (q_p (fst U4)))) = [t_exp; t_exp]. Proof. vm_compute. reflexivity. Qed.
Lemma u6_log : map HC.text (b_log (p_back (q_p (fst U6)))) = [t_exp; t_exp]. Proof. vm_compute. reflexivity. Qed.
Local Transparent Y1 Y2 Y3 V2 V3 V4.
Lemma whole_logs : map (whole_text bd) (b_log (p_back (q_p (fst V2)))) = [t_exp] /\ map (whole_text bd) (b_log (p_back (q_p (fst V4)))) = [t_exp] /\
  map (whole_text bd) (b_log (p_back (q_p (fst V5)))) = [t_exp] /\ map (whole_text bd) (b_log (p_back (q_p (fst U6)))) = [t_exp; t_exp].
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Local Opaque Y1 Y2 Y3 V2 V3 V4.
Lemma eq_u : U1 = hread V5 3 h_part /\ U5 = hmore U4 h_exp bd. Proof. split; reflexivity. Qed.
Global Opaque V5 U1 U2 U3 U4 U5 U6.
Lemma puts_w : Forall Out_ok (qputs Y2 cD). Proof. exact (proj1 (proj2 puts_1)). Qed.

(** ** The three programs *)
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation Ds := (DStar unit Q1 (no_undo unit) 1024).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation Xs := (xstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100).
Local Abbreviation Xrun := (xrun Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100).
Local Abbreviation Sst := (Sst unit).
Local Abbreviation had := (had unit hd2).
Local Abbreviation Est := (Est unit).
Local Abbreviation Out s := (out_of unit s).
Definition all_c : bytes := ((hd2 ++ bd) ++ hd2) ++ bd.
Definition Sends2 : policy := fun c out x => starts (c ++ x) all_c.
Local Abbreviation Es := (egstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 []).
Definition Erun2 := (egrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 []).
Inductive go (g0 : est unit) : est unit -> Prop :=
| Go0 : go g0 g0
| GoS g g' : go g0 g -> Es g g' -> go g0 g'.
Lemma go_run a b : Erun2 a -> go a b -> Erun2 b.
Proof. intros R. induction 1; [exact R|eapply EGS; eassumption]. Qed.
Lemma go_app a b c : go a b -> go b c -> go a c.
Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma go_chain c0 s l s' l' r n : Hchain c0 (i_wire (x_i n)) s l s' l' -> go (Est c0 s l r n) (Est c0 s' l' r n).
Proof. induction 1 as [|s1 l1 s2 l2 _ IH (S & Hc & Wi)]; [constructor|]. eapply GoS; [exact IH|]. apply EHap; assumption. Qed.
Lemma go_ngx c0 s l r n n' : xgoes true n n' -> (exists z, enc r = j_got (x_j n') ++ z) -> (read_to n' <= Z.of_nat (length r))%Z -> go (Est c0 s l r n) (Est c0 s l r n').
Proof.
  induction 1 as [|n1 n2 _ IH S]; intros Z L; [constructor|]. pose proof (xs_reads _ _ _ S) as M. eapply GoS; [apply IH|apply ENgx; [exact S|exact Z|exact L]]; [|lia].
  destruct Z as (z & Z), (xs_got _ _ _ S) as (e & E). exists (e ++ z). rewrite Z, E, app_assoc. reflexivity.
Qed.
Lemma go_net c0 s l r n x : starts_b (r ++ x) (sent_of unit s) = true -> go (Est c0 s l r n) (Est c0 s l (r ++ x) n).
Proof. intros H. eapply GoS; [constructor|]. apply ENet. apply starts_ok. exact H. Qed.
Lemma go_client c0 s l r n x : starts (c0 ++ x) all_c -> go (Est c0 s l r n) (Est (c0 ++ x) s l r n).
Proof. intros H. eapply GoS; [constructor|]. apply EClient. exact H. Qed.

(** ** HAProxy's part of one request

    From a state in which HAProxy is between two requests.  nginx goes from
    [n0] to [na] on the header section alone, and its answer is relayed; then
    the client sends the body, and HAProxy writes it on. *)
Lemma round0 k0 f0 x0 r0 n0 na w x1 x2 x3 x4 x5 x6 : let w' := (w ++ s100) ++ fin1 in
  i_wire (x_i n0) = w -> xgoes true n0 na -> j_got (x_j na) = enc r0 ++ enc th -> i_wire (x_i na) = w' -> lost (x_f na) = 0%Z ->
  f_at unit f0 = (LOut, begin unit Q1 false hd2) -> f_tr unit f0 = [] -> (forall q, had (Sst f0 q) = k0) -> idle x0 (nreq unit f0) -> starts (p_in (q_p (fst x0))) w ->
  x1 = hread x0 3 h_part -> x5 = hmore x4 h_exp bd ->
  hgo w x1 cC = Some x2 -> hgo w' x2 cD = Some x3 -> hgo w' x3 cF = Some x4 -> hgo w' x5 cE = Some x6 ->
  Forall Out_ok (qputs x1 cC) -> Forall Out_ok (qputs x2 cD) -> Forall Out_ok (qputs x3 cF) -> Forall Out_ok (qputs x5 cE) ->
  sent x2 = r0 ++ th -> sent x6 = (r0 ++ th) ++ bd -> p_in (q_p (fst x4)) = w' -> p_in (q_p (fst x5)) = w' -> busy x4 (S (nreq unit f0)) -> starts (k0 ++ bd) all_c ->
  exists f3 f7 wC,
    go (Est k0 (Sst f0 (fst x0)) (snd x0) r0 n0) (Est k0 (Sst f3 (fst x4)) (snd x4) (r0 ++ th) na) /\
    go (Est k0 (Sst f3 (fst x4)) (snd x4) (r0 ++ th) na) (Est (k0 ++ bd) (Sst f7 (fst x6)) (snd x6) (r0 ++ th) na) /\
    sent_of unit (Sst f7 (fst x6)) = (r0 ++ th) ++ bd /\
    (f_kept unit f3 = f_kept unit f0 /\ d_st unit (cur unit f3) = MData /\ d_curr unit (cur unit f3) = 5%N /\ so_far unit (cur unit f3) = Some h_part /\ d_stat unit (cur unit f3) = DGo /\ FlagsOf q_exp (d_flags unit (cur unit f3))) /\
    f_from unit f7 = f_from unit f0 /\ f_kept unit f7 = f_kept unit f0 /\ f_now unit f7 = f_now unit f0 /\ f_at unit f7 = (LOut, wC) /\ (forall q, had (Sst f7 q) = k0 ++ bd) /\ HapServerWit.Done wC [] bd /\ so_far unit wC = Some h_exp /\ FlagsOf q_exp (d_flags unit wC).
Proof.
  intros w' Wa X1 Gt Wb Lf Fa Ft Hf0 (N1 & N2 & N3 & N4 & N5) I0 Ex1 Ex5 G1 G2 G3 G4 O1 O2 O3 O4 T2 T6 I4 I5 (K1 & K2 & K3 & K4) Pw.
  destruct exp_parts as (trA & wA & wB & y1 & y2 & wC & RA & VA & GA & SA & CA & DA & HA & FA & StB & DB & HB' & Y1' & H1' & Y2' & H2' & Y3' & HC' & DC & FC).
  destruct f0 as [ff fk fn ftr fat]. cbn [f_at f_tr f_from f_kept f_now] in *. subst fat ftr. set (f0 := Fr unit ff fk fn [] (LOut, begin unit Q1 false hd2)) in *.
  set (f3 := Fr unit ff fk fn ([] ++ trA) (LOut, wA)).
  assert (Hf3 : forall q, had (Sst f3 q) = k0) by (intros q; unfold f3; rewrite (had_more _ _ _ [] trA _ (LOut, begin unit Q1 false hd2)), VA, app_nil_r; apply Hf0).
  assert (Hc3 : starts (had (Sst f3 q0)) k0) by (rewrite Hf3; apply starts_refl).
  assert (I0' : starts (p_in (q_p (fst x0))) w) by exact I0.
  assert (C1 : Hchain k0 w (Sst f0 (fst x0)) (snd x0) (Sst f3 (fst x2)) (snd x2)).
  { refine (chain_app _ _ _ _ _ _ _ _ (HCS _ _ _ _ _ _ _ _ (star_chain k0 f0 w (fst x0) (snd x0) trA (LOut, wA) N1 RA I0 _) _) (hgo_pair k0 f3 w x1 cC x2 G1 O1 Hc3)).
    - change (starts (had (Sst f3 (fst x0))) k0). rewrite Hf3. apply starts_refl.
    - rewrite Ex1. change (Hone k0 w (Sst f3 (fst x0)) (snd x0) (Sst f3 (fst (hread x0 3 h_part))) (snd (hread x0 3 h_part))). apply read_one; auto. }
  assert (Ga : exists z, enc (r0 ++ th) = j_got (x_j na) ++ z) by (exists []; rewrite app_nil_r, Gt; unfold ReqLineStep.zs; apply map_app).
  assert (A1 : go (Est k0 (Sst f0 (fst x0)) (snd x0) r0 n0) (Est k0 (Sst f3 (fst x4)) (snd x4) (r0 ++ th) na)).
  { refine (go_app _ _ _ (go_app _ _ _ (go_chain k0 _ _ _ _ r0 n0 (eq_ind_r (fun v => Hchain k0 v _ _ _ _) C1 Wa)) (go_net _ _ _ r0 _ th _)) (go_app _ _ _ (go_ngx _ _ _ _ _ _ X1 Ga (reads_all _ na Ga Lf)) (go_chain _ _ _ _ _ _ na (eq_ind_r (fun v => Hchain k0 v _ _ _ _) (chain_app _ _ _ _ _ _ _ _ (hgo_pair k0 f3 w' x2 cD x3 G2 O2 Hc3) (hgo_pair k0 f3 w' x3 cF x4 G3 O3 Hc3)) Wb)))).
    unfold sent_of, p_of. cbn [s_q]. unfold sent in T2. rewrite T2. apply starts_b_of, starts_refl. }
  (* the body through HAProxy *)
  set (f4 := move unit f3 (HapDemux.DFwd unit bd bd) (LOut, wB)). set (f5 := move unit f4 (DEnter unit) y1). set (f6 := move unit f5 (DDone unit) y2). set (f7 := move unit f6 (DReturn unit) (LOut, wC)).
  assert (Hf4 : forall q, had (Sst f4 q) = k0 ++ bd) by (intros q; unfold f4, move; rewrite (had_more _ _ _ _ _ _ (LOut, wA)); change (had (Sst f3 q) ++ d_recvd unit [HapDemux.DFwd unit bd bd] = k0 ++ bd); rewrite Hf3; reflexivity).
  assert (Hf5 : forall q, had (Sst f5 q) = k0 ++ bd) by (intros q; unfold f5, move; rewrite (had_more _ _ _ _ _ _ (LOut, wB)); change (had (Sst f4 q) ++ [] = k0 ++ bd); rewrite Hf4; apply app_nil_r).
  assert (Hf6 : forall q, had (Sst f6 q) = k0 ++ bd) by (intros q; unfold f6, move; rewrite (had_more _ _ _ _ _ _ y1); change (had (Sst f5 q) ++ [] = k0 ++ bd); rewrite Hf5; apply app_nil_r).
  assert (Hf7 : forall q, had (Sst f7 q) = k0 ++ bd) by (intros q; unfold f7, move; rewrite (had_more _ _ _ _ _ _ y2); change (had (Sst f6 q) ++ [] = k0 ++ bd); rewrite Hf6; apply app_nil_r).
  assert (Hc7 : starts (had (Sst f7 q0)) (k0 ++ bd)) by (rewrite Hf7; apply starts_refl).
  assert (I4' : starts (p_in (q_p (fst x4))) w') by (rewrite I4; apply starts_refl). assert (I5' : starts (p_in (q_p (fst x5))) w') by (rewrite I5; apply starts_refl).
  assert (D1 : Hone (k0 ++ bd) w' (Sst f3 (fst x4)) (snd x4) (Sst f4 (fst x5)) (snd x5)).
  { rewrite Ex5. refine (more_one _ _ f3 x4 _ (LOut, wB) bd h_part h_exp 3 I4' _ K1 StB HA HB' _ ltac:(discriminate) K2 K3 _); [rewrite Hf4; apply starts_refl|change (cur unit f3) with wA; cbn [snd]; rewrite DB, DA; reflexivity|intros X; rewrite X in K4; discriminate K4]. }
  assert (D2 : Hone (k0 ++ bd) w' (Sst f4 (fst x5)) (snd x5) (Sst f5 (fst x5)) (snd x5)).
  { refine (same_one _ _ f4 (fst x5) (snd x5) _ y1 I5' _ Y1' (eq_trans H1' (eq_sym HB'))). change (starts (had (Sst f5 (fst x5))) (k0 ++ bd)). rewrite Hf5. apply starts_refl. }
  assert (D3 : Hone (k0 ++ bd) w' (Sst f5 (fst x5)) (snd x5) (Sst f6 (fst x5)) (snd x5)).
  { refine (same_one _ _ f5 (fst x5) (snd x5) _ y2 I5' _ Y2' (eq_trans H2' (eq_sym H1'))). change (starts (had (Sst f6 (fst x5))) (k0 ++ bd)). rewrite Hf6. apply starts_refl. }
  assert (D4 : Hone (k0 ++ bd) w' (Sst f6 (fst x5)) (snd x5) (Sst f7 (fst x5)) (snd x5)).
  { refine (same_one _ _ f6 (fst x5) (snd x5) _ (LOut, wC) I5' _ Y3' (eq_trans HC' (eq_sym H2'))). change (starts (had (Sst f7 (fst x5))) (k0 ++ bd)). rewrite Hf7. apply starts_refl. }
  assert (C2 : Hchain (k0 ++ bd) w' (Sst f3 (fst x4)) (snd x4) (Sst f7 (fst x6)) (snd x6)).
  { refine (chain_app _ _ _ _ _ _ _ _ _ (hgo_pair (k0 ++ bd) f7 w' x5 cE x6 G4 O4 Hc7)). eapply HCS; [|exact D4]. eapply HCS; [|exact D3]. eapply HCS; [|exact D2]. eapply HCS; [apply HC0|exact D1]. }
  exists f3, f7, wC. split; [exact A1|]. split; [exact (go_app _ _ _ (go_client _ _ _ _ _ bd Pw) (go_chain _ _ _ _ _ _ na (eq_ind_r (fun v => Hchain (k0 ++ bd) v _ _ _ _) C2 Wb)))|].
  split; [exact T6|]. split; [split; [reflexivity|]; do 4 (split; [assumption|]); assumption|]. do 4 (split; [reflexivity|]). split; [exact Hf7|]. auto.
Qed.

(** ** One request, answered ahead of its body

    From a state in which HAProxy is between two requests, and so is nginx.
    [A]: answered; [A']: the client has sent the body and HAProxy has written
    it on; [B]: nginx has discarded it. *)
Lemma round1 K k0 f0 x0 r0 nx t0 wj w ls E F x1 x2 x3 x4 x5 x6 : let w' := (w ++ s100) ++ fin1 in
  OneLife K -> Begins IRw [] nx (start_in K [] fresh0) [] ->
  f_at unit f0 = (LOut, begin unit Q1 false hd2) -> f_tr unit f0 = [] -> (forall q, had (Sst f0 q) = k0) -> idle x0 (nreq unit f0) -> starts (p_in (q_p (fst x0))) w ->
  x1 = hread x0 3 h_part -> x5 = hmore x4 h_exp bd ->
  hgo w x1 cC = Some x2 -> hgo w' x2 cD = Some x3 -> hgo w' x3 cF = Some x4 -> hgo w' x5 cE = Some x6 ->
  Forall Out_ok (qputs x1 cC) -> Forall Out_ok (qputs x2 cD) -> Forall Out_ok (qputs x3 cF) -> Forall Out_ok (qputs x5 cE) ->
  sent x2 = r0 ++ th -> sent x6 = (r0 ++ th) ++ bd -> p_in (q_p (fst x4)) = w' -> p_in (q_p (fst x5)) = w' -> busy x4 (S (nreq unit f0)) -> starts (k0 ++ bd) all_c -> lost F = 0%Z ->
  exists m0 s0 s1 f f3 f7 wC,
    go (Est k0 (Sst f0 (fst x0)) (snd x0) r0 (X (I (J None nx [] false (enc r0) wj ls) t0 w) E c0 F)) (Est k0 (Sst f3 (fst x4)) (snd x4) (r0 ++ th) (nA K nx (enc r0) wj w ls E F m0 s0)) /\
    go (Est k0 (Sst f3 (fst x4)) (snd x4) (r0 ++ th) (nA K nx (enc r0) wj w ls E F m0 s0)) (Est (k0 ++ bd) (Sst f7 (fst x6)) (snd x6) (r0 ++ th) (nA K nx (enc r0) wj w ls E F m0 s0)) /\
    go (Est (k0 ++ bd) (Sst f7 (fst x6)) (snd x6) (r0 ++ th) (nA K nx (enc r0) wj w ls E F m0 s0)) (Est (k0 ++ bd) (Sst f7 (fst x6)) (snd x6) ((r0 ++ th) ++ bd) (nB K nx (enc r0) wj w ls E (F ++ f) m0 s1)) /\
    (By_way Discarded f /\ (K = [] -> ExitAt m0 keptT) /\ stands m0 = Z.of_nat (length K + length th) /\ got (c_ph m0) = K ++ enc th /\ (exists c, c_ph s0 = IVNgxCaller.PLen c /\ BSC.l_rest c = 5%Z) /\ (NgxPartial.Counted s0 /\ stands s0 = stands m0 /\ got (c_ph s0) = K ++ enc th /\ Meth s0 m_post) /\ NgxLife.scan s0 <> None /\
      got (c_ph s1) = (K ++ enc th) ++ enc bd /\ exists ou, c_ph s1 = IVNgxCaller.PEnd (EAcc (K ++ enc th ++ enc bd) (Z.of_nat (length K + length t_exp)) ou)) /\
    (f_kept unit f3 = f_kept unit f0 /\ d_st unit (cur unit f3) = MData /\ d_curr unit (cur unit f3) = 5%N /\ so_far unit (cur unit f3) = Some h_part /\ d_stat unit (cur unit f3) = DGo /\ FlagsOf q_exp (d_flags unit (cur unit f3))) /\
    f_from unit f7 = f_from unit f0 /\ f_kept unit f7 = f_kept unit f0 /\ f_now unit f7 = f_now unit f0 /\ f_at unit f7 = (LOut, wC) /\ (forall q, had (Sst f7 q) = k0 ++ bd) /\ HapServerWit.Done wC [] bd /\ so_far unit wC = Some h_exp /\ FlagsOf q_exp (d_flags unit wC).
Proof.
  intros w' OL Bg. destruct (nginx_round K nx (enc r0) wj w ls E F t0 OL Bg) as (m0 & s0 & s1 & f & X1 & X2 & Bw & Rs). intros Fa Ft Hf0 Id I0 Ex1 Ex5 G1 G2 G3 G4 O1 O2 O3 O4 T2 T6 I4 I5 By Pw Lf.
  destruct (round0 k0 f0 x0 r0 (X (I (J None nx [] false (enc r0) wj ls) t0 w) E c0 F) (nA K nx (enc r0) wj w ls E F m0 s0) w x1 x2 x3 x4 x5 x6 eq_refl X1 eq_refl eq_refl Lf Fa Ft Hf0 Id I0 Ex1 Ex5 G1 G2 G3 G4 O1 O2 O3 O4 T2 T6 I4 I5 By Pw) as (f3 & f7 & wC & A1 & A2 & Se & Fr).
  exists m0, s0, s1, f, f3, f7, wC. split; [exact A1|]. split; [exact A2|]. split; [|split; [exact (conj Bw Rs)|exact Fr]].
  set (nb := nB K nx (enc r0) wj w ls E (F ++ f) m0 s1) in *.
  assert (Gb : exists z, enc ((r0 ++ th) ++ bd) = j_got (x_j nb) ++ z) by (exists []; rewrite app_nil_r; unfold ReqLineStep.zs; rewrite !map_app; reflexivity).
  refine (go_app _ _ _ (go_net _ _ _ (r0 ++ th) _ bd _) (go_ngx _ _ _ _ _ _ X2 Gb (reads_all _ nb Gb _))).
  - rewrite Se. apply starts_b_of, starts_refl.
  - unfold nb, nB. cbn [x_f]. rewrite lost_app, Lf, (way_lost _ _ Bw). reflexivity.
Qed.
(** nginx goes on to the next request, on the same connection. *)
Lemma goes_on m0 s1 f : ExitAt m0 keptT -> got (c_ph m0) = enc th -> got (c_ph s1) = enc th ++ enc bd ->
  Xs true (nB [] None [] [] [] [] [] f m0 s1) (X (I (J None (Some keptT) [] false (enc (([] ++ th) ++ bd)) fin1 [life1 [] [] m0 s1]) true i2) EA c0 (f ++ [FKept 0])).
Proof.
  intros Xt Gm Gs. pose proof (KLate Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] 7 s1 (start_in [] [] fresh0) m0 [] None (enc th ++ enc bd) fin1 [life1 [] [] m0 s1] keptT (enc bd) Xt ltac:(rewrite Gm; exact Gs) hand1) as Y.
  pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ true i2 [] EA (EBase _ _ _ _ _ _ _ _ _ _ _ _ Y) (eq_sym (app_nil_r _))) as X0.
  unfold head_of in X0. cbn [j_cur app] in X0. rewrite ?app_nil_r in X0. replace (enc (([] ++ th) ++ bd)) with (enc th ++ enc bd) by (vm_compute; reflexivity).
  exact (XKeep _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ kB f _ X0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
Qed.
Local Abbreviation SCENE := (Scene unit 1024 hd2 [q_exp; q_exp] []).
(** The premises of the results on whose a response is, in a state of these
    runs. *)
Lemma scene_at Hs f xq l r nx os : starts Hs all_c -> (f_kept unit f = [] \/ exists it, f_kept unit f = [it] /\ FlagsOf q_exp (d_flags unit (i_end it))) -> FlagsOf q_exp (d_flags unit (cur unit f)) ->
  d_stat unit (cur unit f) = DGo \/ d_stat unit (cur unit f) = DBlk -> d_st unit (cur unit f) = MDone \/ d_st unit (cur unit f) = MData /\ so_far unit (cur unit f) = Some h_part /\ d_curr unit (cur unit f) = 5%N ->
  map (whole_text bd) (b_log (p_back (q_p xq))) = os -> NgxHF.Short (concat os) -> NgxPartial.Going (x_j nx) -> SCENE (gof unit (Est Hs (Sst f xq) l r nx)).
Proof.
  intros St Kf Fc Lv Hd Lg Sh Go. assert (Nr : nreq unit f < 2) by (unfold nreq; destruct Kf as [->|(it & -> & _)]; cbn; lia). split.
  - exact plain_qs. - apply Nat.leb_le. vm_compute. reflexivity. - apply writes_qs. exact St. - exact Nr.
  - unfold FlagsSeen. change (s_f unit (g_s unit (gof unit (Est Hs (Sst f xq) l r nx)))) with f. intros n w0 q Q1 Q2 _. assert (q = q_exp) as -> by (destruct n as [|[|[|n]]]; cbn in Q2; congruence).
    destruct Kf as [Kf|(it & Kf & Fi)]; rewrite Kf in Q1; destruct n as [|[|n]]; cbn in Q1; try (destruct n; discriminate Q1); try discriminate Q1; injection Q1 as <-; assumption.
  - exact Lv.
  - right. destruct Hd as [Hd|(H1 & H2 & H3)]; [left; exact Hd|right]. change (s_f unit (g_s unit (gof unit (Est Hs (Sst f xq) l r nx)))) with f. rewrite H1, H2, H3. repeat split; discriminate.
  - unfold msgs. change (p_of unit (g_s unit (gof unit (Est Hs (Sst f xq) l r nx)))) with (q_p xq). replace (body_now unit [q_exp; q_exp] (g_s unit (gof unit (Est Hs (Sst f xq) l r nx)))) with bd; [rewrite Lg; exact Sh|].
    unfold body_now. change (s_f unit (g_s unit (gof unit (Est Hs (Sst f xq) l r nx)))) with f. destruct (nreq unit f) as [|[|n]]; [reflexivity|reflexivity|lia].
  - exact Go.
Qed.
Lemma short1 : NgxHF.Short (concat [t_exp]). Proof. unfold NgxHF.Short. vm_compute. discriminate. Qed.
Lemma short2 : NgxHF.Short (concat [t_exp; t_exp]). Proof. unfold NgxHF.Short. vm_compute. discriminate. Qed.
Lemma len_all : length t_exp = length th + 5. Proof. vm_compute. reflexivity. Qed.
(** What nginx has taken of a request whose body it has not. *)
Lemma ip_nA K nx g wj w ls E F m0 s0 : (exists c, c_ph s0 = IVNgxCaller.PLen c) -> stands s0 = Z.of_nat (length K + length th) -> got (c_ph s0) = K ++ enc th ->
  NgxPartial.ngx_ip (x_j (nA K nx g wj w ls E F m0 s0)) = Some (length g, length g + length th).
Proof.
  intros (c & Pc) St Gt. unfold NgxPartial.ngx_ip, nA, at_n. cbn [x_j x_i i_j j_cur o_left ob j_got]. unfold NgxPartial.taken, NgxPartial.given. cbn [o_beg o_req ob].
  assert (S1 : NgxLife.scan s0 = Some (Z.of_nat (length K + length th))) by (unfold NgxLife.scan, stands in *; rewrite Pc in *; rewrite St; reflexivity).
  assert (S0 : NgxLife.scan (start_in K [] fresh0) = Some (Z.of_nat (length K))) by (unfold NgxLife.scan, start_in; cbn; f_equal; lia). rewrite S0, S1, Gt, !length_app. unfold ReqLineStep.zs. rewrite length_map.
  replace (Z.to_nat (Z.of_nat (length K + length th) - Z.of_nat (length K))) with (length th) by lia. rewrite Nat2Z.id.
  replace (length th =? 0) with false by (vm_compute; reflexivity). f_equal. f_equal; lia.
Qed.
(** A read of the body fails, and the connection is closed (IV843). *)
Definition nC (m0 s0 : cst) : xst := X (I (J (Some (ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None [] true (enc th) fin1 []) true i2) EA (final (gone kA) false false) [FShut].
Lemma fails m0 s0 : xgoes true (nA [] None [] [] [] [] [] [] m0 s0) (nC m0 s0).
Proof.
  change (nA [] None [] [] [] [] [] [] m0 s0) with (n1 m0 s0). set (ia := x_i (n1 m0 s0)).
  assert (Z1 : Xs true (n1 m0 s0) (X ia EA (gone kA) [])) by (apply (XGone _ _ _ _ _ _ _ _ _ _ _ true ia EA kA []); [reflexivity|split; [split; reflexivity|right; left; reflexivity]]).
  assert (Z2 : Xs true (X ia EA (gone kA) []) (X ia EA (final (gone kA) false false) [])) by exact (XFinDrop _ _ _ _ _ _ _ _ _ _ _ true ia EA (gone kA) [] eq_refl eq_refl eq_refl).
  refine (XgS _ _ _ _ (XgS _ _ _ _ (XgS _ _ _ _ (Xg0 _ _) Z1) Z2) _).
  exact (XShut _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ (final (gone kA) false false) [] (one_quiet _ _ true i2 EA (JClose _ _ _ _ _ _ _ _ _ (Some (ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None [] (enc th) fin1 []) eq_refl eq_refl) eq_refl).
Qed.
(** HAProxy's part of a state. *)
Definition Hap_at (e : est unit) (x : qst * lst) : Prop := p_of unit (h_s unit e) = q_p (fst x) /\ h_l unit e = snd x.
(** The place of a finished request on the connection, in nginx's own
    numbers: from where its line was read to where its body ends. *)
Definition life_at (K0 : list Z) (l : life) : nat * nat :=
  (Z.to_nat (base K0 (l_tb l) (l_beg l) + match NgxLife.scan (l_beg l) with Some a => a | None => 0 end), Z.to_nat (base K0 (l_tb l) (l_beg l) + stands (l_end l)))%Z.
Theorem run_all : exists a b c d e l1 o cc, (Erun2 a /\ go a b /\ go b c /\ go c d /\ go d e /\
  (h_c unit a = hd2 /\ h_r unit a = th /\ Out (h_s unit a) = outA /\ early (x_j (h_n unit a)) = true /\ x_e (h_n unit a) = EA /\ x_f (h_n unit a) = [] /\ j_lives (x_j (h_n unit a)) = []) /\
  (h_c unit b = hd2 ++ bd /\ h_r unit b = th ++ bd /\ Out (h_s unit b) = outA /\ early (x_j (h_n unit b)) = false /\ x_e (h_n unit b) = EA /\ j_lives (x_j (h_n unit b)) = [l1] /\
    stands (l_at l1) = Z.of_nat (length th) /\ body_end (l_at l1) = Z.of_nat (length t_exp) /\ (forall h q, Went h 0 q (x_f (h_n unit b)) <-> h = Discarded /\ (Z.of_nat (length th) <= q < Z.of_nat (length t_exp))%Z)) /\
  (j_cur (x_j (h_n unit c)) = None /\ x_f (h_n unit c) = x_f (h_n unit b) ++ [FKept 0] /\ j_lives (x_j (h_n unit c)) = [l1] /\ x_e (h_n unit c) = EA) /\
  (h_c unit d = (hd2 ++ bd) ++ hd2 /\ h_r unit d = (th ++ bd) ++ th /\ Out (h_s unit d) = outA ++ outA /\ early (x_j (h_n unit d)) = true /\ x_e (h_n unit d) = E5 /\ x_f (h_n unit d) = x_f (h_n unit c) /\ j_lives (x_j (h_n unit d)) = [l1] /\
    j_cur (x_j (h_n unit d)) = Some o /\ o_beg o = start_in memT [] fresh0 /\ (base [] (o_tb o) (o_beg o) + Z.of_nat (length memT) = Z.of_nat (length t_exp))%Z /\
    l_W (h_l unit d) = W5 /\ SCENE (gof unit d)) /\
  (h_c unit e = all_c /\ h_n unit e = h_n unit d /\ h_r unit e = h_r unit d /\ Two (gof unit e) l1 o cc)) /\
  (Hap_at a V2 /\ Hap_at b V4 /\ Hap_at c V5 /\ Hap_at d U4 /\ Hap_at e U6) /\
  NgxPartial.ngx_ip (x_j (h_n unit a)) = Some (0, length th) /\ NgxPartial.ngx_ip (x_j (h_n unit d)) = Some (length t_exp, length t_exp + length th) /\ life_at [] l1 = (0, length t_exp) /\ (accepted (l_end l1) /\ SCENE (gof unit a) /\ SCENE (gof unit b) /\ SCENE (gof unit c) /\ SCENE (gof unit e)) /\ j_got (x_j (h_n unit b)) = enc t_exp /\
  (exists o1, j_cur (x_j (h_n unit b)) = Some o1 /\ o_left o1 = false) /\ (j_over (x_j (h_n unit a)) = false /\ j_over (x_j (h_n unit b)) = false /\ j_over (x_j (h_n unit c)) = false) /\ (exists o1, j_cur (x_j (h_n unit a)) = Some o1 /\ o_left o1 = true /\ Meth (o_req o1) m_post) /\ Meth (o_req o) m_post /\ j_over (x_j (h_n unit d)) = false /\
  (exists f l2 o2, go e f /\ h_c unit f = all_c /\ h_r unit f = t_exp ++ t_exp /\ Hap_at f U6 /\ early (x_j (h_n unit f)) = false /\ j_over (x_j (h_n unit f)) = false /\ x_e (h_n unit f) = E5 /\ j_lives (x_j (h_n unit f)) = [l1; l2] /\
    j_cur (x_j (h_n unit f)) = Some o2 /\ o_left o2 = false /\ j_got (x_j (h_n unit f)) = enc (t_exp ++ t_exp) /\ life_at [] l2 = (length t_exp, length t_exp + length t_exp) /\ accepted (l_end l2) /\ SCENE (gof unit f)) /\
  (exists g o3, go a g /\ h_c unit g = hd2 /\ h_r unit g = th /\ Hap_at g V2 /\ x_e (h_n unit g) = EA /\ x_f (h_n unit g) = [FShut] /\ j_over (x_j (h_n unit g)) = true /\ j_lives (x_j (h_n unit g)) = [] /\ j_cur (x_j (h_n unit g)) = Some o3 /\ o_left o3 = true /\ Meth (o_req o3) m_post /\ NgxPartial.ngx_ip (x_j (h_n unit g)) = Some (0, length th) /\ SCENE (gof unit g)).
Proof.
  destruct run_v as (R0 & R1 & R2 & R3). destruct puts_v as (P1 & P2 & P3). destruct ends_v as ((I2 & W2 & T2) & I3 & (I4 & W4 & T4) & (I5 & W5' & T5)). destruct at_v as (D0 & DB & D1). destruct head_v as (H1 & H2 & H3 & (_ & _ & H4)).
  destruct run_u as (S1 & S2 & S3 & S4). destruct puts_u as (O1 & O2 & O3 & O4). destruct ends_u as ((_ & _ & J2) & (J4i & J4o & _) & J5 & (J6i & J6o & J6s)). destruct eq_u as (Q1' & Q5').
  set (b0 := begin unit Q1 false hd2) in *.
  assert (H0 : forall q, had (Sst (front0 unit b0) q) = hd2) by (intros q; vm_compute; reflexivity).
  destruct (round1 [] hd2 (front0 unit b0) (q0, l0) [] None false [] [] [] [] [] Y1 Y2 Y3 V2 V3 V4 life_a (BFirst IRw [] SI.new_request fresh0 [] eq_refl ltac:(repeat split)) eq_refl eq_refl H0 D0 ltac:(exists []; reflexivity) H1 eq_v H2 R0 R1 R2 H3 puts_w P1 P2 H4 T4 I2 I3 DB ltac:(exists (hd2 ++ bd); unfold all_c; rewrite <- !app_assoc; reflexivity) eq_refl)
    as (m0 & s0 & s1 & f & f3 & f7 & wC & G1 & G2 & G3 & (Bw & Xt & Sm & Gm & (c1 & Pc1 & _) & (Ct1 & Sa & Ga & Ma) & Sc1 & Gs & ou & Es1) & (Ka & Da & Ca & Ha & La & Fa0) & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  match type of G1 with go _ ?g => set (a := g) in * end. match type of G3 with go _ ?g => set (b := g) in * end.
  pose proof (goes_on m0 s1 f (Xt eq_refl) Gm Gs) as S9. set (l1 := life1 [] [] m0 s1) in *. set (nb := nB [] None (enc []) [] [] [] [] ([] ++ f) m0 s1) in *. match type of S9 with Xs _ _ ?n => set (nc := n) in * end.
  assert (Gz : exists z, enc (([] ++ th) ++ bd) = j_got (x_j nc) ++ z) by (exists []; symmetry; apply app_nil_r).
  assert (Lc : lost (f ++ [FKept 0]) = 0%Z) by (rewrite lost_app, (way_lost _ _ Bw); reflexivity).
  assert (Hc7 : starts (had (Sst f7 q0)) (hd2 ++ bd)) by (rewrite F5; apply starts_refl).
  set (c := Est (hd2 ++ bd) (Sst f7 (fst V5)) (snd V5) (([] ++ th) ++ bd) nc).
  assert (G4 : go b c) by exact (go_app _ _ _ (go_ngx _ _ _ _ _ _ (XgS _ _ _ _ (Xg0 _ _) S9) Gz (reads_all _ nc Gz Lc)) (go_chain _ _ _ _ _ _ nc (hgo_pair (hd2 ++ bd) f7 i2 V4 cG V5 R3 P3 Hc7))).
  assert (Ra : Erun2 a) by (refine (go_run _ _ _ G1); apply EG0). pose proof (go_app _ _ _ G2 G3) as Gab.
  (* the client's second header section, and HAProxy's next request *)
  destruct f7 as [ff fk fn ftr fat]. cbn [f_from f_kept f_now f_at] in F1, F2, F3, F4. subst ff fk fn fat. cbn [f_from f_kept f_now front0] in *.
  set (it := Item unit ftr wC ([] : list mstep) hd2 b0). set (f2 := Fr unit b0 ([] ++ [it]) b0 [] (LOut, b0)).
  assert (Hf2 : forall q, had (Sst f2 q) = (hd2 ++ bd) ++ hd2).
  { intros q. rewrite <- (F5 q). unfold HapFeedSrc.had, later_got. cbn [s_f f2 it f_kept f_tr flat_map app i_steps i_idle]. rewrite !app_nil_r. apply app_assoc. }
  assert (G5 : go c (Est ((hd2 ++ bd) ++ hd2) (Sst f2 (fst V5)) (snd V5) (([] ++ th) ++ bd) nc)).
  { refine (GoS _ _ _ (go_client _ _ _ _ _ hd2 _) _); [exists bd; reflexivity|]. apply EHap; [|rewrite Hf2; apply starts_refl|unfold p_of; cbn [s_q]; rewrite I5; apply starts_refl]. pose proof D1 as (N1 & N2 & N3 & N4 & N5).
    refine (CNext unit Q1 kf 1024 (Fr unit b0 [] b0 ftr (LOut, wC)) (fst V5) (snd V5) [] _ hd2 false _ b0 _ _ _ eq_refl (at_done _ _ _ F6) (next_done _ _ _ hd2 F6 ltac:(discriminate) _ _) (HapServerWit.at_new _) _).
    - exact N1. - exact N3. - change (HapHtx.rec_of unit wC <> None). destruct F6 as (_ & _ & Q & _). unfold HapHtx.rec_of. unfold so_far in F7. rewrite Q in F7 |- *. clear - F7. destruct (d_line unit wC); [intros X; discriminate X|discriminate F7].
    - apply Nat.leb_le. vm_compute. reflexivity. - intros (z & E). discriminate E.
    - change (cur unit _) with wC. replace (d_buf unit wC) with (@nil Byte.byte) by (symmetry; apply F6). apply Nat.leb_le. vm_compute. reflexivity. }
  (* the second request *)
  destruct (round1 memT ((hd2 ++ bd) ++ hd2) f2 V5 (([] ++ th) ++ bd) (Some keptT) true fin1 i2 [l1] EA (f ++ [FKept 0]) U1 U2 U3 U4 U5 U6 life_b ltac:(apply (BLater _ _ keptT); repeat split) eq_refl eq_refl Hf2 D1 ltac:(rewrite I5; apply starts_refl) Q1' Q5' S1 S2 S3 S4 O1 O2 O3 O4 J2 J6s J4i J5 at_u (starts_refl _) Lc)
    as (n0 & t0 & t1 & h & k3 & k7 & wD & K1 & K2 & K3 & (_ & _ & Sn & _ & (cc & Pc & Rc) & (Ct & Sd & Gd & Md) & Sc & _ & ov & Es2) & (M1 & M2 & M3 & M4 & M5 & M6) & E1 & E2 & E3 & E4 & E5' & E6 & E7 & E8).
  match type of K1 with go _ ?g => set (d := g) in * end. match type of K2 with go _ ?g => set (e := g) in * end.
  exists a, b, c, d, e, l1. do 2 eexists. split.
  {split; [exact Ra|]. split; [exact Gab|]. split; [exact G4|]. split; [exact (go_app _ _ _ G5 K1)|]. split; [exact K2|].
  assert (Rb : Erun2 b) by exact (go_run _ _ Ra Gab). destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b Rb) as (_ & Xb). change (h_n unit b) with nb in Xb.
  assert (Re : Erun2 e) by exact (go_run _ _ (go_run _ _ (go_run _ _ (go_run _ _ Rb G4) G5) K1) K2). destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e Re) as (Oe & _).
  split; [|split; [|split; [|split]]].
  - do 2 (split; [reflexivity|]). split; [exact W2|]. do 3 (split; [reflexivity|]). reflexivity.
  - do 2 (split; [reflexivity|]). split; [exact W4|]. do 3 (split; [reflexivity|]).
    destruct (fate_past Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same nb 0 l1 Xb eq_refl) as (h1 & Be & X1 & X2).
    assert (Le : stands (l_end l1) = Z.of_nat (length t_exp)) by (unfold l1, life1; cbn [l_end]; unfold stands; rewrite Es1; reflexivity). rewrite Le in Be. rewrite <- Be in *. change (stands (l_at l1)) with (stands m0) in *. cbn [length Nat.add] in Sm. rewrite Sm in *.
    split; [reflexivity|]. split; [reflexivity|]. change (x_f (h_n unit b)) with f. change (x_f nb) with f in X1, X2.
    assert (Wd : forall h' q, Went h' 0 q f -> h' = Discarded) by (intros h' q (p & p' & Ip & _); exact (proj1 (Forall_forall _ _) Bw _ Ip)).
    intros h' q. split; [intros Wt; split; [exact (Wd _ _ Wt)|exact (proj2 (X2 _ _ Wt))]|]. intros (-> & Q). pose proof (X1 q Q) as Wt. rewrite <- (Wd _ _ Wt) at 1. exact Wt.
  - do 3 (split; [reflexivity|]). reflexivity.
  - do 2 (split; [reflexivity|]). split; [exact J4o|]. do 6 (split; [reflexivity|]). split; [vm_compute; reflexivity|]. split; [exact u4_W|].
    assert (Fd : exists Hs, d = Est Hs (Sst k3 (fst U4)) (snd U4) (h_r unit d) (h_n unit d)) by (eexists; reflexivity).
    split.
    + exact plain_qs. + apply Nat.leb_le. vm_compute. reflexivity. + apply writes_qs. exists bd. reflexivity.
    + change (nreq unit k3 < 2). unfold nreq. rewrite M1. apply Nat.leb_le. reflexivity.
    + unfold FlagsSeen. change (s_f unit (g_s unit (gof unit d))) with k3. rewrite M1. cbn [f_kept f2 it map app i_end]. intros [|[|[|k]]] w0 q Q1 Q2 _; try discriminate Q1; injection Q1 as <-; injection Q2 as <-; assumption.
    + left. exact M5.
    + right. right. change (s_f unit (g_s unit (gof unit d))) with k3. rewrite M2, M3, M4. repeat split; discriminate.
    + unfold msgs. change (p_of unit (g_s unit (gof unit d))) with (q_p (fst U4)). replace (body_now unit [q_exp; q_exp] (g_s unit (gof unit d))) with bd; [rewrite u4_log; unfold NgxHF.Short; vm_compute; discriminate|].
      unfold body_now. change (s_f unit (g_s unit (gof unit d))) with k3. replace (nreq unit k3) with 1 by (unfold nreq; rewrite M1; reflexivity). reflexivity.
    + intros o Eo _. injection Eo as <-. exact (conj Sc Ct).
  - split; [reflexivity|]. split; [unfold e, d; cbn [h_n]; reflexivity|]. split; [unfold e, d; cbn [h_r]; reflexivity|]. destruct k7 as [gf gk gn gtr gat]. cbn [f_from f_kept f_now f_at f2] in E1, E2, E3, E4. subst gf gk gn gat.
    assert (Ar : HS1.arrived unit (exec_of unit (gof unit e)) = all_c).
    { change all_c with (((hd2 ++ bd) ++ hd2) ++ bd). rewrite <- (E5' q0). unfold HS1.arrived. match goal with |- d_buf _ (HS1.x_start ?z) ++ _ = _ => change (HS1.x_start z) with b0 end. unfold b0. rewrite begin_buf. reflexivity. }
    split; try reflexivity; try exact u6_W; try exact u6_log; try exact Pc; try exact Rc.
    + exact Oe.
    + split; [exact plain_qs|apply Nat.leb_le; vm_compute; reflexivity|apply writes_qs; apply starts_refl|reflexivity|apply E6|constructor; [exact F8|constructor; [exact E8|constructor]]|].
      change (p_of unit (g_s unit (gof unit e))) with (q_p (fst U6)). rewrite u6_log. unfold NgxHF.Short. vm_compute. discriminate.
    + split; [apply HapPartial.AhNone; left; reflexivity| |exact (ConnSafe.sers_texts [] ltac:(constructor))|intros z Q; discriminate Q|].
      * destruct (writes_qs _ (starts_refl _)) as (z & Q). exists z. rewrite Ar. exact Q.
      * intros o Eo _. injection Eo as <-. exact (conj Sc Ct). }
  destruct whole_logs as (Lg2 & Lg4 & Lg5 & Lg6). pose proof F6 as (_ & _ & Dn & Bk & _ & _ & _). pose proof E6 as (_ & _ & Dn2 & Bk2 & _ & _ & _).
  assert (Sa1 : forall nx, NgxPartial.Going (x_j nx) -> SCENE (gof unit (Est hd2 (h_s unit a) (h_l unit a) (h_r unit a) nx))).
  { intros nx Go. refine (scene_at hd2 _ _ _ _ nx [t_exp] _ (or_introl Ka) Fa0 (or_introl La) (or_intror (conj Da (conj Ha Ca))) Lg2 short1 Go). exists (bd ++ hd2 ++ bd). reflexivity. }
  assert (Ga1 : NgxPartial.Going (x_j (h_n unit a))) by (intros o1 Eo _; injection Eo as <-; exact (conj Sc1 Ct1)).
  assert (S1c : starts (hd2 ++ bd) all_c) by (exists (hd2 ++ bd); unfold all_c; rewrite <- !app_assoc; reflexivity).
  assert (Sb1 : SCENE (gof unit b)) by (refine (scene_at (hd2 ++ bd) (Fr unit b0 [] b0 ftr (LOut, wC)) (fst V4) _ _ _ [t_exp] S1c (or_introl eq_refl) F8 (or_intror Bk) (or_introl Dn) Lg4 short1 _); intros o1 Eo Lo; injection Eo as <-; discriminate Lo).
  assert (Sc2 : SCENE (gof unit c)) by (refine (scene_at (hd2 ++ bd) (Fr unit b0 [] b0 ftr (LOut, wC)) (fst V5) _ _ _ [t_exp] S1c (or_introl eq_refl) F8 (or_intror Bk) (or_introl Dn) Lg5 short1 _); intros o1 Eo; discriminate Eo).
  assert (Cw : cur unit k7 = wD) by (unfold cur; rewrite E4; reflexivity).
  assert (Se1 : forall nx r, NgxPartial.Going (x_j nx) -> SCENE (gof unit (Est all_c (Sst k7 (fst U6)) (snd U6) r nx))).
  { intros nx r Go. refine (scene_at all_c k7 _ _ _ nx [t_exp; t_exp] (starts_refl _) (or_intror (ex_intro _ it (conj E2 F8))) _ _ _ Lg6 short2 Go); rewrite Cw; [exact E8|right; exact Bk2|left; exact Dn2]. }
  assert (Ge1 : NgxPartial.Going (x_j (h_n unit e))) by (intros o1 Eo _; injection Eo as <-; exact (conj Sc Ct)).
  assert (Le1 : stands (l_end l1) = Z.of_nat (length t_exp)) by (unfold l1, life1; cbn [l_end]; unfold stands; rewrite Es1; reflexivity).
  split; [repeat split|]. split; [exact (ip_nA [] None [] [] [] [] [] [] m0 s0 (ex_intro _ _ Pc1) (eq_trans Sa Sm) Ga)|].
  split; [exact (ip_nA memT (Some keptT) (enc (([] ++ th) ++ bd)) fin1 i2 [l1] EA (f ++ [FKept 0]) n0 t0 (ex_intro _ _ Pc) (eq_trans Sd Sn) Gd)|].
  split; [unfold life_at; rewrite Le1; vm_compute; reflexivity|]. split; [split; [do 3 eexists; exact Es1|split; [exact (Sa1 _ Ga1)|split; [exact Sb1|split; [exact Sc2|exact (Se1 _ _ Ge1)]]]]|]. split; [vm_compute; reflexivity|]. split; [eexists; split; reflexivity|]. split; [repeat split|]. split; [eexists; split; [reflexivity|split; [reflexivity|exact Ma]]|]. split; [exact Md|]. split; [reflexivity|]. split.
  - match type of K3 with go _ ?g => exists g end. do 2 eexists. split; [exact K3|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [split; reflexivity|]. do 7 (split; [reflexivity|]).
    split; [|split; [do 3 eexists; exact Es2|apply Se1; intros o1 Eo Lo; injection Eo as <-; discriminate Lo]]. unfold life_at. assert (Le2 : stands t1 = Z.of_nat (length memT + length t_exp)) by (unfold stands; rewrite Es2; reflexivity). unfold life1. cbn [l_end l_beg l_tb]. rewrite Le2. vm_compute. reflexivity.
  - exists (Est (h_c unit a) (h_s unit a) (h_l unit a) (h_r unit a) (nC m0 s0)). eexists. split.
    { apply go_ngx; [exact (fails m0 s0)|exists []; symmetry; apply app_nil_r|apply reads_all; [exists []; symmetry; apply app_nil_r|reflexivity]]. }
    do 2 (split; [reflexivity|]). split; [split; reflexivity|]. do 6 (split; [reflexivity|]). split; [exact Ma|]. split; [exact (ip_nA [] None [] [] [] [] [] [] m0 s0 (ex_intro _ _ Pc1) (eq_trans Sa Sm) Ga)|]. apply Sa1. intros o1 Eo _. injection Eo as <-. exact (conj Sc1 Ct1).
Qed.
Theorem run_twice : exists a b c d e l1 o cc,
  Erun2 a /\ go a b /\ go b c /\ go c d /\ go d e /\
  (h_c unit a = hd2 /\ h_r unit a = th /\ Out (h_s unit a) = outA /\ early (x_j (h_n unit a)) = true /\ x_e (h_n unit a) = EA /\ x_f (h_n unit a) = [] /\ j_lives (x_j (h_n unit a)) = []) /\
  (h_c unit b = hd2 ++ bd /\ h_r unit b = th ++ bd /\ Out (h_s unit b) = outA /\ early (x_j (h_n unit b)) = false /\ x_e (h_n unit b) = EA /\ j_lives (x_j (h_n unit b)) = [l1] /\
    stands (l_at l1) = Z.of_nat (length th) /\ body_end (l_at l1) = Z.of_nat (length t_exp) /\ (forall h q, Went h 0 q (x_f (h_n unit b)) <-> h = Discarded /\ (Z.of_nat (length th) <= q < Z.of_nat (length t_exp))%Z)) /\
  (j_cur (x_j (h_n unit c)) = None /\ x_f (h_n unit c) = x_f (h_n unit b) ++ [FKept 0] /\ j_lives (x_j (h_n unit c)) = [l1] /\ x_e (h_n unit c) = EA) /\
  (h_c unit d = (hd2 ++ bd) ++ hd2 /\ h_r unit d = (th ++ bd) ++ th /\ Out (h_s unit d) = outA ++ outA /\ early (x_j (h_n unit d)) = true /\ x_e (h_n unit d) = E5 /\ x_f (h_n unit d) = x_f (h_n unit c) /\ j_lives (x_j (h_n unit d)) = [l1] /\
    j_cur (x_j (h_n unit d)) = Some o /\ o_beg o = start_in memT [] fresh0 /\ (base [] (o_tb o) (o_beg o) + Z.of_nat (length memT) = Z.of_nat (length t_exp))%Z /\
    l_W (h_l unit d) = W5 /\ SCENE (gof unit d)) /\
  (h_c unit e = all_c /\ h_n unit e = h_n unit d /\ h_r unit e = h_r unit d /\ Two (gof unit e) l1 o cc).
Proof. destruct run_all as (a & b & c & d & e & l1 & o & cc & H & _). exists a, b, c, d, e, l1, o, cc. exact H. Qed.
(** IV841: the verdict of HCC v1 for a state of one run. *)
Theorem run_safe : exists e, Erun2 e /\ early (x_j (h_n unit e)) = true /\ x_e (h_n unit e) = E5 /\ Out (h_s unit e) = all5 /\ Verdict (gof unit e).
Proof.
  destruct run_twice as (a & b & c & d & e & l1 & o & cc & Ra & G1 & G2 & G3 & G4 & _ & _ & _ & _ & (_ & _ & _ & Tw)). exists e. split; [exact (go_run _ _ (go_run _ _ (go_run _ _ (go_run _ _ Ra G1) G2) G3) G4)|].
  split; [exact (tw_early _ _ _ _ Tw)|]. split; [exact (tw_events _ _ _ _ Tw)|]. split; [exact (tw_out _ _ _ _ Tw)|]. exact (two_verdict _ _ _ _ Tw).
Qed.
(** ** The body dropped by the lingering close

    The handler calls the body reader, which finds nothing, and answers.  The
    request is finished with [reading_body] set, so that the connection is not
    kept, and the lingering close begins. *)
Definition kL : ctl := Ctl 1 (Back Processed) false true false false false true true.
Definition nL (m0 s : cst) : xst := X (at_n None (ob s true true true true (start_in [] [] fresh0) (Some m0) []) (enc th) fin1 true i2 []) EA kL [].
Lemma nginx_lingers : exists m0 s0, xgoes true x0 (nL m0 s0) /\ stands m0 = Z.of_nat (length th) /\ stands s0 = stands m0 /\ got (c_ph s0) = enc th /\ exists c, c_ph s0 = IVNgxCaller.PLen c /\ BSC.l_rest c = 5%Z.
Proof.
  destruct life_a as (h & k & rq & lh & trn & rk & M1 & Gm & Kr & Rk & Gn & An & _ & ((c & Pc & Rc & _) & St0) & s1 & M2 & _ & d & Hd & Md). cbv zeta in *.
  set (bg := start_in [] [] fresh0) in *. set (m0 := IVNgxCaller.St (IVNgxCaller.PClose h k) rq lh trn) in *. set (s0 := IVNgxCaller.St (IVNgxCaller.body_of rq h k) (with_keep rq rk) lh (trn ++ [CaClose])) in *.
  assert (Mt : Meth s0 m_post).
  { rewrite <- Md. refine (body_meth _ _ _ _ _ M2 (held_meth _ _ Hd)). exact (enters Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep m0 s0 h k eq_refl (SClose Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep h k rq rk lh trn Kr)). }
  pose proof (to_handler true [] None false [] [] [] [] [] h k rq lh trn rk [] (enc th) c ltac:(apply (BFirst _ _ SI.new_request); [reflexivity|repeat split]) M1 Gm Kr Rk Pc) as S2.
  pose proof (to_answer Processed None bg m0 [] s0 (enc th) [] [] [] [] [] c Pc Rc An Mt) as S3.
  set (ia := at_n None (ob s0 true true true true bg (Some m0) []) (enc th) fin1 true i2 []). set (k5 := Ctl 1 (Back Processed) false true false false false true false).
  assert (S6 : Xs true (X ia EA (k_wait Processed) []) (X ia EA k5 [])) by (eapply (XFinResp _ _ _ _ _ _ _ _ _ _ _ true ia EA (k_wait Processed) []); try reflexivity; discriminate).
  assert (S7 : Xs true (X ia EA k5 []) (nL m0 s0)) by exact (XLinger _ _ _ _ _ _ _ _ _ _ _ true ia EA k5 [] eq_refl).
  exists m0, s0. split; [exact (XgS _ _ _ _ (XgS _ _ _ _ (xgoes_app _ _ _ _ S2 S3) S6) S7)|]. split; [exact St0|]. split; [exact (stands_call _ _ _ _ _ _ _ Pc)|]. split; [exact Gn|]. eauto.
Qed.
Theorem lingers : exists a b o,
  Erun2 a /\ go a b /\
  (h_c unit a = hd2 /\ h_r unit a = th /\ Out (h_s unit a) = outA /\ x_e (h_n unit a) = EA /\ x_f (h_n unit a) = [] /\ j_cur (x_j (h_n unit a)) = Some o /\ o_left o = true /\ to_come (o_req o) = 5%Z) /\
  (h_c unit b = hd2 ++ bd /\ h_r unit b = th ++ bd /\ Out (h_s unit b) = outA /\ x_e (h_n unit b) = EA /\ j_over (x_j (h_n unit b)) = true /\ j_lives (x_j (h_n unit b)) = [] /\ j_got (x_j (h_n unit b)) = enc th /\
    x_f (h_n unit b) = [FLost (Z.of_nat (length th)) (Z.of_nat (length t_exp)); FShut] /\ (forall h n q, ~ Went h n q (x_f (h_n unit b))) /\ NgxPartial.ngx_ip (x_j (h_n unit b)) <> None).
Proof.
  destruct run_v as (R0 & R1 & R2 & _). destruct puts_v as (P1 & P2 & _). destruct ends_v as ((I2 & W2 & T2) & I3 & (I4 & W4 & T4) & _). destruct at_v as (D0 & DB & _). destruct head_v as (H1 & H2 & H3 & (_ & _ & H4)).
  assert (H0 : forall q, had (Sst (front0 unit (begin unit Q1 false hd2)) q) = hd2) by (intros q; vm_compute; reflexivity).
  destruct nginx_lingers as (m0 & s0 & X1 & St0 & Ss & Gl & c & Pc & Rc).
  destruct (round0 hd2 (front0 unit (begin unit Q1 false hd2)) (q0, l0) [] x0 (nL m0 s0) [] Y1 Y2 Y3 V2 V3 V4 eq_refl X1 eq_refl eq_refl eq_refl eq_refl eq_refl H0 D0 ltac:(exists []; reflexivity) H1 eq_v H2 R0 R1 R2 H3 puts_w P1 P2 H4 T4 I2 I3 DB ltac:(exists (hd2 ++ bd); unfold all_c; rewrite <- !app_assoc; reflexivity))
    as (f3 & f7 & wC & G1 & G2 & Se & _).
  set (ia := x_i (nL m0 s0)). set (F1 := [FLost (Z.of_nat (length th)) (Z.of_nat (length t_exp))]).
  assert (Z1 : Xs true (nL m0 s0) (X ia EA kL F1)) by (refine (XLost _ _ _ _ _ _ _ _ _ _ _ true ia EA kL [] _ _ eq_refl _ _ eq_refl eq_refl); vm_compute; reflexivity).
  set (nz := X (I (J (Some (ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None [] true (enc th) fin1 []) true i2) EA kL (F1 ++ [FShut])).
  assert (Z2 : Xs true (X ia EA kL F1) nz) by exact (XShut _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ kL F1 (one_quiet _ _ true i2 EA (JClose _ _ _ _ _ _ _ _ _ (Some (ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None [] (enc th) fin1 []) eq_refl eq_refl) eq_refl).
  match type of G1 with go _ ?g => set (a := g) in * end. match type of G2 with go _ (HccEarly.Est _ ?c1 ?s1 ?l1 ?r1 _) => set (b := Est c1 s1 l1 (r1 ++ bd) nz) end.
  exists a, b. eexists. split; [refine (go_run _ _ _ G1); apply EG0|]. split; [|split].
  - refine (go_app _ _ _ G2 (go_app _ _ _ (go_net _ _ _ _ _ bd _) (go_ngx _ _ _ _ _ _ (XgS _ _ _ _ (XgS _ _ _ _ (Xg0 _ _) Z1) Z2) _ _))).
    + rewrite Se. apply starts_b_of, starts_refl.
    + exists (enc bd). vm_compute. reflexivity.
    + vm_compute. discriminate.
  - do 2 (split; [reflexivity|]). split; [exact W2|]. do 4 (split; [reflexivity|]). unfold to_come. cbn [ob o_req]. rewrite Pc. exact Rc.
  - do 2 (split; [reflexivity|]). split; [exact W4|]. do 5 (split; [reflexivity|]). split; [intros h n q (p & p' & [I0|[I0|[]]] & _); discriminate I0|].
    assert (Q : NgxPartial.ngx_ip (x_j (h_n unit b)) = NgxPartial.ngx_ip (x_j (nA [] None [] [] [] [] [] [] m0 s0))) by reflexivity.
    rewrite Q, (ip_nA [] None [] [] [] [] [] [] m0 s0 (ex_intro _ _ Pc)); [discriminate|cbn [length Nat.add]; rewrite Ss; exact St0|exact Gl].
Qed.
(** IV840 on that run: the client has sent no octet of the body of its second
    request, and never needs to.  The response in HAProxy's output is the one
    that nginx made for the message made from that request. *)
Theorem run_whose : exists d n, Erun2 d /\ nlog unit Q1 kf 1024 (begin unit Q1 false hd2) (h_s unit d) (h_l unit d) n /\ h_c unit d = (hd2 ++ bd) ++ hd2 /\ early (x_j (h_n unit d)) = true /\
  nth_error (l_W (h_l unit d)) 3 = Some (Ev 1 true (145, 240), Some 3) /\ Forwarded unit [q_exp; q_exp] (gof unit d) n 1 1 /\ GeneratedFor unit [] [q_exp; q_exp] (gof unit d) 3 1 /\ DeliveredFor unit (gof unit d) (Ev 1 true (145, 240)) 3 1.
Proof.
  destruct run_twice as (a & b & c & d & e & l1 & o & cc & Ra & G1 & G2 & G3 & _ & _ & _ & _ & (Hc & _ & _ & Ea & Evs & _ & _ & _ & _ & _ & Hw & Sd) & _). assert (Rd : Erun2 d) by exact (go_run _ _ (go_run _ _ (go_run _ _ Ra G1) G2) G3).
  destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rd) as (Od & _). destruct (proj1 (nlog_any _ _ _ _ _ _ _) (eo_hap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Od)) as (n & Nl).
  assert (E3 : nth_error (l_W (h_l unit d)) 3 = Some (Ev 1 true (145, 240), Some 3)) by (rewrite Hw; reflexivity).
  destruct (whose unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls _ _ _ n 3 _ 3 Od Nl Sd E3) as (k & Fk & Gk & Dk).
  assert (k = 1) as -> by (destruct Gk as (te & Et & <- & _); change (g_e unit (gof unit d)) with (x_e (h_n unit d)) in Et; rewrite Evs in Et; injection Et as <-; reflexivity).
  exists d, n. do 7 (split; [assumption|]). exact Dk.
Qed.
