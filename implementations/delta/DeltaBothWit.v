(** * IV-XII-A, IV949 (file DeltaBothWit): the theorems of [DeltaBoth] on
      runs of the programs

    The run is that of [HccEarlyRun] (HAProxy and nginx, two equal POSTs on
    one connection, each with "Expect: 100-continue", each answered while
    its body is still with the client).

    - [both_early]: nginx has answered the first request, HAProxy has relayed
      it, and the body has not come in: not a state at rest.  It has a pair
      of executions, and this pair goes on for a client that reads neither,
      one or both of the responses;
    - [both_reused]: both requests are done and nothing is read; the pair of
      this state goes on in five ways (0 to 4 responses read);
    - [both_twins]: in it the two final responses have the same octets, on
      either connection.  Their numbers, their requests and the events of
      nginx that they come from differ.

    So the theorems are not empty, and not only about states at rest.  Not
    shown on a run: a step of a program between two states of a pair
    ([DeltaTexts.wait_on] asks for the domain at each state in between, and
    [HccEarlyRun] has it at some of them only).
    No octet of the run was sent to a real program.  No axiom. *)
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
From IVDelta Require DeltaTexts DeltaUp DeltaDown DeltaBoth.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation ENV2 := (Env2 unit 1024 hd2 QS [] cxh).
Local Abbreviation WAIT := (DeltaTexts.wait_on unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] QS [] cxh rstrict).
Local Abbreviation PAIR := (DeltaBoth.Pair unit hd2 QS).
Local Abbreviation wrote t := (l_W (h_l unit (t_e unit t))).

(** Both messages of the run keep the connection open. *)
Lemma stays_msg (t : two_st unit) : (forall o, In o (DeltaTexts.otexts unit QS t) -> o = t_exp) -> DeltaUp.Stays unit QS t.
Proof. intros H o a c I U. rewrite (H o I) in U. rewrite (DeltaLife.octets_same t_exp q_msg false a c msg_octets U eq_refl). vm_compute. reflexivity. Qed.
Lemma body_bd (s : sst unit) : nreq unit (s_f unit s) < 2 -> body_now unit QS s = bd.
Proof. intros L. unfold body_now. destruct (nreq unit (s_f unit s)) as [|[|n]]; [reflexivity|reflexivity|lia]. Qed.

Lemma otexts_bd t x : Scene unit 1024 hd2 QS [] (gof unit (t_e unit t)) -> Hap_at (t_e unit t) x -> DeltaTexts.otexts unit QS t = map (whole_text bd) (HB.b_log (p_back (q_p (fst x)))).
Proof.
  intros S (P & _). change (DeltaTexts.otexts unit QS t) with (map (whole_text (body_now unit QS (h_s unit (t_e unit t)))) (HB.b_log (p_back (p_of unit (h_s unit (t_e unit t)))))).
  rewrite body_bd by exact (sc_here _ _ _ _ _ _ S). rewrite P. reflexivity.
Qed.
Local Transparent V2 U6.
Lemma texts_v2 o : In o (map (whole_text bd) (HB.b_log (p_back (q_p (fst V2))))) -> o = t_exp.
Proof. assert (E : map (whole_text bd) (HB.b_log (p_back (q_p (fst V2)))) = [t_exp]) by (vm_compute; reflexivity). rewrite E. intros [<-|[]]. reflexivity. Qed.
Lemma texts_u6 o : In o (map (whole_text bd) (HB.b_log (p_back (q_p (fst U6))))) -> o = t_exp.
Proof. assert (E : map (whole_text bd) (HB.b_log (p_back (q_p (fst U6)))) = [t_exp; t_exp]) by (vm_compute; reflexivity). rewrite E. intros [<-|[<-|[]]]; reflexivity. Qed.

Section Wit.
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must) (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).
Definition Reads_on (t : two_st unit) : Prop := exists gd gu, PAIR ck cd sd su t gd gu /\ forall j, j <= length (wrote t) ->
  exists k dd du, let t' := T2 unit (t_e unit t) (t_n unit t) k in WAIT t t' /\ c_evs k = firstn j (evs (wrote t)) /\ PAIR ck cd sd su t' (gd ++ dd) (gu ++ du) /\ length (reads_in (erase (gd ++ dd))) = j.
Lemma wit_reads t : TRUN t -> ENV2 t -> DeltaUp.Stays unit QS t -> t_k unit t = cli0 -> Reads_on t.
Proof.
  exact (DeltaBoth.read_pairs unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS cxh HapStops.cf_stops rstrict ck cd sd su P1 P2 Lv Q1 Q2 Lw t).
Qed.

Theorem both_early : exists t, TRUN t /\ ENV2 t /\ h_c unit (t_e unit t) = hd2 /\ NgxEarly.early (x_j (h_n unit (t_e unit t))) = true /\ j_lives (x_j (h_n unit (t_e unit t))) = [] /\ length (wrote t) = 2 /\ Reads_on t.
Proof.
  destruct run_all as (a & b & c & d & e & l1 & o & cc & (Ra & _ & _ & _ & _ & (Ha1 & _ & _ & Ha4 & _ & _ & Ha7) & _) & (Pa & _) & _ & _ & _ & (_ & Sa & _) & _).
  assert (La : l_W (h_l unit a) = W1) by (rewrite (proj2 Pa); vm_compute; reflexivity). assert (Na : forall x, ~ In (x, None) (l_W (h_l unit a))) by (rewrite La; apply none_of; reflexivity).
  destruct (unread a Ra ltac:(split; [exact Sa|exact exp_dom]) Na) as (t & <- & Rt & Et & K0). exists t. do 5 (split; [assumption|]). split; [rewrite La; reflexivity|]. apply wit_reads; [assumption|assumption| |assumption].
  apply stays_msg. intros o0 I. rewrite (otexts_bd t _ Sa Pa) in I. exact (texts_v2 o0 I).
Qed.
Theorem both_reused : exists t, TRUN t /\ ENV2 t /\ wrote t = W5 /\ x_e (h_n unit (t_e unit t)) = E5 /\ t_k unit t = cli0 /\
  at_place (p_out (p_of unit (h_s unit (t_e unit t)))) (25, 120) = at_place (p_out (p_of unit (h_s unit (t_e unit t)))) (145, 240) /\ Reads_on t.
Proof.
  destruct run_all as (a & b & c & d & e & l1 & o & cc & (Ra & G1 & G2 & G3 & G4 & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (f & l2 & o2 & G5 & _ & _ & Pf & _ & _ & Hf5 & _ & _ & _ & _ & _ & _ & Sf) & _).
  pose proof (go_run _ _ (go_run _ _ (go_run _ _ (go_run _ _ (go_run _ _ Ra G1) G2) G3) G4) G5) as Rf.
  assert (Lf : l_W (h_l unit f) = W5) by (rewrite (proj2 Pf); exact u6_W). assert (Nf : forall x, ~ In (x, None) (l_W (h_l unit f))) by (rewrite Lf; apply none_of; reflexivity).
  destruct (unread f Rf ltac:(split; [exact Sf|exact exp_dom]) Nf) as (t & <- & Rt & Et & K0). exists t. do 5 (split; [assumption|]). split; [rewrite (proj1 Pf); vm_compute; reflexivity|]. apply wit_reads; [assumption|assumption| |assumption].
  apply stays_msg. intros o0 I. rewrite (otexts_bd t _ Sf Pf) in I. exact (texts_u6 o0 I).
Qed.
(** Which of two equal texts it is, is kept. *)
Theorem both_twins : exists t gd gu, TRUN t /\ PAIR ck cd sd su t gd gu /\ exists r1 r3 s1 s3,
  nth_error (gens (erase gd)) 1 = Some r1 /\ nth_error (gens (erase gd)) 3 = Some r3 /\ nth_error (gens (erase gu)) 1 = Some s1 /\ nth_error (gens (erase gu)) 3 = Some s3 /\
  ri_text r1 = ri_text r3 /\ ri_text s1 = ri_text s3 /\ ri_group r1 = 0 /\ ri_group r3 = 1 /\ ri_group s1 = 0 /\ ri_group s3 = 1 /\
  DeltaBoth.Link unit QS t gd gu 1 1 true /\ DeltaBoth.Link unit QS t gd gu 3 3 true /\ forall fin, ~ DeltaBoth.Link unit QS t gd gu 1 3 fin.
Proof.
  destruct both_reused as (t & R & E & Lw5 & Le5 & _ & Tw & (gd & gu & P & _)). exists t, gd, gu. split; [exact R|]. split; [exact P|].
  assert (Lk : forall p x m, nth_error (wrote t) p = Some (x, Some m) -> DeltaBoth.Link unit QS t gd gu p m (ev_fin x)).
  { intros p x m Ep. exact (DeltaBoth.linked unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS cxh HapStops.cf_stops rstrict ck cd sd su t gd gu p x m R E P Ep). }
  assert (N1 : nth_error (wrote t) 1 = Some (Ev 0 true (25, 120), Some 1)) by (rewrite Lw5; reflexivity). assert (N3 : nth_error (wrote t) 3 = Some (Ev 1 true (145, 240), Some 3)) by (rewrite Lw5; reflexivity).
  pose proof (Lk _ _ _ N1) as L1. pose proof (Lk _ _ _ N3) as L3. pose proof L1 as (r1 & s1 & x1 & e1 & A1 & A2 & A3 & A4 & _ & _ & A5 & A6 & A7 & A8 & _). pose proof L3 as (r3 & s3 & x3 & e3 & B1 & B2 & B3 & B4 & _ & _ & B5 & B6 & B7 & B8 & _).
  rewrite N1 in A3. injection A3 as <-. rewrite N3 in B3. injection B3 as <-. rewrite Le5 in A4, B4. injection A4 as <-. injection B4 as <-. exists r1, r3, s1, s3. do 4 (split; [assumption|]). rewrite A5, A6, A7, A8, B5, B6, B7, B8. cbn [ev_at]. split; [exact Tw|]. split; [reflexivity|].
  do 4 (split; [reflexivity|]). split; [exact L1|]. split; [exact L3|]. intros fin (_ & _ & x & te & _ & _ & C & _). rewrite N1 in C. discriminate C.
Qed.
End Wit.
