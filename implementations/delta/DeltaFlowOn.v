(** * IV983 to IV985 (file DeltaFlowOn): each step of the streaming run, and
      the events of the execution

    [Flow s x t]: the execution [t] of HF-X.G shows the streaming state [s]
    on the connection to the client; [x] says if a response is under way
    there.  [flow_on]: with each step of the run it goes on by events behind
    those that are there.  Which events generate is said by the two states
    alone ([marks_of]):

    - the head is passed on ([SOpen]): the response is begun, [IStart]; if
      earlier output is still waiting, at the step that sends the last of it;
    - more content is passed on ([SMore]): [IAppend] with these octets;
    - all of it was passed on and the program is done with it ([SDone]), or
      the client is lost then: [IFinish];
    - the server closed too early ([SCut]) or the client is lost ([SLost])
      before the end: [IAbort].  Nothing of it is generated afterwards, and
      it is never a whole response;
    - all other steps generate nothing here; what they send, deliver and
      close are the events of HF-X.

    What this asks of the step is [SFol], as [DeltaSent.DFol].  No verdict
    of IV-X or of SD is used.  No axiom. *)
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
From FvHttp Require HFMulti.
From IVDelta Require DeltaJoint.
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow.

(** ** The events that generate *)
Inductive mark := KStart (no : nat) | KMore (v : bytes) | KDone (no : nat) | KStop (no : nat).
Definition mark_of (e : iev) : list mark := match e with IEv _ => [] | IStart op => [KStart (op_num op)] | IAppend _ v => [KMore v] | IFinish op => [KDone (op_num op)] | IAbort op => [KStop (op_num op)] end.
Definition marks (t : list iev) : list mark := flat_map mark_of t.
Lemma marks_app t t' : marks (t ++ t') = marks t ++ marks t'. Proof. apply flat_map_app. Qed.
Lemma marks_evs h : marks (map IEv h) = []. Proof. induction h; cbn; auto. Qed.
Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (cx : HFTargetUri.inbound).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must).
Hypotheses (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).

Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation usteps := (under_steps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FStep := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation Wa := (Wrote_as K qs).
Local Abbreviation rqs := (asks_of qs).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).

Variable hr : hrule.
Local Abbreviation cnt := (cnt K B).
Local Abbreviation begun := (begun K).
Local Abbreviation made := (made K).
Local Abbreviation fcount := (fcount K B).
Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation Opened := (Opened K B qs).
Local Abbreviation Grw := (Grow hr ck sd rqs head_size).
Local Abbreviation Und := (Under hr ck sd rqs head_size).

(** ** What stays while a response is under way *)
Lemma trun_s s : FRun s -> TRun (at_t s).
Proof. intros R. assert (P : PRun (st_p K s)) by (eapply RplyStream.under; exact R). exact (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P). Qed.
Lemma sinv s : FRun s -> SInv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs s.
Proof. intros R. eapply RplyStream.inv; eassumption. Qed.
Lemma ngx_grows t t' : TRun t -> later t t' -> exists X, x_e (h_n K (t_e K t')) = x_e (h_n K (t_e K t)) ++ X.
Proof.
  intros R L. induction L as [|t1 t2 L (X & IH) S]; [exists []; symmetry; apply app_nil_r|]. pose proof (trun_later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ _ R L) as R1.
  assert (Q : length (sent_of K (h_s K (t_e K t1))) <= length (sent_of K (h_s K (t_e K t2))) /\ length (p_in (hp t1)) <= length (p_in (hp t2)) /\ length (l_R (h_l K (t_e K t1))) <= length (l_R (h_l K (t_e K t2))) /\
    (x_i (h_n K (t_e K t2)) = x_i (h_n K (t_e K t1)) /\ x_e (h_n K (t_e K t2)) = x_e (h_n K (t_e K t1)) \/ i1 Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (h_n K (t_e K t1))) (x_e (h_n K (t_e K t1))) (x_i (h_n K (t_e K t2))) (x_e (h_n K (t_e K t2))))) by (eapply step_t; eassumption).
  destruct Q as (_ & _ & _ & [(_ & E)|O]); [rewrite E; eauto|]. destruct (one_grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as (_ & _ & _ & (X2 & De) & _). exists (X ++ X2). rewrite De, IH. symmetry. apply app_assoc.
Qed.
Lemma opened_on t t' m h q r te q' r' te' : TRun t -> later t t' -> nR t' = nR t -> wrote t' = wrote t -> Opened t m h q r te -> Opened t' m h q' r' te' -> Opened t' m h q r te.
Proof.
  intros R L En Ew [(A1 & A2 & A3) (B1 & B2 & B3) C0 (D1 & D2) E F _] [(A1' & A2' & A3') (B1' & B2' & B3') _ (D1' & D2') _ (y & rest & F') G']. destruct (ngx_grows t t' R L) as (X & Ex).
  assert (te' = te) as ->. { rewrite En, Ex in A1'. rewrite (nth_old _ _ _ _ A1) in A1'. congruence. }
  assert (Eb : ngx_body m r' = ngx_body m r).
  { rewrite A3 in A3'. assert (S1 : forall x, ngx_text m x = firstn (length (ngx_text m x) - length (ngx_body m x)) (ngx_text m x) ++ ngx_body m x).
    { intros x. unfold ngx_text, resp_text. set (b := ngx_body m x). match goal with |- ?l = _ => assert (Z : exists u, l = u ++ b) by (eexists; rewrite ?app_comm_cons, !app_assoc; reflexivity) end. destruct Z as (u & ->). rewrite length_app, Nat.add_sub, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. reflexivity. }
    rewrite D1' in D1. injection D1 as D1. pose proof (S1 r) as S. pose proof (S1 r') as S'. rewrite <- A3', D1 in S'. rewrite S in S' at 1. apply app_inv_head in S'. congruence. }
  split; [split; [rewrite En, Ex; exact (nth_old _ _ _ _ A1)|auto]|rewrite Ew; auto|exact C0|auto|exact E| |exact G'].
  exists y, rest. rewrite <- Eb. exact F'.
Qed.
Lemma cur_ok s c : FRun s -> st_c K s = Some c -> Cur_ok K (st_p K s) c /\ pl_shut K (st_p K s) = false. Proof. intros R E. destruct (sinv s R) as [_ _ I _ _ _ _ _ _]. exact (I c E). Qed.
Lemma opened_s s c : FRun s -> Env2 (at_t s) -> st_c K s = Some c -> exists q r te, Opened (at_t s) (cu_m c) (cu_h c) q r te.
Proof. intros R E Ec. destruct (cur_ok s c R Ec) as ([C1 C2 _ _ _ _] & _). eapply opened; try eassumption. exact (trun_s s R). Qed.
Lemma opened_k s c q r te : FRun s -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> cu_k c <= length (ngx_body (cu_m c) r) /\ cu_ka c = p_keep (hp (at_t s)) /\
  the_part K (st_p K s) c = head_text (cu_ka c) (cu_h c) ++ firstn (cu_k c) (ngx_body (cu_m c) r).
Proof.
  intros R Ec [_ _ _ (D1 & _) _ (y & rest & F) _]. destruct (cur_ok s c R Ec) as ([_ _ (C3 & C3') _ _ C6] & _). unfold ka_of in C6. rewrite D1 in C3', C6. split; [exact C3'|]. split; [exact C6|]. unfold the_part, part. f_equal.
  apply (f_equal (firstn (cu_k c))) in F. rewrite !firstn_app in F. rewrite (proj2 (Nat.sub_0_le _ _) C3), (proj2 (Nat.sub_0_le _ _) C3'), !firstn_O, !app_nil_r in F. exact F.
Qed.

(** ** The relation *)
Definition res (c : cur) (r : nresp) : resp := resp_of (cu_ka c) (cu_m c) (cu_h c) r.
Definition bdy (c : cur) (r : nresp) : bytes := ngx_body (cu_m c) r.
Definition Flow (s : str) (x : gen) (tr : list iev) : Prop := exists es, Wa (at_t s) es /\
  if begun s then exists c q r te, st_c K s = Some c /\ Opened (at_t s) (cu_m c) (cu_h c) q r te /\
    ((exists op, Und es (res c r) op x tr (st_shut K s) (st_ceof K s) (bdy c r) (fcount s) /\ op_body op = firstn (cu_k c) (bdy c r) /\
        (st_fate K s = RplyStream.Runs /\ x = Open op \/ st_fate K s <> RplyStream.Runs /\ x = Stopped op /\ cu_k c < length (bdy c r))) \/
     (st_fate K s = RplyStream.Lost /\ cu_k c = length (bdy c r) /\ x = Idle /\ Grw (es ++ [item es (res c r) (bdy c r)]) Idle [] tr (st_shut K s) (st_ceof K s) (fcount s)))
  else x = Idle /\ Grw es Idle [] tr (st_shut K s) (st_ceof K s) (fcount s).

(** What the step may not do on this connection, for HF-X.G has no event for
    it: as [DeltaSent.DFol].  [Ends s]: a response that ends the connection
    was begun, whole or not. *)
Definition Ends (s : str) : Prop := DEnded K qs (at_t s) (made s) \/ exists c, st_c K s = Some c /\ begun s = true /\ cu_ka c = false.
Record Fol (s : str) (t' : two_st K) (o' : nat) : Prop := mkFol {
  fl_shut : st_shut K s = true \/ Ends s -> u_done (down_count K B t') = u_done (down_count K B (at_t s)) /\ u_body (down_count K B t') = u_body (down_count K B (at_t s));
  fl_quit : DEnded K qs (at_t s) (length (c_log (t_k K (at_t s)))) -> length (h_c K (t_e K t')) = length (h_c K (t_e K (at_t s)));
  fl_mid : forall x, made s < started (wrote t') o' -> nth_error (wrote t') (pred (started (wrote t') o')) = Some x -> ev_fin x = false -> ev_no x < u_done (down_count K B t') -> u_done (down_count K B (at_t s)) <= ev_no x;
  fl_end : st_ceof K s = true -> length (h_c K (t_e K t')) = length (h_c K (t_e K (at_t s))) \/
    exists j, U rqs j < length (h_c K (t_e K (at_t s))) /\ length (h_c K (t_e K t')) <= U rqs (S j) }.
Definition SFol (s s' : str) : Prop := Fol s (at_t s') (st_out K s').

(** ** The lists and the counts of a state *)
Lemma asks_s s : Env2 (at_t s) -> Asks sd rqs head_size. Proof. intros E. eapply asks_d; eassumption. Qed.
Lemma says_s s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> DeltaDuo.Says rqs es. Proof. intros R E W. eapply says_d; [..|exact W]; try eassumption. exact (trun_s s R). Qed.
Lemma len_s s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> length es = length (wrote (at_t s)). Proof. intros R E W. eapply des_len; [..|exact W]; eassumption. Qed.
Lemma wall_s s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> DeltaDuo.W es (length es) = wr0 (at_t s). Proof. intros R E W. eapply dw_all; [exact (trun_s s R)|exact W]. Qed.
Lemma outs_s s : FRun s -> length (c_got (t_k K (at_t s))) <= st_got K s <= st_out K s /\ st_out K s <= length (text K s) /\ (st_shut K s = true -> st_c K s <> None -> st_fate K s <> RplyStream.Runs) /\ (st_ceof K s = true -> st_shut K s = true /\ st_got K s = st_out K s).
Proof. intros R. destruct (sinv s R) as [_ (I1 & I2 & I3) _ _ I5 I6 _ _ _]. split; [exact I2|]. split; [exact I3|]. split; [|exact I6]. intros Q N X. destruct (I5 Q) as [Y|[Y|([Y|Y] & _)]]; congruence. Qed.
Lemma not_begun s : FRun s -> begun s = false -> st_out K s <= wr0 (at_t s).
Proof. intros R Bg. destruct (outs_s s R) as (_ & Lt & _). unfold DeltaFlow.begun in Bg. unfold text in Lt. destruct (st_c K s); [apply Nat.leb_gt in Bg; lia|]. rewrite app_nil_r in Lt. exact Lt. Qed.
Lemma is_begun s : begun s = true -> wr0 (at_t s) <= st_out K s. Proof. unfold DeltaFlow.begun. destruct (st_c K s); [apply Nat.leb_le|discriminate]. Qed.
Lemma count_a s : begun s = false -> fcount s = cnt (at_t s) (made s) (st_out K s) (st_got K s). Proof. intros Bg. unfold DeltaFlow.fcount. rewrite Bg, Nat.add_0_r. reflexivity. Qed.
Lemma count_b s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> begun s = true -> fcount s = cnt (at_t s) (S (length es)) (st_out K s) (st_got K s).
Proof.
  intros R E W Bg. unfold DeltaFlow.fcount. rewrite Bg. f_equal. unfold DeltaFlow.made. rewrite (len_s s es R E W).
  assert (X : started (wrote (at_t s)) (st_out K s) = length (wrote (at_t s))) by (eapply started_all; [..|exact (trun_s s R)|exact E|exact (is_begun s Bg)]; eassumption). lia.
Qed.
Lemma fits_a s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> begun s = false -> DeltaDuo.Fits rqs head_size es (fcount s).
Proof. intros R E W Bg. rewrite (count_a s Bg). destruct (outs_s s R) as (L & _). eapply fits_plain; [..|exact (trun_s s R)|exact E|exact W|exact L|exact (not_begun s R Bg)]; eassumption. Qed.
Lemma text_k s c q r te : FRun s -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> length (text K s) = wr0 (at_t s) + length (rs_head (res c r)) + cu_k c /\ cu_k c <= length (bdy c r).
Proof. intros R Ec Op. destruct (opened_k s c q r te R Ec Op) as (Lk & _ & Tp). split; [|exact Lk]. unfold text. rewrite Ec, Tp, !length_app, length_firstn. cbn [res resp_of rs_head]. unfold bdy. lia. Qed.
Lemma fits_b s es c q r te : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> begun s = true -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> DeltaDuo.Fits rqs head_size (es ++ [item es (res c r) (bdy c r)]) (fcount s).
Proof.
  intros R E W Bg Ec Op. rewrite (count_b s es R E W Bg). destruct (outs_s s R) as (L & Lt & _). destruct (text_k s c q r te R Ec Op) as (Tk & Lk). pose proof (is_begun s Bg).
  eapply fits_open; [..|exact (trun_s s R)|exact E|exact W|exact L|lia|exact (od_led _ _ _ _ _ _ _ _ _ Op)]; eassumption.
Qed.
Lemma says_b s es c q r te : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> DeltaDuo.Says rqs (es ++ [item es (res c r) (bdy c r)]).
Proof. intros R E W Ec Op. destruct (cur_ok s c R Ec) as ([C1 _ _ _ _ _] & _). eapply says_open; [..|exact (trun_s s R)|exact E|exact C1|exact Op|exact W]; eassumption. Qed.
Lemma ends_a s es e2 : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> DeltaDuo.shut (es ++ e2) (made s) = true -> DEnded K qs (at_t s) (made s).
Proof.
  intros R E W H. pose proof (started_le (wrote (at_t s)) (st_out K s)) as L. rewrite <- (len_s s es R E W) in L. rewrite shut_app in H by exact L. eapply shut_dended; eassumption.
Qed.
Lemma ends_r s es e2 : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> DeltaDuo.shut (es ++ e2) (length (c_log (t_k K (at_t s)))) = true -> DEnded K qs (at_t s) (length (c_log (t_k K (at_t s)))).
Proof.
  intros R E W H. assert (F : DeltaDuo.Fits rqs head_size es (down_count K B (at_t s))) by (eapply fits_d; [..|exact (trun_s s R)|exact E|exact W]; eassumption). destruct F as [_ _ _ _ (F5 & _) _ (_ & F7)]. cbn [down_count u_rd u_gen] in *.
  rewrite shut_app in H by lia. eapply shut_dended; eassumption.
Qed.

(** ** The others go on: nothing is under way in the execution *)
Lemma plain_on s t' es e2 o' a' tr : FRun s -> Env2 (at_t s) -> TRun t' -> Env2 t' -> later (at_t s) t' -> Wa (at_t s) es -> Wa t' (es ++ e2) -> begun s = false -> Fol s t' o' ->
  st_out K s <= o' <= wr0 t' -> st_got K s <= a' <= o' -> length (c_got (t_k K t')) <= a' -> (st_shut K s = true -> o' = st_out K s /\ wrote t' = wrote (at_t s)) -> (st_ceof K s = true -> a' = st_got K s) ->
  Grw es Idle [] tr (st_shut K s) (st_ceof K s) (fcount s) -> exists h, Grw (es ++ e2) Idle [] (tr ++ map IEv h) (st_shut K s) (st_ceof K s) (cnt t' (started (wrote t') o') o' a').
Proof.
  intros R E R' E' L W W' Bg [F1 F2 F3 F4] Lo La Lg Cs Cc G. pose proof (trun_s s R) as Rt.
  assert (S1 : DeltaDuo.Says rqs (es ++ e2)) by (eapply says_d; [..|exact W']; eassumption).
  assert (Fa : DeltaDuo.Fits rqs head_size (es ++ e2) (fcount s)) by (pose proof (DeltaDuo.fits_more head_size rqs [] es e2 _ (fits_a s es R E W Bg)) as X; rewrite app_nil_r in X; exact X).
  assert (Fb : DeltaDuo.Fits rqs head_size (es ++ e2) (cnt t' (started (wrote t') o') o' a')) by (eapply fits_plain; [..|exact R'|exact E'|exact W'|split; [exact Lg|lia]|lia]; eassumption).
  assert (Lm : grew (wrote (at_t s)) (wrote t')) by (assert (X : grew (p_out (hp (at_t s))) (p_out (hp t')) /\ grew (wrote (at_t s)) (wrote t') /\ grew (c_got (t_k K (at_t s))) (c_got (t_k K t')) /\ grew (c_log (t_k K (at_t s))) (c_log (t_k K t'))) by (eapply grows_l; eassumption); tauto).
  destruct Lm as (a & Ea). assert (Gm : made s <= started (wrote t') o') by (rewrite Ea; apply started_more; lia).
  apply (idle_on hr ck sd rqs head_size Q1 Q2 Lw (asks_s s E) (es ++ e2) S1 _ _ tr (fcount s) _); [apply grow_more; exact G|exact Fa|exact Fb|]. rewrite (count_a s Bg).
  change (Next rqs (es ++ e2) (st_shut K s) (st_ceof K s) (cnt (at_t s) (made s) (st_out K s) (st_got K s)) (cnt t' (started (wrote t') o') o' a')). eapply cnt_next; try eassumption; try lia.
  - intros Q. destruct (Cs Q) as (-> & ->). auto.
  - intros [Q|Q]; apply F1; [left; exact Q|right; left; exact (ends_a s es e2 R E W Q)].
  - intros Q. apply F2. exact (ends_r s es e2 R E W Q).
  - intros it Lt Ek Fi Ln. destruct (forall2_at _ _ _ W' _ _ Ek) as (x0 & Ex & (N & Ft & _)). rewrite N in *. apply (F3 x0 Lt Ex); congruence || lia.
Qed.
(** ** The others go on: a response is under way there *)
Lemma next_b s t' es c r o' a' : FRun s -> Env2 (at_t s) -> Env2 t' -> later (at_t s) t' -> Wa (at_t s) es -> begun s = true -> st_c K s = Some c -> Fol s t' o' ->
  st_out K s <= o' -> st_got K s <= a' -> (st_shut K s = true -> o' = st_out K s) -> (st_ceof K s = true -> a' = st_got K s) ->
  Next rqs (es ++ [item es (res c r) (bdy c r)]) (st_shut K s) (st_ceof K s) (fcount s) (cnt t' (S (length es)) o' a').
Proof.
  intros R E E' L W Bg Ec [F1 F2 _ F4] Lo La Cs Cc. rewrite (count_b s es R E W Bg). 
  assert (H1 : st_shut K s = true -> S (length es) = S (length es) /\ o' = st_out K s) by (intros Q; split; [reflexivity|exact (Cs Q)]).
  assert (H2 : st_shut K s = true \/ DeltaDuo.shut (es ++ [item es (res c r) (bdy c r)]) (S (length es)) = true -> st_shut K s = true \/ Ends s).
  { intros [Q|Q]; [left; exact Q|right]. rewrite shut_item in Q. apply orb_true_iff in Q as [Q|Q].
    - left. unfold DeltaFlow.made. assert (X : started (wrote (at_t s)) (st_out K s) = length (wrote (at_t s))) by (eapply started_all; [..|exact (trun_s s R)|exact E|exact (is_begun s Bg)]; eassumption). rewrite X, <- (len_s s es R E W). eapply shut_dended; eassumption.
    - right. exists c. cbn [res resp_of rs_cl] in Q. apply negb_true_iff in Q. auto. }
  assert (H3 : DeltaDuo.shut (es ++ [item es (res c r) (bdy c r)]) (length (c_log (t_k K (at_t s)))) = true -> length (h_c K (t_e K t')) = length (h_c K (t_e K (at_t s)))) by (intros Q; apply F2; exact (ends_r s es _ R E W Q)).
  eapply cnt_next; [..|exact (trun_s s R)|exact E|exact E'|exact L|apply le_n|exact Lo|exact La|exact H1|exact Cc|intros Q; exact (F1 (H2 Q))|exact H3|intros it Lt; lia|exact F4]; eassumption.
Qed.
Lemma reads_low t es : TRun t -> Env2 t -> Wa t es -> length (c_log (t_k K t)) <= length es.
Proof. intros R E W. assert (F : DeltaDuo.Fits rqs head_size es (down_count K B t)) by (eapply fits_d; eassumption). destruct F as [_ _ _ _ (F5 & _) _ (_ & F7)]. cbn [down_count u_rd u_gen] in *. lia. Qed.
Lemma way_on s t' es c q r te q' te' o' a' tr x op : FRun s -> Env2 (at_t s) -> TRun t' -> Env2 t' -> later (at_t s) t' -> Wa (at_t s) es -> Wa t' es -> begun s = true -> st_c K s = Some c ->
  Opened (at_t s) (cu_m c) (cu_h c) q r te -> Opened t' (cu_m c) (cu_h c) q' r te' -> Fol s t' o' ->
  st_out K s <= o' <= wr0 t' + length (rs_head (res c r)) + cu_k c -> wr0 t' <= o' -> st_got K s <= a' <= o' -> length (c_got (t_k K t')) <= a' -> (st_shut K s = true -> o' = st_out K s) -> (st_ceof K s = true -> a' = st_got K s) ->
  Und es (res c r) op x tr (st_shut K s) (st_ceof K s) (bdy c r) (fcount s) -> op_body op = firstn (cu_k c) (bdy c r) -> (st_shut K s = true -> x = Stopped op) ->
  exists h, Und es (res c r) op x (tr ++ map IEv h) (st_shut K s) (st_ceof K s) (bdy c r) (cnt t' (S (length es)) o' a').
Proof.
  intros R E R' E' L W W' Bg Ec Op Op' F Lo Ly La Lg Cs Cc G Ob Hx. destruct (text_k s c q r te R Ec Op) as (_ & Lk). assert (Lb : length (op_body op) = cu_k c) by (rewrite Ob, length_firstn; lia).
  assert (Wl : DeltaDuo.W es (length es) = wr0 t') by (eapply dw_all; eassumption).
  pose proof (says_b s es c q r te R E W Ec Op) as S1. pose proof (fits_b s es c q r te R E W Bg Ec Op) as Fa.
  assert (Fb : DeltaDuo.Fits rqs head_size (es ++ [item es (res c r) (bdy c r)]) (cnt t' (S (length es)) o' a')) by (eapply fits_open; [..|exact R'|exact E'|exact W'|lia|lia|exact (od_led _ _ _ _ _ _ _ _ _ Op')]; eassumption).
  pose proof (next_b s t' es c r o' a' R E E' L W Bg Ec F ltac:(lia) ltac:(lia) Cs Cc) as N. pose proof (reads_low t' es R' E' W') as Rl. pose proof (asks_s s E) as Aq.
  destruct (st_shut K s) eqn:Sh.
  - rewrite (Hx eq_refl) in *. eapply under_shut; [exact Q1|exact Aq|exact S1|exact G|exact Fb|exact N|exact Rl].
  - eapply under_on; [exact Q1|exact Aq|exact S1|exact G|exact Fa|exact Fb|exact N|reflexivity|exact Rl|cbn [DeltaFlow.cnt u_wr]; lia].
Qed.
(** The client was lost when all of it was passed on: it is generated, and
    the others go on. *)
Lemma lost_on s t' es c q r te g' o' a' tr : FRun s -> Env2 (at_t s) -> Env2 t' -> later (at_t s) t' -> Wa (at_t s) es -> begun s = true -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> Fol s t' o' ->
  st_out K s <= o' -> st_got K s <= a' -> (st_shut K s = true -> o' = st_out K s) -> (st_ceof K s = true -> a' = st_got K s) -> g' = S (length es) ->
  DeltaDuo.Fits rqs head_size (es ++ [item es (res c r) (bdy c r)]) (cnt t' g' o' a') ->
  Grw (es ++ [item es (res c r) (bdy c r)]) Idle [] tr (st_shut K s) (st_ceof K s) (fcount s) ->
  exists h, Grw (es ++ [item es (res c r) (bdy c r)]) Idle [] (tr ++ map IEv h) (st_shut K s) (st_ceof K s) (cnt t' g' o' a').
Proof.
  intros R E E' L W Bg Ec Op F Lo La Cs Cc -> Fb G. pose proof (says_b s es c q r te R E W Ec Op) as S1. pose proof (fits_b s es c q r te R E W Bg Ec Op) as Fa. pose proof (next_b s t' es c r o' a' R E E' L W Bg Ec F Lo La Cs Cc) as N.
  eapply idle_on; [exact Q1|exact Q2|exact Lw|exact (asks_s s E)|exact S1|exact G|exact Fa|exact Fb|exact N].
Qed.

(** ** The response is complete: the smaller run has it now *)
Lemma done_items p c out gt p' es q r te : PRun p -> PRun p' -> Env2 (pl_t K p) -> Env2 (pl_t K p') -> Wa (pl_t K p) es -> Opened (pl_t K p) (cu_m c) (cu_h c) q r te -> cu_ka c = p_keep (hp (pl_t K p)) -> 
  the_part K p c = head_text (cu_ka c) (cu_h c) ++ bdy c r -> RplyStream.Completes K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs p c out gt p' ->
  Wa (pl_t K p') (es ++ [item es (res c r) (bdy c r)]) /\ exists e, wrote (pl_t K p') = wrote (pl_t K p) ++ [e] /\ fst (ev_at e) = wr0 (pl_t K p).
Proof.
  intros R R' E E' W [_ (O1 & O2 & O3) O4 _ (O5 & O6) _ _] _ Tp [Cs Ct _ _ _ _ (e & Ew & Fe) _]. assert (Rt : TRun (pl_t K p)) by exact (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R). assert (Rt' : TRun (pl_t K p')) by exact (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R').
  assert (Ew' : wrote (pl_t K p') = wrote (pl_t K p) ++ [e]) by (rewrite Ew; unfold evs; rewrite map_app; reflexivity).
  assert (Pl : HapRelay.Run 0 (map ev_at (wrote (pl_t K p))) (wr0 (pl_t K p))) by (eapply places_of; eassumption). assert (Pl' : HapRelay.Run 0 (map ev_at (wrote (pl_t K p'))) (wr0 (pl_t K p')) /\ RespEvents.Counted (wrote (pl_t K p'))) by (eapply places_t; eassumption). destruct Pl' as (Pl' & Co).
  assert (Ne : nth_error (wrote (pl_t K p')) (length (wrote (pl_t K p))) = Some e) by (rewrite Ew', nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (Fr : fst (ev_at e) = wr0 (pl_t K p)) by (rewrite (run_start _ _ _ _ _ Pl' Ne), Ew', firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r; exact (run_stop _ _ _ Pl)).
  assert (Lr : snd (ev_at e) = wr0 (pl_t K p')) by (pose proof (run_stop _ _ _ Pl') as X; rewrite Ew' in X; unfold stop in X; rewrite fold_left_app in X; exact X).
  split; [|exists e; auto]. unfold Wrote_as. rewrite Ew'. apply Forall2_app; [eapply ditems_on; [..|exact W]; try eassumption; exists (the_part K p c); exact Ct|]. constructor; [|constructor]. unfold res, bdy. rewrite (resp_item _ _ _ _ _ O5 O6).
  assert (Fw : DeltaDuo.fins es (length es) = length (finals (wrote (pl_t K p)))) by (eapply fins_wrote; [..|exact Rt|exact E|exact W]; eassumption).
  assert (No : DeltaDuo.fins es (length es) = ev_no e) by (rewrite Fw, (Co _ _ Ne), Ew', firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r; reflexivity).
  split; [exact No|]. cbn [i_fin i_txt i_rsp i_cl]. rewrite Fe. split; [reflexivity|]. split.
  - unfold at_place. rewrite Fr, Lr, Ct, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite length_app, Nat.add_comm, Nat.add_sub, firstn_all, Tp, <- O6, O5, text_split. reflexivity.
  - exists q. rewrite <- No, Fw, O2. split; [exact O1|]. split; [exact O3|]. exists r, (cu_ka c). auto.
Qed.

(** ** What the two states say about the events that generate *)
Definition whole_now (c : cur) : bool := match oh_bound (cu_h c) with BLen n => n <=? cu_k c | BEnd => false end.
Definition closing (no : nat) (c : cur) (f : RplyStream.fate) : list mark := match f with RplyStream.Runs => [] | _ => [if whole_now c then KDone no else KStop no] end.
(** Octets of the content that came from nginx: those from the [a]-th to the [b]-th. *)
Definition piece (t : two_st K) (c : cur) (a b : nat) : bytes := skipn a (firstn b (content (cu_h c) (waits (hp t)))).
Definition more_of (t : two_st K) (c : cur) (a b : nat) : list mark := if b =? a then [] else [KMore (piece t c a b)].
Definition shown (s : str) : option cur := if begun s then st_c K s else None.
Definition no_of (s : str) : nat := length (finals (wrote (at_t s))).
Definition marks_of (s s' : str) : list mark :=
  match shown s, shown s' with
  | None, None => []
  | None, Some c' => KStart (no_of s') :: more_of (at_t s') c' 0 (cu_k c') ++ closing (no_of s') c' (st_fate K s')
  | Some c, Some c' => more_of (at_t s') c' (cu_k c) (cu_k c') ++ match st_fate K s with RplyStream.Runs => closing (no_of s) c' (st_fate K s') | _ => [] end
  | Some c, None => [KDone (no_of s)]
  end.

Lemma piece_is s c q r te a b : FRun s -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> b <= cu_k c -> piece (at_t s) c a b = skipn a (firstn b (bdy c r)).
Proof.
  intros R Ec [_ _ _ (D1 & _) _ (y & rest & F) _] Lb. destruct (cur_ok s c R Ec) as ([_ _ (C3 & C3') _ _ _] & _). rewrite D1 in C3'. unfold piece. f_equal.
  apply (f_equal (firstn b)) in F. rewrite !firstn_app in F. rewrite (proj2 (Nat.sub_0_le b (length (content _ _)))), (proj2 (Nat.sub_0_le b (length (ngx_body _ _)))), !firstn_O, !app_nil_r in F by lia. exact F.
Qed.
Lemma whole_is c t q r te : Opened t (cu_m c) (cu_h c) q r te -> whole_now c = (length (bdy c r) <=? cu_k c).
Proof. intros [_ _ _ (D1 & _) _ _ _]. unfold whole_now. rewrite D1. reflexivity. Qed.
Lemma cut_short s c q r te : FRun s -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> st_fate K s = RplyStream.Cut -> cu_k c < length (bdy c r).
Proof. intros R Ec [_ _ _ (D1 & _) _ _ _] Fc. destruct (sinv s R) as [_ _ _ _ _ _ _ I _]. destruct (I Fc) as (c' & n & Ec' & Bd & Lk & _). rewrite Ec in Ec'. injection Ec' as <-. rewrite D1 in Bd. injection Bd as <-. exact Lk. Qed.
Lemma no_end s c q r te : FRun s -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> st_fate K s <> RplyStream.Ended.
Proof. intros R Ec [_ _ _ (D1 & _) _ _ _] Fc. destruct (sinv s R) as [_ _ _ _ _ _ _ _ I]. destruct (I Fc) as (c' & Ec' & Bd & _). rewrite Ec in Ec'. injection Ec' as <-. congruence. Qed.

(** ** More of it, and its end *)
Lemma und_no es R op x tr sh ce c n : Und es R op x tr sh ce c n -> op_num op = DeltaDuo.fins es (length es). Proof. intros (_ & [A _ _ _ _ _ _] & _). exact A. Qed.
Lemma und_len es R op x tr sh ce c n : Und es R op x tr sh ce c n -> length c = rs_len R. Proof. intros (_ & _ & A & _). exact A. Qed.
Lemma grow_piece es R op tr ce c n a b : Und es R op (Open op) tr false ce c n -> op_body op = firstn a c -> a <= b <= length c -> 
  exists op' d, Und es R op' (Open op') (tr ++ d) false ce c n /\ op_body op' = firstn b c /\ marks d = if b =? a then [] else [KMore (skipn a (firstn b c))].
Proof.
  intros G Ob L. destruct (Nat.eqb_spec b a) as [->|N]; [exists op, []; rewrite app_nil_r; auto|]. set (v := skipn a (firstn b c)).
  assert (Ec : op_body op ++ v ++ skipn b c = c). { rewrite Ob, app_assoc. unfold v. replace (firstn a c) with (firstn a (firstn b c)) by (rewrite firstn_firstn, Nat.min_l by lia; reflexivity). rewrite firstn_skipn. apply firstn_skipn. }
  exists (grown op v), [IAppend (op_key op) v]. split; [|split; [|reflexivity]].
  - rewrite <- Ec in G |- * at 1. pose proof (grow_append hr ck sd rqs head_size es R op tr ce v (skipn b c) n G) as X. exact X.
  - cbn [grown op_body]. rewrite Ob. unfold v. replace (firstn a c) with (firstn a (firstn b c)) by (rewrite firstn_firstn, Nat.min_l by lia; reflexivity). apply firstn_skipn.
Qed.
(** From the state in which all that was before it is written: it begins,
    and what is there of it follows. *)
Lemma begins s es c q r te a tr : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> st_fate K s <> RplyStream.Lost ->
  Grw es Idle [] tr false false (cnt (at_t s) (length es) (wr0 (at_t s)) a) ->
  exists d op x, Und es (res c r) op x (tr ++ d) false false (bdy c r) (cnt (at_t s) (S (length es)) (wr0 (at_t s)) a) /\ op_body op = firstn (cu_k c) (bdy c r) /\
    (st_fate K s = RplyStream.Runs /\ x = Open op \/ st_fate K s <> RplyStream.Runs /\ x = Stopped op /\ cu_k c < length (bdy c r)) /\
    marks d = KStart (no_of s) :: more_of (at_t s) c 0 (cu_k c) ++ closing (no_of s) c (st_fate K s).
Proof.
  intros R E W Ec Op Nl G. destruct (text_k s c q r te R Ec Op) as (_ & Lk). pose proof (says_b s es c q r te R E W Ec Op) as S1. assert (S0 : DeltaDuo.Says rqs es) by (eapply says_s; eassumption).
  assert (Fw : DeltaDuo.fins es (length es) = no_of s) by (eapply fins_wrote; [..|exact (trun_s s R)|exact E|exact W]; eassumption).
  destruct (grow_open hr ck sd rqs head_size Q2 Lw (asks_s s E) es S0 (res c r) (bdy c r) tr false _ S1 eq_refl (put_no_te _ _) G eq_refl (eq_sym (wall_s s es R E W))) as (h & op & Ob & U).
  { unfold There. rewrite Fw. exact (od_led _ _ _ _ _ _ _ _ _ Op). }
  pose proof (und_no _ _ _ _ _ _ _ _ _ U) as No. destruct (grow_piece _ _ _ _ _ _ _ 0 (cu_k c) U Ob ltac:(lia)) as (op' & d & U' & Ob' & Md). pose proof (und_no _ _ _ _ _ _ _ _ _ U') as No'.
  assert (Pc : more_of (at_t s) c 0 (cu_k c) = if cu_k c =? 0 then [] else [KMore (skipn 0 (firstn (cu_k c) (bdy c r)))]) by (unfold more_of; rewrite (piece_is s c q r te 0 _ R Ec Op (le_n _)); reflexivity).
  destruct (st_fate K s) eqn:Fa.
  - exists (map IEv h ++ [IStart op] ++ d), op', (Open op'). split; [rewrite !app_assoc in *; exact U'|]. split; [exact Ob'|]. split; [left; auto|]. rewrite !marks_app, marks_evs, Md, Pc. cbn. rewrite No, Fw, app_nil_r. reflexivity.
  - destruct (no_end s c q r te R Ec Op Fa).
  - pose proof (cut_short s c q r te R Ec Op Fa) as Ls. exists (map IEv h ++ [IStart op] ++ d ++ [IAbort op']), op', (Stopped op'). split; [rewrite !app_assoc in *; apply grow_abort; [exact U'|]; rewrite <- (und_len _ _ _ _ _ _ _ _ _ U'), Ob', length_firstn; lia|].
    split; [exact Ob'|]. split; [right; split; [discriminate|auto]|]. rewrite !marks_app, marks_evs, Md, Pc. cbn. rewrite No, No', Fw. unfold closing. rewrite (whole_is c _ q r te Op), (proj2 (Nat.leb_gt _ _) Ls). reflexivity.
  - destruct (Nl eq_refl).
Qed.

(** ** Each step of the streaming run (IV983 to IV985) *)
Lemma shown_a s : begun s = false -> shown s = None. Proof. unfold shown. intros ->. reflexivity. Qed.
Lemma shown_b s c : begun s = true -> st_c K s = Some c -> shown s = Some c. Proof. unfold shown. intros ->. auto. Qed.
Lemma flow_a s es tr : begun s = false -> Wa (at_t s) es -> Grw es Idle [] tr (st_shut K s) (st_ceof K s) (fcount s) -> Flow s Idle tr.
Proof. intros Bg W G. exists es. split; [exact W|]. rewrite Bg. auto. Qed.
Lemma flow_b s es c q r te op x tr : begun s = true -> Wa (at_t s) es -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te ->
  Und es (res c r) op x tr (st_shut K s) (st_ceof K s) (bdy c r) (fcount s) -> op_body op = firstn (cu_k c) (bdy c r) -> (st_fate K s = RplyStream.Runs /\ x = Open op \/ st_fate K s <> RplyStream.Runs /\ x = Stopped op /\ cu_k c < length (bdy c r)) -> Flow s x tr.
Proof. intros Bg W Ec Op U Ob Fa. exists es. split; [exact W|]. rewrite Bg. exists c, q, r, te. split; [exact Ec|]. split; [exact Op|]. left. exists op. auto. Qed.
Lemma flow_l s es c q r te tr : begun s = true -> Wa (at_t s) es -> st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> st_fate K s = RplyStream.Lost -> cu_k c = length (bdy c r) ->
  Grw (es ++ [item es (res c r) (bdy c r)]) Idle [] tr (st_shut K s) (st_ceof K s) (fcount s) -> Flow s Idle tr.
Proof. intros Bg W Ec Op Fa Lk U. exists es. split; [exact W|]. rewrite Bg. exists c, q, r, te. split; [exact Ec|]. split; [exact Op|]. right. auto. Qed.
(** Steps that leave the response as it is, with nothing to close. *)
Lemma still_marks s s' : begun s' = begun s -> st_c K s' = st_c K s -> st_fate K s' = st_fate K s -> marks_of s s' = [].
Proof.
  intros Eb Ec Ef. unfold marks_of, shown. rewrite Eb, Ec, Ef. destruct (begun s); [|reflexivity]. destruct (st_c K s) as [c|]; [|reflexivity]. unfold more_of. rewrite Nat.eqb_refl. destruct (st_fate K s); reflexivity.
Qed.
Lemma wrote_same t t' : TRun t -> Env2 t -> Env2 t' -> later t t' -> p_out (hp t') = p_out (hp t) -> wrote t' = wrote t.
Proof.
  intros R E E' L Eo. assert (R' : TRun t') by (eapply trun_later; eassumption). assert (Pl : HapRelay.Run 0 (map ev_at (wrote t)) (wr0 t)) by (eapply places_of; eassumption). assert (Pl' : HapRelay.Run 0 (map ev_at (wrote t')) (wr0 t')) by (eapply places_of; eassumption).
  assert (X : grew (p_out (hp t)) (p_out (hp t')) /\ grew (wrote t) (wrote t') /\ grew (c_got (t_k K t)) (c_got (t_k K t')) /\ grew (c_log (t_k K t)) (c_log (t_k K t'))) by (eapply grows_l; eassumption). destruct X as (_ & (a & Ea) & _).
  rewrite Eo, Ea in Pl'. rewrite Ea, (run_same _ _ _ _ Pl Pl'), app_nil_r. reflexivity.
Qed.
Theorem flow_same s s' x tr : FRun s -> FRun s' -> Env2 (at_t s) -> Env2 (at_t s') -> later (at_t s) (at_t s') -> SFol s s' -> Flow s x tr ->
  st_c K s' = st_c K s -> st_fate K s' = st_fate K s -> st_shut K s' = st_shut K s -> st_ceof K s' = st_ceof K s -> begun s' = begun s -> p_out (hp (at_t s')) = p_out (hp (at_t s)) -> nR (at_t s') = nR (at_t s) ->
  st_out K s <= st_out K s' -> st_got K s <= st_got K s' -> (st_shut K s = true -> st_out K s' = st_out K s) -> (st_ceof K s = true -> st_got K s' = st_got K s) -> exists h, Flow s' x (tr ++ map IEv h).
Proof.
  intros R R' E E' L F (es & W & Fl) Ec Ef Es Ee Eb Eo En Lo La Cs Cc. pose proof (trun_s s R) as Rt. pose proof (trun_s s' R') as Rt'. pose proof (wrote_same _ _ Rt E E' L Eo) as Ew. destruct (outs_s s' R') as (Lg & Lt & Sf & _).
  assert (W' : Wa (at_t s') es) by (unfold Wrote_as in *; rewrite Ew, Eo; exact W).
  destruct (begun s) eqn:Bg.
  - destruct Fl as (c & q & r & te & Cu & Op & Fl). assert (Cu' : st_c K s' = Some c) by congruence. destruct (opened_s s' c R' E' Cu') as (q' & r' & te' & Op').
    pose proof (opened_on _ _ _ _ _ _ _ _ _ _ Rt L En Ew Op Op') as Op2. destruct (text_k s' c q r te R' Cu' Op2) as (Tk & _). destruct Fl as [(op & U & Ob & Fa)|(Fa & Lk & -> & U)].
    + destruct (way_on s (at_t s') es c q r te _ _ (st_out K s') (st_got K s') tr x op R E Rt' E' L W W' Bg Cu Op Op2 F ltac:(lia) (is_begun s' Eb) ltac:(lia) ltac:(lia) Cs Cc U Ob) as (h & U').
      { intros Q. destruct Fa as [(Fa & _)|(_ & Fa & _)]; [|exact Fa]. exfalso. rewrite <- Es in Q. apply (Sf Q); congruence. }
      exists h. rewrite <- (count_b s' es R' E' W' Eb) in U'. rewrite <- Es, <- Ee in U'. eapply flow_b; try eassumption. rewrite Ef. exact Fa.
    + pose proof (count_b s' es R' E' W' Eb) as Cn. pose proof (fits_b s' es c q r te R' E' W' Eb Cu' Op2) as Fb. rewrite Cn in Fb.
      destruct (lost_on s (at_t s') es c q r te _ (st_out K s') (st_got K s') tr R E E' L W Bg Cu Op F Lo La Cs Cc eq_refl Fb U) as (h & U'). exists h. rewrite <- Cn, <- Es, <- Ee in U'. eapply flow_l; try eassumption. congruence.
  - destruct Fl as (-> & G). pose proof (not_begun s' R' Eb) as Ln. rewrite <- (app_nil_r es) in W'.
    destruct (plain_on s (at_t s') es [] (st_out K s') (st_got K s') tr R E Rt' E' L W W' Bg F ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto) Cc G) as (h & U). exists h. rewrite <- Es, <- Ee in U. eapply flow_a; [exact Eb|exact W'|]. rewrite (count_a s' Eb). exact U.
Qed.
Theorem flow_on s s' x tr : FRun s -> FStep s s' -> Env2 (at_t s) -> Env2 (at_t s') -> SFol s s' -> Flow s x tr -> exists d x', Flow s' x' (tr ++ d) /\ marks d = marks_of s s'.
Proof.
  intros R S0 E E' F Fl. assert (R' : FRun s') by (eapply SRS; eassumption). pose proof (trun_s s R) as Rt. pose proof (trun_s s' R') as Rt'. assert (Rp : PRun (st_p K s)) by (eapply RplyStream.under; exact R). assert (Rp' : PRun (st_p K s')) by (eapply RplyStream.under; exact R').
  assert (L : later (at_t s) (at_t s')) by (eapply usteps_later; eapply step_down; eassumption). pose proof (outs_s s R) as Os. pose proof (outs_s s' R') as Os'.
  destruct S0 as [p p' S|p a m h Rd Oh Lh Wh Sh Ch|p c out gt k Lk Fk Lu|p p' c out gt f sh ce S U Lo Lg Sh|p c out gt n p' Bd Ck Cp Sh Ch|p c out gt n Bd Lk Ef Ll|p c out gt Bd Ef Ll|p c out gt f Nf|p Sh|p c out gt f z Lz Nf|p o out gt f sh z Hf Lz|p c out gt f Hf Lz|p o out f Nf].
  - (* a step of the smaller run *) destruct Fl as (es & W & (-> & G)). assert (Xw : exists e2, Wa (pl_t K p') (es ++ e2)) by (eapply DeltaFlow.wrote_l; [..|exact W]; eassumption). destruct Xw as (e2 & W').
    assert (St : pl_shut K p = true -> pl_shut K p' = true /\ p_out (hp (pl_t K p')) = p_out (hp (pl_t K p)) /\ pl_out K p' = pl_out K p) by (intros Q; eapply shut_stays; eassumption).
    assert (Lo : pl_out K p <= pl_out K p') by (destruct S; cbn [pl_out]; lia). assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). assert (A' : Ahead K rp qs p') by (eapply ahead; eassumption).
    assert (Ce : pl_ceof K p = true -> length (c_got (t_k K (pl_t K p'))) = length (c_got (t_k K (pl_t K p)))).
    { intros Q. pose proof (ah_ceof _ _ _ _ A Q) as (Q1' & Q3). destruct (St Q1') as (Q4 & Q5 & Q6). assert (Q7 : pl_ceof K p' = true) by (destruct S; cbn [pl_ceof] in *; congruence). pose proof (ah_ceof _ _ _ _ A' Q7) as (_ & Q8). congruence. }
    pose proof (ah_out _ _ _ _ A') as Ao. assert (Lg : length (c_got (t_k K (pl_t K p))) <= length (c_got (t_k K (pl_t K p')))) by (apply grew_by; eapply grows_l; eassumption).
    assert (Cx : pl_shut K p = true -> pl_out K p' = pl_out K p /\ wrote (pl_t K p') = wrote (pl_t K p)) by (intros Q; destruct (St Q) as (_ & Q2' & Q3); split; [exact Q3|exact (wrote_same _ _ Rt E E' L Q2')]).
    destruct (plain_on (Whole K p) (pl_t K p') es e2 (pl_out K p') (length (c_got (t_k K (pl_t K p')))) tr R E Rt' E' L W W' eq_refl F) as (h & G'); cbn [Whole st_out st_got st_shut st_ceof]; try exact Cx; try exact Ce; try exact G; try lia.
    cbn [Whole st_shut st_ceof] in G'. assert (Ec : fcount (Whole K p') = cnt (pl_t K p') (started (wrote (pl_t K p')) (pl_out K p')) (pl_out K p') (length (c_got (t_k K (pl_t K p'))))) by (exact (count_a (Whole K p') eq_refl)). rewrite <- Ec in G'. clear Ec.
    assert (Fin : exists d, Grw (es ++ e2) Idle [] (tr ++ d) (pl_shut K p') (pl_ceof K p') (fcount (Whole K p')) /\ marks d = []).
    { destruct S; cbn [pl_shut pl_ceof] in *; try (exists (map IEv h); split; [exact G'|apply marks_evs]).
      - destruct ce; [destruct (ah_ceof _ _ _ _ A eq_refl) as (Q & _); discriminate Q|]. exists (map IEv h ++ [IEv (HX XsShut)]). split; [rewrite app_assoc; apply idle_shuts; exact G'|rewrite marks_app, marks_evs; reflexivity].
      - destruct (idle_ends hr ck sd rqs head_size _ _ _ G') as (h2 & G2). { cbn. destruct (ah_shut _ _ _ _ A eq_refl) as (_ & Q). cbn [pl_out pl_t] in Q. congruence. } exists (map IEv h ++ map IEv h2). split; [rewrite app_assoc; exact G2|rewrite marks_app, !marks_evs; reflexivity]. }
    destruct Fin as (d & G2 & Md). exists d, Idle. split; [exact (flow_a (Whole K p') _ _ eq_refl W' G2)|exact Md].
  - (* the head *) destruct Fl as (es & W & (-> & G)). set (c := Cur m h (ka_of K (pl_t K p) h) a 0) in *. set (s' := Str K p (Some c) (pl_out K p) (length (c_got (t_k K (pl_t K p)))) RplyStream.Runs false false) in *. cbn [Whole st_p st_shut st_ceof] in *. rewrite Sh, Ch in G.
    destruct (begun s') eqn:Bg.
    + destruct (opened_s s' c R' E' eq_refl) as (q & r & te & Op). pose proof (is_begun s' Bg) as Lb. cbn [st_p st_out s'] in Lb. assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). pose proof (ah_out _ _ _ _ A) as Ao. assert (Eo : pl_out K p = wr0 (pl_t K p)) by lia.
      assert (Ec : fcount (Whole K p) = cnt (at_t s') (length es) (wr0 (at_t s')) (length (c_got (t_k K (pl_t K p))))).
      { rewrite (count_a (Whole K p) eq_refl). unfold DeltaFlow.made. cbn [Whole st_p st_out st_got s']. rewrite Eo. f_equal. rewrite (len_s (Whole K p) es R E W). eapply started_all; [..|exact Rt|exact E|]; [eassumption..|apply le_n]. }
      rewrite Ec in G. destruct (begins s' es c q r te _ tr R' E' W eq_refl Op ltac:(discriminate) G) as (d & op & x' & U & Ob & Fa & Md). exists d, x'. split.
      * eapply flow_b; try eassumption; [reflexivity|]. rewrite (count_b s' es R' E' W Bg). cbn [st_out st_got s']. rewrite Eo. exact U.
      * rewrite Md. unfold marks_of. rewrite (shown_a (Whole K p) eq_refl), (shown_b s' c Bg eq_refl). reflexivity.
    + exists [], Idle. rewrite app_nil_r. split; [|unfold marks_of; rewrite (shown_a (Whole K p) eq_refl), (shown_a s' Bg); reflexivity]. eapply flow_a; [exact Bg|exact W|]. rewrite (count_a s' Bg). rewrite (count_a (Whole K p) eq_refl) in G. exact G.
  - (* more content *) destruct Fl as (es & W & Fl). set (s := Str K p (Some c) out gt RplyStream.Runs false false) in *. set (s' := Str K p (Some (moved c k)) out gt RplyStream.Runs false false) in *. assert (Eb : begun s' = begun s) by reflexivity.
    destruct (begun s) eqn:Bg.
    + destruct Fl as (c0 & q & r & te & [= <-] & Op & [(op & U & Ob & [(_ & ->)|(N & _)])|(N & _)]); [|exfalso; apply N; reflexivity|discriminate N].
      assert (Op' : Opened (at_t s') (cu_m (moved c k)) (cu_h (moved c k)) q r te) by exact Op. destruct (text_k s' (moved c k) q r te R' eq_refl Op') as (_ & Lk'). cbn [moved cu_k] in Lk'. change (bdy (moved c k) r) with (bdy c r) in Lk'.
      destruct (grow_piece _ _ _ _ _ _ _ (cu_k c) k U Ob ltac:(lia)) as (op' & d & U' & Ob' & Md). exists d, (Open op'). split.
      * eapply (flow_b s' es (moved c k)); [exact Eb|exact W|reflexivity|exact Op'|exact U'|exact Ob'|left; auto].
      * rewrite Md. unfold marks_of. rewrite (shown_b s c Bg eq_refl), (shown_b s' (moved c k) Eb eq_refl). cbn [st_fate s s' closing]. rewrite app_nil_r. unfold more_of. rewrite (piece_is s' (moved c k) q r te _ _ R' eq_refl Op' (le_n _)). reflexivity.
    + destruct Fl as (-> & G). exists [], Idle. rewrite app_nil_r. split; [exact (flow_a s' es tr Eb W G)|]. unfold marks_of. rewrite (shown_a s Bg), (shown_a s' Eb). reflexivity.
  - (* the others *) destruct U as [U1 U2 U3 U4]. set (s := Str K p (Some c) out gt f sh ce) in *. set (s' := Str K p' (Some c) out gt f sh ce) in *.
    assert (Eb : begun s' = begun s) by (unfold DeltaFlow.begun; cbn [s s' st_c st_out st_p]; rewrite U3; reflexivity).
    assert (En : nR (at_t s') = nR (at_t s)) by (f_equal; eapply same_reads; eassumption).
    destruct (flow_same s s' x tr R R' E E' L F Fl eq_refl eq_refl eq_refl eq_refl Eb U3 En (le_n _) (le_n _) (fun _ => eq_refl) (fun _ => eq_refl)) as (h & X). exists (map IEv h), x. split; [exact X|]. rewrite marks_evs. symmetry. apply still_marks; auto.
  - (* whole *) destruct Fl as (es & W & Fl). set (s := Str K p (Some c) out gt RplyStream.Runs false false) in *. destruct (opened_s s c R E eq_refl) as (q0 & r0 & te0 & Op0). assert (Co : pl_out K p' = out) by (destruct Cp; assumption). assert (Cg : length (c_got (t_k K (pl_t K p'))) = gt) by (destruct Cp; assumption).
    assert (Ec' : fcount (Whole K p') = cnt (pl_t K p') (started (wrote (pl_t K p')) out) out gt) by (rewrite (count_a (Whole K p') eq_refl); unfold DeltaFlow.made; cbn [Whole st_p st_out st_got]; rewrite Co, Cg; reflexivity).
    assert (Dn : forall q r te, Opened (at_t s) (cu_m c) (cu_h c) q r te -> cu_k c = length (bdy c r) /\ Wa (pl_t K p') (es ++ [item es (res c r) (bdy c r)]) /\ exists e, wrote (pl_t K p') = wrote (pl_t K p) ++ [e] /\ fst (ev_at e) = wr0 (pl_t K p)).
    { intros q r te Op. destruct (opened_k s c q r te R eq_refl Op) as (Lk & Kp & Tp). assert (Ek : cu_k c = length (bdy c r)) by (destruct Op as [_ _ _ (D1 & _) _ _ _]; rewrite D1 in Bd; injection Bd as Bd; unfold bdy; lia). split; [exact Ek|].
      eapply done_items; try eassumption. etransitivity; [exact Tp|]. f_equal. apply firstn_all2. change (length (bdy c r) <= cu_k c). rewrite Ek. apply le_n. }
    destruct (begun s) eqn:Bg.
    + destruct Fl as (c0 & q & r & te & [= <-] & Op & [(op & U & Ob & [(_ & ->)|(N & _)])|(N & _)]); [|exfalso; apply N; reflexivity|discriminate N]. destruct (Dn q r te Op) as (Ek & W' & _). rewrite Ek, firstn_all in Ob.
      rewrite <- Ob in U at 1. pose proof (grow_finish _ _ _ _ _ _ _ _ _ _ _ U) as G. rewrite Ob in G. pose proof (is_begun s Bg) as Lb. cbn [s st_out st_p] in Lb.
      assert (Fb : DeltaDuo.Fits rqs head_size (es ++ [item es (res c r) (bdy c r)]) (fcount (Whole K p'))) by exact (fits_a (Whole K p') _ R' E' W' eq_refl). rewrite Ec' in Fb.
      destruct (Dn q r te Op) as (_ & _ & e & Ew & Fe).
      assert (Eg : started (wrote (pl_t K p')) out = S (length es)).
      { rewrite (len_s s es R E W). unfold started. rewrite Ew, filter_app, length_app. cbn [filter]. rewrite Fe, (proj2 (Nat.leb_le _ _) Lb). cbn [length]. rewrite Nat.add_1_r. f_equal. eapply started_all; [..|exact Rt|exact E|exact Lb]; eassumption. }
      assert (F' : Fol s (pl_t K p') out) by (rewrite <- Co; exact F).
      destruct (lost_on s (pl_t K p') es c q r te _ out gt _ R E E' L W Bg eq_refl Op F' (le_n _) (le_n _) (fun _ => eq_refl) (fun _ => eq_refl) Eg Fb G) as (h & G2). exists ([IFinish op] ++ map IEv h), Idle. split.
      * eapply (flow_a (Whole K p')); [reflexivity|exact W'|]. rewrite Ec', app_assoc. cbn [Whole st_shut st_ceof]. rewrite Sh, Ch. exact G2.
      * rewrite marks_app, marks_evs. unfold marks_of. rewrite (shown_b s c Bg eq_refl), (shown_a (Whole K p') eq_refl). cbn. rewrite (und_no _ _ _ _ _ _ _ _ _ U). f_equal. f_equal. eapply fins_wrote; [..|exact Rt|exact E|exact W]; eassumption.
    + destruct Fl as (-> & G). destruct (Dn q0 r0 te0 Op0) as (_ & W' & e & Ew & Fe). pose proof (not_begun s R Bg) as Ln. cbn [s st_out st_p] in Ln. cbn [Whole st_p] in Os'. destruct Os' as (Lg & Lt & _). unfold text in Lt. cbn [Whole st_p st_c st_out st_got] in Lg, Lt. rewrite app_nil_r in Lt. rewrite Co, Cg in Lg. rewrite Co in Lt.
      assert (F' : Fol s (pl_t K p') out) by (rewrite <- Co; exact F).
      destruct (plain_on s (pl_t K p') es _ out gt tr R E Rt' E' L W W' Bg F') as (h & G2); cbn [s st_out st_got st_shut st_ceof]; try discriminate; try exact G; try lia. exists (map IEv h), Idle. split.
      * eapply (flow_a (Whole K p')); [reflexivity|exact W'|]. rewrite Ec'. cbn [Whole st_shut st_ceof]. rewrite Sh, Ch. exact G2.
      * rewrite marks_evs. unfold marks_of. rewrite (shown_a s Bg), (shown_a (Whole K p') eq_refl). reflexivity.
  - (* the server closed too early *) destruct Fl as (es & W & Fl). set (s := Str K p (Some c) out gt RplyStream.Runs false false) in *. set (s' := Str K p (Some c) out gt RplyStream.Cut false false) in *. assert (Eb : begun s' = begun s) by reflexivity.
    destruct (begun s) eqn:Bg.
    + destruct Fl as (c0 & q & r & te & [= <-] & Op & [(op & U & Ob & [(_ & ->)|(N & _)])|(N & _)]); [|exfalso; apply N; reflexivity|discriminate N]. pose proof (cut_short s' c q r te R' eq_refl Op eq_refl) as Ls.
      exists [IAbort op], (Stopped op). split.
      * eapply (flow_b s' es c); [exact Eb|exact W|reflexivity|exact Op| |exact Ob|right; split; [discriminate|auto]]. apply grow_abort; [exact U|]. rewrite <- (und_len _ _ _ _ _ _ _ _ _ U), Ob, length_firstn. lia.
      * unfold marks_of. rewrite (shown_b s c Bg eq_refl), (shown_b s' c Eb eq_refl). unfold more_of. rewrite Nat.eqb_refl. cbn [app st_fate s s' closing]. rewrite (whole_is c _ q r te Op), (proj2 (Nat.leb_gt _ _) Ls). cbn. rewrite (und_no _ _ _ _ _ _ _ _ _ U). f_equal. f_equal. eapply fins_wrote; [..|exact Rt|exact E|exact W]; eassumption.
    + destruct Fl as (-> & G). exists [], Idle. rewrite app_nil_r. split; [exact (flow_a s' es tr Eb W G)|]. unfold marks_of. rewrite (shown_a s Bg), (shown_a s' Eb). reflexivity.
  - exfalso. destruct (opened_s (Str K p (Some c) out gt RplyStream.Ended false false) c R' E' eq_refl) as (q & r & te & Op). exact (no_end _ c q r te R' eq_refl Op eq_refl).
  - (* the client is lost *) destruct Fl as (es & W & Fl). set (s := Str K p (Some c) out gt f false false) in *. set (s' := Str K p (Some c) out gt RplyStream.Lost true false) in *. assert (Eb : begun s' = begun s) by reflexivity.
    destruct (begun s) eqn:Bg.
    + destruct Fl as (c0 & q & r & te & [= <-] & Op & [(op & U & Ob & Fa)|(N & _)]); [|destruct (Nf N)]. destruct (text_k s c q r te R eq_refl Op) as (_ & Lk). cbn [s st_fate st_shut st_ceof] in Fa, U.
      assert (Mk : marks_of s s' = match f with RplyStream.Runs => closing (no_of s) c RplyStream.Lost | _ => [] end) by (unfold marks_of; rewrite (shown_b s c Bg eq_refl), (shown_b s' c Eb eq_refl); unfold more_of; rewrite Nat.eqb_refl; reflexivity).
      assert (Fw : DeltaDuo.fins es (length es) = no_of s) by (eapply fins_wrote; [..|exact Rt|exact E|exact W]; eassumption). pose proof (und_no _ _ _ _ _ _ _ _ _ U) as No.
      destruct Fa as [(-> & ->)|(Fn & -> & Ls)].
      * destruct (Nat.eq_dec (cu_k c) (length (bdy c r))) as [Ek|Nk].
        -- rewrite Ek, firstn_all in Ob. rewrite <- Ob in U at 1. pose proof (grow_finish _ _ _ _ _ _ _ _ _ _ _ U) as G. rewrite Ob in G. apply idle_shuts in G. rewrite <- app_assoc in G. exists ([IFinish op] ++ [IEv (HX XsShut)]), Idle. split.
           ++ eapply (flow_l s' es c); [exact Eb|exact W|reflexivity|exact Op|reflexivity|exact Ek|exact G].
           ++ rewrite Mk. unfold closing. rewrite (whole_is c _ q r te Op), Ek, Nat.leb_refl. cbn. rewrite No, Fw. reflexivity.
        -- exists ([IAbort op] ++ [IEv (HX XsShut)]), (Stopped op). split.
           ++ eapply (flow_b s' es c); [exact Eb|exact W|reflexivity|exact Op| |exact Ob|right; split; [discriminate|split; [reflexivity|lia]]]. rewrite app_assoc. apply under_shuts, grow_abort; [exact U|]. rewrite <- (und_len _ _ _ _ _ _ _ _ _ U), Ob, length_firstn. lia.
           ++ rewrite Mk. unfold closing. rewrite (whole_is c _ q r te Op), (proj2 (Nat.leb_gt (length (bdy c r)) (cu_k c))) by lia. cbn. rewrite No, Fw. reflexivity.
      * exists [IEv (HX XsShut)], (Stopped op). split; [|rewrite Mk; destruct f; try reflexivity; destruct Fn; reflexivity]. eapply (flow_b s' es c); [exact Eb|exact W|reflexivity|exact Op| |exact Ob|right; split; [discriminate|auto]]. apply under_shuts. exact U.
    + destruct Fl as (-> & G). exists [IEv (HX XsShut)], Idle. split; [eapply (flow_a s' es); [exact Eb|exact W|apply idle_shuts; exact G]|]. unfold marks_of. rewrite (shown_a s Bg), (shown_a s' Eb). reflexivity.
  - (* and between two responses *) destruct Fl as (es & W & (-> & G)). cbn [Whole st_p st_shut st_ceof] in *. assert (Ch : pl_ceof K p = false) by (destruct (pl_ceof K p); [destruct Os as (_ & _ & _ & X); destruct (X eq_refl); congruence|reflexivity]). rewrite Sh, Ch in G.
    exists [IEv (HX XsShut)], Idle. split; [|reflexivity]. eapply (flow_a (Str K p None (pl_out K p) (length (c_got (t_k K (pl_t K p)))) RplyStream.Lost true false) es); [reflexivity|exact W|]. apply idle_shuts. exact G.
  - (* sending *) set (s := Str K p (Some c) out gt f false false) in *. set (s' := Str K p (Some c) z gt f false false) in *.
    destruct (begun s) eqn:Bg; [|destruct (begun s') eqn:Bg'].
    + assert (Eb : begun s' = begun s) by (pose proof (is_begun s Bg) as X; cbn [s st_out st_p] in X; rewrite Bg; unfold DeltaFlow.begun; cbn [s' st_c st_out st_p]; apply Nat.leb_le; lia).
      destruct (flow_same s s' x tr R R' E E' L F Fl eq_refl eq_refl eq_refl eq_refl Eb eq_refl eq_refl ltac:(cbn; lia) (le_n _) ltac:(discriminate) ltac:(discriminate)) as (h & X). exists (map IEv h), x. split; [exact X|]. rewrite marks_evs. symmetry. apply still_marks; auto.
    + (* the first octet of it *) destruct Fl as (es & W & Fl). rewrite Bg in Fl. destruct Fl as (-> & G). assert (Ln : out < wr0 (pl_t K p)) by (unfold DeltaFlow.begun in Bg; cbn [s st_c st_out st_p] in Bg; apply Nat.leb_gt in Bg; exact Bg).
      pose proof (is_begun s' Bg') as Lz'. cbn [s' st_out st_p] in Lz'. set (s1 := Str K p (Some c) (wr0 (pl_t K p)) gt f false false) in *.
      assert (R1 : FRun s1) by (eapply SRS; [exact R|]; apply SSent; [change (text K (Str K p (Some c) out gt f false false)) with (text K s) in *; lia|exact Nf]).
      assert (All : forall o, wr0 (pl_t K p) <= o -> started (wrote (pl_t K p)) o = length (wrote (pl_t K p))) by (intros o Lo; eapply started_all; [..|exact Rt|exact E|exact Lo]; eassumption).
      assert (F0 : Fol s (pl_t K p) (wr0 (pl_t K p))).
      { destruct F as [F1 F2 F3 F4]. split; [exact F1|exact F2| |exact F4]. intros y Lt Ey. unfold made in *. rewrite (All _ (le_n _)) in *. apply F3; [unfold DeltaFlow.made; cbn [s s' at_t st_p st_out] in *; rewrite (All z Lz'); exact Lt|]. cbn [s' st_out st_p at_t] in *. rewrite (All z Lz'). exact Ey. }
      assert (W0 : Wa (pl_t K p) (es ++ [])) by (rewrite app_nil_r; exact W). pose proof (outs_s s R) as (Og & _ & _). cbn [s st_got st_out st_p] in Og.
      destruct (plain_on s (pl_t K p) es [] (wr0 (pl_t K p)) gt tr R E Rt E L W W0 Bg F0) as (h & G2); cbn [s st_out st_got st_shut st_ceof]; try discriminate; try exact G; try lia. rewrite app_nil_r in G2. cbn [s st_shut st_ceof] in G2.
      assert (Bg1 : begun s1 = true) by (unfold DeltaFlow.begun; cbn [s1 st_c st_out st_p]; apply Nat.leb_refl).
      pose proof (len_s s es R E W) as Le. cbn [s at_t st_p] in Le. rewrite (All _ (le_n _)), <- Le in G2. destruct (opened_s s1 c R1 E eq_refl) as (q & r & te & Op).
      destruct (begins s1 es c q r te gt _ R1 E W eq_refl Op Nf G2) as (d & op & x1 & U & Ob & Fa & Md).
      assert (Fl1 : Flow s1 x1 ((tr ++ map IEv h) ++ d)) by (eapply (flow_b s1 es c); [exact Bg1|exact W|reflexivity|exact Op| |exact Ob|exact Fa]; rewrite (count_b s1 es R1 E W Bg1); exact U).
      assert (F1 : SFol s1 s').
      { split; [auto|auto| |auto]. intros y Lt. exfalso. unfold made, DeltaFlow.made in Lt. cbn [s1 s' at_t st_p st_out] in Lt. rewrite (All _ (le_n _)), (All z Lz') in Lt. lia. }
      destruct (flow_same s1 s' x1 _ R1 R' E E' L F1 Fl1 eq_refl eq_refl eq_refl eq_refl (eq_trans Bg' (eq_sym Bg1)) eq_refl eq_refl Lz' (le_n _) ltac:(discriminate) ltac:(discriminate)) as (h2 & X).
      exists (map IEv h ++ d ++ map IEv h2), x1. split; [rewrite !app_assoc in *; exact X|]. rewrite !marks_app, !marks_evs, Md, app_nil_r. unfold marks_of. rewrite (shown_a s Bg), (shown_b s' c Bg' eq_refl). reflexivity.
    + assert (Eb : begun s' = begun s) by congruence.
      destruct (flow_same s s' x tr R R' E E' L F Fl eq_refl eq_refl eq_refl eq_refl Eb eq_refl eq_refl ltac:(cbn; lia) (le_n _) ltac:(discriminate) ltac:(discriminate)) as (h & X). exists (map IEv h), x. split; [exact X|]. rewrite marks_evs. symmetry. apply still_marks; auto.
  - (* arriving *) set (s := Str K p o out gt f sh false) in *. set (s' := Str K p o out z f sh false) in *.
    destruct (flow_same s s' x tr R R' E E' L F Fl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (le_n _) ltac:(cbn; lia) ltac:(auto) ltac:(discriminate)) as (h & X). exists (map IEv h), x. split; [exact X|]. rewrite marks_evs. symmetry. apply still_marks; auto.
  - (* the server closes its side of a cut response *) destruct Fl as (es & W & Fl). set (s := Str K p (Some c) out gt f false false) in *. set (s' := Str K p (Some c) out gt f true false) in *. destruct (opened_s s c R E eq_refl) as (q0 & r0 & te0 & Op0). destruct (text_k s c q0 r0 te0 R eq_refl Op0) as (Lx & _).
    assert (Bg : begun s = true) by (unfold DeltaFlow.begun; cbn [s st_c st_out st_p]; apply Nat.leb_le; rewrite Lz; fold s; rewrite Lx; cbn [at_t s st_p]; lia). rewrite Bg in Fl.
    destruct Fl as (c0 & q & r & te & [= <-] & Op & [(op & U & Ob & [(N & _)|(_ & -> & Ls)])|(N & _)]); [cbn in N; destruct Hf; congruence| |cbn in N; destruct Hf; congruence].
    exists [IEv (HX XsShut)], (Stopped op). split; [|symmetry; apply still_marks; auto]. eapply (flow_b s' es c); [exact Bg|exact W|reflexivity|exact Op| |exact Ob|right; split; [cbn; destruct Hf; congruence|auto]]. apply under_shuts. exact U.
  - (* the client sees it *) set (s := Str K p o out out f true false) in *. set (s' := Str K p o out out f true true) in *. assert (Eb : begun s' = begun s) by reflexivity.
    assert (M0 : marks_of s s' = []) by (apply still_marks; auto). destruct Fl as (es & W & Fl). destruct (begun s) eqn:Bg.
    + destruct Fl as (c & q & r & te & Ec & Op & [(op & U & Ob & [(N & _)|(_ & -> & Ls)])|(Fe & Ek & -> & G)]); [destruct (Nf N)| |].
      * apply under_ends in U; [|reflexivity]. destruct U as (h & U'). exists (map IEv h), (Stopped op). split; [|rewrite marks_evs, M0; reflexivity]. eapply (flow_b s' es c); [exact Eb|exact W|exact Ec|exact Op|exact U'|exact Ob|right; auto].
      * destruct (idle_ends hr ck sd rqs head_size _ _ _ G eq_refl) as (h & G'). exists (map IEv h), Idle. split; [|rewrite marks_evs, M0; reflexivity]. eapply (flow_l s' es c); [exact Eb|exact W|exact Ec|exact Op|exact Fe|exact Ek|exact G'].
    + destruct Fl as (-> & G). destruct (idle_ends hr ck sd rqs head_size _ _ _ G eq_refl) as (h & G'). exists (map IEv h), Idle. split; [exact (flow_a s' es _ Eb W G')|rewrite marks_evs, M0; reflexivity].
Qed.

(** ** The start, and what the execution says *)
Lemma whole_run p : PRun p -> FRun (Whole K p).
Proof. induction 1 as [|p p' R IH S]; [constructor|]. eapply SRS; [exact IH|]. apply SWhole. exact S. Qed.
Theorem flow_starts p : PRun p -> Env2 (pl_t K p) -> exists tr, Flow (Whole K p) Idle tr /\ marks tr = [].
Proof.
  intros R E. pose proof (whole_run p R) as Rs. pose proof (trun_s _ Rs) as Rt. cbn [Whole at_t st_p] in Rt. assert (X : exists es, Wa (pl_t K p) es) by (eapply wrote_there; eassumption). destruct X as (es & W).
  pose proof (fits_a (Whole K p) es Rs E W eq_refl) as F. assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). pose proof (outs_s _ Rs) as (Og & _ & _).
  assert (B0 : DeltaDuo.Before es none (fcount (Whole K p))).
  { rewrite (count_a (Whole K p) eq_refl). split; cbn [none cnt u_sent u_in u_gen u_wr u_ar u_rd u_done u_body u_at]; try (split; lia); try (intros X; discriminate X); try (intros; lia).
    destruct (u_done (down_count K B (pl_t K p))) eqn:Dn; [right|left; cbn [at_t Whole st_p]; lia]. split; [cbn [at_t Whole st_p]; lia|]. cbn [at_t Whole st_p]. destruct (u_body (down_count K B (pl_t K p))); [right; auto|left; split; [reflexivity|lia]]. }
  destruct (idle_on hr ck sd rqs head_size Q1 Q2 Lw (asks_s (Whole K p) E) es (says_s (Whole K p) es Rs E W) false false [] none (fcount (Whole K p)) (grow_start hr ck sd rqs head_size (asks_s (Whole K p) E) es false) (none_fits _ _ _) F B0) as (h & G). cbn [app] in G.
  pose proof (ah_shut _ _ _ _ A) as As. pose proof (ah_ceof _ _ _ _ A) as Ac.
  assert (Fin : exists d, Grw es Idle [] (map IEv h ++ d) (pl_shut K p) (pl_ceof K p) (fcount (Whole K p)) /\ marks d = []).
  { destruct (pl_shut K p).
    - apply idle_shuts in G. destruct (pl_ceof K p); [|exists [IEv (HX XsShut)]; auto]. destruct (Ac eq_refl) as (_ & Q), (As eq_refl) as (_ & Q').
      destruct (idle_ends hr ck sd rqs head_size _ _ _ G) as (h2 & G2); [cbn; congruence|]. exists ([IEv (HX XsShut)] ++ map IEv h2). split; [rewrite app_assoc; exact G2|rewrite marks_app, marks_evs; reflexivity].
    - destruct (pl_ceof K p); [destruct (Ac eq_refl) as (Q & _); discriminate Q|]. exists []. rewrite app_nil_r. auto. }
  destruct Fin as (d & G2 & Md). exists (map IEv h ++ d). split; [exact (flow_a (Whole K p) es _ eq_refl W G2)|]. rewrite marks_app, marks_evs. exact Md.
Qed.
(** What the execution [tr] says is what the state [s] has. *)
Record FShown (s : str) (tr : list iev) : Prop := mkFShown {
  fw_run : exists b x, SRun hr (ghf ck sd) ck sd tr (mkIst b x) /\ (s_write (snd b) = WShut <-> st_shut K s = true) /\ (HFClientConn.c_end (fst b) = EFin <-> st_ceof K s = true);
  fw_sent : outs ToClient (wire tr) = firstn (st_out K s) (text K s);
  fw_here : ins ToClient (wire tr) = firstn (st_got K s) (text K s);
  fw_asked : outs ToServer (wire tr) = h_c K (t_e K (at_t s));
  fw_made : begun s = true -> generated tr = text K s }.
Lemma all_out s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> RR es = p_out (hp (at_t s)).
Proof.
  intros R E W. pose proof (trun_s s R) as Rt. pose proof (len_s s es R E W) as Le. assert (Pl : HapRelay.Run 0 (map ev_at (wrote (at_t s))) (length (p_out (hp (at_t s))))) by (eapply places_of; eassumption).
  eapply DeltaJoint.all_written; [exact Pl|]. apply forall2_nth; [rewrite length_map; exact Le|]. intros k x Ex. destruct (forall2_fwd _ _ _ W k x Ex) as (it & Ek & (_ & _ & T & _)). exists (i_txt it). split; [exact (map_nth_error i_txt _ _ Ek)|exact T].
Qed.
Theorem flow_shows s x tr : FRun s -> Env2 (at_t s) -> Flow s x tr -> FShown s tr.
Proof.
  intros R E (es & W & Fl). pose proof (outs_s s R) as (Og & Ot & _). pose proof (all_out s es R E W) as Ao. pose proof (len_s s es R E W) as Le.
  destruct (sc_writes _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E))) as (z' & Wr'). rewrite app_nil_r, xs_concat in Wr'. cbn [gof g_c] in Wr'.
  assert (Asked : firstn (u_sent (fcount s)) (TT rqs) = h_c K (t_e K (at_t s))) by (rewrite tt_asks; cbn [fcount cnt down_count u_sent]; exact (front_is_ _ _ _ Wr')).
  assert (Tail : forall es' y u m d, GrowAt hr ck sd rqs head_size es' y u tr (st_shut K s) (st_ceof K s) (fcount s) m d -> (forall n, n <= st_out K s -> firstn n (RR es') = firstn n (text K s)) -> (begun s = true -> generated tr = text K s) -> FShown s tr).
  { intros es' y u m d A Er Gn. destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ A) as [(b & S1 & S2 & S3) (S4 & _) (S5 & S6) _ _ _].
    split; [|rewrite S5|rewrite S6|rewrite S4; exact Asked|exact Gn].
    - exists b, y. split; [exact S1|]. split; [exact S2|]. rewrite S3. split; [intros (_ & Q); exact Q|]. intros Q. split; [exact (proj1 (proj2 (proj2 (proj2 (outs_s s R))) Q))|exact Q].
    - cbn [fcount cnt u_wr]. apply Er. lia.
    - cbn [fcount cnt u_ar]. apply Er. lia. }
  assert (Pt : forall c r q te, st_c K s = Some c -> Opened (at_t s) (cu_m c) (cu_h c) q r te -> text K s = RR es ++ rs_head (res c r) ++ firstn (cu_k c) (bdy c r)).
  { intros c r q te Ec Op. destruct (opened_k s c q r te R Ec Op) as (_ & _ & Tp). unfold text. rewrite Ec, Tp, Ao. reflexivity. }
  destruct (begun s) eqn:Bg.
  - destruct Fl as (c & q & r & te & Ec & Op & [(op & U & Ob & _)|(Fe & Ek & -> & (m & d & G))]); pose proof (Pt c r q te Ec Op) as Tx.
    + destruct U as (_ & O & _ & _ & Eg & _ & _ & u & m & Ecu & G). eapply Tail; [exact G| |].
      * intros n Ln. assert (Q : RR (es ++ [item es (res c r) (bdy c r)]) = text K s ++ u) by (rewrite rr_item, Tx, <- Ob, Ecu, <- !app_assoc; reflexivity). rewrite Q. apply HFMulti.firstn_app_le. lia.
      * intros _. pose proof (grow_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as Gt. rewrite Eg in Gt. rewrite <- (es_len es (res c r) (bdy c r)), firstn_all2, rr_item, Ecu in Gt by (rewrite rr_len_es; apply le_n). rewrite !app_assoc in Gt. apply app_inv_tail in Gt. rewrite Gt, Tx, <- Ob, app_assoc. reflexivity.
    + assert (Q : RR (es ++ [item es (res c r) (bdy c r)]) = text K s) by (rewrite rr_item, Tx, Ek, firstn_all; reflexivity). eapply Tail; [exact G|rewrite Q; reflexivity|]. intros _.
      pose proof (grow_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as Gt. rewrite app_nil_r, (count_b s es R E W Bg) in Gt. cbn [cnt u_gen] in Gt. rewrite <- (es_len es (res c r) (bdy c r)), firstn_all2, Q in Gt by (rewrite rr_len_es; apply le_n). exact Gt.
  - destruct Fl as (-> & (m & d & G)). eapply Tail; [exact G| |discriminate]. intros n Ln. rewrite Ao. unfold text. symmetry. apply HFMulti.firstn_app_le. pose proof (not_begun s R Bg). lia.
Qed.
End GEN.
