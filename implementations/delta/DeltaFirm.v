(** * IV995, IV996 (file DeltaFirm): what HAProxy decided about the end of a
      response, when, and whether that is firm

    - [framed_when]: the decision that is in force was made at the moment
      that the cause of the response names, from the octets that HAProxy had
      read by then.
    - [head_alone], [same_decision]: it follows from the method and the head
      alone; no octet behind the head has a part in it.
    - [firm_length], [firm_from_head]: with a known length the end is fixed
      from then on, whatever comes.  [close_no_end]: with an end by closing it
      is not; [chunks_not_firm]: nor with chunks, which only the parser reads
      here.
    - [firm_response] (IV-O439): two histories of the domain in which
      HAProxy has read the same head for the same method at the same place
      end that response at the same octet, if they read it whole.

    A decision is not registered as more than that for SD 2.0: this is a
    result about the decision, not another fact.  Function models only.  No
    axiom. *)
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
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow DeltaFlowOn.
From IVDelta Require Import DeltaJoint DeltaFlowJoint.
From IVDelta Require Import DeltaFact.
From IVLife Require HapRelayRules.
From FvHttp Require HFUri.
From Stdlib Require String. Import String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.

(** ** Where a response ends, for whoever reads it (IV996)

    [Ends_at m w e]: a reader of a response to the method [m] can read the
    first [e] octets of [w] as one whole response.  [Firm_end m x e]: with
    [x] seen, some octets after it let the reader read a whole response that
    ends at [e], and no octets after it let the reader read one that ends
    elsewhere.  Nothing is said of who sends the octets. *)
Definition Ends_at (m w : bytes) (e : nat) : Prop := exists t rest r, w = t ++ rest /\ HapRelay.Reads1 true m t rest r /\ length t = e.
Definition Firm_end (m x : bytes) (e : nat) : Prop := (exists y, Ends_at m (x ++ y) e) /\ forall y e', Ends_at m (x ++ y) e' -> e' = e.
Lemma ends_opens m w h e : opens m w = Some h -> Ends_at m w e -> exists n, oh_bound h = BLen n /\ e = oh_len h + n.
Proof.
  intros O (t & rest & r & -> & Rd & <-). destruct (reads_opens _ _ _ _ _ Rd) as [(h1 & n & O1 & Bd & _ & Ln)|(hh & Hh & Hf)].
  - rewrite O in O1. injection O1 as <-. exists n. auto.
  - exfalso. destruct (opens_head _ _ _ O) as (b & Hb & Q). destruct (RplyLook.head_more _ _ _ rest Hh) as (Hh' & _). rewrite Hb in Hh'. injection Hh' as <-. cbn [hd_frame] in Hf. subst b. destruct (oh_bound h); discriminate Q.
Qed.
(** The decision is made from the head and the method alone. *)
Theorem head_alone m x h : opens m x = Some h -> forall y, opens m (firstn (oh_len h) x ++ y) = Some h.
Proof. intros O y. destruct (opens_cut _ _ _ O) as (a & r & -> & L & _ & A & _). rewrite L, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. apply A. Qed.
(** A known length: the end is fixed when the head is seen. *)
Theorem firm_length m x h n : opens m x = Some h -> oh_bound h = BLen n -> Firm_end m x (oh_len h + n).
Proof.
  intros O Bd. split.
  - exists (repeat x00 n). destruct (opens_more m x h (repeat x00 n) O) as (O' & _ & Ct). assert (Ln : n <= length (content h (x ++ repeat x00 n))) by (rewrite Ct, length_app, repeat_length; lia).
    destruct (opens_whole _ _ _ _ O' Bd Ln) as (Rd & Lt & _). eexists _, _, _. split; [|split; [exact Rd|exact Lt]]. symmetry. apply firstn_skipn.
  - intros y e' En. destruct (opens_more m x h y O) as (O' & _ & _). destruct (ends_opens _ _ _ _ O' En) as (n' & Bd' & ->). rewrite Bd in Bd'. injection Bd' as <-. reflexivity.
Qed.
Corollary firm_from_head m x h n : opens m x = Some h -> oh_bound h = BLen n -> Firm_end m (firstn (oh_len h) x) (oh_len h + n).
Proof. intros O Bd. pose proof (head_alone m x h O []) as O'. rewrite app_nil_r in O'. exact (firm_length _ _ _ _ O' Bd). Qed.
(** It ends with the connection: the rule is fixed when the head is seen,
    the end is not.  Where the server closes, there it ends; and no octets
    make it end before that. *)
Theorem close_no_end m x h : opens m x = Some h -> oh_bound h = BEnd -> (forall y, done_eof m (x ++ y) = Some (length x + length y)) /\ (forall y e, ~ Ends_at m (x ++ y) e) /\ forall e, ~ Firm_end m x e.
Proof.
  intros O Bd. assert (N : forall y e, ~ Ends_at m (x ++ y) e) by (intros y e En; destruct (opens_more m x h y O) as (O' & _ & _); destruct (ends_opens _ _ _ _ O' En) as (n' & Bd' & _); congruence).
  split; [|split; [exact N|intros e ((y & En) & _); exact (N _ _ En)]]. intros y. destruct (opens_more m x h y O) as (O' & _ & _). destruct (opens_done _ _ _ O') as (_ & Dn). rewrite (Dn Bd), length_app. reflexivity.
Qed.
(** In chunks: the head alone fixes no end either ([opens] has no such
    responses, and the model does not pass them on in parts). *)
Definition a_get : bytes := HFUri.B "GET".
Definition chunk_head : bytes := HFUri.B "HTTP/1.1 200 OK" ++ CRLF_b ++ HFUri.B "Transfer-Encoding: chunked" ++ CRLF_b ++ CRLF_b.
Definition no_chunk : bytes := HFUri.B "0" ++ CRLF_b ++ CRLF_b.
Definition one_chunk : bytes := HFUri.B "1" ++ CRLF_b ++ HFUri.B "a" ++ CRLF_b ++ no_chunk.
Theorem chunks_not_firm : opens a_get chunk_head = None /\ (exists h, head_at a_get chunk_head = Some h /\ hd_frame h = RplyLook.FChunk) /\ forall e, ~ Firm_end a_get chunk_head e.
Proof.
  split; [vm_compute; reflexivity|]. split; [eexists; split; vm_compute; reflexivity|].
  assert (A : forall w, (exists r, HapRelayRules.take1 a_get w = Some (w, [], r)) -> Ends_at a_get w (length w)) by (intros w (r & E); destruct (HapRelayRules.take1_reads _ _ _ _ _ E) as (Ew & _ & Rd); exists w, [], r; auto).
  intros e (_ & U). pose proof (U no_chunk _ (A (chunk_head ++ no_chunk) ltac:(eexists; vm_compute; reflexivity))) as E1. pose proof (U one_chunk _ (A (chunk_head ++ one_chunk) ltac:(eexists; vm_compute; reflexivity))) as E2. rewrite <- E2 in E1. vm_compute in E1. discriminate E1.
Qed.

(** The place of a message in a log that is made from the messages. *)
Lemma put_at E : forall a m e, nth_error (NgxInterim.put a E) m = Some e -> exists te, nth_error E m = Some te /\ ev_fin e = t_fin te /\ ev_at e = (a + length (NgxInterim.texts (firstn m E)), a + length (NgxInterim.texts (firstn m E)) + length (t_txt te)).
Proof.
  induction E as [|te E IH]; intros a [|m] e Q; try discriminate Q; cbn [NgxInterim.put nth_error] in Q.
  - injection Q as <-. exists te. split; [reflexivity|]. split; [reflexivity|]. cbn. rewrite Nat.add_0_r. reflexivity.
  - destruct (IH _ _ _ Q) as (te' & A1 & A2 & ->). exists te'. split; [exact A1|]. split; [exact A2|]. cbn [firstn]. change (te :: firstn m E) with ([te] ++ firstn m E). rewrite NgxInterim.texts_app, length_app. assert (One : length (NgxInterim.texts [te]) = length (t_txt te)) by (unfold NgxInterim.texts; cbn [map concat]; rewrite app_nil_r; reflexivity). rewrite One, !Nat.add_assoc. reflexivity.
Qed.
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

Variable hr : hrule.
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

Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation plus := (plus K).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp).
Local Abbreviation USide := (USide K qs cd su).
Local Abbreviation UFol := (UFol K qs).
Local Abbreviation Flow := (Flow K B qs ck sd hr).
Local Abbreviation SFol := (SFol K B qs).
Local Abbreviation FShown := (FShown K ck sd hr).
Local Abbreviation marks_of := (marks_of K).
Local Abbreviation begun := (begun K).

Local Abbreviation SDom := (SDom K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation SJRel := (SJRel K B qs ck cd sd su hr).
Local Abbreviation Decided := (Decided K).
Local Abbreviation sources := (sources K).
Local Abbreviation taken := (taken K).
Local Abbreviation fcount := (fcount K B).

(** ** What HAProxy decided, and when (IV995) *)
Local Abbreviation E t := (x_e (nx t)).
Local Abbreviation sdom_run := (sdom_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation sd_steps := (sd_steps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Lemma dom_parts h M k : SDom h M -> k <= M -> FRun (h k) /\ Env2 (at_t (h k)) /\ TRun (at_t (h k)).
Proof. intros D L. assert (R : FRun (h k)) by (eapply sdom_run; eassumption). split; [exact R|]. split; [eapply sdom_env; eassumption|]. eapply forgets_run. eapply RplyStream.under. exact R. Qed.
Lemma hist_t h M i j : SDom h M -> i <= j <= M -> later (at_t (h i)) (at_t (h j)).
Proof.
  intros D (L & Lj). induction L as [|j L IH]; [apply L_here|]. assert (X : later (at_t (h j)) (at_t (h (S j)))).
  { pose proof (sdom_run h M D j ltac:(lia)) as R. pose proof (sd_steps h M D j ltac:(lia)) as S0. eapply usteps_later. eapply step_down; eassumption. }
  eapply later_tr; [exact (IH ltac:(lia))|exact X].
Qed.
Lemma under_way s c : FRun s -> st_c K s = Some c -> Cur_ok K (st_p K s) c.
Proof. intros R Ec. assert (I : SInv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs s) by (eapply sinv; exact R). destruct I as [_ _ Icu _ _ _ _ _ _]. exact (proj1 (Icu _ Ec)). Qed.
Lemma logged t : TRun t -> Env2 t -> l_R (h_l K (t_e K t)) = firstn (nR t) (NgxInterim.put 0 (E t)).
Proof.
  intros Rn En. assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn). pose proof (e2_env _ _ _ _ _ _ _ En) as Ev.
  assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K t) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n1 & Pa).
  assert (Mt : l_R (h_l K (t_e K t)) = firstn (length (l_R (h_l K (t_e K t)))) (NgxInterim.put 0 (E t)) /\ forall m0 r, nth_error (l_R (h_l K (t_e K t))) m0 = Some r -> exists te, nth_error (E t) m0 = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (hp t)) (ev_at r) = t_txt te) by (eapply matches; eassumption).
  exact (proj1 Mt).
Qed.
(** The decision that is in force at a moment [k] was made at a moment [d]
    of the history, from what HAProxy had read of the response then: [d] is
    the moment of the cause of this response, and the place, the length of
    the head and the rule of the end are what they were at [d]. *)
Theorem framed_when h M J k c : SDom h M -> SJRel h M J -> k <= M -> st_c K (h k) = Some c -> exists ca c0,
  nth_error (sj_causes J) (length (lw (at_t (h k)))) = Some ca /\ ca_src ca = nR (at_t (h k)) /\ ca_made ca <= k /\
  st_c K (h (ca_made ca)) = Some c0 /\ cu_m c0 = cu_m c /\ cu_h c0 = cu_h c /\ opens (cu_m c) (waits (hp (at_t (h (ca_made ca))))) = Some (cu_h c) /\
  oh_len (cu_h c) <= pl_up K (st_p K (h (ca_made ca))) /\ p_pos (hp (at_t (h (ca_made ca)))) = p_pos (hp (at_t (h k))).
Proof.
  intros D A L Ec. assert (X : exists ca, nth_error (sj_causes J) (length (lw (at_t (h k)))) = Some ca /\ ca_src ca = nR (at_t (h k)) /\ ca_made ca <= k) by (eapply way_cause; eassumption). destruct X as (ca & Ea & Sa & La).
  destruct (sr_cause _ _ _ _ _ _ _ _ _ _ _ A _ ca Ea) as (B1 & _). pose proof (nth_lt _ _ _ B1) as Lb.
  assert (All : forall i, ca_made ca <= i <= k -> st_c K (h i) <> None).
  { intros i Li Q. assert (G : length (sources (h (ca_made ca))) <= length (sources (h i))) by (eapply src_len; [exact D|lia]). unfold DeltaFlowJoint.sources in G at 2. rewrite Q, app_nil_r, length_map in G.
    assert (W : exists y, evs (lw (at_t (h k))) = evs (lw (at_t (h i))) ++ y) by (assert (Lt : later (at_t (h i)) (at_t (h k))) by (eapply hist_t; [exact D|lia]); destruct (dom_parts h M i D ltac:(lia)) as (_ & _ & Ri); assert (Gr : grew (p_out (hp (at_t (h i)))) (p_out (hp (at_t (h k)))) /\ grew (wrote (at_t (h i))) (wrote (at_t (h k))) /\ grew (c_got (t_k K (at_t (h i)))) (c_got (t_k K (at_t (h k)))) /\ grew (c_log (t_k K (at_t (h i)))) (c_log (t_k K (at_t (h k))))) by (eapply grows_l; eassumption); destruct Gr as (_ & Gr & _); exact Gr).
    destruct W as (y & W). apply (f_equal (@length _)) in W. rewrite length_app in W. unfold evs in W. rewrite !length_map in W. refine (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Lb (Nat.le_trans _ _ _ G _))). refine (eq_ind_r (fun z => _ <= z) (Nat.le_add_r _ _) W). }
  destruct (st_c K (h (ca_made ca))) as [c0|] eqn:E0; [|destruct (All (ca_made ca) ltac:(lia) E0)].
  assert (Y : exists c', st_c K (h k) = Some c' /\ same_src c0 c' /\ p_out (hp (at_t (h k))) = p_out (hp (at_t (h (ca_made ca)))) /\ p_pos (hp (at_t (h k))) = p_pos (hp (at_t (h (ca_made ca))))) by (eapply way_fixed; [..|exact D| |exact E0| |exact All]; try eassumption; lia).
  destruct Y as (c' & E1 & (S1 & S2 & _) & _ & Ps). rewrite Ec in E1. injection E1 as <-. destruct (dom_parts h M (ca_made ca) D ltac:(lia)) as (R0 & _). destruct (under_way _ _ R0 E0) as [_ Op _ Lk _ _].
  exists ca, c0. split; [exact Ea|]. split; [exact Sa|]. split; [exact La|]. split; [exact E0|]. rewrite S1, S2. do 2 (split; [reflexivity|]). split; [exact Op|]. split; [lia|]. symmetry. exact Ps.
Qed.
(** In this domain each decision is a known length: nginx is modelled with
    responses of that kind only (IV-O438). *)
Theorem framed_length h M k c : SDom h M -> k <= M -> st_c K (h k) = Some c -> exists n, oh_bound (cu_h c) = BLen n.
Proof.
  intros D L Ec. destruct (dom_parts h M k D L) as (R & En & Rt). destruct (under_way _ _ R Ec) as [Rd Op _ _ _ _]. assert (O : exists q r te, Opened K B qs (at_t (h k)) (cu_m c) (cu_h c) q r te) by (eapply opened; eassumption).
  destruct O as (q & r & te & [_ _ _ (Bd & _) _ _ _]). eauto.
Qed.

(** ** The end that follows from the decision, in every history (IV996)

    What HAProxy has at the moment [k1] of one history: the method, the
    place, and the head as it was read.  In whichever history of the domain
    HAProxy has the same at a moment [k2], it decides the same; and each
    response that it reads there in whole ends where the decision says. *)
Definition Same_head (s s' : str) (h : ohead) : Prop := reading (hp (at_t s)) = reading (hp (at_t s')) /\ p_pos (hp (at_t s)) = p_pos (hp (at_t s')) /\
  firstn (oh_len h) (waits (hp (at_t s))) = firstn (oh_len h) (waits (hp (at_t s'))).
Theorem same_decision s s' c c' : FRun s -> FRun s' -> st_c K s = Some c -> st_c K s' = Some c' -> Same_head s s' (cu_h c) -> cu_m c' = cu_m c /\ cu_h c' = cu_h c.
Proof.
  intros R R' Ec Ec' (H1 & _ & H3). destruct (under_way _ _ R Ec) as [[U1 _ _ _ _ _] Op _ _ _ _]. destruct (under_way _ _ R' Ec') as [[U1' _ _ _ _ _] Op' _ _ _ _]. assert (Em : cu_m c' = cu_m c) by congruence. split; [exact Em|].
  rewrite Em in Op'. pose proof (head_alone _ _ _ Op (skipn (oh_len (cu_h c)) (waits (hp (at_t s'))))) as Q. rewrite H3, firstn_skipn in Q. congruence.
Qed.
Theorem firm_response h1 M1 k1 h2 M2 k2 j c c2 n e : SDom h1 M1 -> k1 <= M1 -> st_c K (h1 k1) = Some c -> oh_bound (cu_h c) = BLen n ->
  SDom h2 M2 -> k2 <= j <= M2 -> st_c K (h2 k2) = Some c2 -> Same_head (h1 k1) (h2 k2) (cu_h c) ->
  nth_error (l_R (h_l K (t_e K (at_t (h2 j))))) (nR (at_t (h2 k2))) = Some e ->
  ev_fin e = true /\ ev_at e = (p_pos (hp (at_t (h1 k1))), p_pos (hp (at_t (h1 k1))) + (oh_len (cu_h c) + n)).
Proof.
  intros D1 L1 Ec Bd D2 (L2 & Lj) Ec2 Sm Ej. destruct (dom_parts h1 M1 k1 D1 L1) as (R1 & _). destruct (dom_parts h2 M2 k2 D2 ltac:(lia)) as (R2 & En2 & Rt2). destruct (dom_parts h2 M2 j D2 Lj) as (_ & Enj & Rtj).
  destruct (same_decision _ _ _ _ R1 R2 Ec Ec2 Sm) as (Em & Eh). destruct Sm as (_ & Ps & _). rewrite Ps. destruct (under_way _ _ R2 Ec2) as [Rd Op _ _ _ _].
  assert (O : exists q r te, Opened K B qs (at_t (h2 k2)) (cu_m c2) (cu_h c2) q r te) by (eapply opened; eassumption). destruct O as (q & r & te & [(E1 & E2 & E3) _ _ (O1 & O2) _ _ _]). rewrite Eh in O1, O2. rewrite Bd in O1. injection O1 as ->. rewrite <- E3 in O2.
  assert (Pos : p_pos (hp (at_t (h2 k2))) = length (NgxInterim.texts (firstn (nR (at_t (h2 k2))) (E (at_t (h2 k2)))))).
  { assert (Mt : l_R (h_l K (t_e K (at_t (h2 k2)))) = firstn (nR (at_t (h2 k2))) (NgxInterim.put 0 (E (at_t (h2 k2))))) by (eapply logged; eassumption).
    pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rt2) as Nl. destruct (HapNums.read_places _ _ _ _ _ _ _ _ Nl) as (Rp & _). rewrite Mt, NgxInterim.put_firstn in Rp. exact (put_end _ _ Rp). }
  assert (Mj : l_R (h_l K (t_e K (at_t (h2 j)))) = firstn (nR (at_t (h2 j))) (NgxInterim.put 0 (E (at_t (h2 j))))) by (eapply logged; eassumption).
  assert (Gr : exists X, E (at_t (h2 j)) = E (at_t (h2 k2)) ++ X) by (eapply ngx_grows; [..|exact Rt2|eapply hist_t; [exact D2|lia]]; eassumption). destruct Gr as (X & Gr).
  rewrite Mj, nth_error_firstn in Ej. destruct (_ <? _); [|discriminate Ej]. destruct (put_at _ _ _ _ Ej) as (te' & T1 & -> & ->). rewrite Gr, nth_error_app1, E1 in T1 by exact (nth_lt _ _ _ E1). injection T1 as <-.
  rewrite Gr, firstn_app, Pos, O2. pose proof (nth_lt _ _ _ E1) as Lq. replace (_ - length (E (at_t (h2 k2)))) with 0 by lia. rewrite firstn_O, app_nil_r. auto.
Qed.
End GEN.
