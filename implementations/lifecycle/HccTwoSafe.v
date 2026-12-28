(** * IV901 to IV915: one execution, both hops, and HCC-X's two-hop verdict

    [HccTwoSeen.seen_two] takes from one state of the joint run the two
    observations of the hops and HAProxy's own records.  The definition
    that judges them is [XTwo], as frozen (HCC-X v0.1), with [h1p] on both
    hops.

    HAProxy's records (IV901 to IV910):
    - [sent_for] (IV901, IV903, IV908): each message on the server
      connection was made from a request of the client connection, which
      HAProxy has begun to read;
    - [converted] (IV905): the message says what that request says
      ([XTwo.fwd1]);
    - [converted_back] (IV902, IV906): each response to the client was made
      from one response of nginx, and says the same;
    - [proxy_evidence] (IV904, IV907, IV910): the records from one
      execution; with [HccWhose.whose], that response of nginx was given for
      the message that was made from the same client request.

    The two hops together (IV911 to IV915):
    - [two_quiet], [two_never_viol] (IV913): in each state of the domain the
      observation is well formed and has no conflict of any kind;
    - [Settled2] (IV914): counts of the state;
    - [two_safe] (IV915): in such a state the verdict is [TSafe];
    - [two_safe_iff], [two_hop_verdicts]: and in no other, else [TGap];
    - [two_views]: the views exist.

    [Settled2] says: nginx finished as many requests as there are messages,
    HAProxy read a final response for each message ([HccXSafe.Settled]);
    the client began as many requests as there are messages; and the client
    has read a final response for each.  That HAProxy has read each request
    to its end is proved from it ([rest_done]).  It says
    nothing of octets, places, views, or of whose response it is.  No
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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst.
From FvHttp Require Import RHop4 Response XTwo.
From FvHttp Require Sender HFExact.

(** ** Conversions *)
Lemma tok_eq a b : agree eq a b -> agree SFinal.tok_u a b.
Proof. intros H x y X Y. apply SFinal.tok_u_of_eq. exact (H x y X Y). Qed.
Lemma fwd_of a b : qfwd a b -> lift v1of v1of fwd1 (HQ a) (HQ b).
Proof.
  intros (M & T & F & D & Tr). do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact M|]. split; [exact (tok_eq _ _ T)|]. split; [exact F|]. split; [exact D|].
  intros x y X Y. right. exact (Tr x y X Y).
Qed.
Lemma fwd_none_l b : lift v1of v1of fwd1 (HQ XOneH1Hist.qnone) (HQ b).
Proof. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. repeat split; intros x y X Y; discriminate X. Qed.
Lemma fwd_none_r a : lift v1of v1of fwd1 (HQ a) (HQ XOneH1Hist.qnone).
Proof. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. repeat split; intros x y X Y; discriminate Y. Qed.
(** Two readings of one text. *)
Lemma text_same cx sp o a c a' c' : ReqOctets strict o a c -> ReqOctets strict o a' c' -> req_trailers a = [] ->
  qm (qv_of cx sp a') = qm (qv_of cx sp a) /\ qt (qv_of cx sp a') = qt (qv_of cx sp a) /\ qc (qv_of cx sp a') = qc (qv_of cx sp a) /\ qtr (qv_of cx sp a') = qtr (qv_of cx sp a) /\ forall n, field_values n (req_fields a') = field_values n (req_fields a).
Proof.
  intros (_ & R1) (_ & R2) Tn. destruct (Ambiguity.req_unique _ _ _ _ _ _ _ _ _ (R1 []) (R2 [])) as ((M & T & _ & F & Bo & Tr) & _). rewrite Tn in Tr. assert (Ta : req_trailers a' = []) by (inversion Tr; reflexivity).
  assert (Fe : req_fields a' = req_fields a) by (specialize (R1 []); specialize (R2 []); inversion R1; inversion R2; subst; cbn [req_fields]; eapply HFExact.head_exact; eassumption).
  assert (Fv : forall n, field_values n (req_fields a') = field_values n (req_fields a)) by (intros n; rewrite Fe; reflexivity).
  unfold qv_of. cbn [qm qt qc qtr]. rewrite (tview_same cx a a' (eq_sym M) (eq_sym T) (Fv _)), M, Bo, Tn, Ta. auto.
Qed.
Lemma fwd_text cx sp sp' v o a c a' c' : ReqOctets strict o a c -> ReqOctets strict o a' c' -> req_trailers a = [] -> qfwd (qv_of cx sp v) (qv_of cx sp' a) -> qfwd (qv_of cx sp v) (qv_of cx sp' a').
Proof.
  intros U U' Tn (M & T & F & D & Tr). destruct (text_same cx sp' o a c a' c' U U' Tn) as (E1 & E2 & E3 & E4 & Fv). unfold qfwd. rewrite E1, E2, E3, E4. do 2 (split; [assumption|]). split; [|split; assumption].
  intros x y X Y. cbn [qv_of qf] in *. injection X as <-. injection Y as <-. intros n En. specialize (F _ _ eq_refl eq_refl n En). unfold SNField.FKeep in *. rewrite (Fv n). exact F.
Qed.
Lemma plain_low fs : plain (map lower_hdr fs) = map lower_hdr (plain fs).
Proof. unfold plain. induction fs as [|(a, b) fs IH]; [reflexivity|]. cbn [map filter lower_hdr fst]. rewrite Sender.lower_idem. destruct (bytes_eqb (lower a) RField5.s_conn); cbn [negb map]; [exact IH|rewrite IH; reflexivity]. Qed.
Lemma values_low n fs : field_values n (map lower_hdr fs) = field_values n fs.
Proof. unfold field_values. induction fs as [|(a, b) fs IH]; [reflexivity|]. cbn [map filter lower_hdr fst snd]. rewrite Sender.lower_idem. destruct (bytes_eqb (lower a) n); cbn [map]; rewrite ?IH; reflexivity. Qed.
Lemma put_plain kp r : Out_ok r -> plain (put_fields kp r) = map lower_hdr (plain (HapRelay.rp_fields r)).
Proof. intros O. rewrite (put_fields_ok kp r O). unfold plain at 1. rewrite filter_app. fold (plain (map lower_hdr (HapRelay.rp_fields r))). rewrite plain_low. destruct kp; cbn; apply app_nil_r. Qed.
Lemma fwd_final m m' c r b cl cl' kp : Out_ok r -> lift v1of v1of fwd1 (fin_view m c (plain (HapRelay.rp_fields r)) b cl) (fin_view m' c (plain (put_fields kp r)) b cl').
Proof.
  intros O. rewrite (put_plain kp r O). do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply agree_eq|]. split; [intros x y X; discriminate X|]. split; [|split; [apply agree_eq|]].
  - intros x y X Y. cbn in X, Y. injection X as <-. injection Y as <-. intros n _. apply SNField.fkeep_eq. apply values_low.
  - intros x y X Y. cbn in X, Y. injection X as <-. injection Y as <-. left. reflexivity.
Qed.
Lemma fwd_mid m m' : lift v1of v1of fwd1 (mid_view m) (mid_view m').
Proof. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. apply fwd1_refl. Qed.

Lemma final_same v : finalB J v = hfinal v.
Proof. destruct v as [k a1 a2 a3 a4 a5 a6 a7 a8 a9]. destruct k as [[| |]|]; reflexivity. Qed.

(** ** Numbers *)
Lemma sorted_all (l : list nat) : forall a, StronglySorted lt l -> Forall (fun x => a <= x < a + length l) l -> l = seq a (length l).
Proof.
  induction l as [|x l IH]; intros a So F; [reflexivity|]. apply StronglySorted_inv in So as (So & Fx). apply Forall_cons_iff in F as (Hx & F). cbn [length seq] in *.
  assert (E : l = seq (S a) (length l)). { apply IH; [exact So|]. rewrite Forall_forall in *. intros y I. specialize (Fx y I). specialize (F y I). lia. }
  f_equal; [|exact E]. destruct l as [|y l]; [cbn in Hx; lia|]. cbn [length seq] in E. injection E as Ey _. apply Forall_cons_iff in Fx as (Q & _). lia.
Qed.
Lemma forwards_in nn kA kB : In (kA, kB) (forwards nn) <-> nth_error (n_att nn) kB = Some kA.
Proof.
  unfold forwards. set (l := n_att nn). assert (G : forall (l : list nat) a, In (kA, kB) (combine l (seq a (length l))) <-> a <= kB /\ nth_error l (kB - a) = Some kA).
  { clear. induction l as [|x l IH]; intros a; cbn [length seq combine In].
    - split; [intros []|intros (_ & Q); destruct (kB - a); discriminate Q].
    - rewrite IH. split.
      + intros [Q|(L & Q)]; [injection Q as -> ->; rewrite Nat.sub_diag; auto|]. split; [lia|]. replace (kB - a) with (S (kB - S a)) by lia. exact Q.
      + intros (L & Q). destruct (Nat.eq_dec kB a) as [->|N]; [left; rewrite Nat.sub_diag in Q; cbn in Q; congruence|right]. split; [lia|]. replace (kB - a) with (S (kB - S a)) in Q by lia. exact Q. }
  rewrite G, Nat.sub_0_r. split; [tauto|intros Q; split; [lia|exact Q]].
Qed.
Lemma relays_in l i s : In (i, s) (relays l) <-> exists p x o, i = (0, p) /\ nth_error l p = Some (x, o) /\ s = match o with Some m => Relayed (0, m) | None => Local end.
Proof.
  unfold relays. rewrite in_map_iff. split.
  - intros ((p & x & o) & Q & I). apply indexed_nth in I. cbn in Q. injection Q as <- <-. eauto 6.
  - intros (p & x & o & -> & E & ->). exists (p, (x, o)). split; [reflexivity|]. exact (indexed_of_nth _ _ _ E).
Qed.
Lemma forwards_once nn : NoDup (forwards nn).
Proof.
  apply (NoDup_map_inv snd). unfold forwards. set (l := n_att nn). assert (G : forall (l : list nat) a, map snd (combine l (seq a (length l))) = seq a (length l)) by (induction l0 as [|x l0 IH]; intros a; cbn; [reflexivity|rewrite IH; reflexivity]).
  rewrite G. apply seq_NoDup.
Qed.
Lemma relays_once l : NoDup (map fst (relays l)).
Proof.
  unfold relays. rewrite map_map. replace (map _ (indexed l)) with (map (fun k : nat => (0, k)) (map fst (indexed l))) by (rewrite map_map; reflexivity). rewrite indexed_fst. apply Finite.Injective_map_NoDup; [intros a b Q; congruence|apply seq_NoDup].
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
Variables (qs : list request) (us : list bytes) (cx : HFTargetUri.inbound).
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).

Local Abbreviation Env2 := (Env2 K cap B qs us cx).
Local Abbreviation Settled := (Settled K).

(** IV914: when both hops are at rest.  Counts only. *)
Definition Settled2 (t : two_st K) : Prop :=
  Settled (t_e K t) /\ c_begun K qs us t = length (hlog K (t_e K t)) /\
  forall k, k < length (hlog K (t_e K t)) -> exists x, In x (c_evs (t_k K t)) /\ ev_fin x = true /\ ev_no x = k.

Section STATE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (En : Env2 t).
Local Abbreviation e := (t_e K t).
Local Abbreviation n := (t_n K t).
Local Abbreviation f := (s_f K (h_s K e)).
Local Abbreviation w := (cur K f).
Local Abbreviation p := (p_of K (h_s K e)).
Local Abbreviation log := (hlog K e).
Local Abbreviation N := (length log).
Local Abbreviation lw := (l_W (h_l K e)).
Local Abbreviation R2 := (l_R (h_l K e)).
Local Abbreviation ts := (map ser qs).
Local Abbreviation c := (h_c K e).
Local Abbreviation Dn := (done_count K f).
Local Abbreviation RE := (c_evs (t_k K t)).
Lemma s_run : Run e. Proof. exact (t_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn). Qed.
Lemma s_num : nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K e) (h_l K e) n.
Proof. exact (t_num _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn). Qed.
Lemma s_env : Env K cap B qs us cx e. Proof. exact (e2_env _ _ _ _ _ _ _ En). Qed.
Lemma s_slog : slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K e) (h_l K e).
Proof. exact (t_slog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn). Qed.
Lemma s_parts : exists aa, Parts K Kq C kf cap B qs e aa n.
Proof. eapply t_parts; eassumption. Qed.
Lemma s_from k x m : nth_error lw k = Some (x, Some m) -> Delivered K qs t x m.
Proof. intros E. eapply delivered; eassumption. Qed.

(** *** The messages: made from requests that HAProxy reads (IV901, IV903, IV908) *)
Record Sent_for (k i : nat) : Prop := mkSent_for {
  sf_at : nth_error (n_att n) k = Some i;
  sf_made : exists x q, nth_error log k = Some x /\ nth_error qs i = Some q /\ Of K f i (snd x);
  sf_whole : forall x, nth_error log k = Some x -> hx_eom (snd x) = true -> i < Dn;
  sf_read : i < Dn \/ i = Dn /\ taking K f <> None }.
Theorem sent_for k i : nth_error (n_att n) k = Some i -> Sent_for k i.
Proof.
  intros Ei. destruct (forwarded _ _ _ _ _ _ _ _ s_num) as (La & _ & Fw). change (HB.b_log (p_back p)) with log in *.
  destruct (nth_some log k ltac:(rewrite <- La; exact (nth_lt _ _ _ Ei))) as (x & Ex). destruct (Fw k x Ex) as (i1 & Ei1 & Li & w0 & Ew & So). rewrite Ei in Ei1. injection Ei1 as <-.
  destruct (so_some K w0 _ So) as (lin & _ & Cs). rewrite seen_len in Li.
  destruct (en_scene _ _ _ _ _ _ _ s_env) as [_ _ _ Lq _ _ _ _ _]. cbn [gof g_s] in Lq. destruct (nth_some qs i ltac:(lia)) as (q & Eq).
  assert (Wh : HapDemux.d_st K w0 = HapState.MDone -> i < Dn).
  { intros Sd. apply (done_split K cap t). destruct (Nat.eq_dec i (nreq K f)) as [->|Q]; [right|left; lia]. rewrite seen_last in Ew. injection Ew as <-. auto. }
  split; [exact Ei| | |].
  - exists x, q. split; [exact Ex|]. split; [exact Eq|]. exists w0. auto.
  - intros x1 Ex1 Em. rewrite Ex in Ex1. injection Ex1 as <-. destruct Cs as [(_ & Q & _)|(Sd & _)]; [rewrite Q in Em; discriminate Em|exact (Wh Sd)].
  - destruct Cs as [(Sd & _)|(Sd & _)]; [|left; exact (Wh Sd)]. destruct (Nat.eq_dec i (nreq K f)) as [->|Q]; [|left; apply (done_split K cap t); left; lia].
    rewrite seen_last in Ew. injection Ew as <-. destruct (body_there K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp t Rn En Sd) as (D & T). right. auto.
Qed.
Lemma att_len : length (n_att n) = N. Proof. exact (proj1 (forwarded _ _ _ _ _ _ _ _ s_num)). Qed.

Section VIEWS.
Variables v1 v2 : views.
Hypotheses (Vw1 : Views1 K cx qs us t v1) (Vw2 : HccXSeen.Views K cx K0 e v2).
Local Abbreviation O1 := (seen_front K qs us t v1).
Local Abbreviation O2 := (HccXSeen.seen K K0 true true e v2).
Local Abbreviation T := (seen_two K K0 qs us t v1 v2).

(** *** What they say (IV905, IV906) *)
Theorem converted k i : nth_error (n_att n) k = Some i -> i < Dn -> lift v1of v1of fwd1 (HQ (v_rd v1 i)) (HQ (v_wr v2 k)).
Proof.
  intros Ei L. destruct (sent_for k i Ei) as [_ (x & _ & Ex & _) _ _]. pose proof (vw_wr _ _ _ _ _ Vw2 k x Ex) as W. destruct (hx_eom (snd x)) eqn:Em; [|rewrite W; apply fwd_none_r]. destruct W as (a1 & c1 & U1 & ->).
  destruct (en_scene _ _ _ _ _ _ _ s_env) as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. destruct (t_wr K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp t Rn En) as (z & Wr).
  destruct (made_whole K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 s_slog Wr S4 S5 S6 n k x s_num Ex Em) as (i1 & q & a & c2 & Ei1 & Eq & Ok & U & Oa & Mo & _). rewrite Ei in Ei1. injection Ei1 as <-.
  destruct (done_there K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp t Rn En i L) as (q1 & w0 & lin & cc & Eq1 & Ew & _ & _ & Rc & _ & Iq & Hd & Nm). rewrite Eq in Eq1. injection Eq1 as <-.
  assert (Lt : i < length (taken K f)) by (erewrite taken_len; eassumption). destruct (nth_some _ _ Lt) as (sp & Es). rewrite (v1_rd _ _ _ _ _ _ Vw1 i w0 cc sp Ew Rc Es). apply fwd_of.
  pose proof (proj1 (Forall_forall _ _) (en_dom _ _ _ _ _ _ _ s_env) q Iq) as D.
  refine (fwd_text cx sp _ _ _ a c2 a1 c1 U U1 _ (HccView.fwd_view cx sp _ q _ a D Ok (HccView.held_same cx q _ D Ok Hd Nm) (HapReads.hd_method _ _ Hd) (HapReads.hd_target _ _ Hd) (HapReads.hd_body _ _ Hd) (HapReads.hd_trailers _ _ Hd) Oa Mo)).
  destruct Mo as [Co _ _ _ _]. exact (HapForward.fc_trailers _ _ Co).
Qed.
Theorem converted_back k x m : nth_error lw k = Some (x, Some m) -> lift v1of v1of fwd1 (v_got v2 m) (v_ans v1 k).
Proof.
  intros Ep. destruct (s_from k x m Ep) as [(r & g & q & w0 & lin & Er & Fr & _ & Eg & Eq & Me & Nc & Ew & Hl & Ml & Tx) _].
  destruct (v1_ans _ _ _ _ _ _ Vw1 k x m Ep) as (w1 & lin1 & Ew1 & Hl1 & A). rewrite Ew in Ew1. injection Ew1 as <-. rewrite Hl in Hl1. injection Hl1 as <-. cbv zeta in A. rewrite Ml in A.
  destruct (vw_got _ _ _ _ _ Vw2 m r Er) as (g1 & Eg1 & G). rewrite Eg in Eg1. injection Eg1 as <-. cbv zeta in G. rewrite Me, Fr in G. destruct (ev_fin x) eqn:Fx.
  - destruct Tx as (r0 & kp0 & Ok & _ & _ & _ & _ & U1 & _). destruct A as (r1 & kp & why & Rd & _ & _ & ->). rewrite (U1 _ Rd). destruct G as (r2 & Rd2 & ->).
    assert (r2 = value_of (req_method q) r0) as -> by (apply U1; exists r, true, g; rewrite Me; auto). apply fwd_final. exact (NgxToClient.value_out _ r0 Ok).
  - destruct A as (_ & ->), G as (why & _ & ->). apply fwd_mid.
Qed.

(** *** Where each record comes from *)
Lemma o2_fits : Fits log (length (sent_of K (h_s K e))) R2 (map (life_at K0) (j_lives (nj K e))) (NgxPartial.ngx_ip (nj K e)) (put 0 (x_e (h_n K e))) v2.
Proof. destruct s_parts as (aa & Pa). eapply fits; try eassumption; [exact s_run|exact s_env]. Qed.
Lemma o1_fits : Front (c_places K qs us t) (fun k => snd (place (ts ++ us) k) <=? length c) (taken K f) (taking K f) (evs lw) RE v1.
Proof. eapply state_front; eassumption. Qed.
Lemma tk_len : length (taken K f) = Dn. Proof. eapply taken_len; eassumption. Qed.
Lemma w_a y : In y (XOne.w (rsp (xone O1))) -> exists k x m, nth_error lw k = Some (x, Some m) /\ y = Wr (0, k) (Some (ev_no x)) (v_ans v1 k).
Proof.
  intros (k & u & Q & ->)%wrote. apply HccTwoLook.bw_r in Q as (x & Ex & ->). apply evs_nth in Ex as ([m|] & Ex); [|destruct (e2_src _ _ _ _ _ _ _ En x (nth_error_In _ _ Ex))]. exists k, x, m. auto.
Qed.
Lemma r_b x : In x (XOne.r (rsp (xone O2))) -> exists k r, nth_error R2 k = Some r /\ rk x = Some (ev_no r) /\ rs x = Some (0, k) /\ rv x = v_got v2 k.
Proof.
  intros I. destruct (from_which _ (HccXLook.seq_r _ _ _ _ _ (j_over (nj K e)) _ true _ o2_fits) (HccXLook.at_r _ _ _ _ _ (j_over (nj K e)) _ true _ o2_fits) (HccXLook.pt_r _ _ _ _ _ (j_over (nj K e)) _ true _) x I) as (y & _ & Wy & Sy & _).
  apply HccXLook.took in I as [(k & u & Q & ->)|(u & Q & _)]; [|discriminate Q]. apply HccXLook.br_r in Q as (r & Er & ->). cbn [rk rv bkey bval fst snd XOne.rp] in *. exists k, r. rewrite Wy in Sy. auto.
Qed.
Lemma r_b_there k r : nth_error R2 k = Some r -> exists x, In x (XOne.r (rsp (xone O2))) /\ rs x = Some (0, k).
Proof.
  intros Er. pose proof (proj2 (HccXLook.br_r log (length (sent_of K (h_s K e))) R2 (map (life_at K0) (j_lives (nj K e))) (NgxPartial.ngx_ip (nj K e)) (j_over (nj K e)) (put 0 (x_e (h_n K e))) true v2 k _) (ex_intro _ r (conj Er eq_refl))) as Q.
  eexists. split; [apply HccXLook.took; left; exists k; eexists; split; [exact Q|reflexivity]|]. cbn [rs]. destruct (HccXLook.at_r _ _ _ _ _ (j_over (nj K e)) _ true _ o2_fits k _ Q) as (y & Y & <- & _).
  exact (src_at _ (HccXLook.seq_r _ _ _ _ _ (j_over (nj K e)) _ true _ o2_fits) k y Y).
Qed.
Lemma r_a x : In x (XOne.r (rqs (xone O1))) -> (exists k, k < Dn /\ rk x = Some k /\ rv x = HQ (v_rd v1 k)) \/ rv x = HQ XOneH1Hist.qnone.
Proof.
  intros [(k & u & Q & ->)|(u & Q & ->)]%HccXLook.took; cbn [rk rv].
  - left. apply HccTwoLook.br_q in Q as (s & Es & ->). exists k. rewrite <- tk_len. split; [exact (nth_lt _ _ _ Es)|auto].
  - right. unfold seen_front, front_look, front_q in Q. cbn [hq bp] in Q. destruct (taking K f); [|discriminate Q]. injection Q as <-. reflexivity.
Qed.
Lemma w_b y : In y (XOne.w (rqs (xone O2))) -> exists k, k < N /\ wk y = Some k /\ wv y = HQ (v_wr v2 k).
Proof. intros (k & u & Q & ->)%wrote. apply HccXLook.bw_q in Q as (L & ->). eauto. Qed.
Lemma a_keys : rkeys (rqs (xone O1)) = reqs (taken K f) (taking K f). Proof. apply HccTwoLook.keys_qr. Qed.
Lemma b_keys : wkeys (rqs (xone O2)) = seq 0 N. Proof. apply HccXLook.keys_qw. Qed.

(** *** No conflict of any kind (IV911 to IV913) *)
Theorem two_wf : TWF J T.
Proof.
  destruct s_parts as (aa & Pa). split; [exact (proj1 (first_quiet K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx HS rp t Rn En v1 Vw1))|].
  split; [exact (proj1 (state_quiet K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx e s_run s_env aa n Pa v2 Vw2 true))|].
  split; [apply relays_once|apply forwards_once].
Qed.
Lemma no_hop : ~ HopConf J T.
Proof.
  destruct s_parts as (aa & Pa). intros [(Q & _)|(Q & _)].
  - exact (proj2 (first_quiet K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx HS rp t Rn En v1 Vw1) Q).
  - exact (proj2 (state_quiet K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx e s_run s_env aa n Pa v2 Vw2 true) Q).
Qed.
Lemma conv_q kA kB x y : In (kA, kB) (fq T) -> In x (XOne.r (rqs (xone O1))) -> rk x = Some kA -> In y (XOne.w (rqs (xone O2))) -> wk y = Some kB -> lift v1of v1of fwd1 (rv x) (wv y).
Proof.
  intros I X Kx Y Ky. apply forwards_in in I. destruct (w_b y Y) as (k & _ & Ky' & ->). rewrite Ky in Ky'. injection Ky' as <-. destruct (r_a x X) as [(i & L & Kx' & ->)| -> ]; [|apply fwd_none_l].
  rewrite Kx in Kx'. injection Kx' as <-. exact (converted kB kA I L).
Qed.
(** The entry of [relays] for an event. *)
Lemma relay_at k x m s : nth_error lw k = Some (x, Some m) -> In ((0, k), s) (fr T) -> s = Relayed (0, m).
Proof. intros Ep I. apply relays_in in I as (k1 & x1 & o & Q & Ep1 & ->). injection Q as <-. rewrite Ep in Ep1. injection Ep1 as _ <-. reflexivity. Qed.
Theorem two_calm : ~ TConflict J T.
Proof.
  intros [Q|[Q|[Q|[Q|[Q|[Q|[Q|Q]]]]]]].
  - exact (no_hop Q).
  - destruct Q as (kA & kB & x & y & I & X & Kx & Y & Ky & No & _). exact (No (conv_q kA kB x y I X Kx Y Ky)).
  - destruct Q as (y & i & x & Y & I & X & Sx & No). destruct (w_a y Y) as (k & x1 & m & Ep & ->). pose proof (relay_at k x1 m _ Ep I) as Q. injection Q as ->. destruct (r_b x X) as (k2 & r & _ & _ & Sx' & Vx). rewrite Sx in Sx'. injection Sx' as <-.
    apply No. rewrite Vx. exact (converted_back k x1 m Ep).
  - destruct Q as (_ & y & i & x & kA & kB & Y & Ky & I & X & Sx & Kx & No). destruct (w_a y Y) as (k & x1 & m & Ep & ->). pose proof (relay_at k x1 m _ Ep I) as Q. injection Q as ->. destruct (r_b x X) as (k2 & r & Er & Kx' & Sx' & _). rewrite Sx in Sx'. injection Sx' as <-.
    cbn [wk] in Ky. apply No. apply forwards_in. destruct (s_from k x1 m Ep) as [(r1 & g & q & w0 & lin & Er1 & _ & Ei & _) _]. rewrite Er in Er1. injection Er1 as <-. congruence.
  - destruct Q as (_ & y & i & Y & I & No). destruct (w_a y Y) as (k & x1 & m & Ep & ->). pose proof (relay_at k x1 m _ Ep I) as Q. injection Q as ->. apply No. destruct (s_from k x1 m Ep) as [(r1 & _ & _ & _ & _ & Er1 & _) _]. exact (r_b_there m r1 Er1).
  - destruct Q as (kA & kB & I & [(_ & No)|(_ & No)]); apply forwards_in in I; apply No.
    + change (In kB (wkeys (rqs (xone O2)))). rewrite b_keys. apply in_seq. pose proof (nth_lt _ _ _ I) as L. rewrite att_len in L. lia.
    + change (In kA (rkeys (rqs (xone O1)))). rewrite a_keys. apply HccTwoLook.reqs_in. rewrite tk_len. exact (sf_read _ _ (sent_for kB kA I)).
  - destruct Q as (_ & _ & kB & I & No & _). change (In kB (wkeys (rqs (xone O2)))) in I. rewrite b_keys in I. apply in_seq in I. destruct (nth_some (n_att n) kB ltac:(rewrite att_len; lia)) as (kA & E). apply No. apply in_map_iff. exists (kA, kB). split; [reflexivity|apply forwards_in; exact E].
  - destruct Q as (y & y' & i & Y & Y' & Ne & I & I'). destruct (w_a y Y) as (k & x1 & m & Ep & ->). destruct (w_a y' Y') as (k' & x1' & m' & Ep' & ->). pose proof (relay_at k x1 m _ Ep I) as Q. pose proof (relay_at k' x1' m' _ Ep' I') as Q'. rewrite Q in Q'. injection Q' as <-. cbn [wi] in Ne.
    destruct (Nat.lt_trichotomy k k') as [L|[ -> |L]]; [pose proof (HapNums.apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ s_num Ep Ep' L); lia|congruence|pose proof (HapNums.apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ s_num Ep' Ep L); lia].
Qed.

(** *** And at rest only *)
Theorem two_only : TSafe J T -> Settled2 t.
Proof.
  intros Sf. destruct (tsafe_hops J T Sf) as (S1 & S2). destruct Sf as (_ & _ & (_ & _ & _ & _ & _ & Fw & _)). destruct s_parts as (aa & Pa).
  change (HSafe O1) in S1. change (HSafe O2) in S2.
  pose proof (ft_len _ _ _ _ _ _ _ o1_fits) as Le. destruct (front_only _ _ _ _ _ _ _ Le S1) as (Np & Ln & An). rewrite tk_len, (ws_len K cap) in Ln. rewrite (ws_len K cap) in An.
  assert (St : Settled e) by (exact (state_only K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx e s_run s_env aa n Pa v2 S2)).
  assert (E1 : forall i, In i (seq 0 Dn) <-> In i (n_att n)).
  { intros i. rewrite in_seq. split.
    - intros L. destruct (Fw i) as [(k & I)|(y & Y & _ & I & _)].
      + change (In i (rkeys (rqs (xone O1)))). rewrite a_keys. apply HccTwoLook.reqs_in. rewrite tk_len. left. lia.
      + apply forwards_in in I. exact (nth_error_In _ _ I).
      + destruct (w_a y Y) as (k & x & m & Ep & ->). discriminate (relay_at k x m _ Ep I).
    - intros I. apply In_nth_error in I as (k & I). destruct (sf_read _ _ (sent_for k i I)) as [L|(_ & Q)]; [lia|destruct (Q Np)]. }
  assert (Nd : NoDup (n_att n)) by (apply sorted_nodup; exact (proj1 (proj2 (forwarded _ _ _ _ _ _ _ _ s_num)))).
  assert (Dq : Dn = N).
  { rewrite <- att_len. rewrite <- (length_seq Dn 0) at 1. apply Nat.le_antisymm; apply NoDup_incl_length; try exact Nd; try apply seq_NoDup; intros i I; apply E1; exact I. }
  split; [exact St|]. split; [congruence|]. intros k L. apply fin_is. apply An. congruence.
Qed.

(** *** At rest (IV914, IV915) *)
Hypothesis St : Settled2 t.
Lemma all_whole k x : nth_error log k = Some x -> hx_eom (snd x) = true.
Proof.
  destruct s_parts as (aa & Pa). intros Ex. destruct St as (S1 & _). exact (proj1 (proj1 (proj2 (proj2 (state_settled K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx e s_run s_env aa n Pa S1))) k x Ex)).
Qed.
Lemma att_low i : In i (n_att n) -> i < Dn.
Proof. intros I. apply In_nth_error in I as (k & Ei). destruct (sent_for k i Ei) as [_ (x & _ & Ex & _) Wh _]. exact (Wh x Ex (all_whole k x Ex)). Qed.
Lemma rest_done : Dn = N.
Proof.
  destruct St as (_ & Bg & _). pose proof (ft_len _ _ _ _ _ _ _ o1_fits) as Le. rewrite tk_len, (ws_len K cap), Bg in Le. apply Nat.le_antisymm; [exact Le|]. rewrite <- att_len, <- (length_seq Dn 0). apply NoDup_incl_length.
  - apply sorted_nodup. exact (proj1 (proj2 (forwarded _ _ _ _ _ _ _ _ s_num))).
  - intros i I. apply in_seq. pose proof (att_low i I). lia.
Qed.
Lemma att_all : n_att n = seq 0 N.
Proof.
  destruct (forwarded _ _ _ _ _ _ _ _ s_num) as (_ & So & _). rewrite <- att_len. apply sorted_all; [exact So|]. apply Forall_forall. intros i I. pose proof (att_low i I) as L. rewrite rest_done in L. rewrite att_len. lia.
Qed.
Lemma att_self k : k < N -> nth_error (n_att n) k = Some k.
Proof. intros L. rewrite att_all, (nth_error_nth' (seq 0 N) 0) by (rewrite length_seq; exact L). rewrite List.seq_nth by exact L. reflexivity. Qed.
Lemma first_rests : Settled1 K qs us t.
Proof. pose proof rest_done as D. destruct St as (_ & Bg & F). split; [congruence|]. rewrite Bg. exact F. Qed.
Lemma no_taking : taking K f = None.
Proof. pose proof rest_done as D. destruct St as (_ & Bg & F). apply (HccTwoLook.no_part _ _ _ _ _ _ _ o1_fits). rewrite tk_len, D, <- Bg. symmetry. exact (ws_len K cap qs us t). Qed.
Theorem two_complete : TComplete J T.
Proof.
  destruct s_parts as (aa & Pa). pose proof rest_done as D. destruct St as (S1 & Bg & Fa).
  split; [exact (proj2 (proj2 (first_rest K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx HS rp t Rn En v1 Vw1 first_rests)))|].
  split; [exact (proj2 (proj2 (state_safe K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx e s_run s_env aa n Pa v2 Vw2 S1)))|].
  do 2 (split; [reflexivity|]). split; [|split; [|split]].
  - intros y Y. destruct (w_a y Y) as (k & x & m & Ep & ->). exists (Relayed (0, m)). apply relays_in. exists k, x, (Some m). auto.
  - intros kA I. change (In kA (rkeys (rqs (xone O1)))) in I. rewrite a_keys in I. apply HccTwoLook.reqs_in in I. rewrite tk_len, no_taking in I. left. exists kA. apply forwards_in. apply att_self. destruct I as [I|(_ & Q)]; [lia|congruence].
  - intros (kA & kB & x & y & I & X & Kx & Y & Ky & No & _). exact (No (conv_q kA kB x y I X Kx Y Ky)).
  - intros x X Fx i Sx. destruct (r_b x X) as (m & r & Er & Kx & Sx' & Vx). rewrite Sx in Sx'. injection Sx' as ->. left. rewrite final_same, Vx in Fx.
    destruct (got_views K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx e s_run s_env aa n Pa v2 Vw2 m r Er) as (_ & _ & _ & Fr). rewrite Fr in Fx.
    assert (L : ev_no r < N) by (eapply low_read; [exact Pa|exact (nth_error_In _ _ Er)]). destruct (Fa _ L) as (x1 & I1 & F1 & K1). apply (HccTwoLook.in_read _ _ _ _ _ _ _ o1_fits) in I1. apply In_nth_error in I1 as (k & I1).
    apply evs_nth in I1 as ([m1|] & Ep); [|destruct (e2_src _ _ _ _ _ _ _ En x1 (nth_error_In _ _ Ep))]. destruct (s_from k x1 m1 Ep) as [(r1 & g & q & w0 & lin & Er1 & Fr1 & Ei & Eg & _) _]. rewrite (att_self _ (nth_lt _ _ _ Eg)) in Ei. injection Ei as Ei.
    assert (m1 = m) as ->.
    { destruct (Nat.lt_trichotomy m1 m) as [Q|[Q|Q]]; [exfalso|exact Q|exfalso]; [exact (HccXLook.fin_once _ _ _ _ _ _ _ o2_fits m1 m r1 r Er1 Er ltac:(congruence) ltac:(congruence) Q)|exact (HccXLook.fin_once _ _ _ _ _ _ _ o2_fits m m1 r r1 Er Er1 Fx ltac:(congruence) Q)]. }
    assert (Ek : nth_error (evs lw) k = Some x1) by (apply evs_nth; eauto).
    exists (Wr (0, k) (Some (ev_no x1)) (v_ans v1 k)). split; [|apply relays_in; exists k, x1, (Some m); auto]. change (In (Wr (0, k) (Some (ev_no x1)) (v_ans v1 k)) (XOne.w (rsp (xone O1)))). apply wrote. exists k. eexists. split; [apply HccTwoLook.bw_r; exists x1; split; [exact Ek|reflexivity]|reflexivity].
Qed.
End VIEWS.
End STATE.

(** ** The theorems *)
(** IV913: in each state of the domain the observation of the two hops is
    well formed and has no conflict: not in a hop, not in a conversion, not
    in the association. *)
Theorem two_quiet t v1 v2 : TRun t -> Env2 t -> Views1 K cx qs us t v1 -> HccXSeen.Views K cx K0 (t_e K t) v2 -> TWF J (seen_two K K0 qs us t v1 v2) /\ ~ TConflict J (seen_two K K0 qs us t v1 v2).
Proof. intros Rn En V1 V2. split; [exact (two_wf t Rn En v1 v2 V1 V2)|exact (two_calm t Rn En v1 v2 V1 V2)]. Qed.
Corollary two_never_viol t v1 v2 : TRun t -> Env2 t -> Views1 K cx qs us t v1 -> HccXSeen.Views K cx K0 (t_e K t) v2 -> ~ TViol J (seen_two K K0 qs us t v1 v2).
Proof. intros Rn En V1 V2 (_ & Q). exact (two_calm t Rn En v1 v2 V1 V2 Q). Qed.
(** IV915 *)
Theorem two_safe t v1 v2 : TRun t -> Env2 t -> Views1 K cx qs us t v1 -> HccXSeen.Views K cx K0 (t_e K t) v2 -> Settled2 t -> TSafe J (seen_two K K0 qs us t v1 v2).
Proof. intros Rn En V1 V2 St. destruct (two_quiet t v1 v2 Rn En V1 V2) as (A & Q). split; [exact A|]. split; [exact Q|exact (two_complete t Rn En v1 v2 V1 V2 St)]. Qed.
(** The verdict is [TSafe] in no other state. *)
Theorem two_safe_iff t v1 v2 : TRun t -> Env2 t -> Views1 K cx qs us t v1 -> HccXSeen.Views K cx K0 (t_e K t) v2 -> (TSafe J (seen_two K K0 qs us t v1 v2) <-> Settled2 t).
Proof. intros Rn En V1 V2. split; [exact (two_only t Rn En v1 v2 V1)|exact (two_safe t v1 v2 Rn En V1 V2)]. Qed.
Corollary two_hop_verdicts t v1 v2 : TRun t -> Env2 t -> Views1 K cx qs us t v1 -> HccXSeen.Views K cx K0 (t_e K t) v2 ->
  (Settled2 t -> TSafe J (seen_two K K0 qs us t v1 v2)) /\ (~ Settled2 t -> TGap J (seen_two K K0 qs us t v1 v2)).
Proof.
  intros Rn En V1 V2. split; [exact (two_safe t v1 v2 Rn En V1 V2)|]. intros Ns. destruct (two_quiet t v1 v2 Rn En V1 V2) as (A & Q). split; [exact A|]. split; [exact Q|].
  intros Cm. apply Ns, (two_safe_iff t v1 v2 Rn En V1 V2). split; [exact A|]. split; assumption.
Qed.
(** IV904, IV910: HAProxy's records, from one execution.  Each message is
    entered once, with the request that it was made from; each response to
    the client once, with the response of nginx that it was made from, which
    nginx gave for the message that was made from the same request
    ([HccWhose.whose]); no response of nginx is given twice. *)
Theorem proxy_evidence t : TRun t -> Env2 t ->
  (forall kB, kB < length (hlog K (t_e K t)) -> exists kA, forall i, In (i, kB) (forwards (t_n K t)) <-> i = kA) /\
  (forall kA kB, In (kA, kB) (forwards (t_n K t)) -> Sent_for t kB kA) /\
  (forall kA kA' kB kB', In (kA, kB) (forwards (t_n K t)) -> In (kA', kB') (forwards (t_n K t)) -> (kA < kA' <-> kB < kB')) /\
  (forall i s, In (i, s) (relays (l_W (h_l K (t_e K t)))) -> exists p x m k, i = (0, p) /\ s = Relayed (0, m) /\ nth_error (l_W (h_l K (t_e K t))) p = Some (x, Some m) /\ In (ev_no x, k) (forwards (t_n K t)) /\
     Forwarded K qs (gof K (t_e K t)) (t_n K t) (ev_no x) k /\ GeneratedFor K K0 qs (gof K (t_e K t)) m k /\ DeliveredFor K (gof K (t_e K t)) x m (ev_no x)) /\
  (forall i i' s, In (i, s) (relays (l_W (h_l K (t_e K t)))) -> In (i', s) (relays (l_W (h_l K (t_e K t)))) -> i = i').
Proof.
  intros Rn En. pose proof (s_num t Rn) as Nl. pose proof (att_len t Rn) as La. destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (_ & So & _).
  assert (Rel : forall i s, In (i, s) (relays (l_W (h_l K (t_e K t)))) -> exists p x m, i = (0, p) /\ s = Relayed (0, m) /\ nth_error (l_W (h_l K (t_e K t))) p = Some (x, Some m)).
  { intros i s I. apply relays_in in I as (p & x & [m|] & -> & Ep & ->); [eauto 8|destruct (e2_src _ _ _ _ _ _ _ En x (nth_error_In _ _ Ep))]. }
  split; [|split; [|split; [|split]]].
  - intros kB L. destruct (nth_some (n_att (t_n K t)) kB ltac:(lia)) as (kA & E). exists kA. intros i. rewrite forwards_in, E. split; [congruence|intros ->; reflexivity].
  - intros kA kB I. apply forwards_in in I. exact (sent_for t Rn En kB kA I).
  - intros kA kA' kB kB' I I'. apply forwards_in in I. apply forwards_in in I'.
    assert (M : forall a b x y, nth_error (n_att (t_n K t)) a = Some x -> nth_error (n_att (t_n K t)) b = Some y -> a < b -> x < y).
    { clear - So. induction So as [|z l S IH F]; intros [|a] [|b] x y X Y L; try discriminate X; try discriminate Y; try lia; cbn in X, Y; [injection X as <-; rewrite Forall_forall in F; exact (F y (nth_error_In _ _ Y))|exact (IH a b x y X Y ltac:(lia))]. }
    destruct (Nat.lt_trichotomy kB kB') as [L|[ -> |L]]; [pose proof (M _ _ _ _ I I' L); lia|assert (kA = kA') by congruence; lia|pose proof (M _ _ _ _ I' I L); lia].
  - intros i s I. destruct (Rel i s I) as (p & x & m & -> & -> & Ep). pose proof (e2_env _ _ _ _ _ _ _ En) as Ev.
    destruct (whose K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects B K0 IRm BRm BRi CRm Xf CS qs us (gof K (t_e K t)) (t_n K t) p x m (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (s_run t Rn))) Nl (en_scene _ _ _ _ _ _ _ Ev) Ep) as (k & A1 & A2 & A3).
    exists p, x, m, k. do 3 (split; [auto|]). split; [apply forwards_in; exact (proj1 A1)|auto].
  - intros i i' s I I'. destruct (Rel i s I) as (p & x & m & -> & Q & Ep). destruct (Rel i' s I') as (p' & x' & m' & -> & Q' & Ep'). rewrite Q in Q'. injection Q' as <-.
    destruct (Nat.lt_trichotomy p p') as [L|[ -> |L]]; [pose proof (HapNums.apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nl Ep Ep' L); lia|reflexivity|pose proof (HapNums.apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nl Ep' Ep L); lia].
Qed.
(** The views exist, so the statements are not about nothing. *)
Theorem two_views t : TRun t -> Env2 t -> exists v1 v2, Views1 K cx qs us t v1 /\ HccXSeen.Views K cx K0 (t_e K t) v2.
Proof.
  intros Rn En. assert (X1 : exists v1, Views1 K cx qs us t v1) by (eapply first_views; eassumption). assert (X2 : exists v2, HccXSeen.Views K cx K0 (t_e K t) v2) by (eapply views_there; try eassumption; [exact (s_run t Rn)|exact (s_env t En)]).
  destruct X1 as (v1 & X1), X2 as (v2 & X2). eauto.
Qed.
(** A state at rest is reached: from any run of the three programs whose
    second hop is [Settled], where the client began as many requests as there
    are messages and HAProxy wrote it a final response for each, the client
    can read them all. *)
Theorem rest_reached e : Run e -> Env K cap B qs us cx e -> (forall x, ~ In (x, None) (l_W (h_l K e))) -> Forall (fun u : bytes => u <> []) us ->
  Settled e -> HapFwdObs.begun (length (h_c K e)) (map ser qs ++ us) = length (hlog K e) -> (forall k, k < length (hlog K e) -> exists x, In x (evs (l_W (h_l K e))) /\ ev_fin x = true /\ ev_no x = k) ->
  exists t, t_e K t = e /\ TRun t /\ Env2 t /\ Settled2 t /\ c_evs (t_k K t) = evs (l_W (h_l K e)).
Proof.
  intros Re Ee Sr Us Se Bg Fa. destruct (run_beside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rp qs e Re) as (n & R1). assert (E1 : Env2 (T2 K e n cli0)) by (split; assumption).
  destruct (catch_up K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx HS rp (T2 K e n cli0) R1 E1 eq_refl) as (k & R2 & Ek).
  exists (T2 K e n k). split; [reflexivity|]. split; [exact R2|]. split; [split; assumption|]. split; [|exact Ek]. split; [exact Se|]. split; [exact Bg|]. cbn [t_k t_e]. rewrite Ek. exact Fa.
Qed.
End GEN.
