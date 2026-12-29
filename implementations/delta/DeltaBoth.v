(** * IV-XII-A, IV948 and IV949 (file DeltaBoth): the two connections of one
      run together

    [DeltaDown] has an execution of HF-X for the connection of the client
    and HAProxy, [DeltaUp] one for that of HAProxy and nginx.  Here both are
    had for one run ([Pair]), and the association between them.

    - [linked]: the [p]-th response of the first execution comes from the
      [m]-th of the second, and their requests are the request and the
      message forwarded for it.  Which [m], and which message, is taken
      from the run ([l_W], [n_att]), not from a comparison of the two
      executions;
    - [declared_actual]: for a final response the origin so declared is the
      one that steps of HAProxy and the stream object make it have, at
      reachable states ([DeltaWhose.origin_right]);
    - [two_on]: when the programs run on, both executions go on, each from
      what it was, and every association stays;
    - [two_fork]: so do different futures of one state;
    - [read_pairs]: for each number of responses that the client reads from
      here on there is such a future, all from one pair.

    The two executions are two: HF-X has no event that lies on both
    connections, and nothing is said of the order between events of the one
    and of the other.  No verdict of IV-X or of SD is used.  No axiom. *)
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
From IVLife Require Import RespEvents HccClient HccInterim.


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
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp).
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must).
Hypotheses (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).
Local Abbreviation Up t := (Rel K qs cd su t).
Local Abbreviation Dn t := (DRel K B qs ck sd t).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation Fwd t := (HccWhose.Forwarded K qs (gof K (t_e K t)) (t_n K t)).

(** HAProxy is the server of the first connection ([sd]) and the client of
    the second ([cd]). *)
Record Pair (t : two_st K) (gd gu : list gev) : Prop := mkPair { pr_down : Dn t gd; pr_up : Up t gu }.

(** The [p]-th response of [gd] and the [m]-th of [gu]: the text of the one
    is what HAProxy wrote as event [p], of the other what nginx generated as
    event [m], and request and message are associated by HAProxy. *)
Definition Link (t : two_st K) (gd gu : list gev) (p m : nat) (fin : bool) : Prop := exists rd ru x te,
  nth_error (gens (erase gd)) p = Some rd /\ nth_error (gens (erase gu)) m = Some ru /\
  nth_error (l_W (h_l K (t_e K t))) p = Some (x, Some m) /\ nth_error (x_e (h_n K (t_e K t))) m = Some te /\ ev_fin x = fin /\ t_fin te = fin /\
  ri_group rd = ev_no x /\ ri_text rd = at_place (p_out (hp t)) (ev_at x) /\ ri_group ru = t_no te /\ ri_text ru = t_txt te /\ Fwd t (ri_group rd) (ri_group ru).
Theorem linked t gd gu p x m : TRun t -> Env2 t -> Pair t gd gu -> nth_error (l_W (h_l K (t_e K t))) p = Some (x, Some m) -> Link t gd gu p m (ev_fin x).
Proof.
  intros R E [Pd Pu] Ep.
  assert (Sd : map (fun r => (ri_group r, ri_text r)) (gens (erase gd)) = map (fun x => (ev_no x, at_place (p_out (hp t)) (ev_at x))) (evs (l_W (h_l K (t_e K t))))).
  { edestruct down_shows as (b & y & z & _ & _ & _ & _ & _ & _ & G & _); [..|exact G]; eassumption. }
  assert (Su : map (fun r => (ri_group r, ri_text r)) (gens (erase gu)) = map (fun te => (t_no te, t_txt te)) (x_e (h_n K (t_e K t)))).
  { edestruct up_shows as (b & y & z & _ & _ & _ & _ & _ & _ & G & _); [..|exact G]; eassumption. }
  destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (DeltaTexts.t_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t R)) as (Od & _).
  pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t R) as Nl.
  destruct (whose K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects B K0 IRm BRm BRi CRm Xf CS qs [] (gof K (t_e K t)) (t_n K t) p x m Od Nl (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E)) Ep) as (k & Fw & (te & Em & Nk & _) & (_ & te' & r & Em' & _ & Fi & _)).
  rewrite Em in Em'. injection Em' as <-.
  assert (Ex : nth_error (evs (l_W (h_l K (t_e K t)))) p = Some x) by (apply evs_nth; eauto).
  apply (map_nth_error (fun x => (ev_no x, at_place (p_out (hp t)) (ev_at x)))) in Ex. rewrite <- Sd, nth_error_map in Ex. destruct (nth_error (gens (erase gd)) p) as [rd|] eqn:Er; [|discriminate Ex]. injection Ex as D1 D2.
  pose proof (map_nth_error (fun te => (t_no te, t_txt te)) _ _ Em) as Eu. change (g_e K (gof K (t_e K t))) with (x_e (h_n K (t_e K t))) in Eu. rewrite <- Su, nth_error_map in Eu. destruct (nth_error (gens (erase gu)) m) as [ru|] eqn:Eq; [|discriminate Eu]. injection Eu as U1 U2.
  exists rd, ru, x, te. do 4 (split; [assumption|]). split; [reflexivity|]. split; [symmetry; exact Fi|]. do 4 (split; [assumption|]). rewrite D1, U1, Nk. exact Fw.
Qed.
(** The origin of it is an actual one: there is a step of HAProxy, from a
    reachable state, that appends just this event and takes it out of the
    stream object at hand, and what was in there had been read into that
    object as event [m].  That this step is one of the run that led to [t]
    is not stated (IV-O430). *)
Theorem declared_actual t p x m : TRun t -> nth_error (l_W (h_l K (t_e K t))) p = Some (x, Some m) -> ev_fin x = true ->
  exists s1 l1, Written K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) p x (Some m) s1 l1 /\ exists a, l_W (h_l K (t_e K t)) = l_W l1 ++ a.
Proof.
  intros R Ep Fx. pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t R) as Nl. eapply origin_right; [|exact Ep|exact Fx]. eapply nlog_any. eexists. exact Nl.
Qed.

(** ** Together, along a run *)
Theorem two_start t : TRun t -> Env2 t -> Stays K qs t -> exists gd gu, Pair t gd gu.
Proof.
  intros R E St. assert (A : exists g, Dn t g) by (eapply down_start; eassumption). assert (A' : exists g, Up t g) by (eapply up_start; eassumption). destruct A as (gd & A), A' as (gu & A'). exists gd, gu. split; assumption.
Qed.
Record Both_follow (t t' : two_st K) : Prop := mkBoth { bo_stays : Stays K qs t'; bo_up : Followable K qs t t'; bo_down : DFollowable K B qs t t' }.
Lemma gens_more (g d : list gev) k r : nth_error (gens (erase g)) k = Some r -> nth_error (gens (erase (g ++ d))) k = Some r.
Proof. intros E. rewrite erase_app. unfold gens. rewrite flat_map_app. exact (nth_old _ _ _ _ E). Qed.
Theorem two_on t t' gd gu : TRun t -> Env2 t -> Pair t gd gu -> wait_on t t' -> Both_follow t t' -> exists dd du, Pair t' (gd ++ dd) (gu ++ du) /\
  forall p x m, nth_error (l_W (h_l K (t_e K t))) p = Some (x, Some m) ->
    Link t gd gu p m (ev_fin x) /\ Link t' (gd ++ dd) (gu ++ du) p m (ev_fin x) /\
    exists rd ru, nth_error (gens (erase gd)) p = Some rd /\ nth_error (gens (erase (gd ++ dd))) p = Some rd /\ nth_error (gens (erase gu)) m = Some ru /\ nth_error (gens (erase (gu ++ du))) m = Some ru.
Proof.
  intros R E P W [B1 B2 B3]. pose proof P as [Pd Pu]. assert (A : exists d, Dn t' (gd ++ d)) by (eapply down_on; eassumption). assert (A' : exists d, Up t' (gu ++ d)) by (eapply up_on; eassumption). destruct A as (dd & A), A' as (du & A').
  destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp _ _ R E W) as (R' & E'). exists dd, du. assert (P' : Pair t' (gd ++ dd) (gu ++ du)) by (split; assumption). split; [exact P'|]. intros p x m Ep.
  assert (Ep' : nth_error (l_W (h_l K (t_e K t'))) p = Some (x, Some m)).
  { assert (X : exists b, l_W (h_l K (t_e K t')) = l_W (h_l K (t_e K t)) ++ b) by (eapply events_on; eassumption). destruct X as (b & ->). exact (nth_old _ _ _ _ Ep). }
  pose proof (linked t gd gu p x m R E P Ep) as L. split; [exact L|]. split; [exact (linked t' _ _ p x m R' E' P' Ep')|]. destruct L as (rd & ru & _ & _ & L1 & L2 & _). exists rd, ru. split; [exact L1|]. split; [exact (gens_more _ _ _ _ L1)|]. split; [exact L2|exact (gens_more _ _ _ _ L2)].
Qed.
Corollary two_fork t t1 t2 gd gu : TRun t -> Env2 t -> Pair t gd gu -> wait_on t t1 -> Both_follow t t1 -> wait_on t t2 -> Both_follow t t2 ->
  exists d1 u1 d2 u2, Pair t1 (gd ++ d1) (gu ++ u1) /\ Pair t2 (gd ++ d2) (gu ++ u2).
Proof. intros R E P W1 B1 W2 B2. destruct (two_on _ _ _ _ R E P W1 B1) as (d1 & u1 & A1 & _). destruct (two_on _ _ _ _ R E P W2 B2) as (d2 & u2 & A2 & _). exists d1, u1, d2, u2. auto. Qed.
(** Two final or interim responses that the client was given are two in
    both executions, whatever they say. *)
Theorem two_apart t gd gu p p' x x' m m' : TRun t -> Env2 t -> Pair t gd gu -> nth_error (l_W (h_l K (t_e K t))) p = Some (x, Some m) -> nth_error (l_W (h_l K (t_e K t))) p' = Some (x', Some m') -> p < p' ->
  m < m' /\ Link t gd gu p m (ev_fin x) /\ Link t gd gu p' m' (ev_fin x').
Proof.
  intros R E P Ep Ep' L. split; [|split; eapply linked; eassumption]. exact (HapNums.apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t R) Ep Ep' L).
Qed.

(** ** A client that reads
    From a state where the client has read nothing it can go on to have read
    any number of the responses.  No program moves meanwhile. *)
Lemma skip_place (o : bytes) (s : nat * nat) : fst s <= snd s -> skipn (fst s) o = at_place o s ++ skipn (snd s) o.
Proof. intros L. unfold at_place. rewrite <- (firstn_skipn (snd s - fst s) (skipn (fst s) o)) at 1. rewrite List.skipn_skipn. do 2 f_equal. lia. Qed.
Theorem read_on t : TRun t -> Env2 t -> t_k K t = cli0 -> forall j, j <= length (l_W (h_l K (t_e K t))) -> exists k, wait_on t (T2 K (t_e K t) (t_n K t) k) /\ c_evs k = firstn j (evs (l_W (h_l K (t_e K t)))).
Proof.
  intros R E K0'. set (o := p_out (hp t)).
  assert (W0 : wait_on t (T2 K (t_e K t) (t_n K t) (Cli o []))).
  { eapply W_step; [apply W_here| |destruct E; split; assumption]. pose proof (TRecv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (t_e K t) (t_n K t) cli0 o (ex_intro _ [] (eq_sym (app_nil_r _)))) as X.
    replace (TStep t) with (TStep (T2 K (t_e K t) (t_n K t) cli0)) by (rewrite <- K0'; destruct t; reflexivity). exact X. }
  assert (G : forall j, j <= length (evs (l_W (h_l K (t_e K t)))) -> exists log0, wait_on t (T2 K (t_e K t) (t_n K t) (Cli o log0)) /\ c_evs (Cli o log0) = firstn j (evs (l_W (h_l K (t_e K t))))).
  { induction j as [|j IH]; intros L; [exists []; split; [exact W0|reflexivity]|]. destruct (IH ltac:(lia)) as (log0 & R1 & E1). destruct (nth_some _ j L) as (x & Ex). destruct (ev_from K cap B qs [] cx t E j x Ex) as (m & Ep).
    assert (S0 : exists q r, nth_error qs (ev_no x) = Some q /\ HccClient.Says o x q r /\ ev_fin x = (200 <=? rsp_status r) /\ rsp_trailers r = [] /\ forall v, Views1 K cx qs [] t v -> v_ans v j = client_view (req_method q) (ev_fin x) r) by (eapply HccTwoFirst.said; eassumption).
    destruct S0 as (q & r & Eq & (c0 & Sa) & Fi & _). assert (Pl : HapRelay.Run 0 (map ev_at (evs (l_W (h_l K (t_e K t))))) (length o) /\ RespEvents.Counted (evs (l_W (h_l K (t_e K t))))) by (eapply w_places; eassumption).
    destruct Pl as (Wr & Co). pose proof (run_start _ _ _ _ _ Wr Ex) as Fs. pose proof (run_le _ _ _ Wr (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))) as Le. pose proof (Co _ _ Ex) as Nx.
    assert (Ak : xlen (ev_no x) (map ser qs) < length (h_c K (t_e K t))) by (eapply HccTwoFirst.asked; eassumption).
    exists (log0 ++ [Cr x r]). split; [|unfold c_evs in *; cbn [c_log] in *; rewrite map_app, E1; cbn [map cr_ev]; symmetry; exact (firstn_at _ _ _ Ex)].
    eapply W_step; [exact R1| |destruct E; split; assumption]. apply TTake.
    assert (Hh : c_here (Cli o log0) = ev_no x) by (unfold c_here; rewrite E1; symmetry; exact Nx). assert (Hp : c_pos (Cli o log0) = fst (ev_at x)) by (unfold c_pos; rewrite E1; symmetry; exact Fs).
    replace (Cr x r) with (Cr (Ev (c_here (Cli o log0)) (200 <=? rsp_status r) (c_pos (Cli o log0), length o - length (skipn (snd (ev_at x)) o))) r).
    - eapply CTake; cbv zeta; [rewrite Hh; exact Eq|rewrite Hh; exact Ak|]. rewrite Hp, (skip_place o (ev_at x)) by lia. eapply (Response.Resp_mono rstrict rp (rprofile_le_strict rp)). apply Sa.
    - rewrite Hh, Hp, <- Fi, length_skipn. replace (length o - (length o - snd (ev_at x))) with (snd (ev_at x)) by lia. destruct x as [a b0 (s1 & s2)]. reflexivity. }
  intros j L. destruct (G j ltac:(unfold evs; rewrite length_map; exact L)) as (log0 & A). exists (Cli o log0). exact A.
Qed.
Lemma still_follow t k : Stays K qs t -> Both_follow t (T2 K (t_e K t) (t_n K t) k).
Proof. intros St. split; [exact St|split; cbn; auto; intros; lia|split; cbn; auto; intros; lia]. Qed.
(** All of it at one state. *)
Theorem read_pairs t : TRun t -> Env2 t -> Stays K qs t -> t_k K t = cli0 -> exists gd gu, Pair t gd gu /\ forall j, j <= length (l_W (h_l K (t_e K t))) ->
  exists k dd du, let t' := T2 K (t_e K t) (t_n K t) k in wait_on t t' /\ c_evs k = firstn j (evs (l_W (h_l K (t_e K t)))) /\ Pair t' (gd ++ dd) (gu ++ du) /\ length (reads_in (erase (gd ++ dd))) = j.
Proof.
  intros R E St K0'. assert (P : exists gd gu, Pair t gd gu) by (eapply two_start; eassumption). destruct P as (gd & gu & P). exists gd, gu. split; [exact P|]. intros j L. destruct (read_on t R E K0' j L) as (k & W & Ek).
  pose proof (still_follow t k St) as Bf. assert (X : exists dd du, Pair (T2 K (t_e K t) (t_n K t) k) (gd ++ dd) (gu ++ du) /\ True).
  { edestruct two_on as (dd & du & A & _); [..|exists dd, du; split; [exact A|exact Logic.I]]; eassumption. }
  destruct X as (dd & du & P' & _). exists k, dd, du. cbv zeta. do 3 (split; [assumption|]). destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp _ _ R E W) as (R' & E').
  assert (Sd : map (fun r => (rd_owner r, rd_final r, (rd_from r, rd_to r))) (reads_in (erase (gd ++ dd))) = map (fun e => (ev_no e, ev_fin e, ev_at e)) (c_evs (t_k K (T2 K (t_e K t) (t_n K t) k)))).
  { destruct P' as [Pd _]. edestruct down_shows as (b & y & z & _ & _ & _ & _ & _ & _ & _ & G); [..|exact G]; eassumption. }
  cbn [t_k] in Sd. apply (f_equal (@length _)) in Sd. rewrite !length_map, Ek, length_firstn in Sd. rewrite Sd. unfold evs. rewrite length_map. apply Nat.min_l. exact L.
Qed.
End GEN.
