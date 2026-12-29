(** * IV983 to IV985 (file DeltaFlow): the streaming state and its
      connection to the client

    For each state [s] of [RplyStream.frun], what an execution of HF-X.G on
    the connection between the client and HAProxy has to show, and its
    counts:

    - [begun s]: the response under way is in the execution: all that
      HAProxy made before it was taken by the kernel.  Before that, HF-X.G's
      server cannot begin it (IV-O436);
    - [fcount s]: octets sent, taken, generated, written, arrived;
    - [resp_of]: the response that HAProxy begins, from what [DeltaOpen]
      found;
    - [says_open], [fits_plain], [fits_open]: these counts are possible.

    No axiom. *)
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
From FvHttp Require Import HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow.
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

(** ** The counts *)
Definition cnt (t : two_st K) (g o a : nat) : duo := let n := down_count K B t in Duo (u_sent n) (u_in n) (u_done n) (u_body n) (u_at n) g o a (u_rd n).
Definition begun (s : str) : bool := match st_c K s with Some _ => wr0 (at_t s) <=? st_out K s | None => false end.
Definition made (s : str) : nat := started (wrote (at_t s)) (st_out K s).
Definition fcount (s : str) : duo := cnt (at_t s) (made s + if begun s then 1 else 0) (st_out K s) (st_got K s).

(** ** The response that is begun *)
Definition resp_of (ka : bool) (m : bytes) (h : ohead) (r : nresp) : resp := Resp (hap_rsp ka m (nr_why r) r) (head_text ka h) (length (ngx_body m r)) (negb ka).
Lemma resp_item ka m h r es : value_of m r = whole h (ngx_body m r) -> oh_why h = nr_why r ->
  item es (resp_of ka m h r) (ngx_body m r) = Itm (DeltaDuo.fins es (length es)) true (hap_rsp ka m (nr_why r) r) (hap_text ka (nr_why r) (value_of m r)) (negb ka).
Proof. intros Ev Ew. unfold item, resp_of. cbn [rs_rsp rs_head rs_cl]. f_equal. rewrite <- Ew, Ev, text_split. reflexivity. Qed.

Lemma open_items t a m es : TRun t -> Env2 t -> Ready K t a m -> Wa t es -> forall k it, nth_error es k = Some it -> i_cl it = false.
Proof.
  intros Rn En Rd W k it Ek. destruct (i_cl it) eqn:Cl0; [|reflexivity]. exfalso. destruct (forall2_at _ _ _ W k it Ek) as (x & Ex & (N & F & Tx & q & Eq & Nc & R)). destruct (ev_fin x) eqn:Fx; [|destruct R as (_ & _ & R); congruence].
  destruct R as (r & ka & Ok & Et & _ & Ec). rewrite Cl0 in Ec. symmetry in Ec. apply negb_true_iff in Ec. subst ka. destruct (ev_from K cap B qs [] cx t En k x Ex) as (m0 & Ep).
  assert (Dl : Delivered K qs t x m0) by (eapply delivered; eassumption). destruct Dl as [(r1 & g & q1 & w0 & lin & _ & _ & _ & _ & Eq1 & _ & _ & _ & _ & _ & Y) _]. rewrite Fx in Y. rewrite Eq in Eq1. injection Eq1 as <-. destruct Y as (r0 & ka0 & Ok0 & _ & _ & _ & _ & U1 & U2).
  assert (Nl : nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K (t_e K t)) (h_l K (t_e K t)) (t_n K t)) by (eapply nlog_t; eassumption).
  destruct (DeltaLife.shut_last _ _ _ _ _ _ _ _ Nl k x m0 Ep Fx) as [(r2 & why & Rd2 & Rs2 & To2)|(Sh & _)].
  - change (Read_as (hp t) (l_R (h_l K (t_e K t))) m0 r2) in Rd2. rewrite (U1 _ Rd2), (U2 _ Rs2) in To2. rewrite Tx in Et. change (at_place (p_out (hp t)) (ev_at x) = hap_text true (nr_why r0) (value_of (req_method q) r0)) in To2. rewrite Et in To2.
    pose proof (hap_item false _ _ r Ok (no_why _ Ok) Nc) as I1. pose proof (hap_item true _ _ r0 Ok0 (no_why _ Ok0) Nc) as I2. rewrite <- To2 in I2. destruct (rsp_same _ _ _ _ _ _ I1 I2 eq_refl) as (_ & _ & Ff & _). cbn [hap_rsp rsp_fields] in Ff. pose proof (HccLife.put_persistent false (req_method q) r Ok) as Y1. pose proof (HccLife.put_persistent true (req_method q) r0 Ok0) as Y2. congruence.
  - destruct Rd as [_ _ _ (_ & F1 & F2) _ _]. destruct Sh as [(X & _)|(X & _)]; congruence.
Qed.
Lemma fins_wrote t es : TRun t -> Env2 t -> Wa t es -> DeltaDuo.fins es (length es) = length (finals (wrote t)).
Proof. intros Rn En W. rewrite (ditems_fins _ _ _ _ (length es) W). assert (L : length es = length (wrote t)) by (eapply des_len; eassumption). rewrite L, firstn_all. reflexivity. Qed.
Theorem says_open t a m h q r te ka es : TRun t -> Env2 t -> Ready K t a m -> Opened K B qs t m h q r te -> Wa t es -> DeltaDuo.Says rqs (es ++ [item es (resp_of ka m h r) (ngx_body m r)]).
Proof.
  intros Rn En Rd [_ (O1 & O2 & O3) O4 _ (O5 & O6) _ _] W. assert (S0 : DeltaDuo.Says rqs es) by (eapply says_d; eassumption). rewrite (resp_item _ _ _ _ _ O5 O6). intros j it Ej. destruct (nth_snoc _ _ _ _ Ej) as [X|(-> & ->)].
  - destruct (S0 j it X) as (A1 & A2 & A3 & _). rewrite DeltaDuo.fins_app by (pose proof (nth_lt _ _ _ X); lia). do 3 (split; [assumption|]). rewrite (open_items t a m es Rn En Rd W j it X). discriminate.
  - cbn [i_no i_fin i_txt i_rsp i_cl]. rewrite DeltaDuo.fins_app by lia. split; [reflexivity|]. split; [|split].
    + exists (q, ser q). rewrite (fins_wrote t es Rn En W). split; [exact (map_nth_error (fun q => (q, ser q)) _ _ O1)|]. cbn [fst]. rewrite O2. replace (go (negb ka)) with (go_on ka) by (destruct ka; reflexivity). apply hap_item; [exact O4|exact (no_why _ O4)|exact O3].
    + cbn [hap_rsp rsp_status]. pose proof (no_code _ O4). lia.
    + intros _. rewrite length_app. cbn. lia.
Qed.

(** ** The counts fit *)
Lemma places_of t : TRun t -> Env2 t -> HapRelay.Run 0 (map ev_at (wrote t)) (wr0 t). Proof. intros R E. eapply places_t; eassumption. Qed.
Lemma started_all t o : TRun t -> Env2 t -> wr0 t <= o -> started (wrote t) o = length (wrote t).
Proof.
  intros R E L. pose proof (places_of t R E) as Pl. pose proof (started_le (wrote t) o) as Q. destruct (Nat.eq_dec (started (wrote t) o) (length (wrote t))) as [|N]; [assumption|exfalso]. destruct (nth_some (wrote t) (started (wrote t) o) ltac:(lia)) as (x & Ex).
  pose proof (started_is _ o _ _ Pl _ x Ex) as X. pose proof (run_from _ _ _ Pl x (nth_error_In _ _ Ex)). pose proof (run_le _ _ _ Pl (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))). lia.
Qed.
Lemma w_started t es j x o : TRun t -> Env2 t -> Wa t es -> nth_error (wrote t) j = Some x -> (j < started (wrote t) o <-> DeltaDuo.W es j <= o).
Proof.
  intros R E W Ex. pose proof (places_of t R E) as Pl. assert (Wi : DeltaDuo.W es j = stop 0 (firstn j (wrote t))) by (eapply dw_is; eassumption). rewrite Wi, <- (run_start _ _ _ _ _ Pl Ex). exact (started_is _ _ _ _ Pl j x Ex).
Qed.
Theorem fits_plain t es o a : TRun t -> Env2 t -> Wa t es -> length (c_got (t_k K t)) <= a <= o -> o <= wr0 t -> DeltaDuo.Fits rqs head_size es (cnt t (started (wrote t) o) o a).
Proof.
  intros R E W La Lo. assert (F : DeltaDuo.Fits rqs head_size es (down_count K B t)) by (eapply fits_d; eassumption). destruct F as [F1 F2 F3 F4 [F5 F5'] _ [F7 F7']]. assert (Le : length es = length (wrote t)) by (eapply des_len; eassumption). assert (Wl : DeltaDuo.W es (length es) = wr0 t) by (eapply dw_all; eassumption).
  pose proof (started_le (wrote t) o) as Lg. split; cbn [cnt down_count u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd] in *; try assumption.
  - split; [lia|]. intros j it Lj Ej. apply (F5' j it); [lia|exact Ej].
  - split.
    + destruct (Nat.eq_dec (started (wrote t) o) (length es)) as [->|N]; [rewrite Wl; lia|]. destruct (nth_some (wrote t) (started (wrote t) o) ltac:(lia)) as (x & Ex). pose proof (w_started t es _ x o R E W Ex). lia.
    + intros j Lj. destruct (nth_some (wrote t) j ltac:(lia)) as (x & Ex). apply (w_started t es _ x o R E W Ex). exact Lj.
  - split; [lia|]. destruct (Nat.le_gt_cases (length (c_log (t_k K t))) (started (wrote t) o)) as [Q|Q]; [exact Q|exfalso]. destruct (nth_some (wrote t) (started (wrote t) o) ltac:(lia)) as (x & Ex). pose proof (proj2 (w_started t es _ x o R E W Ex)) as X.
    pose proof (at_mono (map i_txt es) (started (wrote t) o) _ (Nat.lt_le_incl _ _ Q)). unfold DeltaDuo.W in *. lia.
Qed.
Theorem fits_open t es RR0 c o a : TRun t -> Env2 t -> Wa t es -> length (c_got (t_k K t)) <= a <= o -> wr0 t <= o <= wr0 t + length (rs_head RR0) + length c ->
  length (finals (wrote t)) < u_done (down_count K B t) \/ length (finals (wrote t)) = u_done (down_count K B t) /\ u_body (down_count K B t) = true ->
  DeltaDuo.Fits rqs head_size (es ++ [item es RR0 c]) (cnt t (S (length es)) o a).
Proof.
  intros R E W La Lo Ld. assert (F : DeltaDuo.Fits rqs head_size es (down_count K B t)) by (eapply fits_d; eassumption). destruct F as [F1 F2 F3 F4 [F5 F5'] _ [F7 F7']]. assert (Le : length es = length (wrote t)) by (eapply des_len; eassumption). assert (Wl : DeltaDuo.W es (length es) = wr0 t) by (eapply dw_all; eassumption).
  split; cbn [cnt down_count u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd] in *; try assumption.
  - rewrite es_len. split; [lia|]. intros j it Lj Ej. destruct (nth_snoc _ _ _ _ Ej) as [X|(-> & ->)]; [apply (F5' j it); [pose proof (nth_lt _ _ _ X); lia|exact X]|]. cbn [item i_no]. rewrite (fins_wrote t es R E W). exact Ld.
  - rewrite w_all, Wl. split; [lia|]. intros j Lj. rewrite w_app by lia. unfold DeltaDuo.W in *. pose proof (at_mono (map i_txt es) j (length es) ltac:(lia)). lia.
  - rewrite w_app by lia. lia.
Qed.

(** ** From one state of the run to a later one *)
Lemma later_step t t1 t2 : later t t1 -> TStep t1 t2 -> later t t2. Proof. intros L S. eapply L_step; eassumption. Qed.
Lemma later_tr t t1 t2 : later t t1 -> later t1 t2 -> later t t2. Proof. intros A L. induction L as [|t2 t3 _ IH S]; [exact A|exact (later_step _ _ _ IH S)]. Qed.
Lemma usteps_later p p' : usteps p p' -> later (pl_t K p) (pl_t K p').
Proof. induction 1 as [p|p p' p'' _ IH S]; [apply L_here|]. destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [X| ->]; [exact (later_step _ _ _ IH X)|exact IH]. Qed.
Lemma trun_later t t' : TRun t -> later t t' -> TRun t'. Proof. intros R L. induction L as [|t1 t2 _ IH S]; [exact R|]. exact (TRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IH S). Qed.
Lemma grows_l t t' : TRun t -> later t t' -> grew (p_out (hp t)) (p_out (hp t')) /\ grew (wrote t) (wrote t') /\ grew (c_got (t_k K t)) (c_got (t_k K t')) /\ grew (c_log (t_k K t)) (c_log (t_k K t')).
Proof.
  intros R L. induction L as [|t1 t2 L (A1 & A2 & A3 & A4) S]; [repeat split; apply grew_refl|].
  assert (X : grew (p_out (hp t1)) (p_out (hp t2)) /\ grew (wrote t1) (wrote t2) /\ grew (c_got (t_k K t1)) (c_got (t_k K t2)) /\ grew (c_log (t_k K t1)) (c_log (t_k K t2))) by (eapply step_d; [exact (trun_later _ _ R L)|exact S]). destruct X as (B1 & B2 & B3 & B4).
  repeat split; eapply grew_trans; eassumption.
Qed.
Lemma ditems_on t t' es : TRun t -> Env2 t -> grew (p_out (hp t)) (p_out (hp t')) -> Wa t es -> Forall2 (DItem qs (p_out (hp t'))) (wrote t) es.
Proof.
  intros R E (o & Eo) W. pose proof (places_of t R E) as Pl. unfold Wrote_as in W. apply forall2_nth; [symmetry; exact (Forall2_length W)|]. intros k x Ex. destruct (forall2_fwd _ _ _ W k x Ex) as (it & Ei & D). exists it. split; [exact Ei|]. rewrite Eo. apply ditem_more; [exact D|].
  pose proof (run_le _ _ _ Pl (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))). lia.
Qed.
Lemma wrote_l t t' es : TRun t -> Env2 t -> Env2 t' -> later t t' -> Wa t es -> exists e2, Wa t' (es ++ e2).
Proof.
  intros R E E' L W. assert (W' : exists es', Wa t' es') by (eapply wrote_there; [..|exact (trun_later _ _ R L)|exact E']; eassumption). destruct W' as (es' & W'). destruct (grows_l t t' R L) as (Go & (a & Ea) & _). unfold Wrote_as in W'. rewrite Ea in W'.
  apply Forall2_app_inv_l in W' as (e1 & e2 & _ & F2 & _). exists e2. unfold Wrote_as. rewrite Ea. apply Forall2_app; [exact (ditems_on t t' es R E Go W)|exact F2].
Qed.
(** Nothing that is needed of a step but these: see [SFol]. *)
Theorem cnt_next t t' L sh ce g o a g' o' a' : TRun t -> Env2 t -> Env2 t' -> later t t' -> g <= g' -> o <= o' -> a <= a' -> (sh = true -> g' = g /\ o' = o) -> (ce = true -> a' = a) ->
  (sh = true \/ DeltaDuo.shut L g = true -> u_done (down_count K B t') = u_done (down_count K B t) /\ u_body (down_count K B t') = u_body (down_count K B t)) ->
  (DeltaDuo.shut L (length (c_log (t_k K t))) = true -> length (h_c K (t_e K t')) = length (h_c K (t_e K t))) ->
  (forall it, g < g' -> nth_error L (pred g') = Some it -> i_fin it = false -> i_no it < u_done (down_count K B t') -> u_done (down_count K B t) <= i_no it) ->
  (ce = true -> length (h_c K (t_e K t')) = length (h_c K (t_e K t)) \/ exists j, U rqs j < length (h_c K (t_e K t)) /\ length (h_c K (t_e K t')) <= U rqs (S j)) ->
  Next rqs L sh ce (cnt t g o a) (cnt t' g' o' a').
Proof.
  intros R E E' Lt Lg Lo La Hs Hc F1 F2 F3 F4. destruct (grows_l t t' R Lt) as (_ & _ & _ & G4). apply grew_by in G4.
  assert (Cb : DeltaLead.Before (count_of K B t) (count_of K B t')) by (eapply count_before; eassumption). destruct Cb as (I1 & I2 & I3).
  unfold Next. destruct sh.
  - destruct (Hs eq_refl) as (-> & ->). destruct (F1 (or_introl eq_refl)) as (D1 & D2). split; cbn [cnt down_count count_of u_gen u_rd u_done u_body u_sent u_in u_wr u_ar DeltaLead.n_sent DeltaLead.n_in] in *; auto.
  - split; cbn [cnt down_count count_of u_gen u_rd u_done u_body u_sent u_in u_wr u_ar u_at DeltaLead.n_sent DeltaLead.n_in DeltaLead.n_done DeltaLead.n_body DeltaLead.n_at] in *; auto.
Qed.
End GEN.
