(** * IV892 to IV900: the hop between the client and HAProxy

    [HccTwoSeen.seen_front] is the observation of the hop between the client
    and HAProxy, taken from a state of the joint run.  Here, for each state
    in the domain [Env2]:

    - [delivered]: what each response is that HAProxy wrote: its text is
      what the client's grammar reads as a response to the client request
      whose number the event has, and that request is the one that the
      message was made from, for which nginx gave the response;
    - [speaks]: so HAProxy's octets are those of a writer of responses, and
      [HccClient.client_matches] applies: the client's own reading, by RFC
      9112 and for its own requests, comes to the same events;
    - [front_of]: the lists satisfy [HccTwoLook.Front];
    - [first_never_viol] (IV898): the observation is never [HViol];
    - [first_safe] (IV899): it is [HSafe] once each request that the client
      began was read to its end and has a final response in the client's own
      log ([Settled1], which only compares numbers);
    - [first_views] (IV897): the views exist.

    [Env2] is [HccXSafe.Env] and, for this configuration, that HAProxy made
    no final response itself.  What a client is assumed to do is in
    [HccClient]: it takes a front part of what HAProxy wrote and parses it
    for its own requests in order (the part of IV-O417 that is needed).

    The premise [HeadStops] (IV-O411) is used for a request whose head is
    not complete.  No axiom. *)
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
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen.
From FvHttp Require Import Response XTwo.
From FvHttp Require ReqFwdSp DowngradeAgree HapResp.
From IVLife Require NgxToClient HccClose.

(** ** Small facts *)
Lemma s100_strict m x : Response.Resp rstrict false m (s100 ++ x) (mkResponse (1, 1) 100 [x43; x6f; x6e; x74; x69; x6e; x75; x65] [] [] []) x CKeep.
Proof.
  set (why := [x43; x6f; x6e; x74; x69; x6e; x75; x65]). set (l := s_HTTP11 ++ SP :: [x31; x30; x30] ++ SP :: why).
  assert (E : s100 ++ x = l ++ CR :: LF :: (CRLF_b ++ x)) by reflexivity.
  assert (HL : StatusLine rstrict l (1, 1) 100 why).
  { pose proof (SL_strict rstrict s_HTTP11 [x31; x30; x30] why) as X. apply X; apply matchb_spec; vm_compute; reflexivity. }
  assert (HH : RHead rstrict (s100 ++ x) (1, 1) 100 why [] x).
  { rewrite E. eapply RH_intro; [apply pline_strict; repeat constructor|exact HL|]. exact (DowngradeAgree.ser_fields_sp_ok [] None [] true x eq_refl eq_refl). }
  eapply Rs_intro; [exact HH|reflexivity|apply RB_nobody; [unfold tunnel; cbn; rewrite andb_false_r; reflexivity|unfold no_body; cbn; rewrite orb_true_r; reflexivity]|cbn; right; auto].
Qed.
Lemma prun_text code why fs b x : 200 <= code < 1000 -> reason_ok why = true -> HapResp.prun HapResp.PBefore (resp_text code why fs b ++ x) = HapResp.PDone s_HTTP11 code why (flat_map ReqFwdSp.ser_field_sp fs ++ CRLF_b ++ b ++ x).
Proof. intros Hc Hw. rewrite <- (prun_line code why _ Hc Hw). f_equal. unfold resp_text. rewrite <- ?app_assoc. cbn [app]. repeat (rewrite <- app_assoc; cbn [app]). reflexivity. Qed.
Lemma meth_front r d e : meth_of (shape (front_of r) d e) = HapState.hl_m (hr_line r).
Proof. reflexivity. Qed.
Lemma ser_some q : ser q <> [].
Proof. unfold ser. intros H. apply app_eq_nil in H as (_ & H). discriminate H. Qed.

Lemma client_final m b v : hfinal (client_view m b v) = b. Proof. destruct b; reflexivity. Qed.
Lemma client_full m b v : hfull (client_view m b v) /\ hmeth (client_view m b v).
Proof. destruct b; (split; [repeat split; try discriminate; intros Q; try discriminate Q; discriminate|repeat split; discriminate]). Qed.
Lemma client_mid m why : client_view m false (mkResponse (1, 1) 100 why [] [] []) = mid_view m.
Proof. unfold client_view, bnd_of. cbn [rsp_status rsp_body]. replace (no_body m 100) with true by (unfold no_body; cbn; rewrite orb_true_r; reflexivity). reflexivity. Qed.
Lemma client_same m b v w : Same_rsp v w -> rsp_trailers w = [] -> client_view m b v = client_view m b w.
Proof. intros (V & S & F & B & T) E. specialize (T E). unfold client_view, keeps_open. rewrite V, S, F, B, T, E. reflexivity. Qed.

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

(** ** The domain, and when the hop is at rest *)
Record Env2 (t : two_st K) : Prop := mkEnv2 {
  e2_env : Env K cap B qs us cx (t_e K t);
  (* no response of HAProxy's own (IV-X-E1 leaves them out) *)
  e2_src : forall x, ~ In (x, None) (l_W (h_l K (t_e K t)));
  e2_us : Forall (fun u : bytes => u <> []) us }.
(** The client's requests that were begun were all read, and each has a final
    response in the client's log.  Numbers only. *)
Definition Settled1 (t : two_st K) : Prop :=
  done_count K (s_f K (h_s K (t_e K t))) = c_begun K qs us t /\
  forall k, k < c_begun K qs us t -> exists x, In x (c_evs (t_k K t)) /\ ev_fin x = true /\ ev_no x = k.

Section STATE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (En : Env2 t).
Local Abbreviation e := (t_e K t).
Local Abbreviation n := (t_n K t).
Local Abbreviation f := (s_f K (h_s K e)).
Local Abbreviation w := (cur K f).
Local Abbreviation p := (p_of K (h_s K e)).
Local Abbreviation log := (hlog K e).
Local Abbreviation lw := (l_W (h_l K e)).
Local Abbreviation R2 := (l_R (h_l K e)).
Local Abbreviation ts := (map ser qs).
Local Abbreviation c := (h_c K e).
Local Abbreviation Dn := (done_count K f).
Local Abbreviation bg := (c_begun K qs us t).
Local Abbreviation RE := (c_evs (t_k K t)).

Lemma t_run : Run e. Proof. exact (bs_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (beside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn)). Qed.
Lemma t_num : nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K e) (h_l K e) n.
Proof. exact (bs_num _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (beside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn)). Qed.
Lemma t_own : Reads_own rp qs (length c) (t_k K t). Proof. exact (bs_own _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (beside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn)). Qed.
Lemma t_got : starts (c_got (t_k K t)) (p_out p). Proof. exact (bs_got _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (beside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn)). Qed.
Lemma t_parts : exists aa, Parts K Kq C kf cap B qs e aa n.
Proof.
  destruct (parts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx e t_run (e2_env _ En)) as (aa & n' & [P1 P2 P3 P4 P5 P6 P7 P8 P9 PA]).
  exists aa. split; try assumption. exact t_num.
Qed.
Lemma t_slog : slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K e) (h_l K e).
Proof. destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_run) as ([H1 _ _ _ _ _] & _). exact H1. Qed.
Lemma t_scene : Scene K cap B qs us (gof K e). Proof. exact (en_scene _ _ _ _ _ _ _ (e2_env _ En)). Qed.
Lemma t_wr : exists z, had K B (h_s K e) ++ z = xs ts ++ xs us.
Proof.
  destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_run) as ([_ _ H3 _ _ _] & _). destruct (starts_trans _ _ _ H3 (sc_writes _ _ _ _ _ _ t_scene)) as (z & X). exists z. rewrite xs_app in X. symmetry. exact X.
Qed.
Lemma had_sent : length (had K B (h_s K e)) <= length c.
Proof. destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_run) as ([_ _ (z & H3) _ _ _] & _). cbn [gof g_s g_c] in H3. rewrite H3, length_app. lia. Qed.

(** *** The requests that HAProxy read *)
Lemma done_low : Dn <= length qs.
Proof. destruct t_scene as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. destruct t_wr as (z & Wr). exact (proj1 (proj2 (taken_at K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 t_slog Wr S4 S6))). Qed.
Lemma taken_is : taken K f = map (place ts) (seq 0 Dn) /\ forall k, k < Dn -> snd (place ts k) <= length c.
Proof.
  destruct t_scene as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. destruct t_wr as (z & Wr). destruct (taken_at K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 t_slog Wr S4 S6) as (A & _ & D). split; [exact A|]. intros k L. pose proof (D k L). pose proof had_sent. lia.
Qed.
Lemma taken_len : length (taken K f) = Dn. Proof. rewrite (proj1 taken_is), length_map, length_seq. reflexivity. Qed.
Lemma taken_nth k s : nth_error (taken K f) k = Some s -> k < Dn /\ s = place ts k.
Proof.
  intros Q. pose proof (nth_lt _ _ _ Q) as L. rewrite taken_len in L. split; [exact L|]. rewrite (proj1 taken_is) in Q. rewrite (map_nth_error (place ts) k (seq 0 Dn)) with (d := k) in Q; [congruence|].
  rewrite (nth_error_nth' (seq 0 Dn) 0) by (rewrite length_seq; exact L). rewrite List.seq_nth by exact L. reflexivity.
Qed.
Lemma done_split k : k < Dn <-> k < nreq K f \/ k = nreq K f /\ HapDemux.d_st K w = HapState.MDone.
Proof. unfold done_count, is_done. destruct (HapDemux.d_st K w); split; try (intros [H|(H & Q)]; [lia|first [discriminate Q|lia]]); intros H; try (left; lia). destruct (Nat.eq_dec k (nreq K f)); [right; auto|left; lia]. Qed.
Lemma done_there k : k < Dn -> exists q w0 lin cc, nth_error qs k = Some q /\ nth_error (HapNums.seen K f) k = Some w0 /\ HapDemux.d_st K w0 = HapState.MDone /\ HapDemux.d_line K w0 = Some lin /\ HapHtx.rec_of K w0 = Some cc /\ ser_ok q = true /\ In q qs /\ HapReads.Held q (HapReads.held cc) /\ NamesFrom q (HapReads.held cc).
Proof.
  destruct t_scene as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. destruct t_wr as (z & Wr). intros L. assert (Ls : k < length (HapNums.seen K f)) by (rewrite seen_len; apply done_split in L; lia). destruct (nth_some _ _ Ls) as (w0 & Ew).
  assert (Sd : HapDemux.d_st K w0 = HapState.MDone).
  { apply done_split in L as [L|(-> & Q)]; [exact (kept_done K Kq C kf IO cap B _ _ t_slog k w0 Ew L)|]. rewrite seen_last in Ew. injection Ew as <-. exact Q. }
  destruct (seen_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 t_slog Wr S4 S5 S6 k w0 Ew Sd) as (q & lin & Eq & H & Dt & Fq). pose proof (proj1 (Forall_forall _ _) S1 q (nth_error_In _ _ Eq)) as (Ok & Nc & NT).
  destruct (held_good _ _ _ _ Ok H Fq (HapDemux.d_data K w0)) as (_ & _ & Kp). pose proof (he_line _ _ _ _ H) as Hl. exists q, w0, lin, (rec_now K w0 lin). do 4 (split; [assumption|]). split; [unfold HapHtx.rec_of; rewrite Sd, Hl; reflexivity|]. split; [exact Ok|]. split; [exact (nth_error_In _ _ Eq)|].
  split.
  - split; cbn [HapReads.held rec_now hr_line hr_hdrs hr_data req_method req_target req_version req_fields req_body req_trailers]; [exact (he_m _ _ _ _ H)|exact (he_u _ _ _ _ H)|rewrite (he_v _ _ _ _ H); symmetry; exact (proj1 (proj2 (proj2 (HapForward.ser_parts q Ok))))|exact Dt| |reflexivity].
    + exact Kp.
  - destruct (he_hdrs _ _ _ _ H) as (s & Hi). intros g I. exact (index_names _ _ _ _ Hi g I).
Qed.
Lemma taking_is sp : taking K f = Some sp -> Dn = nreq K f /\ nreq K f < length qs /\ fst sp = fst (place ts Dn) /\ fst sp < snd sp /\ snd sp <= snd (place ts Dn) /\ snd sp <= length c.
Proof.
  destruct t_scene as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. destruct t_wr as (z & Wr). intros T. destruct (taking_at K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 t_slog Wr S4 S6 HS sp T) as (D & q & _ & A1 & A2 & A3 & A4). rewrite D. pose proof had_sent. split; [reflexivity|]. do 4 (split; [assumption|]). lia.
Qed.
Lemma body_there : HapDemux.d_st K w = HapState.MData -> Dn = nreq K f /\ taking K f <> None.
Proof.
  destruct t_scene as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. destruct t_wr as (z & Wr). intros Sd. destruct (now_place K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 t_slog Wr S4 S6) as (q & _ & _ & _ & U).
  specialize (U ltac:(intros k; rewrite Sd; discriminate)). unfold done_count, taking, is_done. rewrite Sd. split; [lia|]. rewrite (proj2 (Nat.ltb_lt _ _) (proj1 U)). discriminate.
Qed.

(** *** What the client has begun *)
Local Abbreviation all := (ts ++ us).
Lemma all_ne : Forall (fun u : bytes => u <> []) all.
Proof. apply Forall_app. split; [rewrite Forall_map; apply Forall_forall; intros q _; apply ser_some|exact (e2_us _ En)]. Qed.
Lemma begun_le (l : list bytes) : forall m, HapFwdObs.begun m l <= length l.
Proof. induction l as [|x l IH]; intros m; cbn; [lia|]. destruct (m =? 0); [lia|]. specialize (IH (m - length x)). lia. Qed.
Lemma begun_all : bg <= length all. Proof. apply begun_le. Qed.
Lemma places_len (l : list bytes) : length (places l) = length l.
Proof. destruct (Nat.lt_trichotomy (length (places l)) (length l)) as [L|[E|L]]; [|exact E|]; exfalso.
  - pose proof (places_nth l (length (places l))) as Q. rewrite (proj2 (nth_error_None _ _) (le_n _)) in Q. destruct (nth_some l _ L) as (x & X). rewrite X in Q. discriminate Q.
  - pose proof (places_nth l (length l)) as Q. rewrite (proj2 (nth_error_None l _) (le_n _)) in Q. destruct (nth_some (places l) _ L) as (x & X). rewrite X in Q. discriminate Q.
Qed.
Local Abbreviation ws := (c_places K qs us t).
Local Abbreviation upto_now s := (fst s, Nat.min (snd s) (length c)).
Lemma ws_len : length ws = bg.
Proof. unfold c_places. rewrite length_firstn, length_map, places_len. pose proof begun_all. lia. Qed.
Lemma ws_at k : k < bg -> nth_error ws k = Some (upto_now (place all k)).
Proof. intros L. unfold c_places. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) L), nth_error_map, places_nth. pose proof begun_all. destruct (nth_some all k ltac:(lia)) as (x & ->). reflexivity. Qed.
Lemma low_begun k : k < length qs -> fst (place ts k) < length c -> k < bg /\ place all k = place ts k.
Proof.
  intros L H. assert (Pf : place all k = place ts k) by (apply HapReads.place_front; rewrite length_map; exact L). split; [|exact Pf]. apply begun_iff; [rewrite length_app, length_map; lia|]. rewrite <- Pf in H. exact H.
Qed.

Lemma ws_seq : H1Joint.Excl ws /\ SMCore.NonEmptyReads ws.
Proof.
  destruct (places_seq all bg all_ne) as (Ex & Ne). assert (Lb : length (firstn bg (places all)) = bg) by (rewrite length_firstn, places_len; pose proof begun_all; lia).
  assert (At : forall k, k < bg -> nth k ws (0, 0) = upto_now (place all k) /\ nth k (firstn bg (places all)) (0, 0) = place all k).
  { intros k L. split; [exact (nth_error_nth _ _ _ (ws_at k L))|]. apply nth_error_nth. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) L), places_nth. pose proof begun_all. destruct (nth_some all k ltac:(lia)) as (x & ->). reflexivity. }
  split.
  - intros i j L Lj. rewrite ws_len in Lj. pose proof (Ex i j L ltac:(rewrite Lb; exact Lj)) as X. rewrite (proj2 (At i ltac:(lia))), (proj2 (At j Lj)) in X. rewrite (proj1 (At i ltac:(lia))), (proj1 (At j Lj)). cbn [fst snd]. lia.
  - intros i L. rewrite ws_len in L. pose proof (Ne i ltac:(rewrite Lb; exact L)) as X. rewrite (proj2 (At i L)) in X. rewrite (proj1 (At i L)). cbn [fst snd]. pose proof begun_all as Bl.
    pose proof (proj1 (begun_iff all (length c) i ltac:(lia)) L) as Y. unfold place in *. cbn [fst snd] in *. lia.
Qed.

(** *** Its responses *)
Record Delivered (x : ev) (m : nat) : Prop := mkDelivered {
  dl_from : exists r g q w0 lin, nth_error R2 m = Some r /\ ev_fin r = ev_fin x /\ nth_error (n_att n) (ev_no r) = Some (ev_no x) /\ nth_error log (ev_no r) = Some g /\ nth_error qs (ev_no x) = Some q /\
    meth_of (snd g) = req_method q /\ bytes_eqb (req_method q) s_CONNECT = false /\ nth_error (HapNums.seen K f) (ev_no x) = Some w0 /\ HapDemux.d_line K w0 = Some lin /\ HapState.hl_m lin = req_method q /\
    if ev_fin x then exists r0 kp, nresp_ok r0 /\ at_place (p_in p) (ev_at r) = ngx_text (req_method q) r0 /\ at_place (p_out p) (ev_at x) = hap_text kp (nr_why r0) (value_of (req_method q) r0) /\
        Read_as p R2 m (value_of (req_method q) r0) /\ Reason_is p R2 m (nr_why r0) /\ (forall r1, Read_as p R2 m r1 -> r1 = value_of (req_method q) r0) /\ (forall why, Reason_is p R2 m why -> why = nr_why r0)
    else at_place (p_in p) (ev_at r) = s100 /\ at_place (p_out p) (ev_at x) = s100;
  dl_here : ev_no x < Dn \/ ev_no x = Dn /\ taking K f <> None }.
Theorem delivered k x m : nth_error lw k = Some (x, Some m) -> Delivered x m.
Proof.
  intros Ep. destruct (relayed_unfinished _ _ _ _ _ _ _ _ _ _ _ t_num Ep) as (r & Er & Fr & Ei & (g & Eg & w0 & Ew & So) & Pu).
  destruct t_parts as (aa0 & Pa). destruct t_scene as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. destruct t_wr as (z & Wr).
  destruct (wire_texts K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 t_slog Wr S4 S5 S6 n t_num S7) as (aa & _ & _ & Each).
  destruct (Each _ _ Eg) as (i & q & o & a & Ei' & Eq & _ & _ & [Co _ Me Nc]). rewrite Ei in Ei'. injection Ei' as <-. rewrite (HapForward.fc_method _ _ Co) in Me, Nc.
  destruct (so_some K w0 _ So) as (lin & Hl & Cs).
  assert (Ml : HapState.hl_m lin = req_method q) by (rewrite <- Me; destruct Cs as [(_ & -> & _)|(_ & D)]; [reflexivity|rewrite (d_shape _ _ D); reflexivity]).
  split.
  - exists r, g, q, w0, lin. do 10 (split; [assumption|]).
    destruct (proj2 (matches K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx e t_run (e2_env _ En) aa0 n Pa) m r Er) as (te & Em & Nn & Fe & Tx).
    rewrite Nn in Eg. pose proof (ans_text K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx e t_run (e2_env _ En) aa0 n Pa m te g Em Eg) as A. rewrite <- Fe, Fr in A.
    destruct (ev_fin x) eqn:Fx.
    + destruct A as (r0 & Ok & Et & _). rewrite Me in Et. rewrite <- Tx in Et. exists r0.
      assert (U1 : forall r1, Read_as p R2 m r1 -> r1 = value_of (req_method q) r0).
      { intros r1 (e1 & q1 & g1 & Er1 & _ & Eg1 & Rd). rewrite Er in Er1. injection Er1 as <-. rewrite Nn in Eg1. assert (g1 = g) as -> by congruence. rewrite Me, Et in Rd. exact (proj2 (proj2 (reads1_same _ _ _ _ _ _ _ _ _ Rd (ngx_reads true _ r0 [] Ok Nc) eq_refl))). }
      assert (U2 : forall why, Reason_is p R2 m why -> why = nr_why r0).
      { intros why (e1 & v1 & c1 & x1 & Er1 & P1). rewrite Er in Er1. injection Er1 as <-. rewrite Et in P1. unfold ngx_text in P1. rewrite <- (app_nil_r (resp_text _ _ _ _)), prun_text in P1; [congruence|pose proof (no_code _ Ok); lia|exact (no_why _ Ok)]. }
      destruct (written_as _ _ _ _ _ _ _ _ _ _ t_num (nth_error_In _ _ Ep) Fx) as (r1 & kp & why & Rd & Oo & Rs & Tp). pose proof (U1 _ Rd) as Q1. pose proof (U2 _ Rs) as Q2. subst r1 why. exists kp. auto 10.
    + rewrite <- Tx in A. split; [exact A|]. unfold Put in Pu. cbn [fst snd] in Pu. rewrite Fx in Pu. destruct Pu as (m1 & why & E1 & (e1 & Er1 & _ & Rd) & Tp). injection E1 as <-. rewrite Er in Er1. injection Er1 as <-. rewrite A in Rd. rewrite Tp. exact (s100_why _ Rd).
  - pose proof (nth_lt _ _ _ Ew) as Ls. rewrite seen_len in Ls. destruct (Nat.eq_dec (ev_no x) (nreq K f)) as [Q|Q]; [|left; apply done_split; lia].
    rewrite Q, seen_last in Ew. injection Ew as <-. destruct Cs as [(Sd & _)|(Sd & _)].
    + destruct (body_there Sd) as (D & T). right. split; [congruence|exact T].
    + left. apply done_split. right. auto.
Qed.
Lemma ev_from k x : nth_error (evs lw) k = Some x -> exists m, nth_error lw k = Some (x, Some m).
Proof. intros Ex. apply evs_nth in Ex as ([m|] & Ex); [eauto|]. destruct (e2_src _ En x (nth_error_In _ _ Ex)). Qed.
(** The text of each event is the text of one response for its request, and
    the view of HAProxy's record is that of this response. *)
Lemma said k x m : nth_error lw k = Some (x, Some m) -> exists q r, nth_error qs (ev_no x) = Some q /\ Says (p_out p) x q r /\ ev_fin x = (200 <=? rsp_status r) /\ rsp_trailers r = [] /\
  forall v, Views1 K cx qs us t v -> v_ans v k = client_view (req_method q) (ev_fin x) r.
Proof.
  intros Ep. destruct (delivered k x m Ep) as [(r & g & q & w0 & lin & Er & Fr & _ & _ & Eq & Me & Nc & Ew & Hl & Ml & Tx) _]. exists q.
  assert (Ha : forall v, Views1 K cx qs us t v -> if ev_fin x then exists r1 kp why, Read_as p R2 m r1 /\ Reason_is p R2 m why /\ at_place (p_out p) (ev_at x) = hap_text kp why r1 /\
      v_ans v k = fin_view (req_method q) (HapRelay.rp_code r1) (plain (put_fields kp r1)) (HapRelay.rp_body r1) (negb (persistent 1 (put_fields kp r1))) else v_ans v k = mid_view (req_method q)).
  { intros v Vw. destruct (v1_ans _ _ _ _ _ _ Vw k x m Ep) as (w1 & lin1 & Ew1 & Hl1 & A). rewrite Ew in Ew1. injection Ew1 as <-. rewrite Hl in Hl1. injection Hl1 as <-. cbv zeta in A. rewrite Ml in A. destruct (ev_fin x); [exact A|exact (proj2 A)]. }
  destruct (ev_fin x).
  - destruct Tx as (r0 & kp & Ok & _ & Tp & _ & _ & U1 & U2). eexists. split; [exact Eq|]. split; [|split; [|split; [|]]].
    + eexists. intros rest. rewrite Tp. exact (HapRespOut.put_client_at kp (req_method q) (nr_why r0) _ (NgxToClient.value_out (req_method q) r0 Ok) (no_why _ Ok) (NgxToClient.value_fits (req_method q) r0 Ok) Nc false rest).
    + cbn [rsp_status value_of HapRelay.rp_code]. symmetry. apply Nat.leb_le. exact (proj1 (no_code _ Ok)).
    + reflexivity.
    + intros v Vw. destruct (Ha v Vw) as (r1 & kp1 & why & Rd & Rs & Tp1 & ->). rewrite (U1 _ Rd) in *. rewrite (U2 _ Rs) in *. rewrite Tp in Tp1. rewrite <- (HccClose.same_ka kp kp1 (req_method q) _ _ _ r0 Ok eq_refl Nc (no_why _ Ok) (no_why _ Ok) Tp1). reflexivity.
  - destruct Tx as (_ & Tp). eexists. split; [exact Eq|]. split; [eexists; intros rest; rewrite Tp; apply s100_strict|]. split; [reflexivity|]. split; [reflexivity|]. intros v Vw. rewrite (Ha v Vw). symmetry. apply client_mid.
Qed.
Lemma w_places : HapRelay.Run 0 (map ev_at (evs lw)) (length (p_out p)) /\ Counted (evs lw).
Proof. split; [|exact (proj1 (proj2 (proj2 (proj2 (read_places _ _ _ _ _ _ _ _ t_num)))))]. destruct (owned _ _ _ _ _ _ _ _ t_num) as (_ & _ & T). exact (ts_runW _ _ _ T). Qed.
Lemma speaks : Speaks qs (p_out p) (evs lw).
Proof.
  split; [exact (proj1 w_places)|exact (proj2 w_places)|]. intros k x q Ex Eq. destruct (ev_from k x Ex) as (m & Ep). destruct (said k x m Ep) as (q1 & r & Eq1 & Sa & Fi & _). rewrite Eq in Eq1. injection Eq1 as <-. eauto.
Qed.
(** The client's own events are a front part of HAProxy's, and the views of
    the two are the same. *)
Theorem client_events : RE = firstn (length RE) (evs lw). Proof. exact (proj1 (client_matches _ _ _ _ _ _ t_own speaks t_got)). Qed.
Lemma client_at k r : nth_error (c_log (t_k K t)) k = Some r -> exists x m q, nth_error lw k = Some (x, Some m) /\ cr_ev r = x /\ nth_error qs (ev_no x) = Some q /\
  forall v, Views1 K cx qs us t v -> v_ans v k = v_got v k /\ v_got v k = client_view (req_method q) (ev_fin x) (cr_rsp r).
Proof.
  intros Er. destruct (proj2 (client_matches _ _ _ _ _ _ t_own speaks t_got) k r Er) as (x & Ex & Cx & q & Eq & U). destruct (ev_from k x Ex) as (m & Ep). exists x, m, q. do 3 (split; [assumption|]).
  intros v Vw. destruct (said k x m Ep) as (q1 & r1 & Eq1 & Sa & _ & Tr & A). rewrite Eq in Eq1. injection Eq1 as <-. destruct (v1_got _ _ _ _ _ _ Vw k r Er) as (q2 & Eq2 & G). rewrite Cx, Eq in Eq2. injection Eq2 as <-. rewrite Cx in G.
  split; [|exact G]. rewrite (A v Vw), G. symmetry. exact (client_same _ _ _ _ (U r1 Sa) Tr).
Qed.
Lemma c_ev_at k x : nth_error RE k = Some x -> exists r, nth_error (c_log (t_k K t)) k = Some r /\ cr_ev r = x.
Proof. unfold c_evs. rewrite nth_error_map. destruct (nth_error (c_log (t_k K t)) k) as [r|]; [|discriminate]. intros Q. injection Q as <-. eauto. Qed.

(** *** The lists of the hop *)
Section VIEWS.
Variable v : views.
Hypothesis Vw : Views1 K cx qs us t v.
Local Abbreviation dn := (fun k => snd (place all k) <=? length c).
Lemma req_first k : k < Dn -> hok (HQ (v_wr v k)) (HQ (v_rd v k)) /\ hfull (HQ (v_wr v k)) /\ hfull (HQ (v_rd v k)).
Proof.
  intros L. destruct (done_there k L) as (q & w0 & lin & cc & Eq & Ew & _ & _ & Rc & Ok & Iq & Hd & Nm). pose proof (v1_wr _ _ _ _ _ _ Vw k) as A. rewrite Eq in A.
  assert (Lt : k < length (taken K f)) by (rewrite taken_len; exact L). destruct (nth_some _ _ Lt) as (sp & Es). pose proof (v1_rd _ _ _ _ _ _ Vw k w0 cc sp Ew Rc Es) as G. destruct (taken_nth k sp Es) as (_ & ->).
  assert (Pf : place all k = place ts k) by (apply HapReads.place_front; rewrite length_map; exact (nth_lt _ _ _ Eq)). unfold c_sent in A. rewrite Pf, (proj2 (Nat.leb_le _ _) (proj2 taken_is k L)) in A. rewrite A, G. pose proof (proj1 (Forall_forall _ _) (en_dom _ _ _ _ _ _ _ (e2_env _ En)) q Iq) as D.
  split; [exact (q_ok _ _ (held_view cx _ q _ D Ok Hd Nm))|]. split; apply full_q, ident_view; [exact (dm_target _ _ D)|].
  apply (ident_same cx q); [exact (HapReads.hd_method _ _ Hd)|exact (HapReads.hd_target _ _ Hd)|rewrite (HccView.held_same cx q _ D Ok Hd Nm); reflexivity|exact (dm_target _ _ D)].
Qed.
Theorem state_front : Front ws dn (taken K f) (taking K f) (evs lw) RE v.
Proof.
  assert (Pl : forall k, k < Dn -> k < bg /\ place all k = place ts k).
  { intros k L. pose proof (proj2 taken_is k L) as Le. pose proof done_low. apply low_begun; [lia|]. destruct (nth_some qs k ltac:(lia)) as (q & Eq). unfold place in *. cbn [fst snd] in *. rewrite (xlen_next _ _ _ (map_nth_error ser _ _ Eq)) in Le. pose proof (ser_some q) as Nq. destruct (ser q); [congruence|]. cbn [length] in Le. lia. }
  split.
  - exact ws_seq.
  - rewrite ws_len, taken_len. destruct (Nat.eq_dec Dn 0); [lia|]. destruct (Pl (Dn - 1) ltac:(lia)). lia.
  - intros k s Q. destruct (taken_nth k s Q) as (L & ->). destruct (Pl k L) as (Lb & Pf). rewrite (ws_at k Lb), Pf. pose proof (proj2 taken_is k L) as Le. split; [rewrite Nat.min_l by exact Le; destruct (place ts k); reflexivity|]. apply Nat.leb_le. exact Le.
  - rewrite taken_len. intros s Q. destruct (taking_is s Q) as (D & Lq & A1 & A2 & A3 & A4). destruct (low_begun Dn ltac:(lia) ltac:(lia)) as (Lb & Pf). exists (upto_now (place all Dn)). split; [exact (ws_at _ Lb)|]. rewrite Pf. cbn [fst snd]. do 2 (split; [assumption|]). lia.
  - eexists. exact (proj1 w_places).
  - exact (proj2 w_places).
  - exact client_events.
  - intros x I. apply In_nth_error in I as (k & Ex). destruct (ev_from k x Ex) as (m & Ep). rewrite taken_len. exact (dl_here _ _ (delivered k x m Ep)).
  - intros k L. rewrite taken_len in L. exact (proj1 (req_first k L)).
  - intros k L. destruct (nth_some RE k L) as (x & Ex). destruct (c_ev_at k x Ex) as (r & Er & _). destruct (client_at k r Er) as (? & ? & ? & _ & _ & _ & U). rewrite (proj1 (U v Vw)). apply hok_refl.
  - intros k x Ex. destruct (c_ev_at k x Ex) as (r & Er & Cx). destruct (client_at k r Er) as (x1 & ? & ? & _ & Cx1 & _ & U). rewrite (proj2 (U v Vw)), client_final. congruence.
Qed.
Theorem first_quiet : HWF (seen_front K qs us t v) /\ ~ HConflict0 (seen_front K qs us t v).
Proof. split; [exact (front_wf _ _ _ _ _ _ _ state_front)|exact (front_quiet _ _ _ _ _ _ _ state_front)]. Qed.
Theorem first_rest : Settled1 t -> HSafe (seen_front K qs us t v).
Proof.
  intros (Dq & An). refine (front_safe _ _ _ _ _ _ _ state_front _ _ _ _).
  - rewrite ws_len, taken_len. exact Dq.
  - rewrite ws_len. intros k L. apply fin_is. exact (An k L).
  - rewrite ws_len. intros k L. rewrite <- Dq in L. exact (proj2 (req_first k L)).
  - intros k. split; intros L.
    + destruct (nth_some _ k L) as (x & Ex). destruct (ev_from k x Ex) as (m & Ep). destruct (said k x m Ep) as (q & r & _ & _ & _ & _ & A). rewrite (A v Vw). apply client_full.
    + destruct (nth_some RE k L) as (x & Ex). destruct (c_ev_at k x Ex) as (r & Er & _). destruct (client_at k r Er) as (? & ? & ? & _ & _ & _ & U). rewrite (proj2 (U v Vw)). apply client_full.
Qed.
End VIEWS.
(** *** A client that takes everything
    From a state where the client has read nothing, it can receive all that
    HAProxy wrote and read each response of it. *)
Lemma asked x m k : nth_error lw k = Some (x, Some m) -> xlen (ev_no x) ts < length c.
Proof.
  intros Ep. destruct (dl_here _ _ (delivered k x m Ep)) as [L|(-> & T)].
  - pose proof (proj2 taken_is _ L) as Le. pose proof done_low. destruct (nth_some qs (ev_no x) ltac:(lia)) as (q & Eq). unfold place in Le. cbn [snd] in Le. rewrite (xlen_next _ _ _ (map_nth_error ser _ _ Eq)) in Le. pose proof (ser_some q) as Nq. destruct (ser q); [congruence|]. cbn [length] in Le. lia.
  - destruct (taking K f) as [sp|] eqn:Q; [|congruence]. destruct (taking_is sp Q) as (_ & _ & A1 & A2 & _ & A4). unfold place in A1. cbn [fst] in A1. lia.
Qed.
Lemma cut_at (o : bytes) s : fst s <= snd s -> skipn (fst s) o = at_place o s ++ skipn (snd s) o.
Proof. intros L. unfold at_place. rewrite <- (firstn_skipn (snd s - fst s) (skipn (fst s) o)) at 1. rewrite skipn_skipn. do 2 f_equal. lia. Qed.
Theorem catch_up : t_k K t = cli0 -> exists k, TRun (T2 K e n k) /\ c_evs k = evs lw.
Proof.
  intros K0'. assert (R0 : TRun (T2 K e n (Cli (p_out p) []))).
  { eapply TRS; [exact Rn|]. pose proof (TRecv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs e n cli0 (p_out p) (ex_intro _ [] (eq_sym (app_nil_r _)))) as X. replace t with (T2 K e n cli0) by (rewrite <- K0'; destruct t; reflexivity). exact X. }
  assert (G : forall j, j <= length (evs lw) -> exists log0, TRun (T2 K e n (Cli (p_out p) log0)) /\ c_evs (Cli (p_out p) log0) = firstn j (evs lw)).
  { induction j as [|j IH]; intros L; [exists []; split; [exact R0|reflexivity]|]. destruct (IH ltac:(lia)) as (log0 & R1 & E1). destruct (nth_some (evs lw) j ltac:(lia)) as (x & Ex). destruct (ev_from j x Ex) as (m & Ep). destruct (said j x m Ep) as (q & r & Eq & (c0 & Sa) & Fi & _ & _).
    destruct w_places as (Wr & Co). pose proof (run_start _ _ _ _ _ Wr Ex) as Fs. pose proof (run_le _ _ _ Wr (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))) as Le. pose proof (Co _ _ Ex) as Nx.
    assert (Lt : fst (ev_at x) < snd (ev_at x)) by lia.
    exists (log0 ++ [Cr x r]). split; [|unfold c_evs in *; cbn [c_log] in *; rewrite map_app, E1; cbn [map cr_ev]; symmetry; exact (firstn_at _ _ _ Ex)].
    eapply TRS; [exact R1|]. apply TTake.
    assert (Hh : c_here (Cli (p_out p) log0) = ev_no x) by (unfold c_here; rewrite E1; symmetry; exact Nx). assert (Hp : c_pos (Cli (p_out p) log0) = fst (ev_at x)) by (unfold c_pos; rewrite E1; symmetry; exact Fs).
    replace (Cr x r) with (Cr (Ev (c_here (Cli (p_out p) log0)) (200 <=? rsp_status r) (c_pos (Cli (p_out p) log0), length (p_out p) - length (skipn (snd (ev_at x)) (p_out p)))) r).
    - eapply CTake; cbv zeta; [rewrite Hh; exact Eq|rewrite Hh; exact (asked x m j Ep)|]. rewrite Hp, cut_at by lia. eapply (Response.Resp_mono rstrict rp (rprofile_le_strict rp)). apply Sa.
    - rewrite Hh, Hp, <- Fi, length_skipn. replace (length (p_out p) - (length (p_out p) - snd (ev_at x))) with (snd (ev_at x)) by lia. destruct x as [a b (s1 & s2)]. reflexivity. }
  destruct (G _ (le_n _)) as (log0 & R1 & E1). exists (Cli (p_out p) log0). split; [exact R1|]. rewrite E1. apply List.firstn_all.
Qed.

(** *** The views exist (IV897) *)
Theorem first_views : exists v, Views1 K cx qs us t v.
Proof.
  destruct (choose (mid_view []) (fun _ (y : wev) h => forall x m, y = (x, Some m) -> exists w0 lin, nth_error (HapNums.seen K f) (ev_no x) = Some w0 /\ HapDemux.d_line K w0 = Some lin /\ let mt := HapState.hl_m lin in
    if ev_fin x then exists r kp why, Read_as p R2 m r /\ Reason_is p R2 m why /\ at_place (p_out p) (ev_at x) = hap_text kp why r /\ h = fin_view mt (HapRelay.rp_code r) (plain (put_fields kp r)) (HapRelay.rp_body r) (negb (persistent 1 (put_fields kp r)))
    else at_place (p_out p) (ev_at x) = s100 /\ h = mid_view mt) lw) as (f3 & F3).
  { intros k (x & [m|]) Ep; [|destruct (e2_src _ En x (nth_error_In _ _ Ep))]. destruct (delivered k x m Ep) as [(r & g & q & w0 & lin & _ & _ & _ & _ & _ & _ & _ & Ew & Hl & _ & Tx) _]. destruct (ev_fin x) eqn:Fx.
    - destruct Tx as (r0 & kp & _ & _ & Tp & Rd & Rs & _). eexists. intros x1 m1 Q. injection Q as <- <-. exists w0, lin. rewrite Fx. do 2 (split; [assumption|]). do 3 eexists. do 3 (split; [eassumption|]). reflexivity.
    - eexists. intros x1 m1 Q. injection Q as <- <-. exists w0, lin. rewrite Fx. do 2 (split; [assumption|]). split; [exact (proj2 Tx)|reflexivity]. }
  exists (Vs (fun k => match nth_error qs k with Some q => if snd (place all k) <=? length c then qv_of cx (place all k) q else XOneH1Hist.qnone | None => XOneH1Hist.qnone end)
    (fun k => match nth_error (HapNums.seen K f) k, nth_error (taken K f) k with Some w0, Some sp => match HapHtx.rec_of K w0 with Some cc => qv_of cx sp (HapReads.held cc) | None => XOneH1Hist.qnone end | _, _ => XOneH1Hist.qnone end)
    f3 (fun k => match nth_error (c_log (t_k K t)) k with Some r => match nth_error qs (ev_no (cr_ev r)) with Some q => client_view (req_method q) (ev_fin (cr_ev r)) (cr_rsp r) | None => mid_view [] end | None => mid_view [] end)).
  split; cbn [v_wr v_rd v_ans v_got].
  - intros k. destruct (nth_error qs k); reflexivity.
  - intros k w0 cc sp Ew Rc Es. rewrite Ew, Es, Rc. reflexivity.
  - intros k x m Ep. exact (F3 k _ Ep x m eq_refl).
  - intros k r Er. destruct (client_at k r Er) as (x & m & q & _ & Cx & Eq & _). rewrite Er. rewrite Cx, Eq. eauto.
Qed.
End STATE.

(** ** The theorems *)
(** IV898: in no state of the domain is this hop a violation. *)
Theorem first_never_viol t v : TRun t -> Env2 t -> Views1 K cx qs us t v -> ~ HViol (seen_front K qs us t v).
Proof. intros Rn En Vw (_ & Q & _). exact (proj2 (first_quiet t Rn En v Vw) Q). Qed.
(** IV899 *)
Theorem first_safe t v : TRun t -> Env2 t -> Views1 K cx qs us t v -> Settled1 t -> HSafe (seen_front K qs us t v).
Proof. intros Rn En Vw St. exact (first_rest t Rn En v Vw St). Qed.
End GEN.
