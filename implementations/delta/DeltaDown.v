(** * IV-XII-A, IV946 and IV949 (file DeltaDown): the client and HAProxy on
      their connection, and the two connections together

    The same as [DeltaUp], for the other connection: the client writes the
    requests, HAProxy is the server.  The requests are followed as in
    [DeltaFollow]; new here is the way back, the responses that HAProxy
    writes and how far the client has read them.

    - [down_count]: the counts of a state; [DItem]: an event of HAProxy's
      record of what it wrote, as a response of HF-X;
    - [down_start, down_on, down_still, down_fork]: as [DeltaUp.up_start,
      up_on, up_still, up_fork];
    - [down_shows]: the octets of both directions, the requests taken, the
      responses written and those the client has read are the programs';
    - [two_on]: for one run, the execution of each connection goes on, both
      from what they were, and the record that says which event of nginx an
      event of HAProxy is stays as it is.

    The two executions are two: HF-X has no event that lies on both, and no
    order between their events is claimed.

    The domain: IV-X's, with a client that writes nothing but its requests
    ([us = []]).  [DFollowable] are the three conditions of [DeltaMute].  No
    verdict of IV-X or of SD is used.  No axiom. *)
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
From IVDelta Require DeltaLead DeltaWhose.
From IVDelta Require Import DeltaDuo.
From IVLife Require Import RespEvents HccClient HccInterim.


(** ** What HAProxy wrote *)
Lemma run_stop_at l : forall a z (us : list bytes), HapRelay.Run a (map ev_at l) z -> Forall2 (fun x u => length u = snd (ev_at x) - fst (ev_at x)) l us -> forall g, stop a (firstn g l) = a + length (concat (firstn g us)).
Proof.
  unfold stop. induction l as [|x l IH]; intros a z us R F g; inversion F as [|x0 u l0 us0 E F']; subst; [destruct g; cbn; lia|]. cbn [map HapRelay.Run] in R. destruct (ev_at x) as [a1 b1] eqn:Ea. destruct R as (E1 & E2 & R).
  destruct g as [|g]; [cbn; lia|]. cbn [firstn fold_left concat]. rewrite Ea. cbn [fst snd] in *. rewrite (IH _ _ _ R F' g), length_app. lia.
Qed.
Lemma run_order_ l : forall a z, HapRelay.Run a (map ev_at l) z -> a <= z.
Proof. induction l as [|x l IH]; intros a z R; cbn [map HapRelay.Run] in R; [lia|]. destruct (ev_at x) as [a1 b1]. destruct R as (E1 & E2 & R). apply IH in R. lia. Qed.
(** An event of HAProxy, for the requests [qs] and the octets [out]. *)
Definition DItem (qs : list request) (out : bytes) (x : RespEvents.ev) (it : itm) : Prop := i_no it = ev_no x /\ i_fin it = ev_fin x /\ i_txt it = at_place out (ev_at x) /\
  exists q, nth_error qs (ev_no x) = Some q /\ bytes_eqb (req_method q) s_CONNECT = false /\
  if ev_fin x then exists r ka, nresp_ok r /\ i_txt it = hap_text ka (nr_why r) (value_of (req_method q) r) /\ i_rsp it = hap_rsp ka (req_method q) (nr_why r) r /\ i_cl it = negb ka
  else i_txt it = s100 /\ i_rsp it = go_rsp /\ i_cl it = false.
Lemma ditems_fins qs out E es g : Forall2 (DItem qs out) E es -> fins es g = length (finals (firstn g E)).
Proof.
  intros F. revert g. induction F as [|x it E es (_ & Fi & _) _ IH]; intros [|g]; try reflexivity. unfold fins, finals in *. cbn [firstn filter]. rewrite Fi. destruct (ev_fin x); cbn [length]; rewrite IH; reflexivity.
Qed.
Lemma list_eq_ {A : Type} (l1 l2 : list A) : length l1 = length l2 -> (forall k x, nth_error l1 k = Some x -> nth_error l2 k = Some x) -> l1 = l2.
Proof. intros L H. destruct (nth_prefix l1 l2 H) as (t & ->). rewrite length_app in L. destruct t; [symmetry; apply app_nil_r|cbn in L; lia]. Qed.
Lemma front_is_ {A : Type} (l t u : list A) : u = l ++ t -> firstn (length l) u = l.
Proof. intros ->. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r. Qed.
Lemma nums_map {A X Y : Type} (l : list A) (l' : list X) (h : nat * A -> Y) (h' : X -> Y) : length l = length l' -> (forall k a x, nth_error l k = Some a -> nth_error l' k = Some x -> h (k, a) = h' x) -> map h (num l) = map h' l'.
Proof.
  intros L H. apply list_eq_; [rewrite !length_map; unfold num; rewrite length_combine, length_seq, Nat.min_id; exact L|]. intros k v Ek. rewrite nth_error_map in Ek. destruct (nth_error (num l) k) as [(k', a)|] eqn:Ei; [|discriminate Ek]. injection Ek as <-.
  assert (Lk : k < length l) by (pose proof (nth_lt _ _ _ Ei) as Q; unfold num in Q; rewrite length_combine, length_seq, Nat.min_id in Q; exact Q). destruct (nth_some l k Lk) as (a1 & Ea). rewrite (num_nth _ _ _ Ea) in Ei. injection Ei as <- <-.
  destruct (nth_some l' k ltac:(lia)) as (x & Ex). rewrite (map_nth_error _ _ _ Ex). f_equal. symmetry. exact (H k a1 x Ea Ex).
Qed.
Definition asks_of (qs : list request) : list (request * bytes) := map (fun q => (q, ser q)) qs.
Lemma u_asks qs k : U (asks_of qs) k = DeltaLead.upto_ qs ser k.
Proof. unfold U, at_, DeltaLead.upto_, asks_of. rewrite map_map. reflexivity. Qed.
Lemma tt_asks qs : TT (asks_of qs) = concat (map ser qs). Proof. unfold TT, asks_of. rewrite map_map. reflexivity. Qed.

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
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation fr t := (s_f K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation ps := (asks_of qs).
Local Abbreviation Nlog := (nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B)).
Local Abbreviation Sstep := (sstep K (HapDemuxSem.quiet_stages K Kq C) kf cap).

(** ** Where the two programs are, on their connection *)
Definition down_count (t : two_st K) : duo :=
  Duo (length (h_c K (t_e K t))) (length (had K B (h_s K (t_e K t)))) (done_count K (fr t)) (DeltaOnward.phase (HapDemux.d_st K (cur K (fr t))) =? 1) (upto K (fr t))
      (length (wrote t)) (length (p_out (hp t))) (length (c_got (t_k K t))) (length (c_log (t_k K t))).
Definition Wrote_as (t : two_st K) (es : list itm) : Prop := Forall2 (DItem qs (p_out (hp t))) (wrote t) es.

Section STATE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (En : Env2 t).
Local Abbreviation e := (t_e K t).
Local Abbreviation lw := (l_W (h_l K e)).
Local Abbreviation f := (fr t).
Local Abbreviation w := (cur K f).
Lemma nlog_t : Nlog (h_s K e) (h_l K e) (t_n K t).
Proof. eapply t_num; eassumption. Qed.
Lemma places_t : HapRelay.Run 0 (map ev_at (wrote t)) (length (p_out (hp t))) /\ RespEvents.Counted (wrote t).
Proof. eapply w_places; eassumption. Qed.
Lemma place_len x : In x (wrote t) -> length (at_place (p_out (hp t)) (ev_at x)) = snd (ev_at x) - fst (ev_at x).
Proof. intros I. apply place_length. pose proof (run_le _ _ _ (proj1 places_t) (ev_at x) (in_map ev_at _ _ I)). lia. Qed.
Theorem wrote_there : exists es, Wrote_as t es.
Proof.
  destruct (forall2_make (fun _ x it => DItem qs (p_out (hp t)) x it) (wrote t) 0) as (es & Le & He).
  - intros k x Ex. destruct (ev_from K cap B qs [] cx t En k x Ex) as (m & Ep). 
    assert (Dl : Delivered K qs t x m) by (eapply delivered; eassumption). destruct Dl as [(r & g & q & w0 & lin & _ & _ & _ & _ & Eq & _ & Nc & _ & _ & _ & Tx) _]. destruct (ev_fin x) eqn:Fx.
    + destruct Tx as (r0 & ka & Ok & _ & To & _). exists (Itm (ev_no x) true (hap_rsp ka (req_method q) (nr_why r0) r0) (at_place (p_out (hp t)) (ev_at x)) (negb ka)). split; [reflexivity|]. split; [symmetry; exact Fx|]. split; [reflexivity|]. exists q. split; [exact Eq|]. split; [exact Nc|]. rewrite Fx. exists r0, ka. auto.
    + destruct Tx as (_ & To). exists (Itm (ev_no x) false go_rsp (at_place (p_out (hp t)) (ev_at x)) false). split; [reflexivity|]. split; [symmetry; exact Fx|]. split; [reflexivity|]. exists q. split; [exact Eq|]. split; [exact Nc|]. rewrite Fx. auto.
  - exists es. apply forall2_nth; [exact Le|]. exact He.
Qed.
Lemma asks_d (sd : scfg) : Asks sd ps head_size.
Proof.
  intros p I. unfold asks_of in I. apply in_map_iff in I as (q & <- & I). cbn [fst snd]. destruct (dom_ok K cap B qs cx sd t En q I) as (O & Ps & Sc & H). split; [exact O|]. split; [exact Ps|]. split; [exact Sc|]. split; [exact H|]. split; [unfold head_size; cbn [fst snd]; lia|].
  pose proof (sc_plain _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ En))) as Pl. rewrite Forall_forall in Pl. rewrite (ser_minor q (proj1 (Pl q I))). apply le_n.
Qed.
Variable es : list itm.
Hypothesis Wa : Wrote_as t es.
Lemma des_len : length es = length (wrote t). Proof. symmetry. exact (Forall2_length Wa). Qed.
Lemma dw_is g : W es g = stop 0 (firstn g (wrote t)).
Proof.
  symmetry. unfold W, at_. apply (run_stop_at (wrote t) 0 _ (map i_txt es) (proj1 places_t)). apply forall2_nth; [rewrite length_map; exact des_len|]. intros k x Ex. destruct (forall2_fwd _ _ _ Wa k x Ex) as (it & Ek & (_ & _ & T & _)). exists (i_txt it). split; [exact (map_nth_error i_txt _ _ Ek)|]. rewrite T. exact (place_len x (nth_error_In _ _ Ex)).
Qed.
Lemma dw_all : W es (length es) = length (p_out (hp t)).
Proof. rewrite dw_is, des_len, firstn_all. exact (run_stop _ _ _ (proj1 places_t)). Qed.
Lemma says_d : DeltaDuo.Says ps es.
Proof.
  intros k it Ek. destruct (forall2_at _ _ _ Wa k it Ek) as (x & Ex & (N & F & Tx & q & Eq & Nc & R)). split; [|split; [|split]].
  - rewrite N, (ditems_fins _ _ _ _ k Wa). exact (proj2 places_t k x Ex).
  - rewrite N. exists (q, ser q). split; [exact (map_nth_error (fun q => (q, ser q)) _ _ Eq)|]. cbn [fst]. destruct (ev_fin x).
    + destruct R as (r & ka & Ok & -> & -> & ->). replace (go (negb ka)) with (go_on ka) by (destruct ka; reflexivity). exact (hap_item ka _ _ r Ok (no_why _ Ok) Nc).
    + destruct R as (-> & -> & ->). exact (s100_item _).
  - rewrite F. destruct (ev_fin x); [destruct R as (r & ka & Ok & _ & -> & _); destruct Ok as [Co _ _ _ _ _ _]; cbn [hap_rsp rsp_status]; lia|destruct R as (_ & -> & ->); repeat split].
  - intros Cl0. destruct (ev_fin x) eqn:Fx; [|destruct R as (_ & _ & R); congruence]. destruct R as (r & ka & Ok & Et & _ & Ec). rewrite Cl0 in Ec. symmetry in Ec. apply negb_true_iff in Ec. subst ka.
    rewrite des_len. unfold evs. rewrite length_map. destruct (ev_from K cap B qs [] cx t En k x Ex) as (m & Ep).
    assert (Dl : Delivered K qs t x m) by (eapply delivered; eassumption). destruct Dl as [(r1 & g & q1 & w0 & lin & _ & _ & _ & _ & Eq1 & _ & _ & _ & _ & _ & Y) _]. rewrite Fx in Y. rewrite Eq in Eq1. injection Eq1 as <-. destruct Y as (r0 & ka0 & Ok0 & _ & _ & _ & _ & U1 & U2).
    destruct (shut_last _ _ _ _ _ _ _ _ nlog_t k x m Ep Fx) as [(r2 & why & Rd2 & Rs2 & To2)|(_ & La)]; [|exact La]. exfalso.
    change (Read_as (hp t) (l_R (h_l K e)) m r2) in Rd2. rewrite (U1 _ Rd2), (U2 _ Rs2) in To2. rewrite Tx in Et. change (at_place (p_out (hp t)) (ev_at x) = hap_text true (nr_why r0) (value_of (req_method q) r0)) in To2. rewrite Et in To2.
    pose proof (hap_item false _ _ r Ok (no_why _ Ok) Nc) as I1. pose proof (hap_item true _ _ r0 Ok0 (no_why _ Ok0) Nc) as I2. rewrite <- To2 in I2. destruct (rsp_same _ _ _ _ _ _ I1 I2 eq_refl) as (_ & _ & Ff & _). cbn [hap_rsp rsp_fields] in Ff. pose proof (HccLife.put_persistent false (req_method q) r Ok) as Y1. pose proof (HccLife.put_persistent true (req_method q) r0 Ok0) as Y2. congruence.
Qed.
Lemma led_t : DeltaDuo.Led es (u_done (down_count t)) (u_body (down_count t)) (length es).
Proof.
  intros k it _ Ek. destruct (forall2_at _ _ _ Wa k it Ek) as (x & Ex & (N & _)). rewrite N. destruct (ev_from K cap B qs [] cx t En k x Ex) as (m & Ep). destruct (relayed_unfinished _ _ _ _ _ _ _ _ _ _ _ nlog_t Ep) as (r & _ & _ & _ & (g & _ & w0 & Ew & So) & _).
  change (nth_error (HapNums.seen K f) (ev_no x) = Some w0) in Ew. cbn [down_count u_done u_body]. rewrite (done_phase K t). pose proof (nth_lt _ _ _ Ew) as L. rewrite seen_len in L. destruct (Nat.eq_dec (ev_no x) (nreq K f)) as [Q|Q]; [|left; lia].
  rewrite Q, seen_last in Ew. injection Ew as <-. destruct (so_some K w _ So) as (lin & _ & Cs). rewrite Q. destruct Cs as [(Sd & _)|(Sd & _)]; rewrite Sd; cbn [DeltaOnward.phase Nat.eqb]; [right; split; [lia|reflexivity]|left; lia].
Qed.
Lemma reads_t : c_evs (t_k K t) = firstn (length (c_log (t_k K t))) (wrote t) /\ c_pos (t_k K t) <= length (c_got (t_k K t)) <= length (p_out (hp t)).
Proof.
  assert (A : c_evs (t_k K t) = firstn (length (c_evs (t_k K t))) (wrote t)) by (eapply HccTwoFirst.client_events; eassumption). replace (length (c_evs (t_k K t))) with (length (c_log (t_k K t))) in A by (symmetry; apply length_map). split; [exact A|].
  assert (O : Reads_own rp qs (length (h_c K e)) (t_k K t)) by (eapply t_own; eassumption). assert (G : starts (c_got (t_k K t)) (p_out (hp t))) by (eapply t_got; eassumption). split; [exact (ro_pos _ _ _ _ O)|]. destruct G as (z & ->). rewrite length_app. lia.
Qed.
Theorem fits_d : Fits ps head_size es (down_count t).
Proof.
  assert (Cf : DeltaLead.Fits qs ser head_len (count_of K B t)) by (eapply count_fits; eassumption). destruct Cf as [[A1 A2] [B1 B2] C1 D1]. cbn [count_of DeltaLead.n_sent DeltaLead.n_in DeltaLead.n_done DeltaLead.n_body DeltaLead.n_at] in *.
  destruct reads_t as (Rd & G1 & G2). pose proof des_len as Le. pose proof dw_all as Wl.
  split; cbn [down_count u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd].
  - rewrite tt_asks. auto.
  - rewrite u_asks. unfold asks_of. rewrite length_map. auto.
  - rewrite u_asks. exact C1.
  - intros P. destruct (D1 P) as (q & Eq & L). exists (q, ser q). split; [exact (map_nth_error (fun q => (q, ser q)) _ _ Eq)|]. rewrite u_asks. exact L.
  - rewrite <- Le. split; [apply le_n|exact led_t].
  - rewrite <- Le, Wl. split; [apply le_n|]. intros j Lj. rewrite <- Wl. unfold W. apply at_mono. lia.
  - assert (Ll : length (c_log (t_k K t)) <= length (wrote t)) by (pose proof (f_equal (@length _) Rd) as X; unfold c_evs in X at 1; rewrite length_map, length_firstn in X; lia). split; [|exact Ll]. rewrite dw_is, <- Rd. split; [exact G1|exact G2].
Qed.
End STATE.

(** ** The lists only grow *)
Lemma out_grows s l n s' l' : Nlog s l n -> Sstep s l s' l' -> (exists o, p_out (p_of K s') = p_out (p_of K s) ++ o) /\ exists a, l_W l' = l_W l ++ a.
Proof.
  intros _ S. split; [|exact (proj2 (DeltaWhose.log_on _ _ _ _ _ _ _ _ S))]. destruct S; unfold p_of; cbn [s_q q_p]; try (exists []; rewrite app_nil_r; reflexivity); try (eexists; reflexivity).
  match goal with |- exists o, p_out ?q' = p_out ?q ++ o => assert (X : p_out q' = p_out q \/ exists a o t, p_fcur q = Some a /\ p_heap q a = Some o /\ p_out q' = p_out q ++ t) end.
  { edestruct step_put as [Eo|(a0 & o & t0 & A1 & A2 & A3 & _)]; [eassumption|left; exact Eo|right; exists a0, o, t0; auto]. }
  destruct X as [Eo|(_ & _ & t0 & _ & _ & Eo)]; [exists []; rewrite app_nil_r; exact Eo|eauto].
Qed.
Definition grew {A : Type} (l l' : list A) : Prop := exists a, l' = l ++ a.
Lemma grew_refl {A : Type} (l : list A) : grew l l. Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma grew_trans {A : Type} (l l1 l2 : list A) : grew l l1 -> grew l1 l2 -> grew l l2. Proof. intros (a & ->) (b & ->). exists (a ++ b). symmetry. apply app_assoc. Qed.
Lemma grew_len {A : Type} (l l' : list A) : grew l l' -> length l <= length l'. Proof. intros (a & ->). rewrite length_app. lia. Qed.
Lemma step_d t t' : TRun t -> TStep t t' -> grew (p_out (hp t)) (p_out (hp t')) /\ grew (wrote t) (wrote t') /\ grew (c_got (t_k K t)) (c_got (t_k K t')) /\ grew (c_log (t_k K t)) (c_log (t_k K t')).
Proof.
  intros R S. pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t R) as Nl.
  destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e t_k t_n c_got c_log] in *; [|do 2 (split; [apply grew_refl|]); split; [exists x; reflexivity|apply grew_refl]|do 2 (split; [apply grew_refl|]); destruct S; cbn [c_got c_log]; split; [apply grew_refl|eexists; reflexivity]].
  enough (X : grew (p_out (p_of K (h_s K e))) (p_out (p_of K (h_s K e'))) /\ grew (evs (l_W (h_l K e))) (evs (l_W (h_l K e')))) by (destruct X; split; [assumption|]; split; [assumption|]; split; apply grew_refl).
  destruct S as [c s l r n0 x S|c s l r n0 s' l' S S1 S2|c s l r n0 x S|c s l r n0 n1 S S1 S2]; cbn [h_s h_l] in *; try (split; apply grew_refl). destruct (out_grows _ _ _ _ _ Nl S) as (O & (a & ->)). split; [exact O|]. exists (evs a). apply map_app.
Qed.
Lemma wait_later t t' : wait_on t t' -> later t t'. Proof. intros W. induction W as [|t1 t2 W IH S E]; [apply L_here|eapply L_step; eassumption]. Qed.
Theorem grows_d t t' : TRun t -> Env2 t -> wait_on t t' -> grew (p_out (hp t)) (p_out (hp t')) /\ grew (wrote t) (wrote t') /\ grew (c_got (t_k K t)) (c_got (t_k K t')) /\ grew (c_log (t_k K t)) (c_log (t_k K t')).
Proof.
  intros R E W. induction W as [|t1 t2 W (A1 & A2 & A3 & A4) S E2]; [repeat split; apply grew_refl|]. destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp _ _ R E W) as (R1 & _). destruct (step_d t1 t2 R1 S) as (B1 & B2 & B3 & B4).
  repeat split; eapply grew_trans; eassumption.
Qed.
Lemma ditem_more out o x it : DItem qs out x it -> snd (ev_at x) <= length out -> DItem qs (out ++ o) x it.
Proof. intros (A & B0 & C0 & D) L. split; [exact A|]. split; [exact B0|]. split; [rewrite place_app by exact L; exact C0|exact D]. Qed.
Theorem wrote_on t t' es : TRun t -> Env2 t -> wait_on t t' -> Wrote_as t es -> exists e2, Wrote_as t' (es ++ e2).
Proof.
  intros R E W Wa. destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp _ _ R E W) as (R' & E'). destruct (wrote_there t' R' E') as (es' & Wb). destruct (grows_d t t' R E W) as ((o & Eo) & (a & Ea) & _). unfold Wrote_as in *. rewrite Ea in Wb |- *.
  apply Forall2_app_inv_l in Wb as (e1 & e2 & _ & F2 & _). exists e2. apply Forall2_app; [|exact F2]. rewrite Eo. pose proof (proj1 (places_t t R)) as Rw.
  apply forall2_nth; [symmetry; exact (Forall2_length Wa)|]. intros k x Ex. destruct (forall2_fwd _ _ _ Wa k x Ex) as (it & Ei & D). exists it. split; [exact Ei|]. apply ditem_more; [exact D|].
  pose proof (run_le _ _ _ Rw (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))). lia.
Qed.

(** ** One execution of HF-X for a run *)
Variables (cd : ccfg) (sd : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (Lv : k_lv sd = Must).
Definition DRel (t : two_st K) (g : list gev) : Prop := exists es b x y, Wrote_as t es /\ At cd sd ps head_size es g b x y (down_count t).
(** One of the first [g] things that HAProxy wrote says that it ends the
    connection. *)
Definition DEnded (t : two_st K) (g : nat) : Prop := exists k x q r, k < g /\ nth_error (wrote t) k = Some x /\ ev_fin x = true /\ nth_error qs (ev_no x) = Some q /\ nresp_ok r /\
  at_place (p_out (hp t)) (ev_at x) = hap_text false (nr_why r) (value_of (req_method q) r).
(** What HF-X has no step for ([DeltaMute]); as [DeltaUp.Followable]. *)
Record DFollowable (t t' : two_st K) : Prop := mkDFollowable {
  df_shut : DEnded t (length (wrote t)) -> u_done (down_count t') = u_done (down_count t) /\ u_body (down_count t') = u_body (down_count t);
  df_quit : DEnded t (length (c_log (t_k K t))) -> length (h_c K (t_e K t')) = length (h_c K (t_e K t));
  df_mid : forall x, length (wrote t) < length (wrote t') -> nth_error (wrote t') (pred (length (wrote t'))) = Some x -> ev_fin x = false -> ev_no x < done_count K (fr t') -> done_count K (fr t) <= ev_no x }.
Lemma shut_dended t es g : Wrote_as t es -> shut es g = true -> DEnded t g.
Proof.
  intros Wa H. unfold shut in H. apply existsb_exists in H as (it & I & Cl0). apply In_nth_error in I as (k & Ek). assert (Lk : k < g) by (pose proof (nth_lt _ _ _ Ek) as Q; rewrite length_firstn in Q; lia).
  rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lk) in Ek. destruct (forall2_at _ _ _ Wa k it Ek) as (x & Ex & (_ & _ & Tx & q & Eq & _ & R)). destruct (ev_fin x) eqn:Fx; [|destruct R as (_ & _ & R); congruence]. destruct R as (r & ka & Ok & Et & _ & Ec).
  exists k, x, q, r. rewrite Cl0 in Ec. symmetry in Ec. apply negb_true_iff in Ec. subst ka. rewrite <- Tx. auto 8.
Qed.
Theorem down_start t : TRun t -> Env2 t -> exists g, DRel t g.
Proof.
  intros R E. destruct (wrote_there t R E) as (es & Wa). pose proof (fits_d t R E es Wa) as F.
  destruct (lead cd sd ps head_size es P1 P2 Lv (asks_d t E sd) (says_d t R E es Wa) [] jf 0 0 none (down_count t)) as (g & b & x & y & A).
  - apply lead_start.
  - apply none_fits.
  - exact F.
  - split; cbn [none u_sent u_in u_gen u_wr u_ar u_rd u_done u_body u_at]; try (split; lia); try (intros X; discriminate X); try (intros; lia).
    destruct (done_count K (fr t)) eqn:El; unfold down_count; cbn [u_done u_body u_at]; rewrite El; [right|left; lia]. split; [reflexivity|]. destruct (DeltaOnward.phase _ =? 1); [right; auto|left; split; [reflexivity|lia]].
  - exists g, es, b, x, y. split; [exact Wa|exact A].
Qed.
(** The execution that a state has goes on to one of each later state. *)
Theorem down_on t t' g : TRun t -> Env2 t -> DRel t g -> wait_on t t' -> DFollowable t t' -> exists d, DRel t' (g ++ d).
Proof.
  intros R E (es & b & x & y & Wa & A) W [F1 F2 F3]. destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp _ _ R E W) as (R' & E').
  destruct (wrote_on t t' es R E W Wa) as (e2 & Wa'). pose proof (fits_d t R E es Wa) as F. pose proof (fits_d t' R' E' _ Wa') as F'.
  pose proof (at_more cd sd head_size ps [] es e2 g b x y _ A) as A'. pose proof (fits_more head_size ps [] es e2 (down_count t) F) as Fm. rewrite app_nil_r in A', Fm.
  destruct (grows_d t t' R E W) as (G1 & G2 & G3 & G4). apply grew_len in G1, G2, G3, G4. pose proof (des_len t es Wa) as Le. pose proof (des_len t' _ Wa') as Le'.
  pose proof (wait_later _ _ W) as Lt. assert (Cb : DeltaLead.Before (count_of K B t) (count_of K B t')) by (eapply count_before; eassumption). destruct Cb as (I1 & I2 & I3).
  destruct (lead cd sd ps head_size (es ++ e2) P1 P2 Lv (asks_d t' E' sd) (says_d t' R' E' _ Wa') g b x y _ (down_count t') A' Fm F') as (d & b' & x' & y' & A2).
  - split; cbn [down_count count_of u_gen u_rd u_done u_body u_sent u_in u_wr u_ar u_at DeltaLead.n_sent DeltaLead.n_in DeltaLead.n_done DeltaLead.n_body DeltaLead.n_at] in *; [auto|auto|auto|exact I3|..].
    + intros H. rewrite shut_app in H by lia. exact (F1 (shut_dended t es _ Wa H)).
    + intros H. pose proof (proj2 (ft_rd _ _ _ _ F)) as Lr. cbn [down_count u_rd u_gen] in Lr. rewrite shut_app in H by lia. exact (F2 (shut_dended t es _ Wa H)).
    + intros it L Ek Fi Ln. destruct (forall2_at _ _ _ Wa' _ _ Ek) as (x0 & Ex & (N & Ft & _)). rewrite N in *. apply (F3 x0 L Ex); congruence || lia.
  - exists d, (es ++ e2), b', x', y'. split; [exact Wa'|exact A2].
Qed.
Theorem down_still t t' g : TRun t -> Env2 t -> DRel t g -> wait_on t t' -> down_count t' = down_count t -> DRel t' g.
Proof.
  intros R E (es & b & x & y & Wa & A) W Eq. destruct (wrote_on t t' es R E W Wa) as (e2 & Wa'). exists (es ++ e2), b, x, y. split; [exact Wa'|]. rewrite Eq. pose proof (at_more cd sd head_size ps [] es e2 g b x y _ A) as A'. rewrite app_nil_r in A'. exact A'.
Qed.
Corollary down_fork t t1 t2 g : TRun t -> Env2 t -> DRel t g -> wait_on t t1 -> DFollowable t t1 -> wait_on t t2 -> DFollowable t t2 -> exists d1 d2, DRel t1 (g ++ d1) /\ DRel t2 (g ++ d2).
Proof. intros R E Re W1 F1 W2 F2. destruct (down_on _ _ _ R E Re W1 F1) as (d1 & A1). destruct (down_on _ _ _ R E Re W2 F2) as (d2 & A2). eauto. Qed.

(** ** What it shows is what the programs did *)
Theorem down_shows t g : TRun t -> Env2 t -> DRel t g -> exists b x y, Paced (QARead.std sd) by_text cd sd g b x y /\
  c_out (fst b) = h_c K (t_e K t) /\ s_all (snd b) = had K B (h_s K (t_e K t)) /\ s_out (snd b) = p_out (hp t) /\ c_all (fst b) = c_got (t_k K t) /\
  length (takes (erase g)) = done_count K (fr t) /\
  map (fun r => (ri_group r, ri_text r)) (gens (erase g)) = map (fun x => (ev_no x, at_place (p_out (hp t)) (ev_at x))) (wrote t) /\
  map (fun r => (rd_owner r, rd_final r, (rd_from r, rd_to r))) (reads_in (erase g)) = map (fun e => (ev_no e, ev_fin e, ev_at e)) (c_evs (t_k K t)).
Proof.
  intros R E (es & b & x & y & Wa & A). destruct A as (m & d & Eb & Iv & (P & [T1 T2 T3 T4 _]) & _). pose proof (fits_d t R E es Wa) as F. pose proof (des_len t es Wa) as Le.
  assert (Wr : exists z, had K B (h_s K (t_e K t)) ++ z = xs (map ser qs) ++ xs []) by (eapply t_wr; eassumption). destruct Wr as (z & Wr). rewrite app_nil_r, xs_concat in Wr.
  destruct (sc_writes _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E))) as (z' & Wr'). rewrite app_nil_r, xs_concat in Wr'. cbn [gof g_c] in Wr'.
  assert (Gt : starts (c_got (t_k K t)) (p_out (hp t))) by (eapply t_got; eassumption). destruct Gt as (zg & Gt).
  assert (Rt : RR es = p_out (hp t)).
  { pose proof (dw_all t R es Wa) as Wl. unfold RR. pose proof (proj1 (places_t t R)) as Rw. revert Wl. unfold W, at_. rewrite <- (length_map i_txt es), firstn_all. intros Wl.
    assert (X : forall l us a z0, HapRelay.Run a (map ev_at l) z0 -> z0 <= length (p_out (hp t)) -> Forall2 (fun x u => u = at_place (p_out (hp t)) (ev_at x)) l us -> concat us = skipn a (firstn z0 (p_out (hp t)))).
    { induction l as [|x0 l IH]; intros us a z0 R0 L0 Fq; inversion Fq as [|x1 u l0 us0 Eu F']; subst; [cbn in R0; subst z0; symmetry; apply cut_none|]. cbn [map HapRelay.Run] in R0. destruct (ev_at x0) as [a1 b1] eqn:Ea. destruct R0 as (E1 & E2 & R0). cbn [concat]. rewrite (IH _ _ _ R0 L0 F').
      pose proof (run_order_ _ _ _ R0) as Lz. rewrite (cut_at (p_out (hp t)) a b1 z0) by lia. f_equal. unfold at_place. cbn [fst snd]. rewrite skipn_firstn_comm. subst a1. reflexivity. }
    rewrite (X (wrote t) (map i_txt es) 0 _ Rw (le_n _)); [cbn [skipn]; apply firstn_all|]. apply forall2_nth; [rewrite length_map; symmetry; exact (Forall2_length Wa)|]. intros k x0 Ex. destruct (forall2_fwd _ _ _ Wa k x0 Ex) as (it & Ek & (_ & _ & T & _)). exists (i_txt it). split; [exact (map_nth_error i_txt _ _ Ek)|exact T]. }
  exists b, x, y. split; [exact P|]. subst b. cbn [fst snd DeltaDuo.kst DeltaDuo.sst c_out s_all s_out c_all down_count u_sent u_in u_wr u_ar] in *. rewrite Rt, tt_asks.
  split; [exact (front_is_ _ _ _ Wr')|]. split; [exact (front_is_ _ _ _ (eq_sym Wr))|]. split; [apply firstn_all|]. split; [exact (front_is_ _ _ _ Gt)|].
  cbn [down_count u_done u_gen u_rd] in T2, T3, T4. split; [|split].
  - rewrite T2, length_map. unfold num. rewrite length_combine, length_seq, Nat.min_id, length_firstn. pose proof (proj1 (ft_done _ _ _ _ F)) as Ld. cbn [down_count u_done] in Ld. lia.
  - rewrite T3, <- Le, firstn_all, map_map. apply nums_map; [exact Le|]. intros k it x0 Ei Ex. destruct (forall2_at _ _ _ Wa k it Ei) as (x1 & Ex1 & (N & _ & Tx & _)). rewrite Ex in Ex1. injection Ex1 as <-. cbn [ri_ ri_group ri_text snd fst]. rewrite N, Tx. reflexivity.
  - destruct (reads_t t R E) as (Rd & _). set (n := length (c_log (t_k K t))) in *. assert (Ln : length (c_evs (t_k K t)) = n) by apply length_map. assert (Lw : n <= length (wrote t)) by (rewrite Rd, length_firstn in Ln; lia).
    rewrite T4, map_map. apply nums_map; [rewrite length_firstn, Ln; lia|]. intros k it x0 Ei Ex. assert (Lk : k < n) by (rewrite <- Ln; exact (nth_lt _ _ _ Ex)). rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lk) in Ei. rewrite Rd, nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lk) in Ex.
    destruct (forall2_at _ _ _ Wa k it Ei) as (x1 & Ex1 & (N & Fi & _)). rewrite Ex in Ex1. injection Ex1 as <-. cbn [rd_ rd_owner rd_final rd_from rd_to snd fst]. rewrite N, Fi, !(dw_is t R es Wa). f_equal. rewrite <- (run_start _ _ _ _ _ (proj1 (places_t t R)) Ex).
    rewrite (next_firstn _ _ _ Ex). unfold stop. rewrite fold_left_app. cbn [fold_left]. destruct (ev_at x0); reflexivity.
Qed.
End GEN.
