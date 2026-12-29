(** * IV1006 (file DeltaOwn): what is read, by the reader's own record

    [DeltaFact] computes the places of the messages that were read from the
    texts of their sender.  Here the same facts from the reader alone:
    - [own_log]: the client's log, which it fills by reading the octets that
      came to it with the grammar, and that of HAProxy's response parser;
    - [own_spans]: the octets that HAProxy consumed for each request, and the
      places of nginx's request objects in what it read.
    [own_read], [own_took]: a message is a fact exactly when it is in the
    reader's record, with the same number and the same octets.

    Nothing of a security definition is named here.  No axiom. *)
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
From FvHttp Require HFExpect.
From IVLife Require HapTaken.
From IVLife Require Import NgxSpans.
From IVDelta Require Import DeltaLaid DeltaSeen.
(** ** The places in the reader's own record

    [txs]: a list of texts one behind the other; [Run]: places one behind
    the other. *)
Lemma run_us l : forall a z (o : bytes), HapRelay.Run a (map ev_at l) z -> z <= length o -> forall p x, nth_error l p = Some x -> ev_at x = (a + at_us (map (fun y => at_place o (ev_at y)) l) p, a + at_us (map (fun y => at_place o (ev_at y)) l) (Datatypes.S p)).
Proof.
  induction l as [|y l IH]; intros a z o R Lz p x E; [destruct p; discriminate E|]. assert (Ly : a <= fst (ev_at y) /\ fst (ev_at y) < snd (ev_at y) /\ snd (ev_at y) <= z) by (apply (run_le _ _ _ R); left; reflexivity).
  cbn [map HapRelay.Run] in R. destruct (ev_at y) as (b, c) eqn:Ey. destruct R as (-> & Lb & R). cbn [fst snd] in Ly. assert (Lp : length (at_place o (a, c)) = c - a) by (unfold at_place; cbn [fst snd]; rewrite length_firstn, length_skipn; lia).
  destruct p as [|p]; cbn [nth_error] in E.
  - injection E as <-. rewrite Ey. unfold at_us. cbn [map firstn concat]. rewrite Ey, app_nil_r. cbn [length]. rewrite Lp. f_equal; lia.
  - rewrite (IH c z o R Lz p x E). unfold at_us. cbn [map firstn concat]. rewrite !Ey, !length_app, Lp. f_equal; lia.
Qed.
Lemma put_us l : forall a p x, nth_error (NgxInterim.put a l) p = Some x -> exists te, nth_error l p = Some te /\ x = RespEvents.Ev (t_no te) (t_fin te) (a + at_us (map t_txt l) p, a + at_us (map t_txt l) (Datatypes.S p)).
Proof.
  intros a p x E. destruct (put_back _ _ _ _ E) as (te & Et & ->). exists te. split; [exact Et|]. assert (T : length (NgxInterim.texts (firstn p l)) = at_us (map t_txt l) p) by (unfold at_us, NgxInterim.texts; rewrite firstn_map; reflexivity).
  rewrite T, (at_us_S _ p (t_txt te)) by exact (map_nth_error _ _ _ Et). f_equal. f_equal; lia.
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
Local Abbreviation Seen := (Seen K B qs).
(** The responses in the reader's own log: the client's, which it fills by
    reading the octets it got with the grammar; HAProxy's, of its parser. *)
Definition own_log (c : conn) (s : str) : list RespEvents.ev := match c with Front => c_evs (t_k K (at_t s)) | Back => lr (at_t s) end.
(** The octets of each request that the reader read to its end: HAProxy's
    counters of what it consumed; and nginx's places, one for each request
    object, from its buffer. *)
Definition own_spans (c : conn) (s : str) : list (nat * nat) := match c with Front => HapTaken.taken K (s_f K (h_s K (t_e K (at_t s)))) | Back => map (life_at K0) (j_lives (x_j (nx (at_t s)))) end.
Lemma parts_ h M k : SDom h M -> k <= M -> FRun (h k) /\ Env2 (at_t (h k)) /\ TRun (at_t (h k)).
Proof. intros D L. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E0). split; [exact R|]. split; [exact E0|]. eapply forgets_run; eapply RplyStream.under; exact R. Qed.
Theorem own_read h M k c p i a e fin : SDom h M -> k <= M -> Seen h M k (FRead c p i a e fin) <-> nth_error (own_log c (h k)) p = Some (RespEvents.Ev i fin (a, e)).
Proof.
  intros D L. destruct (parts_ h M k D L) as (R & E0 & Rn). set (t := at_t (h k)) in *.
  assert (X : exists W : list RespEvents.ev, own_log c (h k) = firstn (length (own_log c (h k))) W /\ forall q x, nth_error W q = Some x ->
    exists y, nth_error (match c with Front => out_items K (h k) | Back => up_items K t end) q = Some (ev_no x, ev_fin x, y) /\ ev_at x = (at_us (txs (match c with Front => out_items K (h k) | Back => up_items K t end)) q, at_us (txs (match c with Front => out_items K (h k) | Back => up_items K t end)) (Datatypes.S q))).
  { destruct c.
    - exists (wrote t). split; [unfold own_log; eapply HccTwoFirst.client_events; eassumption|]. intros q x Ex. exists (at_place (p_out (hp t)) (ev_at x)). split; [exact (map_nth_error (ev_tx (p_out (hp t))) _ _ Ex)|].
      assert (W : HapRelay.Run 0 (map ev_at (wrote t)) (length (p_out (hp t))) /\ RespEvents.Counted (wrote t)) by (eapply w_places; eassumption). pose proof (run_us _ 0 _ (p_out (hp t)) (proj1 W) (le_n _) q x Ex) as Q. cbn [Nat.add] in Q. unfold txs, out_items. rewrite map_map. exact Q.
    - exists (NgxInterim.put 0 (x_e (nx t))). assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn). pose proof (e2_env _ _ _ _ _ _ _ E0) as Ev.
      assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K t) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n1 & Pa).
      assert (Mt : lr t = firstn (nR t) (NgxInterim.put 0 (x_e (nx t))) /\ forall m0 r, nth_error (lr t) m0 = Some r -> exists te, nth_error (x_e (nx t)) m0 = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (hp t)) (ev_at r) = t_txt te) by (eapply matches; eassumption).
      split; [exact (proj1 Mt)|]. intros q x Ex. destruct (put_us _ _ _ _ Ex) as (te & Et & ->). exists (t_txt te). split; [exact (map_nth_error _ _ _ Et)|]. cbn [ev_at Nat.add]. unfold txs, up_items. rewrite map_map. reflexivity. }
  destruct X as (W & Ew & Each). set (I := match c with Front => out_items K (h k) | Back => up_items K t end) in *. set (n := length (own_log c (h k))) in *.
  assert (Vr : v_read (match c with Front => down_state K B qs (h k) | Back => up_state K qs (h k) end) = read_ I n) by (destruct c; [unfold n, own_log, c_evs; rewrite length_map|]; reflexivity).
  assert (Sn : Seen h M k (FRead c p i a e fin) <-> nth_error (read_ I n) p = Some (i, (a, e), fin)).
  { rewrite <- Vr. split; [intros F; inversion F as [c0 f Vf| | | | |]; subst; inversion Vf; subst; assumption|intros E; apply (SE_view _ _ _ _ _ _ c), VF_read; exact E]. }
  rewrite Sn. split.
  - intros E. assert (Lp : p < n). { apply nth_lt in E. unfold read_ in E. rewrite length_map in E. unfold num in E. rewrite length_combine, length_seq, length_firstn in E. lia. }
    assert (Lo : p < length (own_log c (h k))) by exact Lp. destruct (nth_some _ _ Lo) as (x & Ex). pose proof Ex as Ex'. rewrite Ew, nth_error_firstn, (proj2 (Nat.ltb_lt p n) Lp) in Ex'. destruct (Each _ _ Ex') as (y & Ey & Ea).
    rewrite (read_nth I n p _ Lp Ey) in E. cbn [fst snd] in E. rewrite Ex. destruct x as [no f0 pl]. cbn [ev_no ev_fin ev_at] in *. congruence.
  - intros E. pose proof (nth_lt _ _ _ E) as Lp. pose proof E as E'. rewrite Ew, nth_error_firstn, (proj2 (Nat.ltb_lt p n) Lp) in E'. destruct (Each _ _ E') as (y & Ey & Ea). cbn [ev_no ev_fin ev_at] in *. rewrite (read_nth I n p _ Lp Ey). cbn [fst snd]. congruence.
Qed.
Theorem own_took h M k c i a e : SDom h M -> k <= M -> Seen h M k (FTook c i a e) <-> nth_error (own_spans c (h k)) i = Some (a, e).
Proof.
  intros D L. destruct (parts_ h M k D L) as (R & E0 & Rn). set (t := at_t (h k)) in *.
  assert (X : exists us n, v_took (match c with Front => down_state K B qs (h k) | Back => up_state K qs (h k) end) = took_ us n /\ own_spans c (h k) = map (HapFwdObs.place us) (seq 0 n)).
  { destruct c.
    - exists (map ser qs), (HapTaken.done_count K (s_f K (h_s K (t_e K t)))). split; [reflexivity|]. assert (T : HapTaken.taken K (s_f K (h_s K (t_e K t))) = map (HapFwdObs.place (map ser qs)) (seq 0 (HapTaken.done_count K (s_f K (h_s K (t_e K t)))))) by (eapply taken_is; eassumption). exact T.
    - exists (otexts K qs t), (length (j_lives (x_j (nx t)))). split; [reflexivity|]. assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn). pose proof (e2_env _ _ _ _ _ _ _ E0) as Ev.
      assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K t) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n1 & Pa). destruct (pa_got _ _ _ _ _ _ _ _ _ _ Pa) as (z & Ew).
      assert (El : elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (nx t)) (x_e (nx t))) by (eapply ngx_run; eassumption). pose proof (sc_short _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ Ev)) as Sh. unfold own_spans. fold t.
      apply list_eq_; [rewrite !length_map, length_seq; reflexivity|]. intros j v Ej. rewrite nth_error_map in Ej. destruct (nth_error (j_lives (x_j (nx t))) j) as [l|] eqn:Ll; [|discriminate Ej]. injection Ej as <-.
      rewrite (map_nth_error (HapFwdObs.place (otexts K qs t)) j (seq 0 _) (d := j)) by (rewrite (nth_error_nth' _ 0) by (rewrite length_seq; exact (nth_lt _ _ _ Ll)); rewrite List.seq_nth by exact (nth_lt _ _ _ Ll); reflexivity).
      f_equal. symmetry. eapply life_place; [..|exact El|exact Ew|exact Ll]; first [eassumption|exact (pa_os _ _ _ _ _ _ _ _ _ _ Pa)]. }
  destruct X as (us & n & Vt & Os). rewrite Os.
  assert (Sn : Seen h M k (FTook c i a e) <-> In (i, (a, e)) (took_ us n)).
  { rewrite <- Vt. split; [intros F; inversion F as [c0 f Vf| | | | |]; subst; inversion Vf; subst; assumption|intros E; apply (SE_view _ _ _ _ _ _ c), VF_took; exact E]. }
  rewrite Sn. split.
  - intros I. apply (took_from cap) in I as (Li & -> & ->). rewrite (map_nth_error (HapFwdObs.place us) i (seq 0 n) (d := i)); [reflexivity|]. rewrite (nth_error_nth' _ 0) by (rewrite length_seq; exact Li). rewrite List.seq_nth by exact Li. reflexivity.
  - intros E. pose proof (nth_lt _ _ _ E) as Li. rewrite length_map, length_seq in Li. rewrite (map_nth_error (HapFwdObs.place us) i (seq 0 n) (d := i)) in E by (rewrite (nth_error_nth' _ 0) by (rewrite length_seq; exact Li); rewrite List.seq_nth by exact Li; reflexivity). injection E as <- <-. exact (took_in us n i Li).
Qed.
End GEN.
