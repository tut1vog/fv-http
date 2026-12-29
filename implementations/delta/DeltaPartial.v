(** * IV1007 (file DeltaPartial): what is read of a message that is not read
      to its end

    [Halfway s c w i a z]: in the state [s] the reader of a line is in the
    message of exchange [i], which it takes to begin at the octet [a], and
    has looked at the octets before [z].  Each case is of that reader's own
    state:
    - HAProxy in a request: its counters of what it consumed
      ([HapTaken.taking]);
    - nginx in a request: its request object ([NgxPartial.ngx_ip]);
    - HAProxy in a response, also in its head: how far the parser has looked;
    - the client in a response: every place up to which it may have looked
      in what it got, without having found an end before.

    [halfway_put], [halfway_gave]: such a message begins where a message of
    the sender begins, it is that of the same exchange, and nothing after its
    end or not yet sent was looked at.  [client_look]: the place where the
    client of the model has looked is one of these.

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
From IVDelta Require Import DeltaLaid DeltaSeen DeltaReply DeltaOwn.
Lemma put_part us s i x : nth_error us i = Some x -> at_us us i < s -> In (i, at_us us i, length x) (put_ us s).
Proof. intros E L. unfold put_. apply filter_In. split; [|cbn [fst snd]; apply Nat.ltb_lt; exact L]. apply in_map_iff. exists (i, x). split; [reflexivity|]. exact (nth_error_In _ _ (num_nth _ _ _ E)). Qed.
Lemma xlen_us us k : xlen k us = at_us us k.
Proof. reflexivity. Qed.
(** Of texts one behind the other, the octet where one begins is in no other. *)
Lemma us_one us p n : at_us us p <= at_us us n < at_us us (Datatypes.S p) -> at_us us n < at_us us (Datatypes.S n) -> p = n.
Proof.
  intros (L1 & L2) L3. destruct (Nat.lt_trichotomy p n) as [Q|[Q|Q]]; [|exact Q|].
  - pose proof (at_us_mono us (Datatypes.S p) n Q). lia.
  - pose proof (at_us_mono us (Datatypes.S n) p Q). lia.
Qed.
Lemma run_all l : forall a z (o : bytes), HapRelay.Run a (map ev_at l) z -> z <= length o -> a + at_us (map (fun y => at_place o (ev_at y)) l) (length l) = z.
Proof.
  induction l as [|y l IH]; intros a z o R Lz; [cbn in *; unfold at_us; cbn; lia|]. assert (Ly : a <= fst (ev_at y) /\ fst (ev_at y) < snd (ev_at y) /\ snd (ev_at y) <= z) by (apply (run_le _ _ _ R); left; reflexivity).
  cbn [map HapRelay.Run] in R. destruct (ev_at y) as (b, c) eqn:Ey. destruct R as (-> & Lb & R). cbn [fst snd] in Ly. assert (Lp : length (at_place o (a, c)) = c - a) by (unfold at_place; cbn [fst snd]; rewrite length_firstn, length_skipn; lia).
  pose proof (IH c z o R Lz) as Q. unfold at_us in *. cbn [map length firstn concat]. rewrite Ey, length_app, Lp. lia.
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

Local Abbreviation text s := (text K s).
Local Abbreviation fr t := (s_f K (h_s K (t_e K t))).
(** The place in a message, by its reader; [i]: which one it is, counted by
    the reader. *)
Inductive Halfway (s : str) : conn -> dir -> nat -> nat -> nat -> Prop :=
| HW_hap_ask sp : HapTaken.taking K (fr (at_t s)) = Some sp -> Halfway s Front ToServer (nreq K (fr (at_t s))) (fst sp) (snd sp)
| HW_ngx_ask sp : NgxPartial.ngx_ip (x_j (nx (at_t s))) = Some sp -> Halfway s Back ToServer (length (j_lives (x_j (nx (at_t s))))) (fst sp) (snd sp)
| HW_hap_rsp m : reading (hp (at_t s)) = Some m -> 0 < pl_up K (st_p K s) ->
    Halfway s Back ToClient (now_up (hp (at_t s))) (p_pos (hp (at_t s))) (p_pos (hp (at_t s)) + pl_up K (st_p K s))
| HW_cli_rsp q z : let k := t_k K (at_t s) in nth_error qs (c_here k) = Some q -> c_pos k < z <= st_got K s ->
    (forall n, ~ RplyPlus.c_end rp (req_method q) (firstn (pred (z - c_pos k)) (skipn (c_pos k) (firstn (st_got K s) (text s)))) n) ->
    Halfway s Front ToClient (c_here k) (c_pos k) z.

Lemma parts__ h M k : SDom h M -> k <= M -> FRun (h k) /\ Env2 (at_t (h k)) /\ TRun (at_t (h k)) /\ plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (st_p K (h k)).
Proof. intros D L. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E0). split; [exact R|]. split; [exact E0|]. assert (P : plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (st_p K (h k))) by (eapply RplyStream.under; exact R). split; [eapply forgets_run; exact P|exact P]. Qed.
Lemma octet_seen_ h M k c w x : SDom h M -> k <= M -> x < length (line_out K c w (h k)) ->
    match w with
    | ToServer => exists i a n, Seen h M k (FPut c i a n) /\ a <= x < a + n
    | ToClient => (exists p i a t fin, Seen h M k (FGave c p i a t fin) /\ a <= x < a + length t) \/ exists g, c = Front /\ Seen h M k (FGoing g) /\ go_at g <= x < go_at g + length (go_text g)
    end.
Proof. eapply octet_seen; eassumption. Qed.
(** ** A request *)
Theorem halfway_put h M k c i a z : SDom h M -> k <= M -> Halfway (h k) c ToServer i a z ->
  exists n, Seen h M k (FPut c i a n) /\ a < z <= a + n /\ z <= length (line_out K c ToServer (h k)).
Proof.
  intros D L H. destruct (parts__ h M k D L) as (R & E0 & Rn & _). inversion H as [sp T|sp T| |]; subst; set (t := at_t (h k)) in *.
  - assert (X : HapTaken.done_count K (fr t) = nreq K (fr t) /\ nreq K (fr t) < length qs /\ fst sp = fst (HapFwdObs.place (map ser qs) (HapTaken.done_count K (fr t))) /\ fst sp < snd sp /\ snd sp <= snd (HapFwdObs.place (map ser qs) (HapTaken.done_count K (fr t))) /\ snd sp <= length (h_c K (t_e K t))) by (eapply taking_is; eassumption).
    destruct X as (Q & Lq & F & L1 & L2 & L3). rewrite Q in *. destruct (nth_some qs _ Lq) as (q & Eq). pose proof (map_nth_error ser _ _ Eq) as Es. unfold HapFwdObs.place in F, L2. cbn [fst snd] in F, L2. rewrite !xlen_us in *. rewrite (at_us_S _ _ _ Es) in L2.
    exists (length (ser q)). split; [|split; [lia|exact L3]]. apply (SE_view _ _ _ _ _ _ Front), VF_put. unfold down_state. cbn [v_put]. rewrite F. apply put_part; [exact Es|]. fold t. lia.
  - assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn). pose proof (e2_env _ _ _ _ _ _ _ E0) as Ev.
    assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K t) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n1 & Pa). destruct (pa_got _ _ _ _ _ _ _ _ _ _ Pa) as (z0 & Ew). pose proof (proj1 (pa_bound _ _ _ _ _ _ _ _ _ _ Pa)) as Lb.
    assert (El : elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (nx t)) (x_e (nx t))) by (eapply ngx_run; eassumption). pose proof (sc_short _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ Ev)) as Sh. pose proof (sc_going _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ Ev)) as Go.
    assert (X : let n := length (j_lives (x_j (nx t))) in n < length (otexts K qs t) /\ fst sp = fst (HapFwdObs.place (otexts K qs t) n) /\ fst sp < snd sp /\ snd sp <= snd (HapFwdObs.place (otexts K qs t) n) /\ snd sp <= length (j_got (x_j (nx t)))) by (eapply ip_place; [..|exact El|exact Ew|exact Go|exact T]; first [eassumption|exact (pa_os _ _ _ _ _ _ _ _ _ _ Pa)]).
    cbv zeta in X. destruct X as (Lq & F & L1 & L2 & L3). destruct (nth_some _ _ Lq) as (u & Eu). unfold HapFwdObs.place in F, L2. cbn [fst snd] in F, L2. rewrite !xlen_us in *. rewrite (at_us_S _ _ _ Eu) in L2.
    assert (L4 : snd sp <= length (sent_of K (h_s K (t_e K t)))) by exact (Nat.le_trans _ _ _ L3 Lb).
    exists (length u). split; [|split; [lia|exact L4]]. apply (SE_view _ _ _ _ _ _ Back), VF_put. unfold up_state. cbn [v_put]. fold t. rewrite F. apply put_part; [exact Eu|]. lia.
Qed.
(** ** A response *)
Lemma hap_look h M k m : SDom h M -> k <= M -> reading (hp (at_t (h k))) = Some m -> 0 < pl_up K (st_p K (h k)) ->
  exists p a t fin, Seen h M k (FGave Back p (now_up (hp (at_t (h k)))) a t fin) /\ a = p_pos (hp (at_t (h k))) /\ a + pl_up K (st_p K (h k)) <= a + length t /\ a + pl_up K (st_p K (h k)) <= length (line_out K Back ToClient (h k)).
Proof.
  intros D L Rd Lu0. destruct (parts__ h M k D L) as (R & E0 & Rn & P). set (t := at_t (h k)) in *. set (p := st_p K (h k)) in *.
  assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). pose proof (ah_up _ _ _ _ A) as Lu. pose proof (ah_first _ _ _ _ A m Rd) as Lf. fold t in Lu, Lf.
  assert (Nw : waits (hp t) <> []) by (intros Q; rewrite Q in Lu; cbn in Lu; lia).
  assert (X : p_pos (hp t) = length (NgxInterim.texts (firstn (nR t) (x_e (nx t)))) /\ (exists z, NgxInterim.texts (x_e (nx t)) = p_in (hp t) ++ z) /\
    forall m, reading (hp t) = Some m -> waits (hp t) <> [] -> exists te, nth_error (x_e (nx t)) (nR t) = Some te /\ t_no te = now_up (hp t) /\ forall rest, done m (t_txt te ++ rest) = Some (length (t_txt te))) by (eapply up_next; eassumption).
  destruct X as (Ps & (z & Tz) & Nx). destruct (Nx m Rd Nw) as (te & Em & No & Dn).
  assert (Lp : p_pos (hp t) <= length (p_in (hp t))) by (eapply places; eassumption).
  assert (Wx : exists y, waits (hp t) ++ z = t_txt te ++ y).
  { exists (NgxInterim.texts (skipn (Datatypes.S (nR t)) (x_e (nx t)))). unfold waits. rewrite <- skipn_less, <- Tz by exact Lp. rewrite Ps.
    rewrite <- (firstn_skipn (nR t) (x_e (nx t))) at 2. rewrite NgxInterim.texts_app, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite (skipn_nth _ _ _ Em). reflexivity. }
  destruct Wx as (y & Wx).
  assert (Le : pl_up K p <= length (t_txt te)).
  { destruct (Nat.le_gt_cases (pl_up K p) (length (t_txt te))) as [Q|Q]; [exact Q|exfalso]. destruct (front_of cap _ _ _ _ (pred (pl_up K p)) Wx ltac:(lia)) as (r & Fr). rewrite Fr, Dn in Lf. discriminate Lf. }
  exists (nR t), (p_pos (hp t)), (t_txt te), (t_fin te). split; [|split; [reflexivity|split; [lia|]]].
  - assert (Ex : nth_error (up_items K t) (nR t) = Some (t_no te, t_fin te, t_txt te)) by exact (map_nth_error (fun te => (t_no te, t_fin te, t_txt te)) _ _ Em).
    assert (Pu : p_pos (hp t) = at_us (txs (up_items K t)) (nR t)) by (rewrite Ps; unfold at_us, NgxInterim.texts, txs, up_items; rewrite map_map, firstn_map; reflexivity). rewrite Pu, <- No.
    apply (SE_view _ _ _ _ _ _ Back), VF_gave. unfold up_state. cbn [v_gave]. fold t. exact (gave_nth _ _ _ _ (nth_lt _ _ _ Ex) Ex).
  - assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn). assert (Od : EOrder K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 (gof K (t_e K t))) by (eapply early_order; eassumption). destruct (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Od) as (w & Ew).
    assert (Lwi : length (p_in (hp t)) <= length (i_wire (x_i (nx t)))) by (apply (f_equal (@length _)) in Ew; rewrite length_app in Ew; exact (eq_ind_r (fun q => length (p_in (hp t)) <= q) (Nat.le_add_r _ _) Ew)).
    unfold waits in Lu. rewrite length_skipn in Lu. refine (Nat.le_trans _ _ _ _ Lwi). lia.
Qed.
(** The client's log is a front part of what HAProxy wrote, and it reads on
    where the next response of HAProxy begins. *)
Lemma cli_next h M k q z : SDom h M -> k <= M -> let s := h k in let k0 := t_k K (at_t s) in nth_error qs (c_here k0) = Some q -> c_pos k0 < z <= st_got K s ->
  (forall n, ~ RplyPlus.c_end rp (req_method q) (firstn (pred (z - c_pos k0)) (skipn (c_pos k0) (firstn (st_got K s) (text s)))) n) ->
  let n := length (c_evs k0) in let I := out_items K s ++ last_item K s in
  at_us (txs I) n = c_pos k0 /\ exists fin u, nth_error I n = Some (c_here k0, fin, u) /\ z <= c_pos k0 + length u /\
    (n < length (out_items K s) \/ n = length (out_items K s) /\ c_pos k0 = wr0 (at_t s) /\ exists c, st_c K s = Some c /\ u = the_part K (st_p K s) c /\ c_here k0 = no_of K s /\ fin = true).
Proof.
  intros D L s k0 Eq (Lz0 & Lz) Ne n I. destruct (parts__ h M k D L) as (R & E0 & Rn & _). fold s in R, E0, Rn. set (t := at_t s) in *.
  assert (Iv : SInv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs s) by (eapply sinv; exact R). destruct Iv as [_ (_ & (_ & I1) & I2) _ _ _ _ _ _ _].
  assert (Lt : z <= length (text s)) by exact (Nat.le_trans _ _ _ Lz (Nat.le_trans _ _ _ I1 I2)).
  assert (Sk : Speaks qs (p_out (hp t)) (wrote t)) by (eapply speaks; eassumption). assert (Ce : c_evs k0 = firstn n (wrote t)) by (eapply HccTwoFirst.client_events; eassumption). destruct Sk as [S1 S2 S3].
  assert (Tx : txs (out_items K s) = map (fun y => at_place (p_out (hp t)) (ev_at y)) (wrote t)) by (unfold txs, out_items; rewrite map_map; reflexivity).
  assert (Lo : length (out_items K s) = length (wrote t)) by (unfold out_items; apply length_map). assert (Lx : length (txs (out_items K s)) = length (wrote t)) by (unfold txs; rewrite length_map; exact Lo).
  assert (Ln : n <= length (wrote t)) by (pose proof (f_equal (@length _) Ce) as Q; rewrite length_firstn in Q; fold n in Q; lia).
  assert (Ai : at_us (txs I) n = at_us (txs (out_items K s)) n) by (unfold I, txs; rewrite map_app; apply at_us_old; fold (txs (out_items K s)); lia). rewrite Ai.
  destruct (Nat.lt_ge_cases n (length (wrote t))) as [Q|Q].
  - destruct (nth_some _ _ Q) as (x & Ex). pose proof (run_us _ 0 _ (p_out (hp t)) S1 (le_n _) n x Ex) as Ea. cbn [Nat.add] in Ea. rewrite <- Tx in Ea.
    pose proof (run_start _ _ _ _ _ S1 Ex) as Sa. rewrite <- Ce in Sa. fold (c_pos k0) in Sa. rewrite Ea in Sa. cbn [fst] in Sa. split; [exact Sa|].
    assert (Nx : ev_no x = c_here k0) by (rewrite (S2 n x Ex), <- Ce; reflexivity).
    set (u := at_place (p_out (hp t)) (ev_at x)) in *. exists (ev_fin x), u.
    assert (Ei : nth_error (out_items K s) n = Some (c_here k0, ev_fin x, u)) by (rewrite <- Nx; exact (map_nth_error (ev_tx (p_out (hp t))) _ _ Ex)).
    split; [unfold I; rewrite nth_error_app1 by (rewrite Lo; exact Q); exact Ei|]. split; [|left; rewrite Lo; exact Q].
    rewrite <- Nx in Eq. destruct (S3 n x q Ex Eq) as (w & (c & Sy) & _).
    assert (Dn : forall rest, RplyPlus.c_end rp (req_method q) (u ++ rest) (length u)).
    { intros rest. exists w, rest, c. split; [exact (Resp_mono _ rp (rprofile_le_strict rp) _ _ _ _ _ _ (Sy rest))|rewrite length_app; reflexivity]. }
    pose proof (run_le _ _ _ S1 (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))) as Bx.
    assert (F1 : fst (ev_at x) = c_pos k0) by (rewrite Ea; exact Sa).
    assert (Wx : exists y, skipn (c_pos k0) (text s) = u ++ y).
    { exists (skipn (snd (ev_at x)) (text s)). assert (Eu : u = at_place (text s) (ev_at x)). { unfold u, at_place, RplyStream.text. fold t. rewrite skipn_less by lia. symmetry. apply less_front; [exact cap|]. rewrite length_skipn. lia. }
      rewrite Eu. unfold at_place. rewrite <- F1. rewrite <- (firstn_skipn (snd (ev_at x) - fst (ev_at x)) (skipn (fst (ev_at x)) (text s))) at 1. f_equal. rewrite List.skipn_skipn. f_equal. lia. }
    destruct Wx as (y & Wx). destruct (Nat.le_gt_cases (z - c_pos k0) (length u)) as [Z|Z]; [lia|exfalso].
    assert (Sg : skipn (c_pos k0) (firstn (st_got K s) (text s)) = firstn (st_got K s - c_pos k0) (u ++ y)) by (rewrite skipn_firstn_comm, Wx; reflexivity).
    apply (Ne (length u)). rewrite Sg, firstn_firstn, Nat.min_l by lia. rewrite firstn_app, firstn_all2 by lia. apply Dn.
  - assert (En : n = length (wrote t)) by lia. pose proof (run_all _ 0 _ (p_out (hp t)) S1 (le_n _)) as Al. cbn [Nat.add] in Al. rewrite <- Tx, <- En in Al.
    assert (Cw : c_evs k0 = wrote t) by (rewrite Ce, firstn_all2 by lia; reflexivity). assert (Cp : c_pos k0 = wr0 t) by (unfold c_pos; rewrite Cw; exact (run_stop _ _ _ S1)).
    split; [rewrite Cp; exact Al|]. unfold RplyStream.text in Lt. fold t in Lt. rewrite length_app, <- Cp in Lt. destruct (st_c K s) as [c|] eqn:Ec; [|cbn in Lt; lia].
    exists true, (the_part K (st_p K s) c). assert (Hn : c_here k0 = no_of K s) by (unfold c_here, no_of; rewrite Cw; reflexivity).
    split; [|split; [lia|right; rewrite Lo; split; [exact En|split; [exact Cp|eauto 6]]]]. unfold I. rewrite nth_error_app2 by (rewrite Lo; lia). rewrite Lo, En, Nat.sub_diag. unfold last_item. rewrite Ec, Hn. reflexivity.
Qed.
Theorem halfway_gave h M k c i a z : SDom h M -> k <= M -> Halfway (h k) c ToClient i a z -> a < z /\ z <= length (line_out K c ToClient (h k)) /\
  ((exists p t fin, Seen h M k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ Seen h M k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros D L H. inversion H as [| |m Rd Lu|q z0 k0 Eq Lz Ne]; subst.
  - destruct (hap_look h M k m D L Rd Lu) as (p & a & t & fin & G & Ea & L1 & L2). rewrite <- Ea. split; [lia|]. split; [exact L2|]. left. eauto 6.
  - destruct (cli_next h M k q z D L Eq Lz Ne) as (Ap & fin & u & Ei & Lu & Wh). fold k0 in Ap, Ei, Lu, Wh. set (n := length (c_evs k0)) in *. set (I := out_items K (h k) ++ last_item K (h k)) in *.
    destruct (parts__ h M k D L) as (R & _). assert (Iv : SInv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (h k)) by (eapply sinv; exact R). destruct Iv as [_ (_ & (_ & I1) & I2) _ _ _ _ _ _ _].
    assert (Lo : z <= length (line_out K Front ToClient (h k))) by (unfold line_out; rewrite length_firstn; lia). split; [lia|]. split; [exact Lo|].
    assert (An : at_us (txs I) (Datatypes.S n) = c_pos k0 + length u) by (rewrite (at_us_S _ _ u) by exact (map_nth_error snd _ _ Ei); rewrite Ap; reflexivity).
    assert (Oc : (exists p i a t fin, Seen h M k (FGave Front p i a t fin) /\ a <= c_pos k0 < a + length t) \/ exists g, Front = Front /\ Seen h M k (FGoing g) /\ go_at g <= c_pos k0 < go_at g + length (go_text g)) by (eapply (octet_seen_ h M k Front ToClient); [exact D|exact L|lia]).
    destruct Oc as [(p & i & a & t & f1 & G & Ra)|(g & _ & G & Ra)].
    + left. pose proof G as G0. inversion G as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | | |p0 i0 a0 t0 f0 N| | | |]; subst. unfold down_state in N. cbn [v_gave] in N. fold I in N. apply gave_from in N as (_ & (x & Ex & Q)). injection Q as -> -> -> ->.
      assert (P : p = n). { apply (us_one (txs I)); rewrite ?(at_us_S _ p (snd x)) by exact (map_nth_error snd _ _ Ex); lia. } subst p. rewrite Ei in Ex. injection Ex as <-. cbn [fst snd] in *. rewrite Ap in G0. eauto 6.
    + right. exists g. split; [reflexivity|]. split; [exact G|]. inversion G as [c0 f Vf|g0 Eg| | | |]; subst; [inversion Vf|]. unfold going_state in Eg. destruct (st_c K (h k)) as [cu|] eqn:Ec; [|discriminate Eg]. destruct (_ && _); [|discriminate Eg]. injection Eg as <-. cbn [go_at go_no go_text] in *.
      destruct Wh as [Q|(_ & Cp & c & Ec' & -> & Hn & _)]; [exfalso|injection Ec' as <-; auto].
      assert (W : at_us (txs I) (Datatypes.S n) <= wr0 (at_t (h k))).
      { assert (Rn : TRun (at_t (h k))) by (destruct (parts__ h M k D L) as (_ & _ & X & _); exact X). assert (E0 : Env2 (at_t (h k))) by (destruct (parts__ h M k D L) as (_ & X & _); exact X).
        assert (W : HapRelay.Run 0 (map ev_at (wrote (at_t (h k)))) (length (p_out (hp (at_t (h k))))) /\ RespEvents.Counted (wrote (at_t (h k)))) by (eapply w_places; eassumption). pose proof (run_all _ 0 _ (p_out (hp (at_t (h k)))) (proj1 W) (le_n _)) as Al. cbn [Nat.add] in Al.
        assert (Tx : txs (out_items K (h k)) = map (fun y => at_place (p_out (hp (at_t (h k)))) (ev_at y)) (wrote (at_t (h k)))) by (unfold txs, out_items; rewrite map_map; reflexivity). rewrite <- Tx in Al.
        assert (Lq : length (out_items K (h k)) = length (wrote (at_t (h k)))) by (unfold out_items; apply length_map). rewrite <- Al, <- Lq. unfold I, txs. rewrite map_app, at_us_old by (rewrite length_map; lia). apply at_us_mono. lia. }
      lia.
Qed.
(** The client's own place of the model, which it moves by looking. *)
Theorem client_look h M k q : SDom h M -> k <= M -> nth_error qs (c_here (t_k K (at_t (h k)))) = Some q -> 0 < pl_cli K (st_p K (h k)) ->
  Halfway (h k) Front ToClient (c_here (t_k K (at_t (h k)))) (c_pos (t_k K (at_t (h k)))) (c_pos (t_k K (at_t (h k))) + pl_cli K (st_p K (h k))).
Proof.
  intros D L Eq L0. destruct (parts__ h M k D L) as (R & E0 & Rn & P). set (s := h k) in *. set (t := at_t s) in *.
  assert (A : Ahead K rp qs (st_p K s)) by (eapply ahead; eassumption). pose proof (ah_cli _ _ _ _ A) as Lu. assert (Lp : c_pos (t_k K t) <= length (c_got (t_k K t))) by (eapply places; eassumption).
  assert (Iv : SInv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs s) by (eapply sinv; exact R). destruct Iv as [_ (_ & (I0 & I1) & I2) _ _ _ _ _ _ _].
  unfold RplyPlus.cwaits in Lu. fold t in Lu, I0. rewrite length_skipn in Lu. apply (HW_cli_rsp s q); [exact Eq|fold t; lia|]. fold t. replace (c_pos (t_k K t) + pl_cli K (st_p K s) - c_pos (t_k K t)) with (pl_cli K (st_p K s)) by lia.
  destruct (RplyPlus.asks K qs t) as [m|] eqn:As; [|exfalso; pose proof (ah_cnone _ _ _ _ A As); lia]. pose proof (ah_cfirst _ _ _ _ A m As) as F. pose proof As as As'. unfold RplyPlus.asks in As'. rewrite Eq in As'. destruct (_ <? _) in As'; [|discriminate As']. injection As' as <-.
  assert (Gt : exists y, p_out (hp t) = c_got (t_k K t) ++ y) by (eapply HccTwoFirst.t_got; eassumption). destruct Gt as (y & Gt).
  assert (E : firstn (pred (pl_cli K (st_p K s))) (skipn (c_pos (t_k K t)) (firstn (st_got K s) (text s))) = firstn (pred (pl_cli K (st_p K s))) (RplyPlus.cwaits K t)); [|intros n; rewrite E; exact (F n)].
  unfold RplyPlus.cwaits. rewrite skipn_firstn_comm, firstn_firstn, Nat.min_l by lia. unfold RplyStream.text. fold t. rewrite Gt, <- app_assoc, skipn_less by exact Lp. apply less_front; [exact cap|]. rewrite length_skipn. lia.
Qed.
End GEN.
