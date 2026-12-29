(** * IV1011 (file DeltaPlaces): where each message lies, by its number

    [ask_at c s i]: where the request number [i] of a connection begins;
    [rsp_at c s p]: where the response number [p] begins, of all that were
    written.  Both are read from the state [s].
    - [rsp_own], [rsp_back]: the place of a response is that in HAProxy's own
      record of what it wrote, and in its own record of what it read;
      [rsp_way]: the one that is being passed on is at the present places;
    - [wrote_at], [gave_at], [way_at], [asked_at]: the facts of a message have
      that place, the number of that message, and no other;
    - [fwd_asked]: what was forwarded, the client has asked at that place;
    - [passed_from]: the response of nginx that a response of HAProxy was made
      of, and the request that it answers; [passing_from]: the same while it
      is being passed on;
    - [from_one], [from_apart]: that origin is one, and two responses have
      two, whatever is in them;
    - [begun_at]: a response that counts as begun begins at a place up to
      which the octets were sent.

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
From IVDelta Require Import DeltaLaid DeltaSeen DeltaReply DeltaOwn DeltaPartial.
(** In a run of places, and in texts laid one after the other, each octet is
    in one of them. *)
Lemma run_find l : forall a z, HapRelay.Run a (map ev_at l) z -> forall x, a <= x < z -> exists p e, nth_error l p = Some e /\ fst (ev_at e) <= x < snd (ev_at e).
Proof.
  induction l as [|y l IH]; intros a z R x Lx; [cbn in R; lia|]. cbn [map HapRelay.Run] in R. destruct (ev_at y) as (b, c) eqn:Ey. destruct R as (-> & Lb & R). destruct (Nat.lt_ge_cases x c) as [Q|Q].
  - exists 0, y. rewrite Ey. split; [reflexivity|cbn; lia].
  - destruct (IH _ _ R x ltac:(lia)) as (p & e & E & W). exists (Datatypes.S p), e. auto.
Qed.
Lemma us_find us n x : x < at_us us n -> exists i, i < n /\ at_us us i <= x < at_us us (Datatypes.S i).
Proof.
  induction n as [|n IH]; intros L; [unfold at_us in L; cbn in L; lia|]. destruct (Nat.lt_ge_cases x (at_us us n)) as [Q|Q]; [|exists n; auto]. destruct (IH Q) as (i & Li & R). exists i. auto.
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
Local Abbreviation SJRel := (SJRel K B qs ck cd sd su hr).
Local Abbreviation sources := (sources K).

Local Abbreviation reqs c s := (match c with Front => map ser qs | Back => otexts K qs (at_t s) end).
Local Abbreviation rsps c s := (match c with Front => out_items K s ++ last_item K s | Back => up_items K (at_t s) end).
Definition ask_at (c : conn) (s : str) (i : nat) : nat := at_us (reqs c s) i.
Definition rsp_at (c : conn) (s : str) (p : nat) : nat := at_us (txs (rsps c s)) p.
Lemma parts__ h M k : SDom h M -> k <= M -> FRun (h k) /\ Env2 (at_t (h k)) /\ TRun (at_t (h k)).
Proof. intros D L. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E0). split; [exact R|]. split; [exact E0|]. eapply forgets_run; eapply RplyStream.under; exact R. Qed.
Lemma out_txs s : txs (out_items K s) = map (fun y => at_place (p_out (hp (at_t s))) (ev_at y)) (wrote (at_t s)).
Proof. unfold txs, out_items. rewrite map_map. reflexivity. Qed.
Lemma out_len s : length (txs (out_items K s)) = length (wrote (at_t s)).
Proof. rewrite out_txs. apply length_map. Qed.
Lemma front_old s p : p <= length (wrote (at_t s)) -> rsp_at Front s p = at_us (txs (out_items K s)) p.
Proof. intros Lp. unfold rsp_at, txs. rewrite map_app. apply at_us_old. fold (txs (out_items K s)). rewrite out_len. exact Lp. Qed.
(** HAProxy's record of a response that it wrote has the same place. *)
Theorem rsp_own h M k p x : SDom h M -> k <= M -> nth_error (wrote (at_t (h k))) p = Some x -> ev_at x = (rsp_at Front (h k) p, rsp_at Front (h k) (Datatypes.S p)).
Proof.
  intros D L Ex. destruct (parts__ h M k D L) as (R & E0 & Rn). assert (W : HapRelay.Run 0 (map ev_at (wrote (at_t (h k)))) (length (p_out (hp (at_t (h k))))) /\ RespEvents.Counted (wrote (at_t (h k)))) by (eapply w_places; eassumption).
  pose proof (nth_lt _ _ _ Ex) as Lp. rewrite !front_old by lia. rewrite out_txs. exact (run_us _ 0 _ _ (proj1 W) (le_n _) p x Ex).
Qed.
Theorem rsp_back h M k m r : SDom h M -> k <= M -> nth_error (lr (at_t (h k))) m = Some r -> ev_at r = (rsp_at Back (h k) m, rsp_at Back (h k) (Datatypes.S m)).
Proof.
  intros D L Er. destruct (parts__ h M k D L) as (R & E0 & Rn). set (t := at_t (h k)) in *. assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn). pose proof (e2_env _ _ _ _ _ _ _ E0) as Ev.
  assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K t) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n1 & Pa).
  assert (Mt : lr t = firstn (nR t) (NgxInterim.put 0 (x_e (nx t))) /\ forall m0 r, nth_error (lr t) m0 = Some r -> exists te, nth_error (x_e (nx t)) m0 = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (hp t)) (ev_at r) = t_txt te) by (eapply matches; eassumption).
  rewrite (proj1 Mt), nth_error_firstn in Er. destruct (_ <? _) in Er; [|discriminate Er]. destruct (put_us _ _ _ _ Er) as (te & Et & ->). cbn [ev_at Nat.add]. unfold rsp_at, txs, up_items. fold t. rewrite map_map. reflexivity.
Qed.
(** The one that is being passed on. *)
Theorem rsp_way h M k c : SDom h M -> k <= M -> st_c K (h k) = Some c -> rsp_at Front (h k) (length (wrote (at_t (h k)))) = wr0 (at_t (h k)) /\ rsp_at Back (h k) (nR (at_t (h k))) = p_pos (hp (at_t (h k))).
Proof.
  intros D L Ec. destruct (parts__ h M k D L) as (R & E0 & Rn). split.
  - assert (W : HapRelay.Run 0 (map ev_at (wrote (at_t (h k)))) (length (p_out (hp (at_t (h k))))) /\ RespEvents.Counted (wrote (at_t (h k)))) by (eapply w_places; eassumption).
    rewrite front_old by apply le_n. rewrite out_txs. exact (run_all _ 0 _ _ (proj1 W) (le_n _)).
  - assert (X : p_pos (hp (at_t (h k))) = length (NgxInterim.texts (firstn (nR (at_t (h k))) (x_e (nx (at_t (h k))))))) by (eapply up_next; eassumption). rewrite X. unfold rsp_at, at_us, NgxInterim.texts, txs, up_items. rewrite map_map, firstn_map. reflexivity.
Qed.
Lemma made_len s : made K s <= length (wrote (at_t s)).
Proof. unfold made. apply started_le. Qed.
(** Which responses HAProxy has begun to send: those that begin before the
    octets that it has sent end.  The others wait in its buffer. *)
Theorem begun_is h M k p x : SDom h M -> k <= M -> nth_error (wrote (at_t (h k))) p = Some x -> p < made K (h k) <-> rsp_at Front (h k) p <= st_out K (h k).
Proof.
  intros D L Ex. destruct (parts__ h M k D L) as (R & E0 & Rn). assert (W : HapRelay.Run 0 (map ev_at (wrote (at_t (h k)))) (length (p_out (hp (at_t (h k))))) /\ RespEvents.Counted (wrote (at_t (h k)))) by (eapply w_places; eassumption).
  pose proof (started_is _ (st_out K (h k)) _ _ (proj1 W) _ _ Ex) as X. rewrite (rsp_own h M k p x D L Ex) in X. exact X.
Qed.
Theorem wrote_at h M k p x : SDom h M -> k <= M -> nth_error (wrote (at_t (h k))) p = Some x -> p < made K (h k) ->
  Seen h M k (FGave Front p (ev_no x) (rsp_at Front (h k) p) (at_place (p_out (hp (at_t (h k)))) (ev_at x)) (ev_fin x)).
Proof.
  intros D L Ex Lp. assert (Ei : nth_error (out_items K (h k) ++ last_item K (h k)) p = Some (ev_no x, ev_fin x, at_place (p_out (hp (at_t (h k)))) (ev_at x))) by (apply nth_old; exact (map_nth_error (ev_tx (p_out (hp (at_t (h k))))) _ _ Ex)).
  apply (SE_view _ _ _ _ _ _ Front), VF_gave. unfold down_state. cbn [v_gave]. refine (gave_nth _ _ p _ _ Ei). lia.
Qed.
Theorem gave_at h M k m te : nth_error (x_e (nx (at_t (h k)))) m = Some te -> Seen h M k (FGave Back m (t_no te) (rsp_at Back (h k) m) (t_txt te) (t_fin te)).
Proof.
  intros Et. assert (Ex : nth_error (up_items K (at_t (h k))) m = Some (t_no te, t_fin te, t_txt te)) by exact (map_nth_error (fun te => (t_no te, t_fin te, t_txt te)) _ _ Et).
  apply (SE_view _ _ _ _ _ _ Back), VF_gave. unfold up_state. cbn [v_gave]. exact (gave_nth _ _ _ _ (nth_lt _ _ _ Ex) Ex).
Qed.
Theorem way_at h M k c : SDom h M -> k <= M -> st_c K (h k) = Some c -> begun (h k) = true ->
  (exists g, Seen h M k (FGoing g) /\ go_nth g = length (wrote (at_t (h k))) /\ go_no g = no_of K (h k) /\ go_at g = wr0 (at_t (h k)) /\ go_text g = the_part K (st_p K (h k)) c /\ go_up g = (match st_fate K (h k) with RplyStream.Runs => false | _ => true end)) \/
  (Seen h M k (FGave Front (length (wrote (at_t (h k)))) (no_of K (h k)) (wr0 (at_t (h k))) (the_part K (st_p K (h k)) c) true) /\ st_fate K (h k) = RplyStream.Lost).
Proof.
  intros D L Ec Bg. destruct (parts__ h M k D L) as (R & E0 & Rn). assert (Md : made K (h k) = length (wrote (at_t (h k)))) by (eapply started_all; [..|exact Rn|exact E0|eapply is_begun; exact Bg]; eassumption).
  destruct (dropped K (h k)) eqn:Dr; [right|left].
  - split; [|unfold dropped in Dr; rewrite Ec in Dr; destruct (st_fate K (h k)); [..|reflexivity]; rewrite ?andb_false_r in Dr; discriminate Dr].
    rewrite <- (proj1 (rsp_way h M k c D L Ec)). apply (SE_view _ _ _ _ _ _ Front), VF_gave. unfold down_state. cbn [v_gave]. rewrite Dr, Md.
    refine (gave_nth (out_items K (h k) ++ last_item K (h k)) _ _ (no_of K (h k), true, the_part K (st_p K (h k)) c) _ _); [lia|]. assert (Lo : length (out_items K (h k)) = length (wrote (at_t (h k)))) by (unfold out_items; apply length_map).
    rewrite nth_error_app2 by lia. rewrite Lo, Nat.sub_diag. unfold last_item. rewrite Ec. reflexivity.
  - eexists. split; [apply SE_going; unfold going_state; rewrite Ec, Bg, Dr; reflexivity|]. cbn. rewrite Md. auto 8.
Qed.
(** Which request a number stands for: the first begins at the beginning,
    and each other one where the server has read the one before to its end. *)
Theorem asked_at h M k c i : Asked_of K B qs h M k c i -> i = 0 /\ ask_at c (h k) i = 0 \/ exists j a, i = Datatypes.S j /\ Seen h M k (FTook c j a (ask_at c (h k) i)).
Proof.
  intros [->|(j & a & e & -> & T)]; [left; split; reflexivity|right]. exists j, a. split; [reflexivity|]. pose proof T as T0. inversion T as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | |i0 a0 e0 I| | | | |]; subst. destruct c; unfold down_state, up_state in I; cbn [v_took] in I; apply (took_from cap) in I as (_ & _ & ->); exact T0.
Qed.
Lemma seen_is_ h M J k f : SDom h M -> SJRel h M J -> k <= M -> Seen h M k f <-> FactAt K qs h J k f.
Proof. eapply seen_is; eassumption. Qed.
Lemma joint_there_ h M : SDom h M -> exists J, SJRel h M J.
Proof. intros D. eapply joint_there; eassumption. Qed.
(** Of which response of nginx HAProxy made its own; that one is the answer
    to the request that was forwarded for the request of the client. *)
Theorem passed_from h M k p x m : SDom h M -> k <= M -> nth_error (lw (at_t (h k))) p = Some (x, Some m) -> exists te rd md,
  nth_error (x_e (nx (at_t (h k)))) m = Some te /\ Seen h M k (FFrom p m rd md) /\ Seen h M k (FFwd (ev_no x) (t_no te)) /\ ev_fin x = t_fin te.
Proof.
  intros D L E. destruct (joint_there_ h M D) as (J & A).
  assert (S0 : nth_error (sources (h k)) p = Some (Some m)) by (unfold DeltaFlowJoint.sources; rewrite nth_error_app1 by (rewrite length_map; exact (nth_lt _ _ _ E)); exact (map_nth_error snd _ _ E)).
  assert (F : exists rd md, Seen h M k (FFrom p m rd md)) by (eapply cause_seen; eassumption). destruct F as (rd & md & F). pose proof F as F0. apply (proj1 (seen_is_ h M J k _ D A L)) in F. inversion F as [c1 f1 V1| |p0 c Ec Lc| | |]; subst; [inversion V1|].
  assert (X : exists te i, nth_error (x_e (nx (at_t (h k)))) (ca_src c) = Some te /\ HccWhose.Forwarded K qs (gof K (t_e K (at_t (h k)))) (t_n K (at_t (h k))) i (t_no te) /\
    ((exists x, nth_error (lw (at_t (h k))) p = Some (x, Some (ca_src c)) /\ ev_no x = i /\ ev_fin x = t_fin te) \/
     (exists cu, st_c K (h k) = Some cu /\ p = length (lw (at_t (h k))) /\ ca_src c = nR (at_t (h k)) /\ i = no_of K (h k) /\ t_fin te = true /\ t_no te = now_up (hp (at_t (h k)))))) by (eapply from_linked; eassumption).
  destruct X as (te & i & Et & Fw & [(x' & Ex' & Ni & Fi)|(cu & _ & Q & _)]); [|pose proof (nth_lt _ _ _ E); lia]. rewrite E in Ex'. injection Ex' as <-. subst i. exists te, (ca_read c), (ca_made c). split; [exact Et|]. split; [exact F0|]. split; [apply SE_fwd; exact Fw|exact Fi].
Qed.
Theorem passing_from h M k c : SDom h M -> k <= M -> st_c K (h k) = Some c -> exists te rd md,
  nth_error (x_e (nx (at_t (h k)))) (nR (at_t (h k))) = Some te /\ Seen h M k (FFrom (length (wrote (at_t (h k)))) (nR (at_t (h k))) rd md) /\ Seen h M k (FFwd (no_of K (h k)) (t_no te)) /\ t_no te = now_up (hp (at_t (h k))) /\ t_fin te = true.
Proof.
  intros D L E. destruct (joint_there_ h M D) as (J & A). assert (Lwr : length (wrote (at_t (h k))) = length (lw (at_t (h k)))) by (unfold evs; apply length_map). rewrite Lwr.
  assert (S0 : nth_error (sources (h k)) (length (lw (at_t (h k)))) = Some (Some (nR (at_t (h k))))) by (unfold DeltaFlowJoint.sources; rewrite E, nth_error_app2, length_map, Nat.sub_diag by (rewrite length_map; apply le_n); reflexivity).
  assert (F : exists rd md, Seen h M k (FFrom (length (lw (at_t (h k)))) (nR (at_t (h k))) rd md)) by (eapply cause_seen; eassumption). destruct F as (rd & md & F). pose proof F as F0. apply (proj1 (seen_is_ h M J k _ D A L)) in F. inversion F as [c1 f1 V1| |p0 c0 Ec Lc| | |]; subst; [inversion V1|].
  assert (X : exists te i, nth_error (x_e (nx (at_t (h k)))) (ca_src c0) = Some te /\ HccWhose.Forwarded K qs (gof K (t_e K (at_t (h k)))) (t_n K (at_t (h k))) i (t_no te) /\
    ((exists x, nth_error (lw (at_t (h k))) (length (lw (at_t (h k)))) = Some (x, Some (ca_src c0)) /\ ev_no x = i /\ ev_fin x = t_fin te) \/
     (exists cu, st_c K (h k) = Some cu /\ length (lw (at_t (h k))) = length (lw (at_t (h k))) /\ ca_src c0 = nR (at_t (h k)) /\ i = no_of K (h k) /\ t_fin te = true /\ t_no te = now_up (hp (at_t (h k)))))) by (eapply from_linked; eassumption).
  destruct X as (te & i & Et & Fw & [(x' & Ex' & _)|(cu & _ & _ & Q & -> & Fi & No)]); [pose proof (nth_lt _ _ _ Ex'); lia|]. exists te, (ca_read c0), (ca_made c0). split; [first [exact Et|congruence|rewrite <- Q; exact Et]|]. split; [rewrite Q; exact F0|]. split; [apply SE_fwd; exact Fw|auto].
Qed.
(** The request that was forwarded is one of which the client has sent some,
    and it lies at the place of its number. *)
Theorem fwd_asked h M k i j : SDom h M -> k <= M -> Seen h M k (FFwd i j) -> exists n, Seen h M k (FPut Front i (ask_at Front (h k) i) n).
Proof.
  intros D L F. destruct (parts__ h M k D L) as (R & E0 & Rn). set (t := at_t (h k)) in *.
  assert (Fw : HccWhose.Forwarded K qs (gof K (t_e K t)) (t_n K t) i j) by (inversion F as [c1 f1 V1| | | | |]; subst; [inversion V1|assumption]).
  destruct Fw as (_ & q & x & a & Eq & _ & (w & Ew & So) & _). change (s_f K (g_s K (gof K (t_e K t)))) with (fr t) in Ew.
  assert (Pn : HapTaken.upto K (fr t) <= length (had K B (h_s K (t_e K t))) /\ (0 < DeltaOnward.phase (HapDemux.d_st K (HapFeed.cur K (fr t))) -> at_us (map ser qs) (nreq K (fr t)) < HapTaken.upto K (fr t)) /\ at_us (map ser qs) (nreq K (fr t)) <= HapTaken.upto K (fr t)).
  { edestruct place_now with (t := t) as (q0 & _ & _ & Up & _ & _ & Ph & (Lo & _) & _); [..|split; [exact Up|split; [exact Ph|exact Lo]]]; eassumption. }
  destruct Pn as (Up & Ph & Lo). assert (Hs : length (had K B (h_s K (t_e K t))) <= length (h_c K (t_e K t))) by (eapply had_sent; eassumption).
  pose proof (map_nth_error ser _ _ Eq) as Es. assert (Lt : at_us (map ser qs) i < length (h_c K (t_e K t))).
  { pose proof (nth_lt _ _ _ Ew) as Li. rewrite seen_len in Li. destruct (Nat.lt_ge_cases i (nreq K (fr t))) as [Q|Q].
    - pose proof (at_us_mono (map ser qs) _ _ Q) as Mo. rewrite (at_us_S _ _ _ Es) in Mo. assert (0 < length (ser q)) by (unfold ser; repeat (rewrite length_app || cbn [length]); lia). lia.
    - assert (i = nreq K (fr t)) as -> by lia. rewrite seen_last in Ew. injection Ew as <-. destruct (so_some K _ _ So) as (l & _ & [(St & _)|(St & _)]); rewrite St in Ph; cbn in Ph; specialize (Ph ltac:(lia)); lia. }
  exists (length (ser q)). apply (SE_view _ _ _ _ _ _ Front), VF_put. unfold down_state. cbn [v_put]. exact (put_part _ _ _ _ Es Lt).
Qed.
(** Each response of HAProxy has one origin, whenever one looks. *)
Theorem from_one h M k k' p m m' rd rd' md md' : SDom h M -> k <= M -> k' <= M -> Seen h M k (FFrom p m rd md) -> Seen h M k' (FFrom p m' rd' md') -> m = m'.
Proof.
  intros D L L' F F'. destruct (joint_there_ h M D) as (J & A). apply (proj1 (seen_is_ h M J k _ D A L)) in F. apply (proj1 (seen_is_ h M J k' _ D A L')) in F'.
  inversion F as [c1 f1 V1| |p0 c Ec Lc| | |]; subst; [inversion V1|]. inversion F' as [c1 f1 V1| |p0 c' Ec' Lc'| | |]; subst; [inversion V1|]. rewrite Ec in Ec'. injection Ec' as <-. reflexivity.
Qed.
Theorem from_apart h M k p p' x x' m m' : SDom h M -> k <= M -> nth_error (lw (at_t (h k))) p = Some (x, Some m) -> nth_error (lw (at_t (h k))) p' = Some (x', Some m') -> p < p' -> m < m'.
Proof.
  intros D L E E' Q. destruct (parts__ h M k D L) as (R & E0 & Rn).
  assert (X : m < m' /\ nth_error (lw (at_t (h k))) p = Some (x, Some m) /\ nth_error (lw (at_t (h k))) p' = Some (x', Some m')) by (eapply apart_stay; [..|exact Rn|apply W_here|exact E0|exact E|exact E'|exact Q]; eassumption).
  exact (proj1 X).
Qed.
(** A response that is given for begun, begins where octets were sent. *)
Theorem begun_at h M k : SDom h M -> k <= M ->
  (forall p i a t fin, Seen h M k (FGave Front p i a t fin) -> a <= length (line_out K Front ToClient (h k))) /\ (forall g, Seen h M k (FGoing g) -> go_at g <= length (line_out K Front ToClient (h k))).
Proof.
  intros D L. destruct (parts__ h M k D L) as (R & E0 & Rn).
  assert (Z : length (HccClient.c_got (t_k K (at_t (h k)))) <= st_got K (h k) <= st_out K (h k) /\ st_out K (h k) <= length (text (h k)) /\ (st_shut K (h k) = true -> st_c K (h k) <> None -> st_fate K (h k) <> RplyStream.Runs) /\ (st_ceof K (h k) = true -> st_shut K (h k) = true /\ st_got K (h k) = st_out K (h k))) by (eapply outs_s; eassumption).
  destruct Z as (_ & Z & _). assert (Ln : length (line_out K Front ToClient (h k)) = st_out K (h k)) by (cbn [line_out]; rewrite length_firstn; apply Nat.min_l; exact Z). rewrite Ln.
  assert (Wy : forall c, st_c K (h k) = Some c -> begun (h k) = true -> rsp_at Front (h k) (length (wrote (at_t (h k)))) <= st_out K (h k)) by (intros c Ec Bg; rewrite (proj1 (rsp_way h M k c D L Ec)); apply is_begun; exact Bg).
  split.
  - intros p i a t fin G. inversion G as [c1 f1 V1| | | | |]; subst. inversion V1 as [| | | | | |p1 i1 a1 t1 fin1 Eg| | | |]; subst. unfold down_state in Eg. cbn [v_gave] in Eg. apply gave_from in Eg as (Lp & y & Ey & Q). injection Q as -> -> -> ->.
    destruct (Nat.lt_ge_cases p (length (wrote (at_t (h k))))) as [Lw1|Lw1].
    + destruct (nth_some _ _ Lw1) as (x & Ex). assert (Lm : p < made K (h k) \/ made K (h k) = p) by (destruct (dropped K (h k)); lia). change (rsp_at Front (h k) p <= st_out K (h k)). destruct Lm as [Lm|Lm]; [exact (proj1 (begun_is h M k p x D L Ex) Lm)|].
      destruct (dropped K (h k)) eqn:Dr; [|lia]. unfold dropped in Dr. destruct (st_c K (h k)) as [c|] eqn:Ec; [|discriminate Dr].
      assert (Bg : begun (h k) = true) by (destruct (begun (h k)); [reflexivity|]; cbn in Dr; discriminate Dr). assert (Md : made K (h k) = length (wrote (at_t (h k)))) by (eapply started_all; [..|exact Rn|exact E0|eapply is_begun; exact Bg]; eassumption). lia.
    + pose proof (made_len (h k)). destruct (dropped K (h k)) eqn:Dr; [|lia]. unfold dropped in Dr. destruct (st_c K (h k)) as [c|] eqn:Ec; [|discriminate Dr]. assert (p = length (wrote (at_t (h k)))) as -> by lia.
      apply (Wy c eq_refl). destruct (begun (h k)); [reflexivity|]. cbn in Dr. discriminate Dr.
  - intros g G. inversion G as [c1 f1 V1|g1 Eg| | | |]; subst; [inversion V1|]. unfold going_state in Eg. destruct (st_c K (h k)) as [c|] eqn:Ec; [|discriminate Eg]. destruct (begun (h k)) eqn:Bg; [|discriminate Eg]. destruct (dropped K (h k)); [discriminate Eg|]. injection Eg as <-. cbn [go_at]. apply is_begun. exact Bg.
Qed.
(** *** How far each reader has read (IV1012)

    [read_to c w s]: the place up to which the reader of that direction has
    consumed or examined the octets, by its own state:
    - HAProxy, of requests: the place that its parser is at;
    - nginx, of requests: the end of what it has taken for the request in
      hand, or of the last request, if it has none in hand;
    - the client: the end of its last response, and what it has looked at;
    - HAProxy, of responses: the same, or the end of what it has consumed of
      the response that it is passing on.
    The octets beyond that place have come at most, and wait in a buffer. *)
Definition read_to (c : conn) (w : dir) (s : str) : nat := let t := at_t s in
  match c, w with
  | Front, ToServer => HapTaken.upto K (fr t)
  | Back, ToServer => match NgxPartial.ngx_ip (x_j (nx t)) with Some sp => snd sp | None => at_us (otexts K qs t) (length (j_lives (x_j (nx t)))) end
  | Front, ToClient => c_pos (t_k K t) + pl_cli K (st_p K s)
  | Back, ToClient => Nat.max (p_pos (hp t) + match reading (hp t) with Some _ => pl_up K (st_p K s) | None => 0 end) (match st_c K s with Some u => p_pos (hp t) + oh_len (cu_h u) + cu_k u | None => 0 end)
  end.
(** No octet before that place is left out: each is in a message that the
    reader has read whole, in the one that HAProxy is passing on, or in the
    part that the reader has of the message in hand. *)
Theorem read_all h M k c w x : SDom h M -> k <= M -> x < read_to c w (h k) ->
  match w with
  | ToServer => exists i a e, Seen h M k (FTook c i a e) /\ a <= x < e
  | ToClient => (exists p i a e fin, Seen h M k (FRead c p i a e fin) /\ a <= x < e) \/ exists m j a l b n, c = Back /\ Seen h M k (FFramed m j a l b n) /\ a <= x < a + l + n
  end \/ exists i a z, Halfway K qs rp (h k) c w i a z /\ a <= x < z.
Proof.
  intros D L Lx. destruct (parts__ h M k D L) as (R & E0 & Rn). set (t := at_t (h k)) in *.
  assert (Lg : forall c0 z, HapRelay.Run 0 (map ev_at (own_log K c0 (h k))) z -> x < z -> exists p i a e fin, Seen h M k (FRead c0 p i a e fin) /\ a <= x < e).
  { intros c0 z Rz Lz. destruct (run_find _ _ _ Rz x ltac:(lia)) as (p & [i fin (a & e)] & E & W). cbn [ev_at fst snd] in W. exists p, i, a, e, fin. split; [|exact W].
    assert (O : Seen h M k (FRead c0 p i a e fin) <-> nth_error (own_log K c0 (h k)) p = Some (Ev i fin (a, e))) by (eapply own_read; eassumption). apply O. exact E. }
  destruct c, w; unfold read_to in Lx; fold t in Lx.
  - (* the client, of responses *)
    assert (Ow : Reads_own rp qs (length (h_c K (t_e K t))) (t_k K t)) by (eapply t_own; eassumption). destruct (Nat.lt_ge_cases x (c_pos (t_k K t))) as [Q|Q].
    + left. left. exact (Lg Front _ (ro_run _ _ _ _ Ow) Q).
    + right. assert (Pr : PRun (st_p K (h k))) by (eapply RplyStream.under; exact R). assert (A : Ahead K rp qs (st_p K (h k))) by (eapply ahead; eassumption). assert (As : exists q, nth_error qs (c_here (t_k K t)) = Some q).
      { destruct (RplyPlus.asks K qs t) as [m|] eqn:As; [|pose proof (ah_cnone _ _ _ _ A As); lia]. unfold RplyPlus.asks in As. destruct (nth_error qs (c_here (t_k K t))) as [q|]; [exists q; reflexivity|discriminate As]. }
      destruct As as (q & Eq). eexists _, _, _. split; [eapply client_look; [..|exact D|exact L|exact Eq|]; first [eassumption|lia]|]. fold t. lia.
  - (* HAProxy, of requests *)
    assert (Pn : (0 < DeltaOnward.phase (HapDemux.d_st K (HapFeed.cur K (fr t))) -> at_us (map ser qs) (nreq K (fr t)) < HapTaken.upto K (fr t)) /\ (DeltaOnward.phase (HapDemux.d_st K (HapFeed.cur K (fr t))) = 2 -> HapTaken.upto K (fr t) = at_us (map ser qs) (Datatypes.S (nreq K (fr t)))) /\ HapTaken.here K (fr t) = at_us (map ser qs) (nreq K (fr t))).
    { edestruct place_now with (t := t) as (q0 & _ & He & _ & _ & Pe & Ph & _); [..|split; [exact Ph|split; [exact Pe|exact He]]]; eassumption. }
    destruct Pn as (_ & Pe & He). assert (Tk : forall i, i < HapTaken.done_count K (fr t) -> Seen h M k (FTook Front i (at_us (map ser qs) i) (at_us (map ser qs) (Datatypes.S i)))) by (intros i Li; apply (SE_view _ _ _ _ _ _ Front), VF_took; exact (took_in _ _ _ Li)).
    assert (Dn : forall n, n <= HapTaken.done_count K (fr t) -> x < at_us (map ser qs) n -> exists i a e, Seen h M k (FTook Front i a e) /\ a <= x < e) by (intros n Ln Q; destruct (us_find _ _ _ Q) as (i & Li & W); eexists i, _, _; split; [apply Tk; lia|exact W]).
    pose proof (done_phase K t) as Dp. destruct (HapTaken.is_done K (fr t)) eqn:Id.
    + left. apply (Dn (Datatypes.S (nreq K (fr t)))); [unfold HapTaken.done_count; rewrite Id; lia|]. rewrite <- Pe; [exact Lx|]. unfold HapTaken.is_done in Id. destruct (HapDemux.d_st K (HapFeed.cur K (fr t))); try discriminate Id. reflexivity.
    + destruct (Nat.lt_ge_cases x (HapTaken.here K (fr t))) as [Q|Q]; [left; apply (Dn (nreq K (fr t))); [unfold HapTaken.done_count; lia|rewrite <- He; exact Q]|].
      right. assert (T : HapTaken.taking K (fr t) = Some (HapTaken.here K (fr t), HapTaken.upto K (fr t))) by (unfold HapTaken.taking; rewrite Id, (proj2 (Nat.ltb_lt _ _) (Nat.le_lt_trans _ _ _ Q Lx)); reflexivity).
      eexists _, _, _. split; [exact (HW_hap_ask K qs rp (h k) _ T)|]. cbn [fst snd]. lia.
  - (* HAProxy, of responses *)
    pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rn) as Nl. destruct (HapNums.read_places _ _ _ _ _ _ _ _ Nl) as (Rp & _). fold (hp t) in Rp.
    destruct (Nat.lt_ge_cases x (p_pos (hp t))) as [Q|Q]; [left; left; exact (Lg Back _ Rp Q)|]. apply Nat.max_lt_iff in Lx as [Lx|Lx].
    + right. destruct (reading (hp t)) as [m|] eqn:Rd; [|lia]. eexists _, _, _. split; [eapply (HW_hap_rsp K qs rp (h k) m); [exact Rd|lia]|]. fold t. lia.
    + destruct (st_c K (h k)) as [u|] eqn:Ec; [|lia]. left. right. eexists _, _, _, _, _, _. split; [reflexivity|]. split; [exact (SE_framed K B qs h M k u Ec)|]. fold t. lia.
  - (* nginx, of requests *)
    assert (Dn : x < at_us (otexts K qs t) (length (j_lives (x_j (nx t)))) -> exists i a e, Seen h M k (FTook Back i a e) /\ a <= x < e).
    { intros Q. destruct (us_find _ _ _ Q) as (i & Li & W). eexists i, _, _. split; [apply (SE_view _ _ _ _ _ _ Back), VF_took; exact (took_in _ _ _ Li)|exact W]. }
    destruct (NgxPartial.ngx_ip (x_j (nx t))) as [sp|] eqn:Ip; [|left; exact (Dn Lx)]. destruct (Nat.lt_ge_cases x (fst sp)) as [Q|Q].
    + left. apply Dn. assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn). pose proof (e2_env _ _ _ _ _ _ _ E0) as Ev.
      assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K t) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n1 & Pa). destruct (pa_got _ _ _ _ _ _ _ _ _ _ Pa) as (z0 & Ew).
      assert (El : elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (nx t)) (x_e (nx t))) by (eapply ngx_run; eassumption). pose proof (sc_short _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ Ev)) as Sh. pose proof (sc_going _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ Ev)) as Go.
      assert (X : let n := length (j_lives (x_j (nx t))) in n < length (otexts K qs t) /\ fst sp = fst (HapFwdObs.place (otexts K qs t) n) /\ fst sp < snd sp /\ snd sp <= snd (HapFwdObs.place (otexts K qs t) n) /\ snd sp <= length (j_got (x_j (nx t)))) by (eapply ip_place; [..|exact El|exact Ew|exact Go|exact Ip]; first [eassumption|exact (pa_os _ _ _ _ _ _ _ _ _ _ Pa)]).
      cbv zeta in X. destruct X as (_ & F & _). unfold HapFwdObs.place in F. cbn [fst] in F. rewrite xlen_us in F. rewrite <- F. exact Q.
    + right. eexists _, _, _. split; [exact (HW_ngx_ask K qs rp (h k) _ Ip)|]. lia.
Qed.
End GEN.
