(** * QA-IV (file DeltaAwait): the pilot's correspondence, with a request
      that HAProxy has read in part

    IV-X's states at rest are executions of the base with the delta
    ([DeltaFinal.state_cover]).  Here the client has begun one request
    more, written and sent as far as it is; HAProxy has examined some of
    its header section and forwarded nothing of it.  Such a state is not at
    rest, and no execution is seen as it in the pilot's projection
    ([DeltaFinal.part_front]).

    [await_cover]: it is seen as an execution of the base with the delta in
    the projection [DeltaPart.twoP], which has the server's progress
    ([QAPace]).  The whole observation is equal.  [Open] is asked: what
    was exchanged left both connections open.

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
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial DeltaObs DeltaPict.
From IVDelta Require Import DeltaRows DeltaSem DeltaText DeltaEvs DeltaLife DeltaCover DeltaPart.
From FvHttp Require Import QAPace.
From FvHttp Require UClose UCand UCand2 UConvR UConvR4 UConvR5 UV02 UV02U HFXFate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Rounds that all leave the connections open *)
Local Abbreviation span := (nat * nat)%type.
Section Stay.
Variables (px pu : bool) (Send : request -> request -> Prop) (Pass : request -> response -> response -> Prop) (N Mu Md : nat) (q a : nat -> request) (u v : nat -> bytes)
  (nu nd : nat -> nat) (fu fd ku kd : nat -> bool) (su sd : nat -> span) (iu id : nat -> item) (src : nat -> nat).
Hypothesis T : table px pu Send Pass N Mu Md q a u v nu nd fu fd ku kd su sd iu id src.
Hypotheses (Hq : forall k, k < N -> ReqOctets strict (u k) (q k) false /\ ReqPersists px (q k)) (Ha : forall k, k < N -> ReqOctets strict (v k) (a k) false /\ ReqPersists pu (a k)).
Hypotheses (Hu : forall k, k < Mu -> ku k = true) (Hd : forall k, k < Md -> kd k = true).
Lemma in_tags {A : Type} (ld : list (list A)) i g p : nth_error ld i = Some g -> In p g -> In (i, p) (tags 0 ld).
Proof.
  intros Ng I. assert (H : forall o, In (o + i, p) (tags o ld)); [|exact (H 0)]. revert i Ng. induction ld as [|h l IH]; intros [|i] Ng o; try discriminate Ng; cbn [tags].
  - injection Ng as ->. rewrite Nat.add_0_r. apply in_or_app. left. apply in_map. exact I.
  - apply in_or_app. right. rewrite <- Nat.add_succ_comm. exact (IH i Ng (S o)).
Qed.
Lemma kept_items M no fin kp at_ (it : nat -> item) me ll i : evs_ok N M no fin kp at_ it me -> (forall k, k < M -> kp k = true) -> tags 0 ll = map (fun x => (no x, x)) (seq 0 M) ->
  Forall (fun y : item => RspOctets rstrict (me i) (snd y) (fst y) CKeep) (map it (nth i ll [])).
Proof.
  intros O Kp Tt. apply Forall_forall. intros y I. apply in_map_iff in I as (p & <- & I). destruct (nth_error ll i) as [g|] eqn:Ng.
  - rewrite (nth_error_nth _ _ [] Ng) in I. pose proof (in_tags ll i g p Ng I) as Ip. rewrite Tt in Ip. apply in_map_iff in Ip as (p' & Ep & Ip). injection Ep as Ep ->. apply in_seq in Ip.
    destruct (eo_it _ _ _ _ _ _ _ _ O p ltac:(lia)) as (A & _). rewrite (Kp p ltac:(lia)), Ep in A. exact A.
  - rewrite nth_overflow in I by (apply nth_error_None; exact Ng). destruct I.
Qed.
Theorem table_open : exists l, Valid px pu Send Pass l /\ Clean l /\ Forall open_round l /\ map dq l = map (fun i => (q i, u i)) (seq 0 N) /\
    forall vq vr org, pict vq vr org l = Two (tobs N org (tq N vq q u) (tr vr Md nd sd id (fun k => req_method (q k)))) (tobs N org (tq N vq a v) (tr vr Mu nu su iu (fun k => req_method (a k))))
      (map (fun i => (i, i)) (seq 0 N)) true [] (map (fun p => ((0, p), Relayed (0, src p))) (seq 0 Md)) true [] [].
Proof.
  destruct (groups _ _ _ _ _ _ _ _ (tb_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)) as (lu & Cu & Lu & Tu & Gu). destruct (groups _ _ _ _ _ _ _ _ (tb_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)) as (ld & Cd & Ld & Td & Gd).
  set (rs := rounds N q a u v iu id src lu ld). assert (V : Valid px pu Send Pass rs) by (eapply rounds_valid; eassumption). assert (Cn : Clean rs) by (eapply rounds_clean; eassumption).
  assert (Sy : Forall (Stays px pu) rs).
  { apply Forall_forall. intros x I. apply in_map_iff in I as (i & <- & I). apply in_seq in I. destruct (Hq i ltac:(lia)), (Ha i ltac:(lia)). unfold Stays, x_dit. cbn [x_u x_q x_dn x_v x_a x_up]. split; (split; [assumption|split; [assumption|]]).
    - rewrite map_map. cbn [row_of dr_it]. exact (kept_items _ _ _ _ _ _ _ ld i (tb_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) Hd Td).
    - exact (kept_items _ _ _ _ _ _ _ lu i (tb_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) Hu Tu). }
  destruct (reopen_valid _ _ _ _ _ V Sy) as (V' & Op). exists (map reopen rs). split; [exact V'|]. split; [exact (proj2 (proj2 (reopen_same (fun _ _ => HQ XOneH1Hist.qnone) vrD External rs)) Cn)|]. split; [exact Op|].
  split; [rewrite (proj1 (proj2 (reopen_same (fun _ _ => HQ XOneH1Hist.qnone) vrD External rs))); unfold rs, rounds; rewrite map_map; reflexivity|].
  intros vq vr org. rewrite (proj1 (reopen_same vq vr org rs)). eapply rounds_pict; eassumption.
Qed.
End Stay.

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
Local Abbreviation Settled := (HccXSafe.Settled K).

Local Abbreviation Rested := (Rested K).
Section STATE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (En : Env2 t).
Local Abbreviation e := (t_e K t).
Local Abbreviation n := (t_n K t).
Local Abbreviation f := (s_f K (h_s K e)).
Local Abbreviation p := (p_of K (h_s K e)).
Local Abbreviation log := (hlog K e).
Local Abbreviation N := (length log).
Local Abbreviation lw := (l_W (h_l K e)).
Local Abbreviation R2 := (l_R (h_l K e)).
Local Abbreviation X := (x_e (h_n K e)).
Local Abbreviation E := (NgxInterim.put 0 X).
Local Abbreviation lives := (j_lives (nj K e)).
Local Abbreviation Dn := (done_count K f).
Local Abbreviation RE := (c_evs (t_k K t)).
Local Abbreviation qts := (map ser qs).
Local Abbreviation ats := (map HC.text log).
Variables v1 v2 : views.
Hypotheses (Vw1 : Views1 K cx qs us t v1) (Vw2 : HccXSeen.Views K cx K0 e v2) (St : Rested t).


Local Abbreviation c := (h_c K e).
Local Abbreviation Asked := (Asked K qs cx t v1 v2).
Local Abbreviation Up := (Up K t v2).
Local Abbreviation Down := (Down K qs t v1).
Local Abbreviation LW := (evs lw).
Lemma w_front : Front (c_places K qs us t) (fun k => snd (place (qts ++ us) k) <=? length c) (HapTaken.taken K f) (HapTaken.taking K f) LW RE v1. Proof. eapply c_front; eassumption. Qed.
Lemma w_done : Dn = N. Proof. exact (proj1 (proj2 St)). Qed.
Lemma w_taken k : k < N -> nth_error (HapTaken.taken K f) k = Some (place qts k) /\ snd (place qts k) <= length c. Proof. eapply c_taken; eassumption. Qed.
Lemma w_reads : RE = LW. Proof. eapply c_reads; eassumption. Qed.
Lemma w_nos x : In x LW -> ev_no x < N. Proof. eapply c_nos; eassumption. Qed.

(** ** What was exchanged leaves both connections open *)
Record Open : Prop := mkOpen {
  op_ask : forall x a cl, In x log -> ReqOctets strict (HC.text x) a cl -> cl = false /\ HFPersist.ReqPersists false a;
  op_up : forall y m r cl, In y E -> RspOctets rstrict m (at_place (p_in p) (ev_at y)) r cl -> cl = CKeep;
  op_dn : forall y m r cl, In y LW -> RspOctets rstrict m (at_place (p_out p) (ev_at y)) r cl -> cl = CKeep }.

(** ** The next request *)
Variable q : request.
Hypotheses (Op : Open) (Bg : c_begun K qs us t = S N) (Eq : nth_error qs N = Some q).
Local Abbreviation a0 := (fst (place qts N)).
Local Abbreviation w := (Nat.min (length (ser q)) (length c - a0)).
(** What HAProxy has examined of it. *)
Definition z_ : nat := match HapTaken.taking K f with Some s => snd s - fst s | None => 0 end.
Lemma t_next : nth_error qts N = Some (ser q). Proof. exact (map_nth_error ser _ _ Eq). Qed.
Lemma p_front k : k <= N -> place (qts ++ us) k = place qts k.
Proof. intros L. apply HapReads.place_front. pose proof (nth_lt _ _ _ t_next). lia. Qed.
Lemma p_next : snd (place qts N) = a0 + length (ser q).
Proof. unfold place. cbn [fst snd]. exact (xlen_next _ _ _ t_next). Qed.
Lemma w_begun : a0 < length c.
Proof.
  assert (L : N < length (qts ++ us)) by (rewrite length_app; pose proof (nth_lt _ _ _ t_next); lia). pose proof (proj1 (begun_iff (qts ++ us) (length c) N L)) as A.
  assert (Q : xlen N (qts ++ us) = a0) by (pose proof (p_front N (le_n _)) as P; apply (f_equal fst) in P; exact P). rewrite Q in A. apply A. change (N < c_begun K qs us t). rewrite Bg. lia.
Qed.
Lemma w_some : 0 < w <= length (ser q).
Proof. pose proof w_begun. pose proof (ser_some q). destruct (ser q); [congruence|]. cbn [length]. lia. Qed.
Lemma z_is : z_ <= w /\ HapTaken.taking K f = if 0 <? z_ then Some (a0, a0 + z_) else None.
Proof.
  unfold z_. destruct (HapTaken.taking K f) as [[s1 s2]|] eqn:Tk; [|split; [lia|reflexivity]].
  assert (A : Dn = nreq K f /\ nreq K f < length qs /\ fst (s1, s2) = fst (place qts Dn) /\ fst (s1, s2) < snd (s1, s2) /\ snd (s1, s2) <= snd (place qts Dn) /\ snd (s1, s2) <= length c) by (eapply taking_is; eassumption).
  rewrite w_done in A. destruct A as (_ & _ & A1 & A2 & A3 & A4). rewrite p_next in A3. cbn [fst snd] in *. split; [lia|]. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. f_equal. f_equal; lia.
Qed.
Lemma not_yet l : (forall x, In x l -> ev_no x < N) -> fin_of N l = false.
Proof. intros H. apply not_true_iff_false. intros Q. apply existsb_exists in Q as (x & I & Q). apply andb_true_iff in Q as (_ & Q). apply Nat.eqb_eq in Q. specialize (H x I). lia. Qed.

Section Seen.
Variable aF : nat -> request.
Local Abbreviation qF := (fun k => nth k qs rq0).
Local Abbreviation uF := (fun k => ser (nth k qs rq0)).
Variable id : nat -> item * bool.
Hypotheses (HA : forall k x, nth_error log k = Some x -> Asked k x (aF k)) (HD : forall k y, nth_error lw k = Some y -> Down aF k y (id k)).
Local Abbreviation whole := (if length (ser q) <=? w then Some (vqD cx (length (ser q) - length (req_body q)) q) else None).
Lemma s_q k : k < N -> nth_error qs k = Some (qF k) /\ Sends cx (qF k) (aF k) /\ req_method (aF k) = req_method (qF k) /\ v_wr v1 k = qv_of cx (place qts k) (qF k) /\ v_rd v1 k = qv_of cx (place qts k) (qF k).
Proof. intros L. eapply q_at; eassumption. Qed.
Lemma s_places : c_places K qs us t = map (place qts) (seq 0 N) ++ [(a0, a0 + w)].
Proof.
  assert (Lw : length (c_places K qs us t) = S N) by (rewrite <- Bg; eapply ws_len; eassumption).
  assert (A : forall k, k < S N -> nth_error (c_places K qs us t) k = Some (fst (place (qts ++ us) k), Nat.min (snd (place (qts ++ us) k)) (length c))) by (intros k L; eapply ws_at; try eassumption; rewrite Bg; exact L).
  assert (G : c_places K qs us t = map (fun k => (fst (place qts k), Nat.min (snd (place qts k)) (length c))) (seq 0 (S N))) by (apply list_is; [exact Lw|]; intros k L; rewrite (A k L), (p_front k ltac:(lia)); reflexivity).
  rewrite G, seq_S, map_app. cbn [plus map]. f_equal.
  - apply map_ext_in. intros k I. apply in_seq in I. rewrite Nat.min_l by exact (proj2 (w_taken k ltac:(lia))). destruct (place qts k); reflexivity.
  - rewrite p_next. pose proof w_begun. do 2 f_equal. lia.
Qed.
Lemma s_whole : (snd (place (qts ++ us) N) <=? length c) = (length (ser q) <=? w).
Proof. rewrite (p_front N (le_n _)), p_next. pose proof w_begun. destruct (Nat.leb_spec (length (ser q)) w); [apply Nat.leb_le|apply Nat.leb_gt]; lia. Qed.
Theorem seen_tail : seen_front K qs us t v1 = tailed (HQ XOneH1Hist.qnone) (tobs N External (tq N (vqD cx) qF uF) (tr vrD (length LW) (e_no LW) (e_at LW) (fun k => fst (id k)) (fun k => req_method (qF k)))) a0 N w whole z_.
Proof.
  assert (Lt : length (HapTaken.taken K f) = N) by (rewrite <- w_done; eapply taken_len; eassumption).
  assert (Et : HapTaken.taken K f = map (place qts) (seq 0 N)) by (apply list_is; [exact Lt|]; intros k L; exact (proj1 (w_taken k L))).
  assert (Lp : length (c_places K qs us t) = S N) by (rewrite s_places, length_app, length_map, length_seq; cbn; lia).
  assert (Fa : forall k, k < N -> fin_of k LW = true) by (intros k L; apply fin_is; rewrite <- w_reads; exact (proj2 (proj2 St) k L)).
  assert (Fn : fin_of N LW = false) by exact (not_yet _ w_nos).
  assert (Low : forall k x, nth_error LW k = Some x -> v_ans v1 k = vrD (Some (req_method (qF (ev_no x)))) (fst (fst (id k))) /\ v_got v1 k = vrD (Some (req_method (qF (ev_no x)))) (fst (fst (id k)))).
  { intros k x Ex. apply evs_nth in Ex as (s & Ey). destruct (HD k _ Ey) as [_ _ _ _ A5 A6 _]. cbn [fst] in A5, A6. rewrite <- (proj1 (proj2 (proj2 (s_q _ (w_nos x (in_map fst _ _ (nth_error_In _ _ Ey))))))). auto. }
  assert (Wr : HQ (v_wr v1 N) = match whole with Some v => v | None => HQ XOneH1Hist.qnone end).
  { pose proof (v1_wr _ _ _ _ _ _ Vw1 N) as A. rewrite Eq in A. unfold HccTwoSeen.c_sent in A. rewrite s_whole in A. rewrite A. destruct (length (ser q) <=? w); [|reflexivity]. symmetry. apply vq_at. rewrite (p_front N (le_n _)), p_next. lia. }
  assert (Ix : map (fun x => (snd x, Some (fst x), HQ (v_wr v1 (fst x)))) (indexed (c_places K qs us t)) = tq N (vqD cx) qF uF ++ [((a0, a0 + w), Some N, HQ (v_wr v1 N))]).
  { rewrite (indexed_nths (0, 0)), Lp, map_map, seq_S, map_app. cbn [plus map fst snd]. rewrite s_places. f_equal.
    - rewrite <- (q_rows cx N qts uF qF (v_wr v1)) by (intros k L; destruct (s_q k L) as (Q0 & _ & _ & Q1 & _); split; [exact (map_nth_error ser _ _ Q0)|exact Q1]).
      apply map_ext_in. intros k I. apply in_seq in I. rewrite app_nth1 by (rewrite length_map, length_seq; lia). rewrite (nth_indep _ (0, 0) (place qts 0)) by (rewrite length_map, length_seq; lia). rewrite map_nth, List.seq_nth by lia. reflexivity.
    - rewrite app_nth2 by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq, Nat.sub_diag. reflexivity. }
  unfold seen_front, front_look, tailed, tobs. unfold front_q, look_r. rewrite Ix, w_reads, Lp, Lt, Wr, (proj2 z_is). unfold reqs. rewrite Lt, Et, seq_S, !map_app. cbn [plus map hq hr hcomp hcq hcr hsq hsr hpc hps hclose bw br bp].
  assert (Nr : forall g : nat -> st, map (fun k => (k, g k)) (match (if 0 <? z_ then Some (a0, a0 + z_) else None) with Some _ => [N] | None => [] end) = match (if 0 <? z_ then Some (a0, a0 + z_) else None) with Some _ => [(N, g N)] | None => [] end) by (intros g; destruct (0 <? z_); reflexivity).
  rewrite !Nr, Fn, Nat.ltb_irrefl. unfold next_row. f_equal.
  - f_equal.
    + rewrite indexed_map, indexed_seq, !map_map. cbn [fst snd]. apply q_rows. intros k L. destruct (s_q k L) as (Q0 & _ & _ & _ & Q2). split; [exact (map_nth_error ser _ _ Q0)|exact Q2].
  - f_equal; apply r_rows; intros k x Ex; apply (Low k x Ex).
  - f_equal.
    + apply ended_all. intros k L. unfold HccTwoSeen.c_sent. rewrite (p_front k ltac:(lia)), (proj2 (Nat.leb_le _ _) (proj2 (w_taken k L))). reflexivity.
    + unfold HccTwoSeen.c_sent. rewrite s_whole. destruct (length (ser q) <=? w); reflexivity.
  - f_equal. apply ended_all. intros k L. rewrite (Fa k L). reflexivity.
  - f_equal. apply ended_all. intros k L. rewrite (proj2 (Nat.ltb_lt _ _) L). reflexivity.
  - f_equal. apply ended_all. intros k L. rewrite (Fa k L). reflexivity.
Qed.
End Seen.

(** ** It is an execution of the base with the delta *)
Theorem await_rounds px pu : exists l, Valid px pu (Sends cx) Gives l /\ Clean l /\ Forall open_round l /\ length l = N /\ length (qtext (map dq l)) = a0 /\
  seen_two K K0 qs us t v1 v2 = with_ta (pict (vqD cx) vrD External l) (tailed (HQ XOneH1Hist.qnone) (ta (pict (vqD cx) vrD External l)) a0 N w (if length (ser q) <=? w then Some (vqD cx (length (ser q) - length (req_body q)) q) else None) z_).
Proof.
  assert (As : forall k x, nth_error log k = Some x -> exists a, Asked k x a) by (intros k x Ex; eapply asked; eassumption). destruct (choose rq0 Asked log As) as (aF & HA).
  assert (Ue : forall m y, nth_error E m = Some y -> exists z, Up aF m y z) by (intros m y Ey; eapply up_event; eassumption). destruct (choose ((go_rsp, []), true) (Up aF) E Ue) as (iu & HU).
  assert (De : forall m y, nth_error lw m = Some y -> exists z, Down aF m y z) by (intros m y Ey; eapply down_event; eassumption). destruct (choose ((go_rsp, []), true) (Down aF) lw De) as (id & HD).
  assert (Tb : table px pu (Sends cx) Gives N (length E) (length LW) (fun k => nth k qs rq0) aF (fun k => ser (nth k qs rq0)) (fun k => nth k (map HC.text log) []) (e_no E) (e_no LW) (e_fin E) (e_fin LW) (fun m => snd (iu m)) (fun k => snd (id k)) (e_at E) (e_at LW) (fun m => fst (iu m)) (fun k => fst (id k)) (from_ K t))
    by (eapply state_table; eassumption).
  destruct (table_open _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tb) as (l & Va & Cn & Ol & Dq & P).
  - intros k L. destruct (s_q aF HA k L) as (_ & (D & Ok & _) & _). destruct (dom_reads cx _ D Ok) as (U & Ps). split; [exact U|exact (persists_any px _ Ok Ps)].
  - intros k L. destruct (s_q aF HA k L) as (_ & (_ & _ & Oa & _) & _). destruct (nth_some log k L) as (x & Ex). match goal with |- ReqOctets _ ?y _ _ /\ _ => replace y with (HC.text x) by (symmetry; exact (nth_error_nth _ _ [] (map_nth_error HC.text _ _ Ex))) end. destruct (as_text _ _ _ _ _ _ _ _ _ (HA k x Ex)) as (cl & U & _). destruct (op_ask Op x _ _ (nth_error_In _ _ Ex) U) as (-> & Ps). split; [exact U|exact (persists_any pu _ Oa Ps)].
  - intros m L. destruct (nth_some E m L) as (y & Ey). destruct (HU m y Ey) as [(I & _) _ _ At _ _ _]. destruct (snd (iu m)) eqn:Kp; [reflexivity|]. match type of I with RspOctets _ _ ?x _ (if ?b then _ else _) => replace b with false in I by (symmetry; exact Kp); replace x with (at_place (p_in p) (ev_at y)) in I by exact At end. discriminate (op_up Op y _ _ _ (nth_error_In _ _ Ey) I).
  - intros m L. destruct (nth_some LW m L) as (y & Ey). apply evs_nth in Ey as (s & Ey). destruct (HD m _ Ey) as [_ (I & _) _ _ _ _ At]. destruct (snd (id m)) eqn:Kp; [reflexivity|]. match type of I with RspOctets _ _ ?x _ (if ?b then _ else _) => replace b with false in I by (symmetry; exact Kp); replace x with (at_place (p_out p) (ev_at (fst (y, s)))) in I by exact At end. discriminate (op_dn Op y _ _ _ (in_map fst _ _ (nth_error_In _ _ Ey)) I).
  - exists l. split; [exact Va|]. split; [exact Cn|]. split; [exact Ol|]. assert (Ll : length l = N) by (rewrite <- (length_map dq), Dq, length_map, length_seq; reflexivity). split; [exact Ll|].
    split. { rewrite Dq. unfold qtext. rewrite map_map. cbn [snd]. rewrite (texts_place qts (fun k => ser (nth k qs rq0)) N); [reflexivity| |lia]. intros k L. exact (map_nth_error ser _ _ (proj1 (s_q aF HA k L))). }
    rewrite P. unfold with_ta. cbn [ta tb fq fqc fo fr frc fx fd]. 
    assert (Rs : seen_two K K0 qs us t v1 v2 = Two (seen_front K qs us t v1) (tb (state_two K qs cx t aF iu id)) (fq (state_two K qs cx t aF iu id)) true [] (fr (state_two K qs cx t aF iu id)) true [] []) by (eapply state_rest; eassumption).
    rewrite Rs, (seen_tail aF id HA HD). reflexivity.
Qed.
Theorem await_cover (cd cu : ccfg) (sd su : scfg) : c_persist cd = true -> k_persist sd = true -> k_lv sd = Must -> c_persist cu = true -> k_persist su = true -> k_lv su = Must ->
  exists tr s g x y, PRun (relay_prog cd sd (Sends cx) Gives) cu su jfresh tr s /\ Ordinary (down_ev (F := h1_front cd sd) tr) /\ Ordinary (up_ev (F := h1_front cd sd) 0 tr) /\ Straight cd sd tr /\
    Paced (QARead.std sd) by_text cd sd g (p_dn s) x y /\ erase g = down_ev (F := h1_front cd sd) tr /\
    twoP cd sd (vqD cx) vrD External (HQ XOneH1Hist.qnone) tr (at_hand (snd (p_dn s)) x y) = seen_two K K0 qs us t v1 v2.
Proof.
  intros P1 P2 P3 P4 P5 P6. destruct (await_rounds (k_proxy sd) (k_proxy su)) as (l & Va & Cn & Ol & Ll & La & ->).
  assert (Dq : Dom cx q /\ ser_ok q = true).
  { destruct (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ En)) as [S1 _ _ _ _ _ _ _ _]. pose proof (nth_error_In _ _ Eq) as I. split; [exact (proj1 (Forall_forall _ _) (en_dom _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ En)) q I)|exact (proj1 (proj1 (Forall_forall _ _) S1 q I))]. }
  destruct (dom_reads cx q (proj1 Dq) (proj2 Dq)) as (U & _). pose proof w_some as Lw. pose proof (proj1 z_is) as Lz.
  pose proof (part_run cd cu sd su (Sends cx) Gives P1 P2 P3 P4 P5 P6 (vqD cx) vrD External (HQ XOneH1Hist.qnone) l q (ser q) false w w z_ Va Cn Ol U (ser_trailers q (proj2 Dq)) (conj Lz (le_n _)) Lw) as X.
  rewrite La, Ll in X. exact X.
Qed.
End STATE.
End GEN.
