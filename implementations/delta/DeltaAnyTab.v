(** * IV1033 (file DeltaAnyTab): the table of one state, whatever the client
      wrote

    [tab_of s]: what a state [s] of the streaming run says of the two
    connections, as a table of [DeltaTable].  On the client's side the
    requests are those that HAProxy itself read ([HapTaken.taken]), cut out
    of the client's octets; nothing is said of what the client meant.  The
    rest is what [DeltaFact] reads from a state.

    [sound_any]: the table is in order.  No axiom. *)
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
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState.

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)) (HM : HeadMarks (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variable rp : RProfile.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation E t := (x_e (nx t)).
Local Abbreviation mlog t := (HapBack.b_log (p_back (hp t))).
Local Abbreviation att t := (n_att (t_n K t)).


Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).
Local Abbreviation Here := (Here K cap B).
Local Abbreviation asks_t := (asks_t K).
Local Abbreviation begun := (begun K).
Local Abbreviation made := (made K).
Local Abbreviation text s := (text K s).
Local Abbreviation out_items := (out_items K).
Local Abbreviation last_item := (last_item K).
Local Abbreviation dropped := (dropped K).
Local Abbreviation up_items := (up_items K).
Local Abbreviation no_of := (no_of K).

(** ** The table *)
Definition asks_c (t : two_st K) : list bytes := map (at_place (had K B (h_s K (t_e K t)))) (HapTaken.taken K (s_f K (h_s K (t_e K t)))).
Definition front_items (s : str) : list item := firstn (made s + if dropped s then 1 else 0) (out_items s ++ last_item s).
Definition frame_of (s : str) : option framing :=
  match st_c K s with Some c => Some (Framing (nR (at_t s)) (now_up (hp (at_t s))) (p_pos (hp (at_t s))) (oh_len (cu_h c)) (oh_bound (cu_h c)) (cu_k c)) | None => None end.
Definition tab_of (s : str) : tab := let t := at_t s in
  Tab (fun c => match c with Front => asks_c t | Back => asks_t t end)
    (fun c => match c with Front => concat (asks_c t) | Back => sent_of K (h_s K (t_e K t)) end)
    (fun c => match c with Front => concat (asks_c t) | Back => h_r K (t_e K t) end)
    (fun c => match c with Front => length (asks_c t) | Back => length (j_lives (x_j (nx t))) end)
    (fun c => match c with Front => front_items s | Back => up_items t end)
    (fun c => match c with Front => firstn (st_out K s) (text s) | Back => i_wire (x_i (nx t)) end)
    (fun c => match c with Front => firstn (st_got K s) (text s) | Back => p_in (hp t) end)
    (nR t) (fun c => match c with Front => st_shut K s | Back => closed_n (nx t) end)
    (going_state K s) (frame_of s) (att t) (sources K s).

(** ** HAProxy's responses, by their places *)
Lemma f_trun s : FRun s -> TRun (at_t s). Proof. intros R. eapply trun_s; exact R. Qed.
Lemma txs_out s : FRun s -> Forall2 (fun x u => length u = snd (ev_at x) - fst (ev_at x)) (wrote (at_t s)) (txs (out_items s)).
Proof.
  intros R. pose proof (any_places K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (f_trun s R)) as Pl. unfold txs, DeltaFact.out_items. rewrite map_map. apply forall2_nth; [rewrite length_map; reflexivity|].
  intros k x Ex. eexists. split; [exact (map_nth_error _ _ _ Ex)|]. cbn [DeltaFact.ev_tx snd]. apply DeltaCover.place_length. pose proof (run_from _ _ _ Pl x (nth_error_In _ _ Ex)). pose proof (run_le _ _ _ Pl (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))). lia.
Qed.
Lemma out_stop s j : FRun s -> at_us (txs (out_items s)) j = HccInterim.stop 0 (firstn j (wrote (at_t s))).
Proof. intros R. symmetry. exact (run_stop_at _ _ _ _ (any_places K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (f_trun s R)) (txs_out s R) j). Qed.
Lemma out_at s j x : FRun s -> nth_error (wrote (at_t s)) j = Some x -> at_us (txs (out_items s)) j = fst (ev_at x).
Proof. intros R Ex. rewrite (out_stop s j R). symmetry. exact (run_start _ _ _ _ _ (any_places K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (f_trun s R)) Ex). Qed.
Lemma out_len s : length (out_items s) = length (wrote (at_t s)). Proof. apply length_map. Qed.
Lemma out_all s : FRun s -> at_us (txs (out_items s)) (length (wrote (at_t s))) = wr0 (at_t s).
Proof. intros R. rewrite (out_stop s _ R), firstn_all. exact (run_stop _ _ _ (any_places K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (f_trun s R))). Qed.
Lemma made_le s : made s <= length (wrote (at_t s)). Proof. apply started_le. Qed.
Lemma made_all s : FRun s -> wr0 (at_t s) <= st_out K s -> made s = length (wrote (at_t s)).
Proof.
  intros R L. pose proof (any_places K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (f_trun s R)) as Pl. pose proof (made_le s) as Q. destruct (Nat.eq_dec (made s) (length (wrote (at_t s)))) as [|N]; [assumption|exfalso]. destruct (nth_some (wrote (at_t s)) (made s) ltac:(lia)) as (x & Ex).
  pose proof (started_is _ (st_out K s) _ _ Pl _ x Ex) as X. unfold DeltaFlow.made in *. pose proof (run_from _ _ _ Pl x (nth_error_In _ _ Ex)). pose proof (run_le _ _ _ Pl (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))). lia.
Qed.
Lemma drop_begun s : dropped s = true -> begun s = true. Proof. unfold DeltaFact.dropped. destruct (st_c K s); [|discriminate]. intros Q. apply andb_prop in Q as (Q & _). apply andb_prop in Q as (Q & _). exact Q. Qed.
Lemma front_open s : dropped s = false -> front_items s = firstn (made s) (out_items s).
Proof. intros Q. unfold front_items. rewrite Q, Nat.add_0_r, firstn_app, out_len, (proj2 (Nat.sub_0_le _ _) (made_le s)). cbn [firstn]. apply app_nil_r. Qed.
Lemma front_drop s : FRun s -> dropped s = true -> front_items s = out_items s ++ last_item s.
Proof.
  intros R Q. unfold front_items. rewrite Q. pose proof (made_all s R (is_begun K s (drop_begun s Q))) as M. apply firstn_all2. rewrite length_app, out_len, M. unfold DeltaFact.last_item. destruct (st_c K s); cbn; lia.
Qed.
Lemma concat_front l m : length (concat (txs (firstn m l))) = at_us (txs l) m. Proof. unfold at_us, txs. rewrite firstn_map. reflexivity. Qed.
Lemma part_some p c : 0 < length (the_part K p c). Proof. unfold the_part, part. rewrite length_app. unfold head_text, hap_text, resp_text. cbn. lia. Qed.
Lemma text_c s c : st_c K s = Some c -> length (text s) = wr0 (at_t s) + length (the_part K (st_p K s) c). Proof. intros E0. unfold RplyStream.text. rewrite E0, length_app. reflexivity. Qed.

(** ** The client's requests, as HAProxy read them *)
Lemma asks_c_len t : TRun t -> length B <= cap -> Contig 0 (HapTaken.taken K (s_f K (h_s K (t_e K t)))) (length (concat (asks_c t))) /\ forall u, In u (asks_c t) -> 0 < length u.
Proof.
  intros R LB. pose proof (any_slog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t R) as Sl. destruct (spans_run K Kok Kq C kf OK IO cap B LB _ _ Sl) as (_ & X1 & X2 & _ & Ct & X3). pose proof (all_got K Kq C kf cap B _ _ Sl) as Ag. rewrite Ag in X1, X3.
  unfold asks_c. set (h := had K B (h_s K (t_e K t))) in *. set (z := if HapTaken.is_done K (s_f K (h_s K (t_e K t))) then _ else _) in Ct. assert (Lz : z <= length h) by (unfold z; destruct (HapTaken.is_done _ _); auto). clearbody h z. clear - Ct Lz.
  assert (G : forall l a, a <= z -> Contig a l z -> length (concat (map (at_place h) l)) = z - a /\ forall u, In u (map (at_place h) l) -> 0 < length u).
  { induction l as [|(b, c) l IH]; intros a La Hc; cbn [Contig map concat] in *; [subst; split; [cbn; lia|intros u []]|]. destruct Hc as (-> & L & Hc). assert (Lc : c <= z) by (clear - Hc; revert c Hc; induction l as [|(x, y) l IH]; intros c Hc; cbn [Contig] in Hc; [lia|destruct Hc as (-> & L & Hc); specialize (IH _ Hc); lia]).
    destruct (IH c Lc Hc) as (I1 & I2). assert (Lp : length (at_place h (a, c)) = c - a) by (apply DeltaCover.place_length; cbn; lia). split; [rewrite length_app, I1, Lp; lia|]. intros u [<-|I]; [lia|exact (I2 u I)]. }
  destruct (G _ 0 (Nat.le_0_l _) Ct) as (G1 & G2). rewrite G1, Nat.sub_0_r. split; [exact Ct|exact G2].
Qed.

(** ** The table is in order *)
Section ONE.
Variable s : str.
Hypotheses (R : FRun s) (He : Here (at_t s)).
Local Abbreviation t := (at_t s).
Lemma up_len : length (up_items t) = length (E t). Proof. apply length_map. Qed.
Lemma up_nth m te : nth_error (E t) m = Some te -> nth_error (up_items t) m = Some (t_no te, t_fin te, t_txt te). Proof. intros H. exact (map_nth_error _ _ _ H). Qed.
Lemma up_nth_inv m x : nth_error (up_items t) m = Some x -> exists te, nth_error (E t) m = Some te /\ x = (t_no te, t_fin te, t_txt te).
Proof. unfold DeltaFact.up_items. rewrite nth_error_map. destruct (nth_error (E t) m) as [te|]; [|discriminate]. intros [= <-]. eauto. Qed.
Lemma up_texts : txs (up_items t) = map t_txt (E t). Proof. unfold txs, DeltaFact.up_items. rewrite map_map. reflexivity. Qed.
Lemma going_is g : going_state K s = Some g -> exists c, st_c K s = Some c /\ begun s = true /\ dropped s = false /\ g = Going_ (made s) (no_of s) (wr0 t) (the_part K (st_p K s) c) true (match st_fate K s with RplyStream.Runs => false | _ => true end) /\ made s = length (wrote t).
Proof.
  unfold going_state. destruct (st_c K s) as [c|] eqn:Ec; [|discriminate]. destruct (begun s) eqn:Bg; [|discriminate]. destruct (dropped s) eqn:Dr; [discriminate|]. cbn [andb negb]. intros [= <-]. exists c. repeat (split; [reflexivity|]). exact (made_all s R (is_begun K s Bg)).
Qed.
Lemma cur_open c : st_c K s = Some c -> exists te, nth_error (E t) (nR t) = Some te /\ t_fin te = true /\ t_no te = now_up (hp t) /\ nth_error (att t) (t_no te) = Some (no_of s) /\ 0 < oh_len (cu_h c) /\ oh_len (cu_h c) + cu_k c <= length (t_txt te) /\
  p_pos (hp t) + oh_len (cu_h c) + cu_k c <= length (p_in (hp t)).
Proof.
  intros Ec. destruct (cur_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp s c R Ec) as ([Rd Op (F1 & F2) Lk _ _] & _).
  destruct (open_any K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ (f_trun s R) He _ _ _ Rd Op) as (te & r & O1 & O2 & O3 & O4 & _ & _ & _ & O5 & O6 & O7).
  exists te. do 4 (split; [assumption|]). split; [exact O6|]. rewrite O5 in F2. split; [lia|].
  assert (Rp : plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (st_p K s)) by (eapply RplyStream.under; exact R). assert (A : Ahead K rp [] (st_p K s)) by (eapply ahead; eassumption). pose proof (ah_up _ _ _ _ A) as Lu. unfold waits in Lu. rewrite length_skipn in Lu. lia.
Qed.
Theorem sound_tab : Sound_t (tab_of s).
Proof.
  pose proof (f_trun s R) as Rt. destruct (asks_c_len t Rt (he_cap _ _ _ _ He)) as (Ct & Cu). destruct (outs_s K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp s R) as (Lg & Lo & _).
  destruct (read_in K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ Rt He) as (Nr & Ps & Lp).
  destruct (wire_all K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 BRm BRi CRm Xf rp _ Rt) as (zw & pw & W1 & W2).
  assert (Fi : forall p x, nth_error (front_items s) p = Some x -> (exists e, nth_error (wrote t) p = Some e /\ x = ev_tx (p_out (hp t)) e) \/ p = length (wrote t) /\ dropped s = true /\ exists c, st_c K s = Some c /\ x = (no_of s, true, the_part K (st_p K s) c)).
  { intros p x Ex. assert (Ex' : nth_error (out_items s ++ last_item s) p = Some x) by (unfold front_items in Ex; rewrite nth_error_firstn in Ex; destruct (_ <? _); [exact Ex|discriminate Ex]).
    destruct (Nat.lt_ge_cases p (length (wrote t))) as [L|L].
    - rewrite nth_error_app1 in Ex' by (rewrite out_len; exact L). unfold DeltaFact.out_items in Ex'. rewrite nth_error_map in Ex'. destruct (nth_error (wrote t) p) as [e|]; [|discriminate Ex']. injection Ex' as <-. left. eauto.
    - rewrite nth_error_app2, out_len in Ex' by (rewrite out_len; exact L). unfold DeltaFact.last_item in Ex'. destruct (st_c K s) as [c|] eqn:Ec; [|destruct (p - _); discriminate Ex']. destruct (p - length (wrote t)) as [|q] eqn:Eq; [|destruct q; discriminate Ex']. injection Ex' as <-.
      assert (p = length (wrote t)) as -> by lia. right. split; [reflexivity|]. split; [|eauto]. destruct (dropped s) eqn:Dr; [reflexivity|]. exfalso. rewrite (front_open s Dr) in Ex. apply nth_lt in Ex. rewrite length_firstn, out_len in Ex. lia. }
  constructor; cbn [tab_of a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src].
  - intros [|] u I; [exact (Cu u I)|]. eapply asks_some; eassumption.
  - intros [|]; [split; apply le_n|]. split; [exact (proj1 (came_len K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ Rt))|eapply sent_in; eassumption].
  - intros [|]; [split; [apply le_n|rewrite us_all; apply le_n]|]. eapply lives_in; eassumption.
  - intros [|] x I.
    + destruct (In_nth_error _ _ I) as (p & Ep). destruct (Fi p x Ep) as [(e & Ee & ->)|(_ & _ & c & _ & ->)]; [|apply part_some]. destruct (forall2_fwd _ _ _ (txs_out s R) p e Ee) as (u & Eu & Lu). unfold txs, DeltaFact.out_items in Eu. rewrite map_map in Eu. rewrite (map_nth_error _ _ _ Ee) in Eu. injection Eu as <-. cbn [ev_tx snd] in Lu |- *. rewrite Lu.
      pose proof (run_from _ _ _ (any_places K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ Rt) e (nth_error_In _ _ Ee)). lia.
    + destruct (In_nth_error _ _ I) as (p & Ep). destruct (up_nth_inv p x Ep) as (te & Et & ->). cbn [snd]. eapply ngx_said; [..|exact (nth_error_In _ _ Et)]; eassumption.
  - intros [|]; [rewrite !length_firstn; lia|rewrite W1, length_app; lia].
  - split.
    + rewrite up_texts. change (concat (map t_txt (E t))) with (NgxInterim.texts (E t)). rewrite W2, length_app. lia.
    + rewrite length_firstn, (Nat.min_l _ _ Lo). destruct (dropped s) eqn:Dr.
      * rewrite (front_drop s R Dr). unfold txs. rewrite map_app, concat_app, length_app. pose proof (out_all s R) as A. unfold txs in A. rewrite <- out_len, <- (length_map snd) in A. rewrite <- us_all in A. unfold DeltaFact.last_item. unfold DeltaFact.dropped in Dr. destruct (st_c K s) as [c|] eqn:Ec; [|discriminate Dr].
        cbn [map concat snd]. rewrite app_nil_r. rewrite (text_c s c Ec) in Lo. unfold bytes in *. lia.
      * rewrite (front_open s Dr), concat_front. destruct (begun s) eqn:Bg.
        -- unfold going_state. rewrite Dr, Bg. rewrite (made_all s R (is_begun K s Bg)), (out_all s R). pose proof Bg as Bg0. unfold DeltaFlow.begun in Bg0. destruct (st_c K s) as [c|] eqn:Ec; [|discriminate Bg0]. rewrite (text_c s c Ec) in Lo. cbn [andb negb go_text]. exact Lo.
        -- assert (Ln : st_out K s <= wr0 t) by (eapply not_begun; eassumption). apply Nat.le_trans with (at_us (txs (out_items s)) (made s)); [|lia]. pose proof (made_le s) as Lm.
           destruct (Nat.eq_dec (made s) (length (wrote t))) as [Q|Q]; [rewrite Q, (out_all s R); exact Ln|]. destruct (nth_some (wrote t) (made s) ltac:(lia)) as (x & Ex). rewrite (out_at s _ x R Ex).
           pose proof (started_is _ (st_out K s) _ _ (any_places K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ Rt) _ x Ex) as X. unfold DeltaFlow.made in *. lia.
  - intros g G. destruct (going_is g G) as (c & Ec & Bg & Dr & -> & M). cbn [go_nth go_at go_text]. rewrite (front_open s Dr), concat_front, length_firstn, out_len, M, (out_all s R). split; [lia|]. split; [reflexivity|apply part_some].
  - split; [rewrite <- up_len in Nr; exact Nr|]. rewrite up_texts. unfold at_us. rewrite firstn_map. change (length (NgxInterim.texts (firstn (nR t) (E t))) <= length (p_in (hp t))). lia.
  - unfold frame_of. destruct (st_c K s) as [c|] eqn:Ec; [|discriminate]. intros f [= <-]. cbn [f_m f_j f_a f_l f_n]. destruct (cur_open c Ec) as (te & O1 & O2 & O3 & O4 & O5 & O6 & O7). split; [exact O5|]. exists (t_txt te). split; [pose proof (up_nth _ _ O1) as U; rewrite O2, O3 in U; exact U|]. split; [|split; [exact O6|exact O7]].
    rewrite up_texts. unfold at_us. rewrite firstn_map. exact Ps.
  - intros p m i j b x Es Eu Hi. destruct (up_nth_inv m _ Eu) as (te & Et & [= -> _ _]). unfold DeltaFlowJoint.sources in Es. destruct (Nat.lt_ge_cases p (length (lw t))) as [Lw|Lw].
    + rewrite nth_error_app1 in Es by (rewrite length_map; exact Lw). destruct (nth_some _ _ Lw) as ((x0, o) & Ex). rewrite (map_nth_error _ _ _ Ex) in Es. cbn [snd] in Es. injection Es as ->. assert (Lw' : p < length (wrote t)) by (unfold evs; rewrite length_map; exact Lw).
      destruct (whose_any K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ Rt He p x0 m Ex) as (_ & te' & Et' & _ & At). rewrite Et in Et'. injection Et' as <-. rewrite At. f_equal.
      destruct Hi as [(b' & x' & Hi)|(g & G & <- & <-)].
      * destruct (Fi p _ Hi) as [(e & Ee & Q)|(-> & _)]; [|lia]. unfold evs in Ee. rewrite (map_nth_error fst _ _ Ex) in Ee. injection Ee as <-. injection Q as -> _ _. reflexivity.
      * exfalso. destruct (going_is g G) as (c & _ & _ & _ & -> & M). cbn [go_nth] in Lw'. lia.
    + rewrite nth_error_app2, length_map in Es by (rewrite length_map; exact Lw). destruct (st_c K s) as [c|] eqn:Ec; [|exfalso; apply nth_lt in Es; cbn in Es; lia]. pose proof (nth_lt _ _ _ Es) as Lq; cbn [length] in Lq. assert (Lp0 : p - length (lw t) = 0) by (apply Nat.lt_1_r; exact Lq). assert (Lp1 : p = length (lw t)) by (apply Nat.le_antisymm; [apply Nat.sub_0_le; exact Lp0|exact Lw]). match type of Es with nth_error _ ?q = _ => replace q with 0 in Es by (symmetry; exact Lp0) end. subst p. injection Es as <-.
      destruct (cur_open c Ec) as (te' & O1 & _ & _ & O4 & _). rewrite Et in O1. injection O1 as <-. rewrite O4. f_equal. destruct Hi as [(b' & x' & Hi)|(g & G & _ & <-)].
      * destruct (Fi _ _ Hi) as [(e & Ee & _)|(_ & _ & c' & _ & Q)]; [apply nth_lt in Ee; unfold evs in Ee; rewrite length_map in Ee; exact (False_ind _ (Nat.lt_irrefl _ Ee))|]. injection Q as -> _ _. reflexivity.
      * destruct (going_is g G) as (c' & _ & _ & _ & -> & _). reflexivity.
Qed.
End ONE.
End GEN.
