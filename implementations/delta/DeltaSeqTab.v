(** * IV1069, IV1070 (file DeltaSeqTab): what one moment of the joint run
      says of the two connections, as a table

    The joint run of [DeltaSeqJoint]: HAProxy and nginx, any octets from the
    client, any number of requests on one kept connection.  [tab_s] and
    [way_s] are the table of [DeltaTable] and the request under way of
    [DeltaPendTab], read off the state.

    - [sound_s]: the table is in order;
    - [on_s]: a step only goes on from it.

    The request under way is given up ([dead]) only when HAProxy can put no
    octet of it any more: its output side has failed, or is closed.  That a
    stream is let go is not enough: what waits in the buffer may still go
    ([DeltaSeqWit.and_given_up]).  [dead_back]: from there on neither what is
    put nor what is sent changes.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads RespAgree.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From FvHttp Require Import RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaRespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
Local Abbreviation texts := NgxFacts.texts.

(** ** What a step of HAProxy does to the request under way *)
Definition dead (b : bst) : bool := b_err b || match b_ph b with CClosed => true | _ => false end.
Lemma dead_back b v b' : bstep b v b' -> dead b = true -> b_put b' = b_put b /\ b_sent b' = b_sent b /\ dead b' = true /\ ~ attaches v.
Proof.
  intros S D. unfold dead in *. destruct S; cbn [b_err b_ph b_put b_sent] in *; try (rewrite H0 in *); try (rewrite H1 in *); try (rewrite H in *); cbn in *; try discriminate D; auto; try (exfalso; destruct (b_ph b); cbn in *; congruence); (split; [reflexivity|split; [reflexivity|split; [|intros []]]]); auto.
  - destruct (b_err b); [reflexivity|]. destruct (b_ph b); try discriminate D. reflexivity.
  - destruct (b_err b) eqn:E; [reflexivity|]. destruct (b_ph b) eqn:F; try discriminate D. unfold keeps. rewrite F. reflexivity.
Qed.
Lemma back_put b v b' : bstep b v b' -> More (b_put b) (b_put b').
Proof. intros S. destruct S; cbn [b_put]; first [eexists; reflexivity|exists []; symmetry; apply app_nil_r]. Qed.
Section STEP.
Variables (K : Type) (Kq : K -> Prop) (C : istages K) (kf : K -> N) (cap : nat).
Local Abbreviation Q := (quiet_stages K Kq C).
Local Abbreviation bk x := (p_back (h_p (hx_b K x))).
Lemma base_put s s' : hstep K Q kf cap s s' -> let b := p_back (h_p s) in let b' := p_back (h_p s') in
  More (b_put b) (b_put b') /\ (dead b = true -> b_put b' = b_put b /\ b_sent b' = b_sent b /\ dead b' = true /\ length (b_log b') = length (b_log b)).
Proof.
  intros S b b'. assert (R : forall {T : Type} (l : list T), More l l) by (intros T l; exists []; symmetry; apply app_nil_r).
  destruct S; cbn [h_p p_back open_stream with_heap] in *; subst b b'; try (split; [apply R|auto]; fail).
  - split; [apply R|]. intros D. unfold more_back, dead in *. cbn [b_put b_sent b_err b_ph b_log]. auto using HapFacts.last_len.
  - split; [exact (back_put _ _ _ H1)|]. intros D. destruct (dead_back _ _ _ H1 D) as (_ & _ & _ & N). destruct (N Logic.I).
  - split; [exact (back_put _ _ _ H)|]. intros D. destruct (dead_back _ _ _ H D) as (A1 & A2 & A3 & _). rewrite (proj2 (proj2 (HapFacts.back_onward _ _ _ H)) H0). auto.
Qed.
Lemma put_step L w x x' : hxstep K Q kf cap x x' -> Put K L w (bk x) (hx_w K x) (hx_t K x) -> Kept_order (bk x) ->
  More (b_put (bk x)) (b_put (bk x')) /\
  (hx_t K x' = hx_t K x /\ (dead (bk x) = true -> b_put (bk x') = b_put (bk x) /\ b_sent (bk x') = b_sent (bk x) /\ dead (bk x') = true) \/
   exists u, hx_t K x' = hx_t K x ++ [u] /\ dead (bk x) = false /\ (length (b_sent (bk x)) <= length (concat (hx_t K x)) \/ length (b_put (bk x)) <= length (concat (hx_t K x)) + length u)).
Proof.
  intros S P (Op & _). assert (R : forall {T : Type} (l : list T), More l l) by (intros T l; exists []; symmetry; apply app_nil_r).
  assert (Nd : forall s sv, Writes K s sv -> dead (p_back (h_p s)) = false).
  { intros s sv [_ _ _ E1 E2 _ _]. unfold dead. rewrite E1. destruct (b_ph _); try reflexivity. congruence. }
  destruct S; cbn [hx_b hx_w hx_t] in *.
  - destruct (base_put _ _ H) as (A & D). split; [exact A|]. left. split; [reflexivity|]. intros X. destruct (D X) as (D1 & D2 & D3 & _). auto.
  - destruct (base_put _ _ H) as (A & D). split; [exact A|]. right. eexists. split; [reflexivity|]. split.
    + destruct (dead (p_back (h_p s))) eqn:X; [|reflexivity]. destruct (D eq_refl) as (_ & _ & _ & E). unfold logged in H0. lia.
    + left. destruct (step_taken K Kq C kf cap [] (Nat.le_0_l _) _ _ H H0) as (a & sr & h & ph & b' & _ & _ & _ & Bs & _). destruct (take_idle _ _ _ _ _ _ _ _ _ Bs P) as (T & _ & Eb & El & _). rewrite (concat_len _ _ El), <- Eb, Op, length_app. lia.
  - destruct (base_put _ _ H) as (A & D). split; [exact A|]. left. split; [reflexivity|]. intros X. destruct (D X) as (_ & _ & _ & E). unfold logged in H0. lia.
  - split; [apply R|]. left. auto.
  - split; [eexists; reflexivity|]. left. split; [reflexivity|]. rewrite (Nd _ _ H). discriminate.
  - split; [eexists; reflexivity|]. left. split; [reflexivity|]. rewrite (Nd _ _ H). discriminate.
  - split; [eexists; reflexivity|]. left. split; [reflexivity|]. rewrite (Nd _ _ H). discriminate.
  - split; [eexists; reflexivity|]. right. eexists. split; [reflexivity|]. split; [exact (Nd _ _ H)|]. right. destruct H as [_ _ Cu _ _ Ck _].
    destruct P; try congruence; try (match goal with X : b_cur _ = Some ?s0 |- _ => assert (s0 = sv) as -> by congruence end); try discriminate.
    + clear Op. match goal with E : b_put _ = _, L1 : len _ = len _ |- _ => rewrite E, (concat_len _ _ L1), !length_app end. lia.
    + exfalso. match goal with X : Some _ = Some ?y, Z : cw_s ?y = XDone |- _ => injection X as <-; cbn [cw_s] in Z; subst end. match goal with X : cstep XDone _ _ _ _ |- _ => inversion X end.
  - split; [apply R|]. left. auto.
Qed.
End STEP.

Definition down_item (z : bytes) (w : wr_ev) : item := (wv_no w, wv_fin w, at_place z (wv_at w)).
Lemma out_places z l a : Contig a (map wv_at l) (length z) -> txs (map (down_item z) l) = map (fun w => at_place z (wv_at w)) l /\ length (concat (map (fun w => at_place z (wv_at w)) l)) = length z - a /\ a <= length z /\ Forall (fun w => 0 < length (at_place z (wv_at w))) l.
Proof.
  intros H. split; [unfold txs; rewrite map_map; reflexivity|]. revert a H. induction l as [|w l IH]; intros a H; cbn [map Contig concat] in *; [subst; repeat split; [cbn; lia|lia|constructor]|].
  destruct (wv_at w) as (b, c) eqn:E. destruct H as (-> & L & H). destruct (IH _ H) as (I1 & I2 & I3). assert (Lp : length (at_place z (a, c)) = c - a) by (apply place_length; cbn; lia).
  split; [rewrite length_app, I1, Lp; lia|]. split; [lia|]. constructor; [rewrite E, Lp; lia|exact I3].
Qed.

Section JOINT.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variables (Cl : bytes -> bytes -> bytes -> Prop) (B : octs).
Hypothesis LB : length B <= cap.
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint SeqP (sq_origin cd)).
Local Abbreviation Run := (jo_run SeqP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step SeqP (sq_origin cd) Cl).
Local Abbreviation px := (@jo_px SeqP (sq_origin cd)).
Local Abbreviation ng := (@jo_or SeqP (sq_origin cd)).
Local Abbreviation nt := (@jo_net SeqP (sq_origin cd)).
Local Abbreviation hp j := (h_p (hx_b K (px j))).
Local Abbreviation hg j := (h_log (hx_b K (px j))).
Local Abbreviation bk j := (p_back (hp j)).
Local Abbreviation asks j := (hx_t K (px j)).

(** ** The table *)
Definition up_item (e : D.out_ev) : item := (D.e_no e, D.e_final e, D.e_text e).
(** What the client has of the responses is no part of a state: any front
    part.  The table has all that was written. *)
Definition tab_s (j : J) : tab :=
  Tab (fun c => match c with Front => reqs K (px j) | Back => asks j end)
    (fun c => match c with Front => concat (reqs K (px j)) | Back => b_sent (bk j) end)
    (fun c => match c with Front => concat (reqs K (px j)) | Back => nt j end)
    (fun c => match c with Front => length (reqs K (px j)) | Back => length (D.s_lives (ng j)) end)
    (fun c => match c with Front => map (down_item (p_out (hp j))) (g_wr (hg j)) | Back => map up_item (D.s_resp (ng j)) end)
    (fun c => match c with Front => p_out (hp j) | Back => D.s_wire (ng j) end)
    (fun c => match c with Front => p_out (hp j) | Back => p_in (hp j) end)
    (length (g_rd (hg j))) (fun c => match c with Front => p_fend (hp j) | Back => D.s_shut (ng j) end)
    None None (g_for (hg j)) (map wv_src (g_wr (hg j))).
Definition way_s (j : J) : way := fun c => match c with Front => None | Back =>
  if length (concat (asks j)) <? length (b_sent (bk j)) then Some (length (b_put (bk j)) - length (concat (asks j)), dead (bk j)) else None end.

Lemma txs_up E : txs (map up_item E) = map D.e_text E. Proof. unfold txs. rewrite map_map. reflexivity. Qed.
Lemma at_up E k : at_us (txs (map up_item E)) k = upto E k. Proof. rewrite txs_up. unfold at_us, upto, NgxFacts.texts. rewrite <- firstn_map. reflexivity. Qed.
Lemma run_cs j : Run j -> seq_run K Kq C kf cap B (px j) /\ sq_run cd (ng j). Proof. exact (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B j). Qed.
Lemma answers_t j : Run j -> Answers (g_rd (hg j)) (p_pos (hp j)) (D.s_resp (ng j)).
Proof. exact (answers K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j). Qed.
Lemma asks_some j u : Run j -> In u (asks j) -> 0 < length u.
Proof.
  intros R I. destruct (run_cs j R) as (R1 & _). destruct (row K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R1 (run_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j R)) as (os & y & Rw & _).
  destruct (In_nth_error _ _ I) as (n & En). pose proof (map_nth_error (@length byte) _ _ En) as X. rewrite (rw_t _ _ _ _ Rw) in X.
  assert (Y : In (length u) (len os)) by (apply nth_error_In in X; rewrite <- (firstn_skipn (length (asks j)) (len os)); apply in_or_app; left; exact X). apply in_map_iff in Y as (o & <- & Io).
  pose proof (rw_ok _ _ _ _ Rw) as F. rewrite Forall_forall in F. destruct (F _ Io) as (m & Om). destruct (first_word _ _ Om) as ((w & ->) & _). rewrite length_app. cbn. lia.
Qed.
Lemma text_some j e : Run j -> In e (D.s_resp (ng j)) -> 0 < length (D.e_text e).
Proof.
  intros R I. destruct (run_cs j R) as (_ & R2). pose proof (shaped V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R2) as F. rewrite Forall_forall in F. destruct (F _ I) as (_ & X). destruct (D.e_final e); [|rewrite X; cbn; lia]. destruct X as (m & r & _ & W & _).
  pose proof (any_some _ _ _ W). destruct (D.e_text e); [congruence|cbn; lia].
Qed.
Theorem sound_s j : Run j -> Sound_w (tab_s j) (way_s j).
Proof.
  intros R. destruct (run_cs j R) as (R1 & R2). destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as (_ & (Lg & Lsn) & (zw & Ew)).
  destruct (took_row K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) as (os & y & qs & _ & _ & _ & Ll & Tk).
  pose proof (put_order K Kq C kf cap B _ R1) as (Op & _). pose proof (answers_t j R) as An. pose proof (cnt_run K Kq C kf cap Cl B LB _ R1) as Cn. pose proof (sq_text _ _ R2) as Bt. change (texts (D.s_resp (ng j)) = D.s_wire (ng j) ++ NgxFacts.waits (ng j)) in Bt.
  pose proof (out_run K Kq C kf cap B LB _ R1) as Ou. destruct (out_places _ _ 0 (ou_at _ _ Ou)) as (O1 & O2 & _ & O3). rewrite Nat.sub_0_r in O2. rewrite Forall_forall in O3.
  assert (Bh : forall n, n <= length (D.s_lives (ng j)) -> behind (asks j) n <= length (D.s_got (ng j))).
  { intros [|n] Ln; [cbn; lia|]. destruct (nth_error (D.s_lives (ng j)) n) as [l|] eqn:El; [|apply nth_error_None in El; lia]. destruct (Tk n l El) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X). exact X. }
  assert (Ba : forall n, behind (asks j) n <= length (concat (asks j))) by (intros n; unfold behind; rewrite <- (firstn_skipn n (asks j)) at 2; rewrite concat_app, length_app; lia).
  constructor.
  - constructor; cbn [trim tab_s a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src].
    + intros [|] u I; [exact (reqs_some K Kok Kq C kf OK QOK IO cap B LB _ _ R1 I)|exact (asks_some j u R I)].
    + intros [|]; unfold base; cbn [tab_s a_us]; rewrite !length_firstn; lia.
    + intros [|]; unfold base; cbn [tab_s a_us]; rewrite length_firstn.
      * split; [lia|]. rewrite <- us_all. lia.
      * split; [exact Ll|]. change (at_us (asks j) (length (D.s_lives (ng j)))) with (behind (asks j) (length (D.s_lives (ng j)))). pose proof (Bh _ (le_n _)). pose proof (Ba (length (D.s_lives (ng j)))). lia.
    + intros [|] x I; apply in_map_iff in I as (e & <- & I); cbn [down_item up_item snd]; [exact (O3 _ I)|exact (text_some j e R I)].
    + intros [|]; [lia|]. rewrite Ew, length_app. lia.
    + rewrite txs_up, O1, O2. unfold NgxFacts.texts in Bt. rewrite Bt, length_app. lia.
    + discriminate.
    + rewrite length_map, at_up, <- (an_pos _ _ _ An). split; [exact (an_few _ _ _ An)|exact (cn_in _ _ Cn)].
    + discriminate.
    + intros p m i k b x Es Ek [(b' & x' & Ei)|(g & G & _)]; [|discriminate G]. rewrite nth_error_map in Es, Ei, Ek. destruct (nth_error (g_wr (hg j)) p) as [w|] eqn:Ep; [|discriminate Es]. cbn in Es, Ei. injection Es as Es. injection Ei as <- _ _.
      destruct (nth_error (D.s_resp (ng j)) m) as [ev|] eqn:Em; [|discriminate Ek]. cbn in Ek. injection Ek as <- _ _.
      destruct (HapFacts.pa_wr _ _ (pair_seq K Kq C kf cap B _ R1) w m (nth_error_In _ _ Ep) Es) as (e & Er & _ & Ef). destruct (an_ev _ _ _ An _ _ Er) as (ev' & Em' & No & _). rewrite Em in Em'. injection Em' as <-. rewrite <- No. exact Ef.
  - intros [|]; cbn [tab_s a_c a_z]; lia.
  - intros [|]; unfold way_s, base; cbn [tab_s a_us a_z]; [lia|]. destruct (Nat.ltb_spec (length (concat (asks j))) (length (b_sent (bk j)))) as [L|L]; [|exact L]. rewrite Op, !length_app. lia.
Qed.

(** ** One step *)
Lemma map_more {T U : Type} (f : T -> U) l l' : More l l' -> exists y, map f l' = map f l ++ y. Proof. intros (y & ->). exists (map f y). apply map_app. Qed.
Lemma down_more z z' l l' a : Contig a (map wv_at l) (length z) -> More z z' -> More l l' -> exists y, map (down_item z') l' = map (down_item z) l ++ y.
Proof.
  intros H (d & ->) (y & ->). exists (map (down_item (z ++ d)) y). rewrite map_app. f_equal. apply map_ext_in. intros w I. unfold down_item. f_equal. destruct (out_places z l a H) as (_ & _ & _ & _).
  assert (L : forall l a, Contig a (map wv_at l) (length z) -> In w l -> snd (wv_at w) <= length z).
  { clear. induction l as [|v l IH]; intros a H I; [destruct I|]. cbn [map Contig] in H. destruct (wv_at v) as (b, c) eqn:E. destruct H as (_ & _ & H). destruct I as [->|I]; [|exact (IH _ H I)]. rewrite E. cbn. clear - H. revert c H. induction l as [|v l IH]; intros c H; cbn [map Contig] in H; [lia|]. destruct (wv_at v). destruct H as (-> & L & H). specialize (IH _ H). lia. }
  apply HapClose.place_app. exact (L l a H I).
Qed.
Lemma front_same us us' : us' = us -> Same_front us us'. Proof. intros ->. apply front_refl. Qed.
Theorem on_s j j' : Run j -> Step j j' -> On_w (tab_s j) (way_s j) (tab_s j') (way_s j').
Proof.
  intros R S. pose proof (JoStep _ _ _ _ _ _ R S) as R'. destruct S as [c p r o x H|c p r o p' (H & Dm) H1 H2|c p r o x H|c p r o o' H H1].
  - apply on_w_refl.
  - destruct (run_cs _ R) as (R1 & R2). cbn [jo_px jo_or] in R1, R2. pose proof (put_order K Kq C kf cap B _ R1) as Ko. destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R1) as (_ & [_ _ _ _ _ Pt]).
    destruct (put_step K Kq C kf cap _ _ _ _ H Pt Ko) as (Mp & T). pose proof (hx_onward K Kq C kf cap _ _ H) as [X1 X2 X3 X4 X5].
    assert (Hl : More (g_wr (h_log (hx_b K p))) (g_wr (h_log (hx_b K p'))) /\ More (g_for (h_log (hx_b K p))) (g_for (h_log (hx_b K p')))).
    { assert (Rf : forall {T : Type} (l : list T), More l l) by (intros T0 l; exists []; symmetry; apply app_nil_r). destruct H; cbn [hx_b with_back h_log]; try (match goal with X : hstep _ _ _ _ _ _ |- _ => destruct (HapFacts.hstep_onward _ _ _ _ _ _ X); split; assumption end); split; first [apply Rf|eexists; reflexivity]. }
    destruct Hl as (W1 & W2). pose proof (out_run K Kq C kf cap B LB _ R1) as Ou.
    assert (Ls : length (b_sent (p_back (h_p (hx_b K p)))) <= length (b_sent (p_back (h_p (hx_b K p'))))) by (destruct X2 as (y & X2); unfold h_sent in X2; rewrite X2, length_app; lia).
    assert (Sf : forall c, Same_front (match c with Front => reqs K p | Back => hx_t K p end) (match c with Front => reqs K p' | Back => hx_t K p' end)).
    { intros [|]; [exact (reqs_on K Kok Kq C kf OK QOK IO cap B LB _ _ R1 H)|]. destruct X5 as (y & X5). exists (len y). rewrite X5, map_app. reflexivity. }
    assert (Mb : forall c, length (concat (match c with Front => reqs K p | Back => hx_t K p end)) <= length (concat (match c with Front => reqs K p' | Back => hx_t K p' end))).
    { intros c0. rewrite !us_all. pose proof (front_at _ _ _ (Sf c0) (le_n _)) as X. pose proof (us_upto (match c0 with Front => reqs K p' | Back => hx_t K p' end) _ _ (front_len _ _ (Sf c0))) as Y. unfold bytes in *. lia. }
    constructor.
    + constructor; cbn [trim tab_s a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src jo_px jo_or jo_net].
      * exact Sf.
      * intros c0. unfold base. cbn [tab_s a_us jo_px jo_or jo_net]. rewrite !length_firstn. pose proof (Mb c0). destruct c0; lia.
      * intros [|]; [exact (front_len _ _ (Sf Front))|lia].
      * intros [|]; [exact (down_more _ _ _ _ 0 (ou_at _ _ Ou) X1 W1)|exists []; rewrite app_nil_r; reflexivity].
      * intros [|]; [|auto]. destruct X1 as (y & X1). unfold h_out in X1. split; [rewrite X1, length_app; lia|]. intros F. destruct (out_stop K Kq C kf cap B LB _ _ R1 H F) as (E1 & E2). rewrite E1. auto.
      * discriminate.
      * exact W2.
      * exact (map_more _ _ _ W1).
    + intros [|]; cbn [tab_s a_z jo_px]; [exact (Mb Front)|exact Ls].
    + intros [|] m u; unfold way_s; cbn [tab_s a_us jo_px]; [discriminate|]. destruct (Nat.ltb_spec (length (concat (hx_t K p))) (length (b_sent (p_back (h_p (hx_b K p)))))) as [L|L]; [|discriminate]. intros [= <- <-].
      destruct T as [(Et & Dd)|(u & Et & Nd & [Q0|Q0])]; [left|lia|right].
      * rewrite Et. split; [reflexivity|]. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. do 2 eexists. split; [reflexivity|]. split; [destruct Mp as (y & ->); rewrite length_app; lia|]. intros F. destruct (Dd F) as (-> & _ & D3). auto.
      * split; [exact Nd|]. exists u. rewrite Et, nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|lia].
  - constructor; [constructor|..]; cbn [trim tab_s a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src jo_px jo_or jo_net]; try (intros; first [apply front_refl|apply le_n|exists []; rewrite app_nil_r; reflexivity|split; auto]); try (exists []; rewrite app_nil_r; reflexivity); try discriminate.
    intros c0 m u E. left. split; [reflexivity|]. exists m, u. auto.
  - pose proof (sq_onward _ _ _ H) as [_ N2 _ N4 _ _]. cbn [jo_px jo_or] in *.
    assert (Sh : D.s_shut o = true -> D.s_wire o' = D.s_wire o /\ D.s_shut o' = true) by (destruct H as [S|S|h b m r0 o0 A _ _ _ _ _ _ _ _|a b _ Sf _ _ _ ->|h b m r0 o0 c0 A _ _ _ _ _ _ _ _]; [destruct S|destruct S|destruct A; subst a| |destruct A; subst a]; cbn; intros; first [congruence|split; auto]).
    assert (Rs : More (D.s_resp o) (D.s_resp o')) by (destruct H as [S|S|h b m r0 o0 A _ _ _ _ _ _ _ _|a b _ Sf _ _ _ ->|h b m r0 o0 c0 A _ _ _ _ _ _ _ _]; [destruct S|destruct S|destruct A; subst a| |destruct A; subst a]; cbn; first [exists []; symmetry; apply app_nil_r|eexists; reflexivity]).
    constructor; [constructor|..]; cbn [trim tab_s a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src jo_px jo_or jo_net]; try discriminate; try (exists []; rewrite app_nil_r; reflexivity).
    + intros c0. apply le_n.
    + intros [|]; [apply le_n|]. pose proof (sq_onward _ _ _ H) as O9. destruct (NgxFacts.on_lives _ _ O9) as (y & ->). rewrite length_app. lia.
    + intros [|]; [exists []; rewrite app_nil_r; reflexivity|exact (map_more _ _ _ Rs)].
    + intros [|]; [auto|]. destruct (NgxFacts.on_wire _ _ (sq_onward _ _ _ H)) as (y & Y). split; [rewrite Y, length_app; lia|]. intros F. destruct (Sh F) as (-> & F'). auto.
    + intros c0. apply le_n.
    + intros c0 m u E. left. split; [reflexivity|]. exists m, u. auto.
Qed.
End JOINT.
