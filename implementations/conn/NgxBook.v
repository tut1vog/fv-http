(** * DELTA-IV (B3): nginx + nginx keeps the duties of a connection

    [ConnBook] asks of an implementation what a state shows and what a step
    adds.  Here is that for the pair of [BodyPair.BodyDomain], for the first
    connection between the proxy and the origin:
    - [view]: what a state shows, in the terms of [NgxView];
    - [view_good]: each state keeps [ConnBook.Good];
    - [step_view]: each step of the pair is nothing or a [ConnBook.Move];
    - [nginx_book] (B3-04): so each state has a history in [ConnRun.crun],
      octet by octet, with a proxy and a source of [EarlyConn];
    - [nginx_same] (B3-05): on it each side has a front part of the other's
      units, with the same ends and the same ends of heads;
    - [nginx_conn_safe] (B3-09): and there is no desync in SD 2.1;
    - [nginx_no_inter] (B3-06): there is no unit of an interim response.

    None of these is assumed of nginx: all follow from the two models and the
    condition of the domain.  One client connection and one connection to the
    origin; nothing is said of a pool.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxContent NgxBodies NgxEnds.
From IVLife Require BodyCount.
From DMJoint Require RoleRun ChunkReads RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead LineRead Refused RefusedReads NoChunk PassOn BothRefuse ChunkPass BodyPair PartAll ReadEnd BodyAgree.
From IVPair Require PairPlace.
From IVConn Require HandLen.
From FvHttp Require Import TRCommon TRDesync.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnBook ConnUnits.
From IVConn Require Import NgxHeads.
From DMJoint Require BodyFacts BodySide.
From IVConn Require Import NgxView.
From DMCommon Require Import Compose.
From IVConn Require Import NgxFront.
From DMCommon Require Import Compose.
From DMAttr Require Import ConnRun ConnSide ConnSafe.
From IVConn Require Import NgxOwn.
From DMCommon Require Import Compose.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

(** ** What a state shows *)
Definition put_of (p : X.pst) : list piece := firstn (len (X.up_gives p)) (pieces 0 (put_msgs p)).
Definition got_of (p : X.pst) : list kind := match X.p_cs p with [] => [] | u :: _ => used_k u end.
Definition left_of (p : X.pst) : bool := match X.p_cs p with [] => false | u :: _ => negb (X.u_open u) end.
(** Behind a refusal the origin took a part of a request that it does not
    name; one octet of it is shown. *)
Definition take_of (cd : D.code) (s : D.st) (l : list piece) : Prop :=
  (~ NR.Closing s /\ l = own cd s) \/ (NR.Closing s /\ l = own cd s ++ [Piece (len (D.s_lives s)) Early]).
Record view (cd : D.code) (p : X.pst) (s : D.st) (g : snap) : Prop := mkView {
  vw_put : n_put g = put_of p; vw_got : n_got g = got_of p; vw_left : n_left g = left_of p;
  vw_emit : n_emit g = made s; vw_shut : n_shut g = D.s_shut s;
  vw_take : take_of cd s (n_take g);
  vw_front : exists k, n_take g = firstn k (n_put g);
  vw_begun : forall i, i < len (D.s_resp s) -> exists x, In x (n_take g) /\ p_no x = i }.

(** ** The origin *)
Lemma step_open cd s s' : NB.body_step cd s s' -> D.s_shut s = false.
Proof. intros [[[S|h b m r A _ _ _]|L|a b _ E _ _ _ _] _|C]; [destruct S; reflexivity|destruct A; reflexivity|destruct L; reflexivity|exact E|exact (proj1 (NB.chunk_still _ _ _ C))]. Qed.
Lemma sent_hand cd s : O.origin_run cd s -> forall o, D.s_cur s = Some o -> D.o_sent o = true -> D.o_hand o = true.
Proof.
  induction 1 as [|s s' _ IH [S|h b m r A _ _ _]]; [discriminate| |].
  - intros o Eo So. destruct S; cbn [D.s_cur] in *; try exact (IH _ Eo So); try discriminate Eo; injection Eo as <-; cbn [D.o_sent D.o_hand] in *; try reflexivity; try discriminate So; exact (IH _ eq_refl So).
  - intros o Eo So. destruct A. subst a. cbn in Eo. injection Eo as <-. reflexivity.
Qed.
Lemma run_open cd s : O.origin_run cd s -> ~ NR.Closing s.
Proof. intros R (o & E & Ho & _ & So & _). rewrite (sent_hand _ _ R _ E So) in Ho. discriminate Ho. Qed.
Lemma closing_now cd s : NR.Closing s -> own_now cd s = [].
Proof. intros (o & E & Ho & _). apply now_none. intros o' E' _ Ho'. congruence. Qed.
Lemma own_same cd s s' : own_now cd s = [] -> own_now cd s' = [] -> D.s_lives s' = D.s_lives s -> own cd s' = own cd s.
Proof. intros A A' L. unfold own. now rewrite A, A', L. Qed.
Lemma made_more s s' : More (D.s_resp s) (D.s_resp s') -> exists b, made s' = made s ++ b.
Proof. intros (x & E). unfold made. rewrite E, flat_map_app. eauto. Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation lnk j Do := (body_linked cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation inv j Do := (pair_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Definition shown (j : Jt) (g : snap) : Prop := view cd2 (jo_px j) (jo_or j) g.

Lemma msgs_pos (j : Jt) : Dom j -> Forall (lt 0) (map snd (put_msgs (jo_px j))).
Proof.
  intros Do. unfold put_msgs. rewrite msgs_snd. apply Forall_map, Forall_forall. intros a I. apply In_nth_error in I as (n & E). pose proof (body_le _ _ _ _ _ Ct1 Ct2 Nh Ex j Do n a E). lia.
Qed.
Lemma gives_le (j : Jt) : Dom j -> len (X.up_gives (jo_px j)) <= len (pieces 0 (put_msgs (jo_px j))).
Proof.
  intros Do. rewrite pieces_len. pose proof (lk_inv _ _ _ (lnk j Do)) as Iv. unfold put_msgs, asked, X.up_gives. destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec; [cbn; lia|]. destruct (XF.iv_conn _ _ Iv 0 u ltac:(rewrite Ec; reflexivity)) as ((l & a & k & (Ea & Lk & Ew) & _) & _).
  rewrite msgs_snd, Ea, Ew, length_app, length_firstn, map_app, total_app, whole_total. unfold total at 3. cbn. lia.
Qed.
Lemma put_len (j : Jt) : Dom j -> len (put_of (jo_px j)) = len (X.up_gives (jo_px j)).
Proof. intros Do. unfold put_of. rewrite length_firstn. pose proof (gives_le j Do). lia. Qed.
Lemma put_row (j : Jt) : Dom j -> row (put_of (jo_px j)).
Proof. intros Do. pose proof (pieces_row _ (msgs_pos j Do)) as R. rewrite <- (firstn_skipn (len (X.up_gives (jo_px j))) (pieces 0 (put_msgs (jo_px j)))) in R. exact (row_front _ _ R). Qed.
Lemma made_is (j : Jt) : Dom j -> made (jo_or j) = items 0 (lens (jo_or j)).
Proof. intros Do. exact (made_items _ _ _ (stand_given _ _ _ _ (pi_stand _ _ _ _ (inv j Do)))). Qed.
Lemma lens_ok (j : Jt) : Dom j -> Forall (lt 0) (lens (jo_or j)).
Proof. intros Do. exact (lens_pos _ _ _ (stand_given _ _ _ _ (pi_stand _ _ _ _ (inv j Do)))). Qed.
(** What was used is a front part of what was made. *)
Lemma got_is (j : Jt) : Dom j -> exists k, k <= len (made (jo_or j)) /\ got_of (jo_px j) = firstn k (map i_kind (made (jo_or j))) /\ match X.p_cs (jo_px j) with [] => k = 0 | u :: _ => k = X.u_used u end.
Proof.
  intros Do. rewrite (made_is j Do), items_kinds, items_len. unfold got_of. destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec; [exists 0; split; [lia|split; reflexivity]|]. exists (X.u_used u). split; [|split; [exact (got_front _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec)|reflexivity]].
  destruct (body_stages _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec) as (S1 & S2 & S3 & _). rewrite resp_len in S3. lia.
Qed.
(** No octet of a request is put before the proxy used all responses to
    those before it. *)
Lemma put_turn (j : Jt) x : Dom j -> In x (put_of (jo_px j)) -> p_no x <= fins (got_of (jo_px j)).
Proof.
  intros Do I. unfold put_of in I. assert (I' : In x (pieces 0 (put_msgs (jo_px j)))) by (rewrite <- (firstn_skipn (len (X.up_gives (jo_px j)))); apply in_or_app; now left). apply piece_low in I' as (_ & L). unfold put_msgs, msgs_of in L. rewrite length_map in L. cbn [plus] in L.
  destruct (p_no x) as [|m]; [lia|]. destruct (body_settled _ _ _ _ _ Ct1 Ct2 Nh Ex j m (S m) Do ltac:(lia) L) as ([_ (r & e & u & cs & Ec & _ & Ee & _ & _ & _ & _ & _ & _ & _ & Us & _)] & _).
  unfold got_of. rewrite Ec, (got_front _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec). apply kinds_past; [exact (lens_ok j Do)| |rewrite <- upto_total; exact Us]. unfold lens. rewrite length_map. apply nth_error_Some. congruence.
Qed.
Theorem view_good (j : Jt) g : Dom j -> shown j g -> Good g.
Proof.
  intros Do [V1 V2 V3 V4 V5 V6 (k & V7) V8]. destruct (got_is j Do) as (m & Lm & Eg & _). constructor.
  - rewrite V1. exact (put_row j Do).
  - rewrite V7, V1. pose proof (put_row j Do) as R. rewrite <- (firstn_skipn k (put_of (jo_px j))) in R. exact (row_front _ _ R).
  - rewrite V7, length_firstn. lia.
  - rewrite V2, V4, Eg, length_firstn, length_map. lia.
  - intros x I. rewrite V1 in I. rewrite V2. exact (put_turn j x Do I).
  - rewrite V4, (made_is j Do). exact (items_placed _ (lens_ok j Do)).
  - intros i I. rewrite V4, (made_is j Do) in I. destruct (item_low _ _ _ I) as (n & C & L). unfold lens in L. rewrite length_map in L. destruct (V8 n ltac:(lia)) as (x & Ix & <-). exists x. auto.
Qed.

(** ** A step of the proxy *)
Lemma put_grows (j : Jt) p' : Dom j -> Y.pbody cd1 (zs hostv) (jo_px j) p' -> exists a, put_of p' = put_of (jo_px j) ++ a.
Proof.
  intros Do P. destruct (PassOn.asked_body cd1 hostv _ _ P) as (M1 & (y & M2)). pose proof (pbody_wire _ _ _ _ P) as (z & Mw). unfold put_of, put_msgs. rewrite M2. unfold msgs_of. rewrite map_app.
  assert (E : map (fun a => (head_of p' a, len (X.a_text a))) (asked (jo_px j)) = put_msgs (jo_px j)).
  { apply map_ext_in. intros a I. apply In_nth_error in I as (n & Ea). destruct (asked_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do n a Ea) as ((l & _ & El & _) & _). unfold head_of. rewrite (body_more _ _ _ M1); [reflexivity|congruence]. }
  rewrite E, pieces_app. apply firstn_grow; [rewrite Mw, length_app; lia|exact (gives_le j Do)].
Qed.
Lemma left_stays (j j' : Jt) : Dom j -> Step j j' -> left_of (jo_px j) = true -> X.up_gives (jo_px j') = X.up_gives (jo_px j) /\ left_of (jo_px j') = true.
Proof.
  intros Do St Lf. unfold left_of, X.up_gives in *. destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec; [discriminate Lf|]. apply negb_true_iff in Lf. destruct (BF.closed_stays _ _ _ _ _ Ct1 Ct2 Nh Ex j j' 0 u Do St ltac:(rewrite Ec; reflexivity) Lf) as (u' & Eu' & Sl).
  destruct (X.p_cs (jo_px j')) as [|v cs']; [discriminate Eu'|]. injection Eu' as ->. rewrite (BF.st_open _ _ Sl), (BF.st_wire _ _ Sl). auto.
Qed.
Lemma proxy_view (j : Jt) p' g : Dom j -> Dom (Joint (jo_client j) p' (jo_net j) (jo_or j)) -> Step j (Joint (jo_client j) p' (jo_net j) (jo_or j)) -> Y.pbody cd1 (zs hostv) (jo_px j) p' -> shown j g ->
  exists g', shown (Joint (jo_client j) p' (jo_net j) (jo_or j)) g' /\ Move g g'.
Proof.
  intros Do Do' St P V. pose proof (view_good j g Do V) as Gd. pose proof V as [V1 V2 V3 V4 V5 V6 (k & V7) V8]. set (j' := Joint (jo_client j) p' (jo_net j) (jo_or j)) in *.
  exists (Snap (put_of p') (n_take g) (n_emit g) (got_of p') (left_of p') (n_shut g)). destruct (put_grows j p' Do P) as (a & Ea). destruct (got_is j Do) as (m & Lm & Eg & Em). destruct (got_is j' Do') as (m' & Lm' & Eg' & Em'). change (jo_or j') with (jo_or j) in *. change (jo_px j') with p' in *.
  assert (Lmm : m <= m').
  { destruct (body_conns _ _ _ _ P) as (_ & C). destruct (X.p_cs (jo_px j)) as [|u cs]; [lia|]. destruct (C 0 u eq_refl) as (u' & Eu' & L). destruct (X.p_cs p') as [|v cs']; [discriminate Eu'|]. injection Eu' as ->. lia. }
  split.
  { constructor; cbn [n_put n_take n_emit n_got n_left n_shut jo_px jo_or]; try reflexivity; try assumption. exists (min k (len (n_put g))). change (jo_px j') with p'. rewrite Ea, <- V1, firstn_app. replace (min k (len (n_put g)) - len (n_put g)) with 0 by lia. rewrite firstn_O, app_nil_r, V7. destruct (Nat.le_ge_cases k (len (n_put g))) as [L|L]; [now rewrite Nat.min_l by exact L|rewrite Nat.min_r by exact L; rewrite !firstn_all2; auto]. }
  destruct (firstn_grow (map i_kind (made (jo_or j))) [] m m' Lmm ltac:(rewrite length_map; exact Lm)) as (b & Eb). rewrite app_nil_r, <- Eg, <- Eg' in Eb.
  assert (Aw : awaited (n_put g) (got_of p')).
  { rewrite Eg', <- V4. apply awaited_front; [exact Gd| |rewrite V4; exact Lm']. intros x I. rewrite V7 in I. exists x. split; [|reflexivity]. rewrite <- (firstn_skipn k). apply in_or_app. now left. }
  destruct (left_of (jo_px j)) eqn:Lf.
  - destruct (left_stays j j' Do St Lf) as (Sg & Lf'). change (jo_px j') with p' in Sg, Lf'. apply (MvProxy _ _ [] b); cbn [n_put n_take n_emit n_got n_left n_shut]; try reflexivity; try exact Aw; [|rewrite V2; exact Eb|intros _; auto].
    pose proof (put_len j Do) as Pl. pose proof (put_len j' Do') as Pl'. change (jo_px j') with p' in Pl'. rewrite Ea, length_app, Sg in Pl'. destruct a; [now rewrite V1|cbn in Pl'; lia].
  - apply (MvProxy _ _ a b); cbn [n_put n_take n_emit n_got n_left n_shut]; try reflexivity; try exact Aw; [rewrite V1; exact Ea|rewrite V2; exact Eb|congruence].
Qed.

(** ** A step of the origin *)
Lemma own_all (j : Jt) i : Dom j -> i < len (D.s_lives (jo_or j)) -> exists x, In x (own cd2 (jo_or j)) /\ p_no x = i.
Proof.
  intros Do L. destruct (nth_error (D.s_lives (jo_or j)) i) as [l|] eqn:El; [|apply nth_error_None in El; lia]. destruct (life_head _ _ _ _ _ Ct1 Ct2 Nh Ex j i l Do El) as (a & Ea & F1 & F2 & _). pose proof (body_le _ _ _ _ _ Ct1 Ct2 Nh Ex j Do i a Ea) as Bl.
  pose proof (piece_nth (map (own_msg cd2) (D.s_lives (jo_or j))) 0 i (fst (own_msg cd2 l)) (snd (own_msg cd2 l)) 0 ltac:(rewrite nth_error_map, El; reflexivity) ltac:(unfold own_msg; cbn [snd]; lia)) as N.
  eexists. split; [unfold own; apply in_or_app; left; exact (nth_error_In _ _ N)|reflexivity].
Qed.
Lemma own_begun (j : Jt) : Dom j -> O.origin_run cd2 (jo_or j) -> Giving hostv (jo_px j) (jo_or j) -> forall i, i < len (D.s_resp (jo_or j)) -> exists x, In x (own cd2 (jo_or j)) /\ p_no x = i.
Proof.
  intros Do R [_ Gn Gh] i L. rewrite Gn in L. unfold D.now in L. destruct (D.s_cur (jo_or j)) as [o|] eqn:Eo; [|exact (own_all j i Do L)]. destruct (Gh o Eo) as (H1 & H2).
  destruct (D.o_left o) eqn:Lo.
  - destruct (D.o_sent o) eqn:So; [|exact (own_all j i Do L)]. destruct (Nat.eq_dec i (len (D.s_lives (jo_or j)))) as [->|N]; [|apply (own_all j i Do); lia]. pose proof (sent_hand _ _ R _ Eo So) as Ho.
    destruct (now_front _ _ _ _ _ Ct1 Ct2 Nh Ex j o Do Eo Lo Ho) as (a & k & Ea & K0 & Kt & T0 & _ & E). destruct (len (X.a_text a)) as [|z] eqn:Ez; [lia|]. destruct k as [|k]; [lia|]. eexists. split; [unfold own; apply in_or_app; right; rewrite E; unfold msg_p; cbn; left; reflexivity|reflexivity].
  - destruct (D.o_hand o) eqn:Ho; [|discriminate (H1 eq_refl)]. destruct (H2 eq_refl eq_refl) as (ls & l & El & _). apply (own_all j i Do). rewrite El, length_app in *. cbn in *. destruct (D.o_sent o); lia.
Qed.
Lemma origin_view (j : Jt) s' g : Dom j -> Dom (Joint (jo_client j) (jo_px j) (jo_net j) s') -> NB.body_step cd2 (jo_or j) s' -> shown j g ->
  exists g', shown (Joint (jo_client j) (jo_px j) (jo_net j) s') g' /\ Move g g'.
Proof.
  intros Do Do' St V. pose proof V as [V1 V2 V3 V4 V5 V6 (k & V7) V8]. destruct (made_more _ _ (body_resp _ _ _ St)) as (b & Eb). pose proof (step_open _ _ _ St) as Op. set (j' := Joint (jo_client j) (jo_px j) (jo_net j) s') in *.
  assert (Fin : forall l a, l = n_take g ++ a -> take_of cd2 s' l -> (exists k, l = firstn k (n_put g)) -> (forall i, i < len (D.s_resp s') -> exists x, In x l /\ p_no x = i) -> exists g', shown j' g' /\ Move g g').
  { intros l a El T F Bg. exists (Snap (n_put g) l (made s') (n_got g) (n_left g) (D.s_shut s')). split; [constructor; cbn [n_put n_take n_emit n_got n_left n_shut jo_px jo_or j']; try reflexivity; assumption|].
    apply (MvSource _ _ a b); cbn [n_put n_take n_emit n_got n_left n_shut]; try reflexivity; [exact El|rewrite V4; exact Eb|rewrite V5, Op; discriminate]. }
  pose proof (put_len j Do) as Pl. rewrite <- V1 in Pl. assert (Put : forall m, m <= len (X.up_gives (jo_px j)) -> firstn m (pieces 0 (put_msgs (jo_px j))) = firstn m (n_put g)) by (intros m Lm; rewrite V1; unfold put_of; rewrite firstn_firstn, Nat.min_l by exact Lm; reflexivity).
  destruct (own_front _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) as (O1 & O2). destruct (own_front _ _ _ _ _ Ct1 Ct2 Nh Ex j' Do') as (O1' & O2'). change (jo_or j') with s' in *. change (jo_px j') with (jo_px j) in *.
  destruct (pi_stand _ _ _ _ (inv j Do)) as [R G|C _].
  - assert (Tk : n_take g = own cd2 (jo_or j)) by (destruct V6 as [(_ & E)|(C & _)]; [exact E|destruct (run_open _ _ R C)]).
    pose proof (body_sends _ _ _ _ _ Ct1 Nh j Do) as Sn. pose proof (body_lined _ _ _ _ _ Ct1 Nh j Do) as Ld. destruct (origin_next _ _ _ _ _ Ct2 Ex Sn Ld R G St) as [(S1 & G')|(L & (C' & _) & _)].
    + pose proof (O.ORS _ _ _ R S1) as R'. pose proof (own_grows _ _ _ _ _ Ct1 Ct2 Nh Ex j s' Do Do' R S1) as Gr. destruct (firstn_grow (pieces 0 (put_msgs (jo_px j))) [] _ _ Gr ltac:(pose proof (gives_le j Do); lia)) as (a & Ea). rewrite app_nil_r, <- O2, <- O2', <- Tk in Ea.
      apply (Fin _ a Ea); [left; split; [exact (run_open _ _ R')|reflexivity]|exists (len (own cd2 s')); rewrite <- (Put _ O1'); exact O2'|exact (own_begun j' Do' R' G')].
    + destruct (NR.last_at _ _ _ L) as (e & o & Eo & Lo & Ho & So & _ & _ & _ & Er & _ & _ & _ & _ & El & _). destruct (refused_got _ _ _ _ _ Ct2 Sn Ld R L) as (a & Ea & Lg).
      assert (No : own_now cd2 (jo_or j) = []) by (apply now_none; intros o1 E1 _ H1; congruence). assert (Es : own cd2 s' = own cd2 (jo_or j)) by (apply own_same; [exact No|exact (closing_now _ _ C')|exact El]).
      apply (Fin (own cd2 s' ++ [Piece (len (D.s_lives s')) Early]) [Piece (len (D.s_lives s')) Early]); [now rewrite Es, Tk|right; split; [exact C'|reflexivity]| |].
      { rewrite Es.
        destruct (asked_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do _ a Ea) as ((l & o1 & A) & Bg). pose proof (body_le _ _ _ _ _ Ct1 Ct2 Nh Ex j Do _ a Ea) as Bl. pose proof (sn_gives _ _ _ Sn) as Gv. exists (X.a_beg a + 1). rewrite <- Put by lia. rewrite Bg.
        unfold put_msgs. rewrite (pieces_part _ _ _ _ 1 (msgs_at _ _ _ _ Ea)) by lia. unfold own. rewrite No, app_nil_r, (lives_front _ _ _ _ _ Ct1 Ct2 Nh Ex j Do), El. unfold put_msgs. f_equal.
        destruct (len (X.a_text a)) as [|[|z]] eqn:Ez; [lia|lia|]. unfold msg_p. cbn [seq map firstn]. unfold mark. destruct (head_of (jo_px j) a) eqn:Eh; [unfold head_of in Eh; lia|reflexivity]. }
      { rewrite Es. intros i Li. rewrite Er, length_app in Li. cbn in Li. rewrite (gi_num _ _ _ G), Eo, So in Li. unfold D.now in Li. rewrite Eo, Lo in Li. destruct (Nat.eq_dec i (len (D.s_lives (jo_or j)))) as [->|N].
        -- eexists. split; [apply in_or_app; right; left; reflexivity|cbn; now rewrite El].
        -- destruct (own_all j i Do ltac:(lia)) as (x & Ix & E). exists x. split; [apply in_or_app; now left|exact E]. }
  - destruct (closed_next _ _ _ C St) as ((C' & _) & F). destruct C as (C & _). destruct V6 as [(N & _)|(_ & Tk)]; [destruct (N C)|]. apply (Fin (n_take g) []); [now rewrite app_nil_r| |eauto|rewrite (NR.fr_resp _ _ F); exact V8].
    right. split; [exact C'|]. rewrite (NR.fr_lives _ _ F), Tk. f_equal. symmetry. apply own_same; [exact (closing_now _ _ C)|exact (closing_now _ _ C')|exact (NR.fr_lives _ _ F)].
Qed.

(** ** The run *)
Theorem step_view (j j' : Jt) g : Dom j -> shown j g -> Step j j' -> Dom j' -> shown j' g \/ exists g', shown j' g' /\ Good g' /\ Move g g'.
Proof.
  intros Do V St Do'. assert (Gd : (exists g', shown j' g' /\ Move g g') -> exists g', shown j' g' /\ Good g' /\ Move g g') by (intros (g' & V' & M); exists g'; split; [exact V'|split; [exact (view_good j' g' Do' V')|exact M]]).
  pose proof St as St0. destruct St as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; [left; exact V| |left; exact V|]; right; apply Gd.
  - exact (proxy_view (Joint c p r o) p' g Do Do' St0 H V).
  - exact (origin_view (Joint c p r o) o' g Do Do' H V).
Qed.
Lemma dom_runs (j : Jt) : Dom j -> runs Jt Dom Step shown j.
Proof.
  intros Do. pose proof Do as (J & _). revert Do. induction J as [p o Ip Io Co|j j' J IH S]; intros Do; [|pose proof (body_domain_front _ _ _ _ _ _ _ J S Do) as D0; exact (RSS _ _ _ _ _ _ (IH D0) S Do)].
  apply RS0; [exact Do|]. cbn in Ip, Io. subst p o. constructor; cbn [jo_px jo_or n_put n_take n_emit n_got n_left n_shut snap0]; try reflexivity; [left; split; [intros (o & E & _); discriminate E|reflexivity]|exists 0; reflexivity|cbn; lia].
Qed.
(** B3-04: a state shows what a history of [crun] shows. *)
Theorem nginx_book (j : Jt) : Dom j -> exists t g, crun turned made_once t /\ shows t g /\ shown j g.
Proof. intros Do. exact (book_run Jt Dom Step shown (fun j j' g D0 V S D1 => step_view j j' g D0 V S D1) j (dom_runs j Do)). Qed.
(** B3-05: each side has a front part of what the other side made. *)
Theorem nginx_same (j : Jt) g : Dom j -> shown j g -> exists m k, n_take g = firstn m (n_put g) /\ n_got g = firstn k (map i_kind (n_emit g)).
Proof. intros Do [_ V2 _ V4 _ _ (m & V7) _]. destruct (got_is j Do) as (k & _ & E & _). exists m, k. split; [exact V7|]. now rewrite V2, V4. Qed.
(** B3-06. *)
Theorem nginx_no_inter (j : Jt) g : Dom j -> shown j g -> ~ In Inter (map i_kind (n_emit g)) /\ ~ In Inter (n_got g).
Proof.
  intros Do V. assert (N : ~ In Inter (map i_kind (n_emit g))).
  { rewrite (vw_emit _ _ _ _ V), (made_is j Do), items_kinds. unfold kinds. intros I. apply in_flat_map in I as (z & _ & I). unfold msg_k in I. apply in_map_iff in I as (i & E & _). destruct (S i =? z); discriminate E. }
  split; [exact N|]. destruct (nginx_same j g Do V) as (_ & k & _ & ->). intros I. apply N. rewrite <- (firstn_skipn k). apply in_or_app. now left.
Qed.
(** B3-09: the first connection of nginx + nginx has no desync in SD 2.1. *)
Theorem nginx_conn_safe (j : Jt) : Dom j -> exists t g, crun turned made_once t /\ shows t g /\ shown j g /\ cuts_ok g /\ attributed (px t) (sc t) /\ ~ Conn_desync (px t) (sc t).
Proof.
  intros Do. destruct (nginx_book j Do) as (t & g & R & Sh & V). destruct (nginx_same j g Do V) as (m & k & A & Bk). pose proof (same_cuts g m k A Bk) as C. exists t, g. do 4 (split; [assumption|]). exact (book_safe t g R Sh C).
Qed.
End PAIR.
