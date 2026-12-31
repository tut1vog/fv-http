(** * DELTA-O52 (file PoolOwn): what an nginx origin has taken, from the
      requests on its connection alone

    [NgxOwn] and [NgxBook] say what the origin took of the requests that were
    put, for the pair of one proxy with one client.  Here the same is said of
    any [p] whose requests are as [RespAgree.Sends] and [Asked] say, and an
    origin [s] that has run by itself: nothing is asked of how [p] was
    reached, so [p] may be [PoolMade.twin], the requests of many clients on
    one shared connection.

    - [was_read]: request [n] that the origin read is request [n] of [p];
    - [own_front]: what it took is a front part of what was put;
    - [own_begun]: it had begun a request before it gave its response;
    - [own_grows]: a step takes nothing back.

    The texts are read as [SentText.Text] has it.  Nothing asks for the strict
    grammar.  No axiom. *)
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
From DMAttr Require Import ConnRun ConnSide ConnSafe.
From IVConn Require Import NgxOwn.
From IVConn Require Import NgxBook.
From IVLife Require Import SentText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.

Section ONE.
Variables (cd2 : D.code) (hostv : bytes) (p : X.pst) (s : D.st).
Hypotheses (Ct2 : Contracts cd2) (Sn : Sends hostv p s) (R : O.origin_run cd2 s).
Hypothesis As : forall n a, nth_error (asked p) n = Some a -> XF.Asked (zs hostv) (X.p_n p) (X.a_no a) (X.a_text a).
Definition of_p : list (nat * nat) := msgs_of p (asked p).
Lemma was_put n a : nth_error (asked p) n = Some a -> X.a_beg a = total (map snd (firstn n of_p)).
Proof.
  intros E. rewrite (sn_begin _ _ _ Sn _ _ E). unfold place, of_p. cbn [fst]. rewrite xlen_concat, firstn_map. change (concat (map X.a_text (firstn n (asked p)))) with (XF.whole_of (firstn n (asked p))). rewrite whole_total. f_equal. unfold msgs_of. rewrite firstn_map, map_map. reflexivity.
Qed.
Lemma was_long n a : nth_error (asked p) n = Some a -> body_of p a + 2 <= len (X.a_text a).
Proof. intros E. exact (asked_body _ _ _ (As _ _ E)). Qed.
Lemma was_read n l : nth_error (D.s_lives s) n = Some l -> exists a, nth_error (asked p) n = Some a /\ SameRequest cd2 hostv p n l a.
Proof.
  intros El. pose proof Sn as [(qs & Fq) Bg0 (z & Ew) Gv]. pose proof (texts_read _ _ _ Fq) as Os. pose proof (NC.body_old _ _ (NR.base_wide _ _ _ (proj2 (NR.base_origin _ _) R))) as Rb.
  destruct (places_of _ _ _ _ z Ct2 (NC.body_client_run _ _ Rb) Os Ew n l El (origin_whole _ _ Rb _ (nth_error_In _ _ El))) as (u & q & Eu & Eq & [I1 I2 (d & Hd & [C1 C2 C3 C4 C5 _])] & Lt).
  rewrite nth_error_map in Eu. destruct (nth_error (asked p) n) as [a|] eqn:Ea; [|discriminate Eu]. injection Eu as <-. exists a. split; [reflexivity|].
  assert (Bg : X.a_beg a = length (concat (firstn n (map X.a_text (asked p))))) by (rewrite (Bg0 _ _ Ea); unfold place; cbn [fst]; apply xlen_concat).
  change (CR.behind (map X.a_text (asked p)) n) with (length (concat (firstn n (map X.a_text (asked p))))) in *. rewrite <- Bg in I1, I2, Lt.
  split; [unfold first_of; rewrite I1; lia|unfold end_of; rewrite I2; lia|lia|].
  exists q, d. split; [|auto 10]. clear - Fq Ea Eq. revert n Ea Eq. induction Fq as [|b r A qs M F IH]; intros [|n] Ea Eq; try discriminate Ea; cbn in *; [injection Ea as <-; injection Eq as <-; exact M|exact (IH n Ea Eq)].
Qed.
Lemma was_head n l : nth_error (D.s_lives s) n = Some l -> exists a, nth_error (asked p) n = Some a /\ first_of cd2 l = X.a_beg a /\ end_of cd2 l = X.a_beg a + len (X.a_text a) /\
  head_place cd2 (D.l_beg l) (D.l_at l) (D.l_tb l) = X.a_beg a + len (X.a_text a) - body_of p a.
Proof.
  intros El. destruct (was_read n l El) as (a & Ea & [Sb Se _ (q & d & Mq & Hd & _ & _ & _ & _ & Bd)]). exists a. split; [exact Ea|]. split; [exact Sb|]. split; [exact Se|].
  pose proof (NC.body_old _ _ (NR.base_wide _ _ _ (proj2 (NR.base_origin _ _) R))) as Rb.
  pose proof (origin_whole _ _ Rb l (nth_error_In _ _ El)) as (W & pos & out & Ph). pose proof (plain_lives _ _ R l (nth_error_In _ _ El)) as Pl.
  destruct (NO.bo_lives _ (NO.body_forms _ _ (NC.body_client_run _ _ Rb)) l (nth_error_In _ _ El)) as (F & _).
  assert (Lx : len out = body_of p a) by (rewrite <- (made_body _ _ _ _ Mq), <- Bd, (held_out _ _ Hd _ _ _ Ph); unfold D.zoct; symmetry; apply length_map).
  destruct F as [v P Q|k C P _|W1 p0 x C P _ _ _|x C P N _|l0 C P _ _ _ _ _|W1 p0 x C P At0 Q L Ox]; try congruence.
  all: try (exfalso; rewrite Q in Ph; congruence); try (exfalso; rewrite P in Ph; injection Ph as Ph; exact (N _ _ _ Ph)).
  rewrite P in Ph. injection Ph as -> -> ->. assert (Lo : Z.of_nat (len out) = NO.the_len (D.l_at l)) by (unfold NO.the_len in *; rewrite Ox, NT.wire_len by lia; lia).
  unfold end_of in Se. unfold D.stands in Se at 1. rewrite P in Se. unfold head_place. destruct (Z.le_gt_cases 0 (NgxFacts.shift (D.cd_mem cd2) (D.l_beg l) (D.l_tb l) + D.stands (D.l_at l))); lia.
Qed.
Lemma lives_front : map (own_msg cd2) (D.s_lives s) = firstn (len (D.s_lives s)) of_p.
Proof.
  apply map_front. intros n l El. destruct (was_head n l El) as (a & Ea & F1 & F2 & F3). exists a. split; [exact Ea|]. unfold own_msg. rewrite F1, F2, F3. pose proof (was_long n a Ea). unfold head_of. f_equal; lia.
Qed.
Lemma now_front o : D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true ->
  exists a k, nth_error (asked p) (len (D.s_lives s)) = Some a /\ 0 < k /\ (Z.of_nat k + D.to_come (D.o_c o) = Z.of_nat (len (X.a_text a)))%Z /\ (0 <= D.to_come (D.o_c o))%Z /\ X.a_beg a + k <= len (X.up_gives p) /\
    own_now cd2 s = firstn k (msg_p (len (D.s_lives s)) (head_of p a) (len (X.a_text a))).
Proof.
  intros Eo Lo Ho. destruct (sent_handed _ _ _ _ _ Ct2 Sn R Eo Lo Ho) as (a & q & b & e & Ea & _ & Hf & [I1 (I2 & I3) (I4 & I5) _]).
  destruct (cur_head cd2 hostv Ct2 _ _ _ _ _ Sn R Eo Lo Ho Hf) as (a' & at0 & Ea' & Eat & _ & T0 & Te & Hd). rewrite Ea in Ea'. injection Ea' as <-. pose proof (was_long _ a Ea) as Bl. pose proof (sn_gives _ _ _ Sn) as Gv.
  exists a, (e - b). split; [exact Ea|]. split; [lia|]. split; [lia|]. split; [exact T0|]. split; [lia|]. unfold own_now. rewrite Eo, Hf, Eat, Lo, Ho. cbn [andb]. do 2 f_equal; unfold head_of; lia.
Qed.
Lemma lives_len : len (pieces 0 (map (own_msg cd2) (D.s_lives s))) = total (map snd (firstn (len (D.s_lives s)) of_p)).
Proof. rewrite lives_front, pieces_len. reflexivity. Qed.
Theorem own_front : len (own cd2 s) <= len (X.up_gives p) /\ own cd2 s = firstn (len (own cd2 s)) (pieces 0 of_p).
Proof.
  pose proof lives_len as Ll. unfold own. rewrite length_app, Ll, lives_front. set (n := len (D.s_lives s)) in *.
  destruct (held_dec s) as [(o & Eo & Lo & Ho)|N].
  - destruct (now_front o Eo Lo Ho) as (a & k & Ea & K0 & Kt & T0 & Kw & ->). pose proof (was_put _ a Ea) as Bg. fold n in Ea, Bg |- *. rewrite length_firstn, msg_p_len, Nat.min_l by lia. split; [lia|]. symmetry. apply pieces_part; [exact (msgs_at _ _ _ _ Ea)|lia].
  - rewrite (now_none _ _ N). cbn [len]. rewrite app_nil_r, Nat.add_0_r. split; [|apply pieces_front]. destruct n as [|m] eqn:En; [cbn; lia|]. unfold n in En.
    destruct (nth_error (D.s_lives s) m) as [l|] eqn:El; [|apply nth_error_None in El; lia]. destruct (was_read m l El) as (a & Ea & [_ _ Se _]). pose proof (was_put _ a Ea) as Bg.
    rewrite <- firstn_map. rewrite (total_next _ m (len (X.a_text a))) by (rewrite nth_error_map; unfold of_p; rewrite (msgs_at _ _ _ _ Ea); reflexivity). rewrite firstn_map. lia.
Qed.
Lemma own_all i : i < len (D.s_lives s) -> exists x, In x (own cd2 s) /\ p_no x = i.
Proof.
  intros L. destruct (nth_error (D.s_lives s) i) as [l|] eqn:El; [|apply nth_error_None in El; lia]. destruct (was_head i l El) as (a & Ea & F1 & F2 & _). pose proof (was_long i a Ea) as Bl.
  pose proof (piece_nth (map (own_msg cd2) (D.s_lives s)) 0 i (fst (own_msg cd2 l)) (snd (own_msg cd2 l)) 0 ltac:(rewrite nth_error_map, El; reflexivity) ltac:(unfold own_msg; cbn [snd]; lia)) as N.
  eexists. split; [unfold own; apply in_or_app; left; exact (nth_error_In _ _ N)|reflexivity].
Qed.
Lemma own_begun : Giving hostv p s -> forall i, i < len (D.s_resp s) -> exists x, In x (own cd2 s) /\ p_no x = i.
Proof.
  intros [_ Gn Gh] i L. rewrite Gn in L. unfold D.now in L. destruct (D.s_cur s) as [o|] eqn:Eo; [|exact (own_all i L)]. destruct (Gh o Eo) as (H1 & H2).
  destruct (D.o_left o) eqn:Lo.
  - destruct (D.o_sent o) eqn:So; [|exact (own_all i L)]. destruct (Nat.eq_dec i (len (D.s_lives s))) as [->|N]; [|apply (own_all i); lia]. pose proof (sent_hand _ _ R _ Eo So) as Ho.
    destruct (now_front o Eo Lo Ho) as (a & k & Ea & K0 & Kt & T0 & _ & E). destruct (len (X.a_text a)) as [|z] eqn:Ez; [lia|]. destruct k as [|k]; [lia|]. eexists. split; [unfold own; apply in_or_app; right; rewrite E; unfold msg_p; cbn; left; reflexivity|reflexivity].
  - destruct (D.o_hand o) eqn:Ho; [|discriminate (H1 eq_refl)]. destruct (H2 eq_refl eq_refl) as (ls & l & El & _). apply (own_all i). rewrite El, length_app in *. cbn in *. destruct (D.o_sent o); lia.
Qed.
End ONE.
Section STEP.
Variables (cd2 : D.code) (hostv : bytes) (p : X.pst) (s s' : D.st).
Hypotheses (Ct2 : Contracts cd2) (Sn : Sends hostv p s) (Sn' : Sends hostv p s') (R : O.origin_run cd2 s) (St : O.origin_step cd2 s s').
Hypothesis As : forall n a, nth_error (asked p) n = Some a -> XF.Asked (zs hostv) (X.p_n p) (X.a_no a) (X.a_text a).
Theorem own_grows : len (own cd2 s) <= len (own cd2 s').
Proof.
  pose proof (O.ORS _ _ _ R St) as R'. pose proof (lives_len cd2 hostv p s Ct2 Sn R As) as L1. pose proof (lives_len cd2 hostv p s' Ct2 Sn' R' As) as L2. unfold own. rewrite !length_app, L1, L2.
  assert (Grow : forall l, D.s_lives s' = D.s_lives s ++ [l] -> total (map snd (firstn (len (D.s_lives s)) (of_p p))) + len (own_now cd2 s) <= total (map snd (firstn (len (D.s_lives s')) (of_p p)))).
  { intros l El. rewrite El, length_app. cbn [len]. rewrite Nat.add_1_r. destruct (was_read cd2 hostv p s' Ct2 Sn' R' (len (D.s_lives s)) l) as (a & Ea & _); [rewrite El, nth_error_app2, Nat.sub_diag by lia; reflexivity|].
    rewrite <- !firstn_map. rewrite (total_next _ (len (D.s_lives s)) (len (X.a_text a))) by (rewrite nth_error_map; unfold of_p; rewrite (msgs_at _ _ _ _ Ea); reflexivity).
    destruct (held_dec s) as [(o & Eo & Lo & Ho)|N]; [|rewrite (now_none _ _ N); cbn; lia]. destruct (now_front cd2 hostv p s Ct2 Sn R As o Eo Lo Ho) as (a1 & k & Ea1 & _ & Kt & T0 & _ & ->). rewrite Ea in Ea1. injection Ea1 as <-. rewrite length_firstn, msg_p_len. lia. }
  assert (Same : D.s_lives s' = D.s_lives s -> len (own_now cd2 s) <= len (own_now cd2 s') -> total (map snd (firstn (len (D.s_lives s)) (of_p p))) + len (own_now cd2 s) <= total (map snd (firstn (len (D.s_lives s')) (of_p p))) + len (own_now cd2 s')) by (intros -> L; lia).
  destruct (held_dec s) as [(o & Eo & Lo & Ho)|N].
  - assert (Same' : D.s_lives s' = D.s_lives s -> forall o', D.s_cur s' = Some o' -> D.o_left o' = true -> D.o_hand o' = true -> (D.to_come (D.o_c o') <= D.to_come (D.o_c o))%Z -> len (own_now cd2 s) <= len (own_now cd2 s')).
    { intros El o' Eo' Lo' Ho' Tc. destruct (now_front cd2 hostv p s Ct2 Sn R As o Eo Lo Ho) as (a & k & Ea & _ & Kt & T0 & _ & ->). destruct (now_front cd2 hostv p s' Ct2 Sn' R' As o' Eo' Lo' Ho') as (a' & k' & Ea' & _ & Kt' & T0' & _ & E'). rewrite E'. rewrite El, Ea in Ea'. injection Ea' as <-. rewrite !length_firstn, !msg_p_len. lia. }
    clear L1 L2 Sn' R'. destruct St as [Sd|h b m r A _ _ _ _].
    + pose proof (handed_length _ _ R o Eo Ho) as By. destruct (side_held _ _ _ o Sd Eo Lo Ho (len_not_close _ By) By) as [(El & o' & Eo' & Lo' & Ho' & Tc)|(l & El)]; [exact (Same El (Same' El o' Eo' Lo' Ho' Tc))|pose proof (Grow l El); lia].
    + destruct A. subst a. cbn [D.s_cur] in Eo. injection Eo as <-. cbn [D.o_left] in Lo. subst lf. refine (Same eq_refl (Same' eq_refl _ eq_refl eq_refl eq_refl _)). cbn. lia.
  - rewrite (now_none _ _ N) in *. clear L1 L2 Sn' R'. destruct St as [Sd|h b m r A _ _ _ _].
    + destruct (side_lives _ _ _ Sd) as [El|(l & El)]; [apply (Same El); cbn; lia|pose proof (Grow l El); cbn in *; lia].
    + assert (El : D.s_lives s' = D.s_lives s) by (destruct A; reflexivity). apply (Same El). cbn. lia.
Qed.
End STEP.
