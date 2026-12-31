(** * DELTA-IV (B3): what the origin took is a front part of what was written

    - [own_front]: of an origin that did not refuse a request: the octets that
      it took, by its own ends, are the first octets of the proxy's requests,
      with the same end, the same end of the head, and the same number;
    - [own_grows]: a step of the origin takes nothing back;
    - [refused_got]: where the origin refuses a request, it has an octet of it.
    No axiom. *)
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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

(** ** A step of the origin *)
Lemma side_lives cd s s' : D.side cd s s' -> D.s_lives s' = D.s_lives s \/ exists l, D.s_lives s' = D.s_lives s ++ [l].
Proof. intros S. destruct S; cbn [D.s_lives]; auto. right. eauto. Qed.
Lemma side_held cd s s' o : D.side cd s s' -> D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> (forall h i, c_ph (D.o_c o) <> PClose h i) -> D.by_length (D.o_c o) ->
  (D.s_lives s' = D.s_lives s /\ exists o', D.s_cur s' = Some o' /\ D.o_left o' = true /\ D.o_hand o' = true /\ (D.to_come (D.o_c o') <= D.to_come (D.o_c o))%Z) \/ exists l, D.s_lives s' = D.s_lives s ++ [l].
Proof.
  intros S Eo Lo Ho Nc By. destruct S; cbn [D.s_cur D.s_lives] in *; try discriminate Eo; try (injection Eo as <-); cbn [D.o_left D.o_hand D.o_c] in *; try discriminate;
    try (left; split; [reflexivity|]; eexists; (split; [first [reflexivity|eassumption]|]); cbn [D.o_left D.o_hand D.o_c]; repeat split; auto; lia); try (right; eexists; reflexivity).
  match goal with X : CStep _ _ _ _ _ _ ?a ?b, Y : D.by_length ?b |- _ => destruct (NO.length_inv _ _ _ X Nc By Y) as (c & q0 & l0 & t0 & -> & [(c' & -> & L)|(E0 & ->)]) end.
  - left. split; [reflexivity|]. eexists. split; [reflexivity|]. cbn [D.o_left D.o_hand D.o_c]. repeat split. unfold D.to_come. cbn [c_ph]. destruct L; cbn; lia.
  - left. split; [reflexivity|]. eexists. split; [reflexivity|]. cbn [D.o_left D.o_hand D.o_c]. repeat split. unfold D.to_come. cbn [c_ph]. lia.
Qed.
Lemma len_not_close c : D.by_length c -> forall h i, c_ph c <> PClose h i. Proof. intros By h i E. unfold D.by_length in By. rewrite E in By. exact By. Qed.
(** An origin refuses nothing before it has an octet of it. *)
Lemma refused_got cd hostv p s s' : Contracts cd -> Sends hostv p s -> AllLined hostv p -> O.origin_run cd s -> NR.last cd s s' -> exists a, nth_error (asked p) (len (D.s_lives s)) = Some a /\ X.a_beg a < len (D.s_got s).
Proof.
  intros Ct Sn Ld R L. pose proof Sn as [(qs & Fq) Bg (z & Ew) _]. pose proof (texts_read _ _ _ Fq) as Os. set (os := map X.a_text (asked p)) in *.
  assert (Li : forall n u, nth_error os n = Some u -> exists a q, nth_error (asked p) n = Some a /\ X.a_text a = u /\ MadeOf hostv p a q /\ RefusedReads.Lined a q).
  { intros n u E. unfold os in E. rewrite nth_error_map in E. destruct (nth_error (asked p) n) as [a|] eqn:Ea; [|discriminate E]. injection E as <-. destruct (sent_made _ _ _ _ _ Sn Ea) as (q & Mq). exists a, q. do 3 (split; [first [reflexivity|assumption]|]). exact (Ld _ _ _ Ea Mq). }
  destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  assert (G : forall o s2 code hd nine, D.s_cur s = Some o -> D.o_left o = true -> NR.refuses (ocd V Call Disp PCall KR IR BR CR K0 Expects) (D.o_c o) s2 code hd nine -> exists a, nth_error (asked p) (len (D.s_lives s)) = Some a /\ X.a_beg a < len (D.s_got s)).
  { intros o s2 code hd nine Eo Lo Rf. destruct (origin_refuses on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os _ z o _ _ _ _ R Ew Eo Lo Rf) as (u & Eu & _). destruct (Li _ _ Eu) as (a & q & Ea & _). exists a. split; [exact Ea|].
    destruct (origin_open on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os s z o R Ew Eo Lo) as (K & R0 & q1 & t0 & Fr & Er & St & Rl).
    assert (Nn : got (c_ph t0) <> []) by (intros E; exact (empty_no V Call Disp PCall KR IR BR CR K0 Expects K R0 q1 _ s2 t0 code hd nine Fr St Rl E Rf)).
    rewrite (Bg _ _ Ea). fold os. unfold place. cbn [fst]. rewrite xlen_concat. set (n := len (D.s_lives s)) in *. apply (f_equal (@List.length Z)) in Ew, Er. rewrite <- (firstn_skipn n os), concat_app in Ew. unfold ReqLineStep.zs in Ew, Er. rewrite map_app, !length_app, !length_map in Ew. rewrite length_app, length_map in Er.
    destruct (got (c_ph t0)); [destruct (Nn eq_refl)|]. cbn [List.length] in Er. lia. }
  inversion L as [c0 s2 z0 hd nine kp bg at0 tb nx out g w t ls E F h b r Rf|c0 v kp bg at0 tb nx out g w t ls E F h b E9]; subst; [exact (G _ _ _ _ _ eq_refl eq_refl Rf)|].
  exfalso. refine (origin_not_nine on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os _ z _ _ R Ew eq_refl eq_refl ltac:(eassumption) _).
  intros u Eu. destruct (Li _ _ Eu) as (a & q & _ & <- & _ & _ & t1 & r1 & _ & Nl). eauto.
Qed.

(** ** Two lists of messages *)
Lemma map_front {T1 T2 U} (f : T1 -> U) (g : T2 -> U) : forall l l', (forall n x, nth_error l n = Some x -> exists y, nth_error l' n = Some y /\ f x = g y) -> map f l = firstn (len l) (map g l').
Proof.
  induction l as [|x l IH]; intros l' H; [reflexivity|]. destruct (H 0 x eq_refl) as (y & Ey & E). destruct l' as [|y' l']; [discriminate Ey|]. injection Ey as ->. cbn [map len firstn]. rewrite E. f_equal. apply IH. intros n x' Ex. exact (H (S n) x' Ex).
Qed.
Lemma pieces_front l n : pieces 0 (firstn n l) = firstn (total (map snd (firstn n l))) (pieces 0 l).
Proof. assert (Q : pieces 0 l = pieces 0 (firstn n l) ++ pieces (0 + len (firstn n l)) (skipn n l)) by (rewrite <- pieces_app, firstn_skipn; reflexivity). rewrite Q, firstn_app, pieces_len, Nat.sub_diag, firstn_O, app_nil_r, (firstn_all2 (pieces 0 (firstn n l))); [reflexivity|rewrite pieces_len; lia]. Qed.
Lemma pieces_part l n h z k : nth_error l n = Some (h, z) -> k <= z -> firstn (total (map snd (firstn n l)) + k) (pieces 0 l) = pieces 0 (firstn n l) ++ firstn k (msg_p n h z).
Proof.
  intros E L. assert (Q : l = firstn n l ++ (h, z) :: skipn (S n) l).
  { clear L. revert n E. induction l as [|x l IH]; intros [|n] E; try discriminate E; cbn in *; [now injection E as ->|f_equal; exact (IH n E)]. }
  assert (Ln : len (firstn n l) = n) by (rewrite length_firstn; assert (n < len l) by (apply nth_error_Some; congruence); lia).
  assert (Q' : pieces 0 l = pieces 0 (firstn n l) ++ pieces (0 + len (firstn n l)) ((h, z) :: skipn (S n) l)) by (rewrite <- pieces_app, <- Q; reflexivity). rewrite Q', firstn_app, pieces_len, (firstn_all2 (pieces 0 (firstn n l))) by (rewrite pieces_len; lia). f_equal. replace (total (map snd (firstn n l)) + k - total (map snd (firstn n l))) with k by lia. cbn [pieces]. rewrite Ln, firstn_app, msg_p_len. replace (k - z) with 0 by lia. now rewrite firstn_O, app_nil_r.
Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation lnk j Do := (body_linked cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation inv j Do := (pair_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Definition put_msgs (p : X.pst) : list (nat * nat) := msgs_of p (asked p).
Lemma asked_ok (j : Jt) : Dom j -> forall n a, nth_error (asked (jo_px j)) n = Some a -> XF.Asked (zs hostv) (X.p_n (jo_px j)) (X.a_no a) (X.a_text a) /\ X.a_beg a = total (map snd (firstn n (put_msgs (jo_px j)))).
Proof.
  intros Do n a E. pose proof (lk_inv _ _ _ (lnk j Do)) as Iv. unfold put_msgs. unfold asked in *. destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec; [destruct n; discriminate E|]. destruct (XF.iv_conn _ _ Iv 0 u ltac:(rewrite Ec; reflexivity)) as (_ & At). destruct (At n a E) as (A1 & A2). split; [exact A1|].
  rewrite A2, whole_total. f_equal. unfold msgs_of. rewrite firstn_map, map_map. reflexivity.
Qed.
Lemma body_le (j : Jt) : Dom j -> forall n a, nth_error (asked (jo_px j)) n = Some a -> body_of (jo_px j) a + 2 <= len (X.a_text a).
Proof. intros Do n a E. exact (asked_body _ _ _ (proj1 (asked_ok j Do n a E))). Qed.
Lemma lives_front (j : Jt) : Dom j -> map (own_msg cd2) (D.s_lives (jo_or j)) = firstn (len (D.s_lives (jo_or j))) (put_msgs (jo_px j)).
Proof.
  intros Do. apply map_front. intros n l El. destruct (life_head _ _ _ _ _ Ct1 Ct2 Nh Ex j n l Do El) as (a & Ea & F1 & F2 & F3). exists a. split; [exact Ea|]. unfold own_msg. rewrite F1, F2, F3. pose proof (body_le j Do n a Ea). unfold head_of. f_equal; lia.
Qed.
(** Of the request that a handler has. *)
Lemma now_front (j : Jt) o : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_left o = true -> D.o_hand o = true ->
  exists a k, nth_error (asked (jo_px j)) (len (D.s_lives (jo_or j))) = Some a /\ 0 < k /\ (Z.of_nat k + D.to_come (D.o_c o) = Z.of_nat (len (X.a_text a)))%Z /\ (0 <= D.to_come (D.o_c o))%Z /\ X.a_beg a + k <= len (X.up_gives (jo_px j)) /\
    own_now cd2 (jo_or j) = firstn k (msg_p (len (D.s_lives (jo_or j))) (head_of (jo_px j) a) (len (X.a_text a))).
Proof.
  intros Do Eo Lo Ho. pose proof (handed_origin _ _ _ _ _ Ct1 Ct2 Nh Ex j o Do Eo Ho) as R. pose proof (body_sends _ _ _ _ _ Ct1 Nh j Do) as Sn.
  destruct (body_part_handed _ _ _ _ _ Ct1 Ct2 Nh Ex j o Do Eo Lo Ho) as (a & q & b & e & Ea & _ & Hf & [I1 (I2 & I3) (I4 & I5) _]).
  destruct (cur_head cd2 hostv Ct2 _ _ _ _ _ Sn R Eo Lo Ho Hf) as (a' & at0 & Ea' & Eat & _ & T0 & Te & Hd). rewrite Ea in Ea'. injection Ea' as <-. pose proof (body_le j Do _ a Ea) as Bl.
  exists a, (e - b). split; [exact Ea|]. split; [lia|]. split; [lia|]. split; [exact T0|]. split; [lia|]. unfold own_now. rewrite Eo, Hf, Eat, Lo, Ho. cbn [andb]. do 2 f_equal; unfold head_of; lia.
Qed.
Lemma now_none s : (forall o, D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> False) -> own_now cd2 s = [].
Proof. intros N. unfold own_now. destruct (D.s_cur s) as [o|]; [|reflexivity]. destruct (half s) as [[b e]|]; [|reflexivity]. destruct (D.o_at o); [|reflexivity]. destruct (D.o_left o) eqn:L; [|reflexivity]. destruct (D.o_hand o) eqn:H; [|reflexivity]. destruct (N o eq_refl L H). Qed.
Lemma held_dec s : (exists o, D.s_cur s = Some o /\ D.o_left o = true /\ D.o_hand o = true) \/ forall o, D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> False.
Proof. destruct (D.s_cur s) as [o|]; [|right; discriminate]. destruct (D.o_left o) eqn:L, (D.o_hand o) eqn:H; [left; eauto|right; intros o1 [= <-]; congruence..]. Qed.
Lemma lives_len (j : Jt) : Dom j -> len (pieces 0 (map (own_msg cd2) (D.s_lives (jo_or j)))) = total (map snd (firstn (len (D.s_lives (jo_or j))) (put_msgs (jo_px j)))).
Proof. intros Do. rewrite (lives_front j Do), pieces_len. reflexivity. Qed.
Theorem own_front (j : Jt) : Dom j -> len (own cd2 (jo_or j)) <= len (X.up_gives (jo_px j)) /\ own cd2 (jo_or j) = firstn (len (own cd2 (jo_or j))) (pieces 0 (put_msgs (jo_px j))).
Proof.
  intros Do. pose proof (lives_len j Do) as Ll. unfold own. rewrite length_app, Ll, (lives_front j Do). set (n := len (D.s_lives (jo_or j))) in *.
  destruct (held_dec (jo_or j)) as [(o & Eo & Lo & Ho)|N].
  - destruct (now_front j o Do Eo Lo Ho) as (a & k & Ea & K0 & Kt & T0 & Kw & ->). destruct (asked_ok j Do _ a Ea) as (_ & Bg). fold n in Ea, Bg |- *. rewrite length_firstn, msg_p_len, Nat.min_l by lia. split; [lia|]. symmetry. apply pieces_part; [exact (msgs_at _ _ _ _ Ea)|lia].
  - rewrite (now_none _ N). cbn [len]. rewrite app_nil_r, Nat.add_0_r. split; [|apply pieces_front]. destruct n as [|m] eqn:En; [cbn; lia|]. unfold n in En.
    destruct (nth_error (D.s_lives (jo_or j)) m) as [l|] eqn:El; [|apply nth_error_None in El; lia]. destruct (proj2 (body_request_agree _ _ _ _ _ Ct1 Ct2 Nh j Do) m l El) as (a & Ea & [_ _ Se _]). destruct (asked_ok j Do _ a Ea) as (_ & Bg).
    rewrite <- firstn_map. rewrite (total_next _ m (len (X.a_text a))) by (rewrite nth_error_map; unfold put_msgs; rewrite (msgs_at _ _ _ _ Ea); reflexivity). rewrite firstn_map. lia.
Qed.
Theorem own_grows (j : Jt) s' : Dom j -> Dom (Joint (jo_client j) (jo_px j) (jo_net j) s') -> O.origin_run cd2 (jo_or j) -> O.origin_step cd2 (jo_or j) s' -> len (own cd2 (jo_or j)) <= len (own cd2 s').
Proof.
  intros Do Do' R St. pose proof (lives_len j Do) as L1. pose proof (lives_len _ Do') as L2. cbn [jo_or jo_px] in L2. unfold own. rewrite !length_app, L1, L2.
  assert (Grow : forall l, D.s_lives s' = D.s_lives (jo_or j) ++ [l] -> total (map snd (firstn (len (D.s_lives (jo_or j))) (put_msgs (jo_px j)))) + len (own_now cd2 (jo_or j)) <= total (map snd (firstn (len (D.s_lives s')) (put_msgs (jo_px j))))).
  { intros l El. rewrite El, length_app. cbn [len]. rewrite Nat.add_1_r. destruct (proj2 (body_request_agree _ _ _ _ _ Ct1 Ct2 Nh _ Do') (len (D.s_lives (jo_or j))) l) as (a & Ea & _); [cbn [jo_or]; rewrite El, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. cbn [jo_px] in Ea.
    rewrite <- !firstn_map. rewrite (total_next _ (len (D.s_lives (jo_or j))) (len (X.a_text a))) by (rewrite nth_error_map; unfold put_msgs; rewrite (msgs_at _ _ _ _ Ea); reflexivity).
    destruct (held_dec (jo_or j)) as [(o & Eo & Lo & Ho)|N]; [|rewrite (now_none _ N); cbn; lia]. destruct (now_front j o Do Eo Lo Ho) as (a1 & k & Ea1 & _ & Kt & T0 & _ & ->). rewrite Ea in Ea1. injection Ea1 as <-. rewrite length_firstn, msg_p_len. lia. }
  assert (Same : D.s_lives s' = D.s_lives (jo_or j) -> len (own_now cd2 (jo_or j)) <= len (own_now cd2 s') -> total (map snd (firstn (len (D.s_lives (jo_or j))) (put_msgs (jo_px j)))) + len (own_now cd2 (jo_or j)) <= total (map snd (firstn (len (D.s_lives s')) (put_msgs (jo_px j)))) + len (own_now cd2 s')) by (intros -> L; lia).
  destruct (held_dec (jo_or j)) as [(o & Eo & Lo & Ho)|N].
  - assert (Same' : D.s_lives s' = D.s_lives (jo_or j) -> forall o', D.s_cur s' = Some o' -> D.o_left o' = true -> D.o_hand o' = true -> (D.to_come (D.o_c o') <= D.to_come (D.o_c o))%Z -> len (own_now cd2 (jo_or j)) <= len (own_now cd2 s')).
    { intros El o' Eo' Lo' Ho' Tc. destruct (now_front j o Do Eo Lo Ho) as (a & k & Ea & _ & Kt & T0 & _ & ->). destruct (now_front _ o' Do' Eo' Lo' Ho') as (a' & k' & Ea' & _ & Kt' & T0' & _ & E'). cbn [jo_or jo_px] in Ea', E'. rewrite E'. rewrite El, Ea in Ea'. injection Ea' as <-. rewrite !length_firstn, !msg_p_len. lia. }
    destruct St as [Sd|h b m r A _ _ _ _].
    + pose proof (handed_length _ _ R o Eo Ho) as By. destruct (side_held _ _ _ o Sd Eo Lo Ho (len_not_close _ By) By) as [(El & o' & Eo' & Lo' & Ho' & Tc)|(l & El)]; [exact (Same El (Same' El o' Eo' Lo' Ho' Tc))|pose proof (Grow l El); lia].
    + destruct j as [c p r0 s]. cbn [jo_or] in *. destruct A. subst a. cbn [D.s_cur] in Eo. injection Eo as <-. cbn [D.o_left] in Lo. subst lf. refine (Same eq_refl (Same' eq_refl _ eq_refl eq_refl eq_refl _)). cbn. lia.
  - rewrite (now_none _ N) in *. destruct St as [Sd|h b m r A _ _ _ _].
    + destruct (side_lives _ _ _ Sd) as [El|(l & El)]; [apply (Same El); cbn; lia|pose proof (Grow l El); cbn in *; lia].
    + assert (El : D.s_lives s' = D.s_lives (jo_or j)) by (destruct A; reflexivity). apply (Same El). cbn. lia.
Qed.
End PAIR.
