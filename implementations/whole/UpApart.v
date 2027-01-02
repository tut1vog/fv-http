(** * DELTA-O73-A (file UpApart): the response that the proxy reads is the one
      that the origin made for the same request

    What follows from [UpTurn.Turn], for the executions of
    [ChunkWorld.phist_any].  Three things are kept apart: a request of a
    client, an attempt of the proxy to send it on a connection
    ([ChunkFacts.Attempt]) and the request that the origin has read.

    - [origin_made]: the origin made its response [i] on a connection for the
      attempt [i] on it ([Made]), whether it has read that request whole or
      not;
    - [read_is_made]: the record [i] of the proxy is of that same response
      ([Same]); [held_in]: no octet that it uses for it lies outside;
    - [answer_from]: an answer that was passed on has one such response, one
      attempt and one request of one client behind it; [one_answer]: no two
      answers have the same;
    - [idle_clean]: nothing is left on a connection that is open and free;
      [failed_unread]: what was read for an attempt, by how it ended;
    - [put_from]: the same for a single octet, at the step that wrote it;
      [Filled], [octets_apart]: no two answers have octets of one response;
    - [up_agree_any]: [SKPool.UpAgree], which was known for [phist_w] only
      ([PoolApart.up_agree]).

    About attribution and places only: no conclusion on desynchronisation.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxBodies.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree.
From DMJoint Require ChunkPass BodyPair PassOn.
From IVPair Require Import ClientRun PoolView PoolPick PoolSides PoolLoans PoolMade PoolWorld PoolLinked PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts TryRule TryConn TryBook TryFacts.
From DMNgxProxy Require NgxProxyOctets.
From IVPair Require TakenFrom ConnDrawn PoolDraw PoolNgx.
From IVPair Require Import RefuseFacts OuterWorld.
From IVWhole Require Import UpTurn.
From IVWhole Require SKPool.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation len := List.length.
Local Abbreviation In_resp := ConnDrawn.In_resp.
Module XO := DMNgxProxy.NgxProxyOctets.
Module PD := IVPair.PoolDraw.
Module TA := IVPair.TakenFrom.

(** ** Places of the responses *)
Lemma upto_le E i j : i <= j -> upto E i <= upto E j.
Proof.
  intros L. unfold upto. replace (firstn i E) with (firstn i (firstn j E)) by (rewrite firstn_firstn; f_equal; lia). rewrite <- (firstn_skipn i (firstn j E)) at 2. rewrite NgxFacts.texts_app, length_app. lia.
Qed.
Lemma upto_all E i : len E <= i -> upto E i = len (NgxFacts.texts E). Proof. intros L. unfold upto. now rewrite firstn_all2 by exact L. Qed.
Lemma one_place (o : D.st) i j q : In_resp o i q -> In_resp o j q -> i = j. Proof. exact (PoolNgx.same_resp o i j q). Qed.
Lemma place_later (o o' : D.st) x i q : D.s_resp o' = D.s_resp o ++ x -> In_resp o i q -> In_resp o' i q.
Proof. intros Ex (L & A). unfold ConnDrawn.In_resp. rewrite Ex. split; [rewrite length_app; lia|rewrite !upto_more by lia; exact A]. Qed.

Lemma find_place (o : D.st) q : q < len (NgxFacts.texts (D.s_resp o)) -> exists i, In_resp o i q.
Proof.
  rewrite <- (upto_all (D.s_resp o) (len (D.s_resp o)) (le_n _)). unfold ConnDrawn.In_resp. generalize (le_n (len (D.s_resp o))). generalize (len (D.s_resp o)) at 1 3 as n. induction n as [|n IH]; intros Ln L; [cbn in L; lia|].
  destruct (Nat.lt_ge_cases q (upto (D.s_resp o) n)) as [Q|Q]; [apply IH; [lia|exact Q]|]. exists n. split; [lia|split; assumption].
Qed.

(** ** What the proxy takes, in the pool alone *)
Section POOL.
Variables (cd : D.code) (hostv : bytes).
Local Abbreviation host := (zs hostv).
Local Abbreviation Brun := (brun cd host).
Lemma body_begun s : Brun s -> PD.Begun (m_cs s).
Proof.
  induction 1 as [|s k p' R IH S Al]; [intros [|k] u r E; discriminate E|]. cbn [after m_cs]. destruct (Y.conns_shadow _ _ _ _ S) as [(-> & _)|(s1 & S1 & -> & _)]; [exact IH|exact (PD.begun_step _ _ _ _ S1 IH)].
Qed.
Lemma body_turns s k x : Brun s -> q_tx (m_cl s k) = Some x -> XL.Turns (q_n (m_cl s k)).
Proof.
  intros R E. destruct (po_seen _ _ (body_all _ _ _ R) k) as (vs & vt & vr & pl & A). pose proof (xb_good _ _ _ (se_run _ _ _ _ _ _ _ _ _ A)) as G. pose proof (se_tx _ _ _ _ _ _ _ _ _ A) as T. rewrite E in T.
  destruct (W.go_turns _ _ G) as [Tu|(_ & N & _)]; [exact Tu|exfalso]. cbn [X.p_tx] in N. subst vt. destruct (X.tx_on (Some x)); [destruct T as (v & b & u & _ & _ & _ & Q); discriminate Q|discriminate T].
Qed.
Lemma body_flowing s k : Brun s -> PD.Flowing (as_one s k).
Proof.
  intros R c x w f co cl Et Ph E. destruct (po_seen _ _ (body_all _ _ _ R) k) as (vs & vt & vr & pl & A). pose proof (xb_good _ _ _ (se_run _ _ _ _ _ _ _ _ _ A)) as G.
  cbn [as_one X.p_tx X.p_cs X.p_n X.p_src] in *. pose proof (se_tx _ _ _ _ _ _ _ _ _ A) as Ht. rewrite Et in Ht. cbn [X.tx_on] in Ht. rewrite Ph in Ht. destruct Ht as (v & b & u & Pv & Vv & Cc & ->).
  assert (w = sh b u) as -> by congruence.
  destruct (W.go_flows _ _ G _ v f co cl eq_refl ltac:(cbn; now rewrite Ph)) as (i & m & e & r & I & F & U & ((u1 & G1 & G2) & G3) & N). cbn [X.p_cs X.p_n X.p_src] in *. assert (u1 = u) as -> by congruence.
  destruct (XL.cr_on _ _ _ (W.go_runs _ _ G _ _ Vv) _ eq_refl ltac:(cbn; now rewrite Ph)) as (On1 & _). unfold XL.On in On1. cbn in On1. rewrite Ph in On1. cbn in On1. destruct On1 as (_ & _ & l & r0 & Q & El & N0 & _).
  assert (m = len l) as ->.
  { rewrite Q in G2. destruct (Nat.lt_trichotomy m (len l)) as [L|[L|L]]; [|exact L|]; exfalso.
    - rewrite nth_error_app1 in G2 by exact L. exact (El _ (nth_error_In _ _ G2) N).
    - assert (H : m < len (l ++ [r0])) by (apply nth_error_Some; congruence). rewrite length_app in H. cbn in H. lia. }
  exists i, e, (X.u_rd b ++ map (sh_rd b) l), (sh_rd b r0). assert (Qr : X.u_rd (sh b u) = (X.u_rd b ++ map (sh_rd b) l) ++ [sh_rd b r0]) by (cbn; rewrite Q, map_app, app_assoc; reflexivity).
  split; [exact Qr|]. split; [|split; [exact F|split; [exact U|split; [cbn; now rewrite N0|]]]].
  - rewrite (se_src _ _ _ _ _ _ _ _ _ A). apply in_map_iff. exists (i, Some (v, len l)). split; [|exact I]. cbn. rewrite Pv, length_app, length_map. reflexivity.
  - apply (body_begun _ R c (sh b u) _ Cc). rewrite Qr. apply in_or_app. right. now left.
Qed.
End POOL.

Section WORLD.
Variables (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation side w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Local Abbreviation Open_ := (Basic_o cd1 cd2 hostv).
Local Abbreviation hist := (phist_any cd1 cd2 hostv).
Local Abbreviation Turn := (UpTurn.Turn cd2 hostv).
Local Abbreviation Trun := (trun cd1 (zs hostv)).
Local Abbreviation E_ w c := (D.s_resp (w_or w c)).

(** ** What the proxy read, and what the origin made *)
(** Response [i] of the origin on connection [c]: for attempt [i] there, made
    once, whole, and of a request that is the one that nginx wrote. *)
Record Made (w : world) (c i : nat) (e : D.out_ev) : Prop := mkMade {
  md_at : nth_error (E_ w c) i = Some e;
  md_no : D.e_no e = i;
  md_final : D.e_final e = true;
  md_whole : D.e_upto e = D.Whole;
  md_for : exists a k q r, Attempt w c i a k /\ MadeOf hostv (as_one (w_px w) k) a q /\ O.resp_ok r /\ D.e_text e = O.resp_text (req_method q) r }.
Theorem origin_made w c i e : Open_ w -> Turn w c -> nth_error (E_ w c) i = Some e -> Made w c i e.
Proof.
  intros B T Q. destruct (BP.stand_given _ _ _ _ (tn_stand _ _ _ _ T) _ _ Q) as (G1 & G2 & G3 & b & q & r & Eb & Mb & Ok & _ & Tx). split; [exact Q|exact G1|exact G2|exact G3|].
  destruct (con w c) as [u|] eqn:U; [|unfold asked, twin in Eb; cbn [X.p_cs] in Eb; rewrite U in Eb; destruct i; discriminate Eb]. rewrite (twin_asked _ _ _ U), renum_nth in Eb. destruct (nth_error (X.u_att u) i) as [a|] eqn:A; [|discriminate Eb]. injection Eb as <-.
  destruct (attempt_known _ _ _ w c u i a B U A) as (k & At). exists a, k, q, r. split; [exact At|]. split; [|auto]. destruct At as (u1 & U1 & A1 & Wk).
  exact (proj2 (twin_made_by hostv (w_px w) (fun c u j a => body_asked _ _ _ _ _ _ _ (bo_px _ _ _ _ B)) _ _ _ _ _ q U1 A1 Wk) Mb).
Qed.
(** Record [i] of nginx on a connection is response [i] of the origin there. *)
Record Same (w : world) (c i : nat) (u : X.uconn) (r : X.rd) (e : D.out_ev) : Prop := mkSame {
  sm_made : Made w c i e;
  sm_final : X.r_fin r = true;
  sm_for : X.r_for r = i;
  sm_beg : X.r_beg r = upto (E_ w c) i;
  sm_end : forall z, X.r_end r = Some z -> z = upto (E_ w c) (S i);
  sm_open : X.r_end r = None -> S i = len (X.u_rd u) /\ X.u_used u <= upto (E_ w c) (S i) }.
Lemma open_last s c u i r : brun cd1 (zs hostv) s -> nth_error (m_cs s) c = Some u -> nth_error (X.u_rd u) i = Some r -> X.r_end r = None -> S i = len (X.u_rd u).
Proof.
  intros R U Er En. assert (Z : XL.AtHead u \/ XL.AtBody u \/ XL.AtRest u).
  { destruct (holder _ _ _ c R) as [(k & T)|N]; [exact (fine_three _ _ _ (held_fine _ _ _ _ _ _ R T U))|exact (fine_three _ _ _ (free_fine _ _ _ _ _ R N U))]. }
  destruct Z as [(_ & _ & H)|[(_ & _ & l & r0 & Q & H & _)|(_ & H)]]; [destruct (H _ (nth_error_In _ _ Er) En)| |destruct (H _ (nth_error_In _ _ Er) En)].
  rewrite Q in Er |- *. rewrite length_app. cbn. destruct (Nat.lt_trichotomy i (len l)) as [L|[L|L]]; [rewrite nth_error_app1 in Er by exact L; destruct (H _ (nth_error_In _ _ Er) En)|lia|]. apply nth_error_Some_lt in Er. rewrite length_app in Er. cbn in Er. lia.
Qed.
Theorem read_is_made w c u i r : Open_ w -> Turn w c -> con w c = Some u -> nth_error (X.u_rd u) i = Some r -> exists e, Same w c i u r e.
Proof.
  intros B T U Er. destruct (tn_use _ _ _ _ T) as (t & _ & H). destruct (H _ U) as (_ & [A _ _]). destruct (A _ _ Er) as (L & B1 & B2 & B3 & B4). destruct (nth_error (E_ w c) i) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia].
  exists e. split; auto; [exact (origin_made _ _ _ _ B T Ee)|]. intros En. pose proof (open_last _ _ _ _ _ (bo_px _ _ _ _ B) U Er En) as La. split; [exact La|]. rewrite La. exact (tn_half _ _ _ _ T _ U).
Qed.
(** Each octet that a record holds lies in that response. *)
Theorem held_in w c u i r q : Open_ w -> Turn w c -> con w c = Some u -> nth_error (X.u_rd u) i = Some r -> XO.Holds u r q -> In_resp (w_or w c) i q.
Proof.
  intros B T U Er (H1 & H2). destruct (read_is_made _ _ _ _ _ B T U Er) as (e & [Md _ _ Bg En Op]). split; [exact (nth_error_Some_lt _ _ _ (md_at _ _ _ _ Md))|]. split; [lia|].
  unfold XO.rd_to in H2. destruct (X.r_end r) as [z|]; [rewrite <- (En _ eq_refl); exact H2|]. destruct (Op eq_refl) as (_ & L). lia.
Qed.

(** ** One transaction *)
(** Answer [i] of client [k] was made from record [m] on [c], which nginx read
    for attempt [r].  Then record, attempt and response have one number, and
    both ends have it for the same request of the same client. *)
Theorem answer_from w L T k i c m r : Open_ w -> Sendable hostv (w_px w) -> Turn w c -> Trun (w_px w) L T -> made_by w k i (Passed c m r) -> m = r /\ exists x e a,
  nth_error (D.s_resp (side w k)) i = Some x /\ Attempt w c r a k /\ X.a_no a = D.e_no x /\ Made w c r e /\
  (forall lo, nth_error (D.s_lives (w_or w c)) r = Some lo -> D.whole (D.l_end lo) /\ first_of cd2 lo = X.a_beg a /\ end_of cd2 lo = X.a_beg a + len (X.a_text a)) /\
  ~ In (End c r k (D.e_no x) FAgain) T /\ forall c' j', Tried (w_px w) c' j' k (D.e_no x) -> (c', j') <> (c, r) -> In (End c' j' k (D.e_no x) FAgain) T.
Proof.
  intros B Do Tn R I. pose proof I as (_ & u & d & U & D0 & Fo). destruct (read_is_made _ _ _ _ _ B Tn U D0) as (e & [Md _ F0 _ _ _]). assert (m = r) as -> by congruence. split; [reflexivity|].
  destruct (source_attempt _ _ _ _ _ _ _ _ _ _ _ B R I) as (x & a & X1 & At & N & No & Oth). exists x, e, a. do 4 (split; [assumption|]). split; [|auto].
  intros lo Lo. destruct (origin_has _ _ _ Ct1 Ct2 Nh w c r lo B Do Lo) as (a' & k' & l & d' & At' & _ & W & F1 & F2 & _). destruct At as (v & V & A1 & _), At' as (v' & V' & A2 & _). assert (a' = a) as -> by congruence. auto.
Qed.
(** One response of an origin is the source of one answer of one client. *)
Theorem one_answer w k i k' i' c m r m' : Open_ w -> Turn w c -> made_by w k i (Passed c m r) -> made_by w k' i' (Passed c m' r) -> k = k' /\ i = i'.
Proof.
  intros B Tn I J. assert (Q : forall k i m, made_by w k i (Passed c m r) -> m = r).
  { intros k0 i0 m0 (_ & u & d & U & D0 & Fo). destruct (read_is_made _ _ _ _ _ B Tn U D0) as (e & [_ _ F0 _ _ _]). congruence. }
  rewrite (Q _ _ _ I) in I. rewrite (Q _ _ _ J) in J. exact (body_once _ _ _ _ _ _ _ _ _ (bo_px _ _ _ _ B) (proj1 I) (proj1 J)).
Qed.

(** ** A connection that no one has, and attempts that failed *)
Lemma made_few w c u : Turn w c -> con w c = Some u -> len (E_ w c) <= len (X.u_att u).
Proof.
  intros T U. rewrite <- (renum_len (X.u_att u)), <- (twin_asked _ _ _ U). destruct (Nat.le_gt_cases (len (E_ w c)) (len (asked (twin (w_px w) c)))) as [L|L]; [exact L|].
  destruct (nth_error (E_ w c) (len (asked (twin (w_px w) c)))) as [e|] eqn:N0; [|apply nth_error_None in N0; lia]. destruct (BP.stand_given _ _ _ _ (tn_stand _ _ _ _ T) _ _ N0) as (_ & _ & _ & a & _ & _ & Ea & _). apply nth_error_Some_lt in Ea. lia.
Qed.
Lemma read_few w c u : Open_ w -> con w c = Some u -> len (D.s_wire (w_or w c)) >= len (X.u_got u) /\ X.u_used u <= len (X.u_got u) /\ len (NgxFacts.texts (E_ w c)) = len (D.s_wire (w_or w c)) + len (NgxFacts.waits (w_or w c)).
Proof.
  intros B U. destruct (response_lines _ _ _ _ _ _ B U) as ((z & Ez) & L). apply (f_equal (@length Z)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. split; [lia|]. split; [exact L|]. rewrite (NB.body_text _ _ (bo_or _ _ _ _ B c)). apply length_app.
Qed.
(** An open connection that waits in the pool has nothing of an old response on
    it, at neither end: as many responses as requests, all read and used. *)
Theorem idle_clean w c u : Open_ w -> Turn w c -> con w c = Some u -> X.u_open u = true -> (forall k, X.tx_on (q_tx (m_cl (w_px w) k)) <> Some c) ->
  len (X.u_rd u) = len (X.u_att u) /\ len (E_ w c) = len (X.u_att u) /\ X.there u = [] /\ octz (D.s_wire (w_or w c)) = X.u_got u /\ NgxFacts.waits (w_or w c) = [].
Proof.
  intros B T U Op N. destruct (tn_use _ _ _ _ T) as (t & Hb & H). destruct Hb as [(k & O & _)|(_ & ->)]; [destruct (N _ O)|]. destruct (H _ U) as (_ & [A Pl Us]). destruct (Pl Op) as (P1 & P2).
  pose proof (made_few _ _ _ T U) as F1. pose proof (rds_few _ _ A) as F2. assert (Le : len (E_ w c) = len (X.u_att u)) by lia. destruct (read_few _ _ _ B U) as (G1 & G2 & G3). rewrite upto_all in P2 by lia.
  split; [lia|]. split; [exact Le|]. split; [unfold X.there; apply skipn_all2; lia|]. split.
  - destruct (bo_got _ _ _ _ B _ _ U) as (z & Ez). rewrite Ez. pose proof (f_equal (@length Z) Ez) as Lz. unfold D.octz in Lz. rewrite length_map, length_app in Lz. destruct z; [apply app_nil_r|cbn in Lz; lia].
  - destruct (NgxFacts.waits (w_or w c)); [reflexivity|cbn in G3; lia].
Qed.
(** What nginx has read on a connection, by how attempt [j] on it ended.
    After a second attempt, or an answer of its own, nothing of response
    [j] is read. *)
Theorem failed_unread w L T c j k n f u : Open_ w -> Turn w c -> Trun (w_px w) L T -> In (End c j k n f) T -> con w c = Some u ->
  match f with
  | FAgain | FOwn => len (X.u_rd u) = j /\ X.u_used u <= upto (E_ w c) j
  | FCut => len (X.u_rd u) = S j /\ X.u_used u <= upto (E_ w c) (S j)
  | FLeft => len (X.u_rd u) <= S j /\ X.u_used u <= upto (E_ w c) (S j)
  | FDone => exists r, nth_error (X.u_rd u) j = Some r /\ X.r_beg r = upto (E_ w c) j /\ X.r_end r = Some (upto (E_ w c) (S j)) end.
Proof.
  intros B Tn R I U. destruct (end_says _ _ _ _ _ R _ _ _ _ _ I) as (_ & u1 & U1 & E). assert (u1 = u) as -> by congruence. destruct (tn_use _ _ _ _ Tn) as (t & _ & H). destruct (H _ U) as (_ & [A _ _]). pose proof (tn_half _ _ _ _ Tn _ U) as Hf.
  assert (Fl : len (XL.fors u) = len (X.u_rd u)).
  { unfold XL.fors. rewrite length_map. rewrite forallb_filter_id; [reflexivity|]. apply forallb_forall. intros r Ir. apply In_nth_error in Ir as (i & Ir). exact (proj1 (proj2 (proj2 (A _ _ Ir)))). }
  assert (Hd : XL.AtHead u -> len (X.u_rd u) = pred (len (X.u_att u))) by (intros (_ & Q & _); rewrite <- Fl, Q; apply length_seq).
  assert (Bd : XL.AtBody u -> len (X.u_rd u) = len (X.u_att u)) by (intros (_ & Q & _); rewrite <- Fl, Q; apply length_seq).
  assert (Go : forall i, len (X.u_rd u) <= i -> X.u_used u <= upto (E_ w c) i) by (intros i Li; pose proof (upto_le (E_ w c) _ _ Li); lia).
  destruct f.
  - destruct E as (r & Ir & F1 & F2 & F3). apply In_nth_error in Ir as (i & Ir). destruct (A _ _ Ir) as (_ & B1 & _ & B3 & B4). assert (i = j) as -> by congruence. exists r. split; [exact Ir|]. split; [exact B1|]. destruct (X.r_end r) as [z|]; [rewrite (B4 _ eq_refl); reflexivity|congruence].
  - destruct E as ((_ & Q & _) & P). specialize (Bd P). split; [lia|apply Go; lia].
  - destruct E as ((_ & Q & _) & P). specialize (Hd P). split; [lia|apply Go; lia].
  - destruct E as ((_ & Q & _) & P & _). specialize (Hd P). split; [lia|apply Go; lia].
  - destruct E as ((_ & Q & _) & _ & P). assert (L1 : len (X.u_rd u) <= S j) by (destruct P as [P|P]; [specialize (Hd P)|specialize (Bd P)]; lia). split; [exact L1|exact (Go _ L1)].
Qed.

(** ** Each octet of an answer *)
Theorem put_from h M n k p c b y f d : hist h M -> n < M -> Sendable hostv (w_px (h (S n))) -> Put_at cd1 hostv h n k p c b y f -> In d (TA.srcs f) -> exists i x r a e,
  nth_error (D.s_resp (side (h (S n)) k)) i = Some x /\ In_resp (side (h (S n)) k) i p /\ made_by (h (S n)) k i (Passed c r r) /\ Made (h (S n)) c r e /\ In_resp (w_or (h (S n)) c) r (b + d) /\
  Attempt (h (S n)) c r a k /\ X.a_no a = D.e_no x.
Proof.
  intros H Ln Do (t & i0 & G & Ep & Et) Id. pose proof (basic_any _ _ _ _ _ n H ltac:(lia)) as B0. pose proof (basic_any _ _ _ _ _ (S n) H Ln) as B. pose proof (turn_all cd1 cd2 hostv Ct1 Ct2 Nh Ex h M (S n) H Ln Do c) as Tn.
  assert (Own : forall x, nth_error (TA.own_ x) i0 = Some (y, f) -> False) by (intros x Q; rewrite (TA.own_at _ _ _ _ Q) in Id; destruct Id).
  destruct G as [c b t S W|x _ _ _|x _ _ _|_]; [|destruct (Own _ Et)|destruct (Own _ Et)|destruct i0; discriminate Et].
  pose proof (TA.wrote_in _ _ _ _ _ _ _ _ _ _ W Et Id) as Dr. pose proof (TA.wrote_text _ _ _ _ _ _ W) as Tx. cbn [as_one X.p_n] in Tx.
  assert (Lp : len (NgxFacts.texts (D.s_resp (side (h n) k))) <= p < len (NgxFacts.texts (D.s_resp (side (h (Datatypes.S n)) k)))).
  { rewrite Tx, length_app. unfold TA.plain. rewrite length_map. apply nth_error_Some_lt in Et. rewrite Ep. lia. }
  assert (Tu : XL.Turns (side (h n) k)).
  { destruct (q_tx (m_cl (w_px (h n)) k)) as [x|] eqn:Ex1; [exact (body_turns cd1 hostv _ _ _ (bo_px _ _ _ _ B0) Ex1)|exfalso]. remember (as_one (w_px (h n)) k) as s0 eqn:Es. remember (as_one (w_px (h (Datatypes.S n))) k) as s1 eqn:Es1. destruct W; try (injection Es as; congruence); try (exact (Own _ Et)). destruct i0; discriminate Et. }
  destruct (PD.drawn_row cd1 (zs hostv) (as_one (w_px (h n)) k) (as_one (w_px (h (Datatypes.S n))) k) p c _ (b + d) Tu (body_flowing cd1 hostv _ k (bo_px _ _ _ _ B0)) S Lp Dr) as (i & m & u & r & Is & Ir & U & Rm & Ho). cbn [as_one X.p_src X.p_n X.p_cs] in *.
  destruct (body_from _ _ _ _ _ _ _ (bo_px _ _ _ _ B) Is) as (u' & r' & a & x & U' & Rm' & Fi & Am & Wh & Er & Ea & _). assert (u' = u) as -> by congruence. assert (r' = r) as -> by congruence.
  destruct (read_is_made _ _ _ _ _ B Tn U Rm) as (e & Sm). pose proof (sm_for _ _ _ _ _ _ Sm) as Fo. rewrite Fo in Am, Wh. exists i, x, m, a, e. split; [exact Er|]. split; [exact Ir|]. split; [split; [exact Is|exists u, r; auto]|]. split; [exact (sm_made _ _ _ _ _ _ Sm)|].
  split; [exact (held_in _ _ _ _ _ _ B Tn U Rm Ho)|]. split; [exists u; auto|exact Ea].
Qed.

(** ** Later moments *)
Lemma resp_more h M n m c : hist h M -> n <= m -> m <= M -> exists x, E_ (h m) c = E_ (h n) c ++ x.
Proof.
  intros H Le Lm. induction Le as [|m Le IH]; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (x & E). destruct (Hist.hi_step _ _ _ _ H m ltac:(lia)) as [ev cl _|k p' _ _ _ _|d u o' _ S _]; cbn [w_or]; try (exists x; exact E).
  destruct (Nat.eq_dec c d) as [->|N]; [|rewrite put_off by exact N; eauto]. rewrite put_at. destruct (BP.body_resp _ _ _ S) as (y & Ey). exists (x ++ y). now rewrite Ey, E, app_assoc.
Qed.
Lemma place_stays h M n m c i q : hist h M -> n <= m -> m <= M -> In_resp (w_or (h n) c) i q -> In_resp (w_or (h m) c) i q.
Proof. intros H Le Lm. destruct (resp_more _ _ _ _ c H Le Lm) as (x & E). exact (place_later _ _ x _ _ E). Qed.
(** Answer [i] of client [k] has an octet that was made from an octet of
    response [m] of the origin of [c]. *)
Definition Filled (h : nat -> world) (M k i c m : nat) : Prop := exists n p b y f d, n < M /\ Put_at cd1 hostv h n k p c b y f /\ In d (TA.srcs f) /\ In_resp (side (h (S n)) k) i p /\ In_resp (w_or (h M) c) m (b + d).
Lemma put_sendable h M n : hist h M -> n <= M -> Sendable hostv (w_px (h M)) -> Sendable hostv (w_px (h n)).
Proof. intros H L. exact (sendable_front_any _ _ _ _ _ n M H L (le_n M)). Qed.
Theorem filled_made h M k i c m : hist h M -> Sendable hostv (w_px (h M)) -> Filled h M k i c m -> made_by (h M) k i (Passed c m m).
Proof.
  intros H Do (n & p & b & y & f & d & Ln & P & I & Ir & Io). destruct (put_from _ _ _ _ _ _ _ _ _ _ H Ln (put_sendable _ _ _ H Ln Do) P I) as (i' & x & r & a & e & _ & Ir' & Mb & _ & Io' & _).
  rewrite (one_place _ _ _ _ Ir Ir'). rewrite (one_place _ _ _ _ Io (place_stays _ _ _ _ _ _ _ H Ln (le_n M) Io')). exact (fact_stays_any _ _ _ _ _ _ _ _ _ _ H Ln (le_n M) Mb).
Qed.
Theorem octets_apart h M k i k' i' c m : hist h M -> Sendable hostv (w_px (h M)) -> Filled h M k i c m -> Filled h M k' i' c m -> k = k' /\ i = i'.
Proof.
  intros H Do A A'. pose proof (basic_any _ _ _ _ _ M H (le_n M)) as B. exact (one_answer _ _ _ _ _ _ _ _ _ B (turn_all cd1 cd2 hostv Ct1 Ct2 Nh Ex h M M H (le_n M) Do c) (filled_made _ _ _ _ _ _ H Do A) (filled_made _ _ _ _ _ _ H Do A')).
Qed.
(** The premise of [SKPool.isolation] on the server side, which was known for
    the strict clients of [PoolWorld.phist_w] only ([PoolApart.up_agree]). *)
Theorem up_agree_any h M c : hist h M -> Sendable hostv (w_px (h M)) -> SKPool.UpAgree h M c.
Proof.
  intros H Do n u r q L U Ir Fi Ho. apply In_nth_error in Ir as (i & Ir). pose proof (basic_any _ _ _ _ _ n H L) as B. pose proof (turn_all cd1 cd2 hostv Ct1 Ct2 Nh Ex h M n H L (put_sendable _ _ _ H L Do) c) as T.
  destruct (read_is_made _ _ _ _ _ B T U Ir) as (e & Sm). rewrite (sm_for _ _ _ _ _ _ Sm). split; [exact (place_stays _ _ _ _ _ _ _ H L (le_n M) (held_in _ _ _ _ _ _ B T U Ir Ho))|]. destruct (sm_made _ _ _ _ _ _ Sm) as [A N _ _ _]. destruct (resp_more _ _ _ _ c H L (le_n M)) as (x & E).
  exists e. split; [rewrite E, nth_error_app1 by (apply nth_error_Some; congruence); exact A|exact N].
Qed.
End WORLD.
