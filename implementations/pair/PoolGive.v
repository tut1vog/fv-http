(** * DELTA-V (file PoolGive): what the executions with many clients give to
      SD 2.1, and what SD 2.1 still has to be told

    [PoolWorld.phist_w] is an execution of the clients, of nginx with its pool,
    and of the origins.  SD 2.1 judges an execution of [TRMany], which says of
    each connection what was sent and read there, and for each request to the
    origin and each octet for a client where it came from.

    - [given]: what is read off the steps of nginx, with no premise on the
      execution but [PoolView.Alone].  Whom each request to the origin was sent
      for; and for each octet that was written for a client, which octets were
      taken from which connection, as a part of which response there, and that
      the request with that number was sent for the same request of the same
      client;
    - [handed]: with that, SD 2.1 has all but one thing: an execution of each
      connection by itself ([PoolJoin.Client_seen], [PoolJoin.Server_seen]).
      These are premises.  They say of one connection each what its two ends
      take the octets on it for, and none of them speaks of two clients.

    That a connection by itself has no desync is not claimed here.  Nor is it
    claimed that what is on record is all that the program used: [drawn] has
    what the step that writes takes out of the buffer, and not what an earlier
    step took and kept, such as the head that says how long a body is.  No
    axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFClientConn.
From FvHttp Require TRCommon TROrigin TRDesync TRRelay TRLink TRMany.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require Import RespAgree.
From IVPair Require Import ConnDrawn PoolView PoolDraw PoolLoans PoolNgx PoolJoin.
From IVPair Require PoolWorld PoolRight.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module W := IVPair.PoolWorld.
Local Abbreviation zs := ReqLineStep.zs.

Lemma nth_combine {A B : Type} (l : list A) (l' : list B) j : nth_error (combine l l') j = match nth_error l j, nth_error l' j with Some a, Some b => Some (a, b) | _, _ => None end.
Proof. revert l' j. induction l as [|a l IH]; intros [|b l'] [|j]; cbn; try reflexivity; [destruct (nth_error l j); reflexivity|apply IH]. Qed.

Section NGX.
Variables (cd : code) (host : list Z) (h : nat -> mst) (M : nat).
Hypothesis H : History cd host h M.
(** What is on record of whom a request was sent for is what the loans say. *)
Theorem noted_loans L c j : lrun cd host (h M) L -> noted h M c j = nth_error (loans c L) j.
Proof.
  intros R. rewrite (loans_requests _ _ _ _ c R), nth_combine. unfold noted, nos. destruct (nth_error (m_who (h M) c) j) as [k|]; [|reflexivity]. destruct (nth_error (m_cs (h M)) c) as [w|]; [|destruct j; reflexivity]. rewrite nth_error_map. now destruct (nth_error (u_att w) j).
Qed.
(** Octet [p] for client [k] is in the response to its request [i], and octet
    [q] of connection [c] was read there as a part of response [r]. *)
Record From_one (k p c q i r : nat) : Prop := mkFromOne {
  fo_for : exists j e, In_resp (q_n (m_cl (h M) k)) j p /\ nth_error (s_resp (q_n (m_cl (h M) k))) j = Some e /\ e_no e = i;
  fo_read : exists n u x, n <= M /\ nth_error (m_cs (h n)) c = Some u /\ In x (u_rd u) /\ r_fin x = true /\ Holds u x q /\ r_for x = r;
  fo_got : exists w, nth_error (m_cs (h M)) c = Some w /\ q < length (u_got w) }.
Theorem drawn_one (Xb : Type) (yo : Xb) L k p : lrun cd host (h M) L -> p < length (texts (s_resp (q_n (m_cl (h M) k)))) ->
  exists l, drawn_for h M Xb yo k p = Some l /\ forall c y q, In (c, (y, q)) l -> exists i r, From_one k p c q i r /\ nth_error (loans c L) r = Some (k, i).
Proof.
  intros R Lp. destruct (drawn_there cd host h M H Xb yo k p Lp) as (n & Ln & Lq & S1 & S2 & S3 & D). eexists. split; [exact D|]. intros c y q I. apply in_map_iff in I as ((c0 & y0 & q0) & [= -> <- ->] & I).
  destruct (pool_drawn cd host _ _ _ _ _ _ _ (run_at cd host h M H n ltac:(lia)) S1 S2 Lq I) as (j & e & w & r & a0 & E1 & I1 & Q & Rm & Fi & Ho & Wh & At & No). cbn [as_one p_cs p_n] in E1, I1, Q.
  destruct (later cd host h M H (S n) M Ln (le_n _)) as [LC LW LR LI]. destruct (LC _ _ Q) as (w' & Q' & U). destruct (DMJoint.PairFacts.ro_each _ _ (LR k) _ _ E1) as (e' & E' & N' & _). exists (a_no a0), (r_for r). split.
  - split; [exists j, e'; split; [exact (LI _ _ _ I1)|split; [exact E'|congruence]]|exists (S n), w, r; auto 8|]. exists w'. split; [exact Q'|]. apply in_drawn in I. cbn [as_one p_cs] in I. unfold used_at in I. rewrite Q in I. pose proof (po_fits _ _ _ (pool_all _ _ _ (run_at cd host h M H (S n) Ln)) _ _ Q) as F. destruct (uo_got _ _ U) as (z & ->). rewrite length_app. lia.
  - rewrite <- (noted_loans L c _ R). rewrite <- S3 in Wh. unfold noted. rewrite (more_nth _ _ _ _ (LW c) Wh), Q', (more_nth _ _ _ _ (uo_att _ _ U) At). reflexivity.
Qed.
End NGX.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : code) (hostv : bytes).
Local Abbreviation run_of h M g N f := (History cd1 (zs hostv) g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ (forall n, n <= M -> g (f n) = W.w_px (h n)) /\ (forall n, n <= N -> exists j, j <= M /\ g n = W.w_px (h j)) /\ forall n, n < M -> f (S n) <= S (f n)).
Theorem given h M : W.phist_w cc cd1 cd2 hostv h M -> exists g N f L, run_of h M g N f /\ lrun cd1 (zs hostv) (W.w_px (h M)) L /\
  (forall c j k i, nth_error (loans c L) j = Some (k, i) -> exists x, Asked (zs hostv) (q_n (m_cl (W.w_px (h M)) k)) i x) /\
  forall (Xb : Type) (yo : Xb) k p, p < length (texts (s_resp (q_n (m_cl (W.w_px (h M)) k)))) -> exists l, drawn_for g N Xb yo k p = Some l /\ forall c y q, In (c, (y, q)) l -> exists i r, From_one g N k p c q i r /\ nth_error (loans c L) r = Some (k, i).
Proof.
  intros P. destruct (W.world_pool _ _ _ _ _ _ P) as (g & N & f & Hg & Fm & Mo & A & On & Sp). assert (E : g N = W.w_px (h M)) by (rewrite <- Fm; apply A; apply le_n). destruct (run_lrun _ _ _ (history_run _ _ _ _ _ Hg (le_n N))) as (L & R).
  exists g, N, f, L. split; [auto 10|]. rewrite <- E. split; [exact R|]. split; [|intros Xb yo k p; exact (drawn_one _ _ _ _ Hg Xb yo L k p R)].
  intros c j k i Q. rewrite <- (noted_loans _ _ _ _ L c j R) in Q. unfold noted in Q. destruct (nth_error (m_who (g N) c) j) as [k'|] eqn:Wh; [|discriminate Q]. destruct (nth_error (m_cs (g N)) c) as [w|] eqn:Cw; [|discriminate Q]. destruct (nth_error (u_att w) j) as [a0|] eqn:At; [|discriminate Q]. injection Q as -> <-.
  destruct (pool_request _ _ _ _ _ _ _ (history_run _ _ _ _ _ Hg (le_n N)) Cw At) as (k' & Wh' & Q). assert (k' = k) as -> by congruence. eauto.
Qed.
(** [a]: what a connection of a client is for SD 2.1; [b]: one to an origin. *)
Theorem handed h M : W.phist_w cc cd1 cd2 hostv h M -> exists g N f L, run_of h M g N f /\ lrun cd1 (zs hostv) (W.w_px (h M)) L /\
  forall (a b : L.engine) (w1 w2 : nat -> list (L.g_ev a)) (V : nat -> list (L.g_ev b)) (yo : L.g_X b), L.Lawful a -> Y.Steady a -> L.Lawful b -> L.g_good a [] -> L.g_good b [] -> ~ Z_.Desync_on (L.g_side a []) -> ~ Z_.Desync_on (L.g_side b []) ->
  (forall k, Client_seen (zs hostv) g N a w1 w2 k) -> (forall c w, nth_error (m_cs (g N)) c = Some w -> Server_seen g N b V c w) ->
  exists K t, L.JRun (Y.many a) b t /\ L.On_record (Y.many a) b t /\ L.Goods (Y.many a) b t /\
    (forall k, k < K -> Y.at_c k (L.dn (Y.many a) b t) = w1 k ++ w2 k) /\ ((forall c, c < length (m_cs (g N)) -> L.ups (Y.many a) b c t = V c) /\ forall c, length (m_cs (g N)) <= c -> L.ups (Y.many a) b c t = []) /\
    (forall k, K <= k -> m_cl (g N) k = Cl s0 None [] /\ Y.at_c k (L.dn (Y.many a) b t) = []) /\
    (forall k x p l, L.Rec_of (Y.many a) b t (k, x) p (Some l) -> drawn_for g N (L.g_X b) yo k p = Some l) /\
    (forall c j k i, Y.Sent_for a b t c j k i <-> c < length (m_cs (g N)) /\ L.Is_asked (L.g_side b (V c)) j /\ nth_error (loans c L) j = Some (k, i)) /\
    PoolRight.Ledger a b t /\ (forall c j, ~ Y.Sent_own a b t c j) /\
    (~ L.Link_desync (Y.many a) b t <-> (forall k, k < K -> ~ Z_.Desync_on (L.g_side a (w1 k ++ w2 k))) /\ forall c, c < length (m_cs (g N)) -> ~ Z_.Desync_on (L.g_side b (V c))).
Proof.
  intros P. destruct (W.world_pool _ _ _ _ _ _ P) as (g & N & f & Hg & Fm & Mo & A & On & Sp). assert (E : g N = W.w_px (h M)) by (rewrite <- Fm; apply A; apply le_n). destruct (run_lrun _ _ _ (history_run _ _ _ _ _ Hg (le_n N))) as (L & R).
  exists g, N, f, L. split; [auto 10|]. rewrite <- E. split; [exact R|]. intros a b w1 w2 V yo La St Lb Ga Gb Ea Eb Cs Ss.
  destruct (join_run cd1 (zs hostv) g N Hg a b La St Lb w1 w2 V Cs Ss Gb Ga Ea Eb yo) as (K & t & J & Rc & Go & D1 & D2 & U & Rf & Sf & Le & Ow & So). exists K, t. repeat (split; [assumption|]). split; [|auto].
  intros c j k i. rewrite (Sf c j k i), (noted_loans _ _ _ _ L c j R). reflexivity.
Qed.
End WORLD.
