(** * IV1357, IV1358, IV1359 (file PoolNgx): nginx with many clients and one
      pool gives each response to him who asked

    [PoolView] has the model; [PoolRight] what a proxy has to keep.  Here the
    two meet.

    [Told] says that an execution of [TRMany] is one of nginx: what is on
    record of whom a request was sent for, what was taken for which response,
    and what an octet was drawn from, is what the steps of nginx did.  Each of
    the three is about one record and one step.  None says that an octet is
    given to the right client.

    - [ngx_ledger] (IV1357): such an execution keeps [PoolRight.Ledger];
    - [ngx_pool_safe] (IV1358): if besides no connection by itself has a desync,
      then there is none in the whole.  For a connection to a server that is
      the matter of nginx and that server, whoever the clients are;
    - [ngx_pool_exact] (IV1359): the whole is without a desync if and only if
      each connection by itself is.  So sharing the pool adds none of its own.

    Not asked: how many connections the pool may keep, in which order they are
    taken, and how long they stay.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvHttp Require TRCommon TRDesync TRRelay TRLink TRMany.
From DMCommon Require Import Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require Import RespAgree.
From IVPair Require Import ConnDrawn PoolView PoolDraw.
From IVPair Require PoolRight.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module L := FvHttp.TRLink.
Module Y := FvHttp.TRMany.

Section NGX.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
(** One after the other. *)
Record History (h : nat -> mst) (M : nat) : Prop := mkHistory {
  hi_start : h 0 = m0;
  hi_step : forall n, n < M -> exists k p', Pstep (as_one (h n) k) p' /\ Alone (h n) k p' /\ h (S n) = after (h n) k p' }.
Lemma history_run h M n : History h M -> n <= M -> mrun cd host (h n).
Proof.
  intros [S0 St]. induction n as [|n IH]; intros Le; [rewrite S0; constructor|]. destruct (St n Le) as (k & p' & S & A & ->). refine (MRS _ _ _ _ _ (IH _) S A). lia.
Qed.
(** In step [n], for client [k], octet [p] of the answer to its request [i] is
    written, and octet [q] is taken out of the buffer of [c]. *)
Definition Writes (h : nat -> mst) (n k p i c q : nat) : Prop := exists p' j e, Pstep (as_one (h n) k) p' /\ Alone (h n) k p' /\ h (S n) = after (h n) k p' /\
  length (texts (s_resp (q_n (m_cl (h n) k)))) <= p < length (texts (s_resp (p_n p'))) /\ In_resp (p_n p') j p /\ nth_error (s_resp (p_n p')) j = Some e /\ e_no e = i /\ In (c, (tt, q)) (drawn (as_one (h n) k) p').

Variables (a b : L.engine).
Hypotheses (La : L.Lawful a) (St : Y.Steady a) (Lb : L.Lawful b).
Record Told (t : list (L.jev (Y.many a) b)) (h : nat -> mst) (M : nat) : Prop := mkTold {
  to_run : History h M;
  (* a request is noted for the client that makes it *)
  to_sent : forall n c w j x k, n <= M -> nth_error (m_cs (h n)) c = Some w -> nth_error (u_att w) j = Some x -> nth_error (m_who (h n) c) j = Some k -> Y.Sent_for a b t c j k (a_no x);
  (* what nginx reads as its response number [r_for] on a connection is taken for that *)
  to_took : forall n c w r q y, n <= M -> nth_error (m_cs (h n)) c = Some w -> In r (u_rd w) -> r_fin r = true -> Holds w r q -> FvHttp.TRRelay.s_takes (L.g_side b (L.ups (Y.many a) b c t)) y q (r_for r);
  (* an octet is drawn from what the step takes that writes it *)
  to_drew : forall k x p i c y q, PoolRight.Given_to a b t k x p i -> L.drew_ (Y.many a) b t (k, x) p c y q -> exists n, n < M /\ Writes h n k p i c q }.
Variable t : list (L.jev (Y.many a) b).
Variables (h : nat -> mst) (M : nat).
Hypothesis T : Told t h M.
Lemma same_resp n i j p : In_resp n i p -> In_resp n j p -> i = j.
Proof.
  intros (_ & A) (_ & B). assert (Mo : forall x y, x <= y -> upto (s_resp n) x <= upto (s_resp n) y).
  { intros x y Le. unfold upto, texts. rewrite <- (firstn_skipn x (firstn y (s_resp n))), firstn_firstn, Nat.min_l by exact Le. rewrite map_app, concat_app, length_app. lia. }
  destruct (Nat.lt_trichotomy i j) as [Lt|[E|Lt]]; [|exact E|]; exfalso; [pose proof (Mo (S i) j Lt)|pose proof (Mo (S j) i Lt)]; lia.
Qed.
(** IV1357 *)
Theorem ngx_ledger : PoolRight.Ledger a b t.
Proof.
  destruct T as [H Se Tk Dr]. intros k x p i c y q Gi D. destruct (Dr _ _ _ _ _ _ _ Gi D) as (n & Ln & (p' & j & e & Sp & A & E & Lp & Ij & Ej & <- & I)).
  destruct (pool_drawn cd host _ _ _ _ _ _ _ (history_run h M n H ltac:(lia)) Sp A Lp I) as (i' & e' & w & r & z & E1 & I1 & W & Rm & Fi & Ho & Wh & At & No). pose proof (same_resp _ _ _ _ Ij I1) as <-. assert (e' = e) as -> by congruence.
  exists (r_for r). split.
  - apply (Tk (S n) c w r q y Ln); [rewrite E; exact W|exact Rm|exact Fi|exact Ho].
  - rewrite <- No. apply (Se (S n) c w (r_for r) z k Ln); [rewrite E; exact W|exact At|rewrite E; exact Wh].
Qed.
Hypotheses (R : L.JRun (Y.many a) b t) (G : L.Goods (Y.many a) b t).
Local Abbreviation D := (fun k => L.g_side a (Y.at_c k (L.dn (Y.many a) b t))).
Local Abbreviation U := (fun c => L.g_side b (L.ups (Y.many a) b c t)).
(** IV1358 *)
Theorem ngx_pool_safe : (forall k, ~ FvHttp.TRRelay.Desync_on (D k)) -> (forall c, ~ FvHttp.TRRelay.Desync_on (U c)) -> ~ L.Link_desync (Y.many a) b t.
Proof. exact (PoolRight.ledger_safe a b La St Lb t R G ngx_ledger). Qed.
(** IV1359 *)
Theorem ngx_pool_exact : ~ L.Link_desync (Y.many a) b t <-> (forall k, ~ FvHttp.TRRelay.Desync_on (D k)) /\ forall c, ~ FvHttp.TRRelay.Desync_on (U c).
Proof.
  split; [|intros [Nd Nu]; exact (ngx_pool_safe Nd Nu)]. intros N. split; [intros k X|intros c X]; apply N, (Y.many_is a La St b Lb t R G); [left; now exists k|right; left; now exists c].
Qed.
(** What a client uses for its request was made for a request that nginx sent
    for it. *)
Corollary ngx_pool_source k x p i : L.On_record (Y.many a) b t -> (forall k, ~ FvHttp.TRRelay.Desync_on (D k)) -> (forall c, ~ FvHttp.TRRelay.Desync_on (U c)) -> FvHttp.TRRelay.s_takes (D k) x p i ->
  exists l, L.Rec_of (Y.many a) b t (k, x) p (Some l) /\ forall c y p', In (c, (y, p')) l -> exists q' j, FvHttp.TRRelay.s_for (U c) y p' q' /\ FvHttp.TRRelay.s_deeds (U c) (FvHttp.TRDesync.Asked q' j) /\ Y.Sent_for a b t c j k i.
Proof. intros O Nd Nu Tk. exact (Y.many_source a La St b Lb t R G k x p i O (ngx_pool_safe Nd Nu) Tk). Qed.
End NGX.
