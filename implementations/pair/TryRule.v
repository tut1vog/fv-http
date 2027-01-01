(** * DELTA-D2-B (file TryRule): when nginx sends a request a second time

    ngx_http_upstream_next (src/http/ngx_http_upstream.c of nginx 1.31.10,
    4613 to 4769) decides, when an attempt to use a server connection has
    failed, if another attempt follows.  [again] is that decision as it is
    written there, with what the configuration says as an argument; [dflt] is
    the default configuration with one server address, the topology of this
    study.  Read by hand, line by line:

    - 4650: the failure was an error, and the connection was from the cache:
      one try more ([u->peer.tries++]);
    - 4701: the request was sent, and its method is POST, LOCK or PATCH: the
      failure is also one of a non-idempotent request;
    - 4707: no try is left, or the failure is not one of
      proxy_next_upstream: no other attempt;
    - ngx_http_upstream_round_robin.c, free of a single peer: [pc->tries = 0];
    - ngx_http_proxy_module.c, 3849: proxy_next_upstream is "error timeout";
      3740 and 3704: no limit on the number and the time of the tries.

    - [default_again] (D2-14): with the default, another attempt follows just
      when the connection was from the cache, it failed with an error, and the
      request was not sent or is not POST, LOCK, PATCH;
    - [rule_sound], [rule_full]: the rule of [NgxProxy.PRetry] is that one:
      each retry of the model has values for which [again] decides so, and for
      such values the model has the retry.  If the request was sent is one of
      these values ([Decided]): with no octet written, the state of the model
      does not say it.  So this is about the rule as written here and the
      steps of the model, not about the program in the same state.  The model
      is wider in two known cases (DELTA-O77, docs/delta-d2-b.md);
    - [retry_only], [fresh_last]: no other step takes a request from a
      connection back to the wait for one; and from a new connection none does;
    - [other_server], [timed_out], [bad_header]: the kinds of retry that this
      topology and configuration do not have.

    Why a connection failed is not in the state of the model, so what is said
    is that there is a cause, not which.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes RSer.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The decision of the source *)
(** NGX_HTTP_UPSTREAM_FT_ERROR (connect, send, or an end or error before a
    whole head), _TIMEOUT, _INVALID_HEADER, _NOLIVE. *)
Inductive why := WError | WTimeout | WHeader | WNolive.
(** [nx_mask]: proxy_next_upstream; [nx_twice]: if it has non_idempotent;
    [nx_rest]: the tries that are left when the peer is given back. *)
Record next_conf := NextConf { nx_mask : why -> bool; nx_twice : bool; nx_rest : nat }.
Definition dflt : next_conf := NextConf (fun w => match w with WError | WTimeout => true | _ => false end) false 0.
Definition is_error (w : why) : bool := match w with WError => true | _ => false end.
(** [cached]: the connection was from the cache; [sent]: [u->request_sent];
    [o]: the method is POST, LOCK or PATCH. *)
Definition again (cf : next_conf) (cached sent o : bool) (w : why) : bool :=
  let tries := nx_rest cf + (if cached && is_error w then 1 else 0) in
  negb (tries =? 0) && nx_mask cf w && (negb (sent && o) || nx_twice cf).
Definition once_b (m : bytes) : bool := existsb (bytes_eqb m) [[x50; x4f; x53; x54]; [x4c; x4f; x43; x4b]; [x50; x41; x54; x43; x48]].
Lemma once_is m : once_b m = true <-> once m.
Proof.
  unfold once_b, once. rewrite existsb_exists. split; [intros (x & I & E); apply bytes_eqb_eq in E as ->; exact I|]. intros I. exists m. split; [exact I|]. now apply bytes_eqb_eq.
Qed.
Lemma once_not m : once_b m = false <-> ~ once m.
Proof. rewrite <- once_is. destruct (once_b m); split; congruence. Qed.

Theorem default_again cached sent o w : again dflt cached sent o w = true <-> cached = true /\ w = WError /\ (sent = false \/ o = false).
Proof. destruct cached, sent, o, w; cbn; intuition congruence. Qed.
(** What is not there in the default with one address, whatever the request
    is.  Each needs another topology or another configuration. *)
Corollary other_server sent o w : again dflt false sent o w = false. Proof. destruct sent, o, w; reflexivity. Qed.
Corollary timed_out cached sent o : again dflt cached sent o WTimeout = false. Proof. destruct cached, sent, o; reflexivity. Qed.
Corollary bad_header cached sent o : again dflt cached sent o WHeader = false. Proof. destruct cached, sent, o; reflexivity. Qed.
Corollary no_live cached sent o : again dflt cached sent o WNolive = false. Proof. destruct cached, sent, o; reflexivity. Qed.
Corollary sent_once cached w : again dflt cached true true w = false. Proof. destruct cached, w; reflexivity. Qed.
(** With a second address a new connection may be tried again, and a timeout
    too: so these are facts of the topology, not of the program. *)
Lemma two_servers sent : let two := NextConf (nx_mask dflt) false 1 in again two false sent false WError = true /\ again two false sent false WTimeout = true.
Proof. destruct sent; split; reflexivity. Qed.

(** ** The rule of the model *)
Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Pbody := (pbody cd host).
(** The failure [w] of attempt [x] on connection [c]: [p] octets of it were
    written, and then it was sent. *)
Definition Decided (n : st) (p : nat) (ca : bool) (w : why) : Prop := exists m sent, method_of n m /\ (0 < p -> sent = true) /\ again dflt ca sent (once_b m) w = true.
Theorem rule_sound n cs no x p c ca sr p' : Pstep (P n cs (Some (Tx no x p (THead c ca))) sr) p' -> p_tx p' = Some (Tx no x 0 TWait) -> Decided n p ca WError /\ p_n p' = n /\ p_src p' = sr /\
  exists u, nth_error cs c = Some u /\ p_cs p' = setn c (closed u) cs.
Proof.
  intros S T. remember (P n cs (Some (Tx no x p (THead c ca))) sr) as s eqn:Es. destruct S; try discriminate Es; injection Es; intros; subst; cbn [p_tx p_n p_src p_cs] in *; try discriminate T.
  all: try (destruct ph; discriminate).
  - destruct (over f); discriminate T.
  - split; [|split; [reflexivity|split; [reflexivity|eauto]]]. match goal with M : method_of _ _, O : _ \/ _ |- _ => exists m, (negb (p =? 0)); split; [exact M|]; destruct O as [->|O] end.
    + split; [lia|]. apply default_again. auto.
    + split; [destruct (Nat.eqb_spec p 0); [lia|reflexivity]|]. apply default_again. split; [reflexivity|]. split; [reflexivity|]. right. now apply once_not.
Qed.
Theorem rule_full n cs no x p c ca sr u w : nth_error cs c = Some u -> Decided n p ca w -> Pstep (P n cs (Some (Tx no x p (THead c ca))) sr) (P n (setn c (closed u) cs) (Some (Tx no x 0 TWait)) sr).
Proof.
  intros E (m & sent & M & Se & A). apply default_again in A as (-> & _ & O). refine (PRetry _ _ _ _ _ _ _ _ _ _ _ E M _).
  destruct O as [->|O]; [left; destruct p; [reflexivity|discriminate (Se ltac:(lia))]|right; now apply once_not].
Qed.
(** The only way back from a connection to the wait for one. *)
Theorem retry_only s s' c x : Pbody s s' -> tx_on (p_tx s) = Some c -> p_tx s' = Some x -> t_ph x = TWait -> exists n cs no t p sr u, s = P n cs (Some (Tx no t p (THead c true))) sr /\ s' = P n (setn c (closed u) cs) (Some (Tx no t 0 TWait)) sr /\
  nth_error cs c = Some u /\ Decided n p true WError.
Proof.
  intros S T E W. assert (Same : p_tx s' <> p_tx s) by (intros Q; rewrite Q in E; rewrite E in T; cbn in T; rewrite W in T; discriminate T).
  revert T E Same. destruct S as [[s1 s2 S _|n n' cs sr _ _|n cs sr a b _ _ _ _ _|n n' cs sr _|n n' cs sr no x1 p k ca u h d m o l c1 fr mk _ _ _ _ _ _ _ _ _ _ _ f _|n n' cs sr _ _|n n' cs sr no x1 p k ca u _ _ _|n n' cs sr no x1 p _ _] _|n' _ ->]; cbn [p_tx]; intros T E Same; try discriminate E; try congruence.
  - revert T E Same. destruct S; intros T E Same; cbn [p_tx] in *; try congruence; try discriminate E; try discriminate T; injection E as <-; cbn [t_ph] in W; subst; try discriminate W; try discriminate.
    + destruct (over f); discriminate W.
    + destruct (over f'); discriminate W.
    + cbn in T. injection T as ->. do 7 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [eassumption|].
      pose proof (PRetry cd host n cs sr no x0 p c u m H H0 H1) as Q. apply (rule_sound _ _ _ _ _ _ _ _ _ Q eq_refl).
  - injection E as <-. cbn [t_ph] in W. destruct (over f); discriminate W.
Qed.
Corollary fresh_last n cs no t p c sr s' x : Pbody (P n cs (Some (Tx no t p (THead c false))) sr) s' -> p_tx s' = Some x -> t_ph x <> TWait.
Proof. intros S E W. destruct (retry_only _ _ c _ S eq_refl E W) as (? & ? & ? & ? & ? & ? & ? & Q & _). discriminate Q. Qed.
End PROXY.
