(** * ES139 (file ImplRRCorr): nginx's response path as an ES-V-E correspondence

    An adapter, kept out of the generic model: [ESResp] does not depend on
    nginx, and this file does not change [ImplRR].

    In [ImplRR] each delivery [ev] is a whole exchange (interim responses
    and the final one) handed to the client holding the connection's lease
    ([e_cl]); the request it was read for ([e_id]) is the head of the
    connection's pending queue.  The two are recorded separately, as in
    [ESResp].  [rr_corr_owner] is [ESResp.resp_owner] for this model:
    the delivery's request was sent by the client it went to, and that
    request is unique.  [rr_corr_partial]: the deliveries are an
    [INVEvent.PartialMatch] over the requests nginx sent (from
    [ImplRR.rr_owner] and [ImplRR.rr_unique]); requests without a
    delivery are allowed.

    What carries over: the ownership and at-most-once statements.  What
    does not: [ImplRR] sends one request at a time on a connection
    (pipelining depth one) and hands out a response only as a whole
    exchange, so the interim/final ordering of [ESResp.resp_order] and the
    queue of several waiting requests have no counterpart here.

    ES159 [rr_written]: the byte-level link, under ImplRR's own reader
    contract [ExchangeRefines]: when the back end writes interim responses
    and a final one with [RSer.rser] (the writer of
    [ESBytesRFC]), an exchange reader that refines the RFC one returns
    those responses (up to [rsp_sim]) and stops where they end. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec CompStream Response RSer INVCore INVEvent.
From FvHttp Require ESBytesRFC ESTermRFC.
From FvNgxBridge Require Import ImplPool ImplRR.
Import ListNotations.

Section Corr.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variable xr : xreader.

  (** The client that sent request [k], from nginx's request log. *)
  Definition RROrigin (s : rrs) (k cl : nat) : Prop := exists u q, nth_error (p_log (r_p s)) k = Some (cl, u, q).
  (** The request a delivery was read for. *)
  Definition RRCorr (e : ev) (k : nat) : Prop := e_id e = k.

  Theorem rr_corr_owner s e : RRReach early hostv part mr2 xr s -> In e (r_ev s) ->
    exists! k, RRCorr e k /\ RROrigin s k (e_cl e).
  Proof.
    intros H I. destruct (rr_owner early hostv part mr2 xr s e H I) as (_ & _ & q & E).
    exists (e_id e). split; [split; [reflexivity|exists (e_u e), q; exact E]|]. intros k (C & _). exact C.
  Qed.

  Theorem rr_corr_partial s : RRReach early hostv part mr2 xr s ->
    PartialMatch nat ev (fun k e => RRCorr e k /\ RROrigin s k (e_cl e)) (seq 0 (length (p_log (r_p s)))) (r_ev s).
  Proof.
    intros H. split.
    - apply Forall_forall. intros e I. destruct (rr_owner early hostv part mr2 xr s e H I) as (_ & _ & q & E).
      exists (e_id e). split; [apply in_seq; pose proof (nth_error_Some (p_log (r_p s)) (e_id e)) as Hn; rewrite E in Hn; cbn;
        assert (e_id e < length (p_log (r_p s))) by (apply Hn; discriminate); lia|].
      split; [split; [reflexivity|exists (e_u e), q; exact E]|]. intros k _ (C & _). exact (eq_sym C).
    - intros i j k e e' Ei Ej (C & _) (C' & _). pose proof (rr_unique early hostv part mr2 xr s H) as D.
      apply (proj1 (NoDup_nth_error _) D); [rewrite length_map; apply nth_error_Some; rewrite Ei; discriminate|].
      rewrite !nth_error_map, Ei, Ej. cbn. unfold RRCorr in C, C'. rewrite C, C'. reflexivity.
  Qed.
End Corr.

Theorem rr_written xr rp eof up m rs0 rl y rs c x' :
  ExchangeRefines xr rp ->
  Forall (fun r => ESBytesRFC.rwok m r /\ interim (rsp_status r) = true) rs0 -> ESBytesRFC.rwok m rl -> interim (rsp_status rl) = false ->
  xr eof up m (W [rs0 ++ [rl]] ++ y) = Exec.Ok (rs, c) x' -> x' = y /\ Forall2 rsp_sim rs (rs0 ++ [rl]).
Proof.
  intros Hx Hs Hl Fl E. destruct (Hx _ _ _ _ _ _ _ E) as (rs1 & E1 & S1).
  destruct (ESBytesRFC.written_spec_exchange rp eof up m rs0 rl y Hs Hl Fl) as (rs2 & c2 & E2 & S2).
  unfold W in E1. cbn [map concat] in E1. rewrite app_nil_r in E1. rewrite E1 in E2. injection E2 as <- _ ->.
  split; [reflexivity|]. exact (f2_sim_trans _ _ _ S1 S2).
Qed.

(** ES169: an exchange reader that refines the RFC one stops for a tunnel
    exactly when the RFC reader does: when the final response it read is
    a 101 or a 2xx to CONNECT ([ESTermRFC.rfc_stop_scope]). *)
Theorem rr_conn_class xr rp eof up m x rs c x' :
  ExchangeRefines xr rp -> xr eof up m x = Exec.Ok (rs, c) x' ->
  exists rs0 rl, rs = rs0 ++ [rl] /\ (c = CTunnel <-> tunnel m (rsp_status rl) = true).
Proof.
  intros Hx E. destruct (Hx _ _ _ _ _ _ _ E) as (rs1 & E1 & S1).
  destruct (ESTermRFC.exchange_conn_class _ _ _ _ _ _ _ _ (exchange_exec_sound _ _ _ _ _ _ _ _ _ E1)) as (rs0 & rl & -> & C).
  destruct (Forall2_app_inv_r _ _ S1) as (l1 & l2 & F1 & F2 & ->).
  inversion F2 as [|a b l l' Sa Fn E2 E3]; subst. inversion Fn; subst.
  exists l1, a. split; [reflexivity|]. destruct Sa as (_ & Es & _). rewrite Es. exact C.
Qed.
