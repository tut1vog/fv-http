(** * V01: the nginx relay with its connection lifecycle

    [Middle.ngx_relay] forwards every request nginx reads and drops the
    close flag of [NgxReq.ngx_req]; [NgxNgx.ngx_mr], nginx's read loop as
    a message reader, keeps it ([c || early m t]: [Connection: close], or
    a request nginx answers early and closes after).  This file adds the
    lifecycle to the relay.

    - [ngx_relay_close lim early ...]: forward the current request if its
      check passes, then stop if the connection closes after it ([c] from
      the parser, or the implementation's early-close policy [early], a
      parameter), else read on.
    - [ngx_relay_close_prefix]: its writes are a prefix of
      [ngx_relay]'s, so every theorem about [ngx_relay]'s writes holds of
      them; [ngx_relay_close_front], [ngx_relay_close_relay] (against
      [be_stream (be_ngx lim)]) follow.
    - [ngx_relay_close_mr]: the views of the writes are a prefix of what
      the closing reader [NgxNgx.ngx_mr lim early] takes off the
      connection ([CompStream.mstream]): nginx forwards nothing after a
      request it closes on.
    - [ngx_hap_chain_relay_close], [ngx_rfc_chain_relay_close]: the
      chains of [Middle] without the [Relay] premise, with the lifecycle.
    - [ngx_relay_close_stops]: a witness that the close flag cuts the
      relay: two pipelined requests, the first with [Connection: close];
      [ngx_relay] forwards both, [ngx_relay_close] only the first. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun FwdSer H1Ser NgxReq HapReq ReqFwd ReqFwdDev Pair ReqFwdSp
  CompSpec CompStream CompCompose Middle.
From FvHttp Require NgxNgx.
Import ListNotations.

Fixpoint ngx_relay_close (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool)
    (part : bytes -> list bytes) (fuel : nat) (x : bytes) : list qwrite :=
  match fuel with
  | 0 => []
  | S f =>
      match ngx_req lim x with
      | NAccept m t _ fs b r c =>
          if ngx_fwd_ok hostv m t fs
          then ngx_fwd hostv buffering part m t fs (chunked_of fs) b ::
               (if c || early m t then [] else ngx_relay_close lim early hostv buffering part f r)
          else []
      | _ => []
      end
  end.

Theorem ngx_relay_close_prefix lim early hostv buffering part fuel : forall x,
  is_prefix (ngx_relay_close lim early hostv buffering part fuel x) (ngx_relay lim hostv buffering part fuel x).
Proof.
  induction fuel as [|f IH]; intros x; [exists 0; reflexivity|].
  cbn [ngx_relay_close ngx_relay].
  destruct (ngx_req lim x) as [m t v fs b r c| |]; try (exists 0; reflexivity).
  destruct (ngx_fwd_ok hostv m t fs); [|exists 0; reflexivity].
  destruct (c || early m t).
  - exists 1. reflexivity.
  - destruct (IH r) as [k Hk]. exists (S k). cbn [firstn]. rewrite Hk. reflexivity.
Qed.

Lemma is_prefix_Forall {X} (P : X -> Prop) (a b : list X) : is_prefix a b -> Forall P b -> Forall P a.
Proof.
  intros [k ->] H. revert k. induction H as [|y l Hy _ IH]; intros [|k]; cbn; constructor; auto.
Qed.

Lemma is_prefix_map {X Y} (f : X -> Y) (a b : list X) : is_prefix a b -> is_prefix (map f a) (map f b).
Proof. intros [k ->]. exists k. symmetry. apply firstn_map. Qed.

Corollary ngx_relay_close_front lim early hostv buffering part fuel x :
  (forall b, concat (part b) = b) -> Forall ngx_front (ngx_relay_close lim early hostv buffering part fuel x).
Proof.
  intros Hp. eapply is_prefix_Forall; [apply ngx_relay_close_prefix|]. apply ngx_relay_front, Hp.
Qed.

Corollary ngx_relay_close_relay lim early hostv buffering part fuel x :
  Relay (fun v => v) (be_stream (be_ngx lim) fuel x)
        (map qw_view (ngx_relay_close lim early hostv buffering part fuel x)).
Proof.
  apply prefix_relay. eapply is_prefix_trans; [apply is_prefix_map, ngx_relay_close_prefix|].
  apply ngx_relay_prefix.
Qed.

(** Against nginx's closing reader: nothing is forwarded after a request
    nginx closes on. *)
Theorem ngx_relay_close_mr lim early hostv buffering part fuel : forall x,
  is_prefix (map qw_view (ngx_relay_close lim early hostv buffering part fuel x))
            (mstream (NgxNgx.ngx_mr lim early) fuel x).
Proof.
  induction fuel as [|f IH]; intros x; [exists 0; reflexivity|].
  cbn [ngx_relay_close mstream]. unfold NgxNgx.ngx_mr at 1.
  destruct (ngx_req lim x) as [m t v fs b r c| |]; try (exists 0; reflexivity).
  destruct (ngx_fwd_ok hostv m t fs); [|exists 0; reflexivity].
  cbn [map]. rewrite ngx_fwd_view. destruct (c || early m t).
  - exists 1. reflexivity.
  - destruct (IH r) as [k Hk]. exists (S k). cbn [firstn]. rewrite Hk. reflexivity.
Qed.

Corollary ngx_relay_close_relay_mr lim early hostv buffering part fuel x :
  Relay (fun v => v) (mstream (NgxNgx.ngx_mr lim early) fuel x)
        (map qw_view (ngx_relay_close lim early hostv buffering part fuel x)).
Proof. apply prefix_relay, ngx_relay_close_mr. Qed.

(** ** The chains, with the lifecycle *)

Lemma chain_of_prefix be lim fuel ws1 ws2 :
  Forall qw_ok ws1 -> Forall ngx_front ws2 ->
  is_prefix (map qw_view ws2) (be_stream (be_ngx lim) fuel (qstream ws1)) ->
  (forall ws, Forall ngx_front ws -> exists k, k <= length ws /\ be_stream be fuel (qstream_sp ws) = map qw_view (firstn k ws)) ->
  prefix_by eq (be_stream be fuel (qstream_sp ws2)) (map qw_view ws1).
Proof.
  intros Hok Hf Hp Hback. apply is_prefix_prefix_by.
  destruct (Hback ws2 Hf) as (k & _ & E2). rewrite E2.
  apply (is_prefix_trans _ (map qw_view ws2)); [exists k; rewrite firstn_map; reflexivity|].
  apply (is_prefix_trans _ _ _ Hp).
  apply ex_firstn_prefix. destruct (pair_ngx_backend lim fuel ws1 Hok) as (k' & Hk' & E). eauto.
Qed.

Theorem ngx_hap_chain_relay_close lim early hostv buffering part fuel ws1 :
  Forall qw_ok ws1 -> (forall b, concat (part b) = b) ->
  prefix_by eq (be_stream be_hap fuel (qstream_sp (ngx_relay_close lim early hostv buffering part fuel (qstream ws1))))
    (map qw_view ws1).
Proof.
  intros H Hp. apply (chain_of_prefix be_hap lim); [exact H|apply ngx_relay_close_front, Hp| |].
  - eapply is_prefix_trans; [apply is_prefix_map, ngx_relay_close_prefix|apply ngx_relay_prefix].
  - intros ws. apply pair_ngx_hap_sp.
Qed.

Theorem ngx_rfc_chain_relay_close q lim early hostv buffering part fuel ws1 :
  Forall qw_ok ws1 -> (forall b, concat (part b) = b) ->
  prefix_by eq (be_stream (be_spec q) fuel (qstream_sp (ngx_relay_close lim early hostv buffering part fuel (qstream ws1))))
    (map qw_view ws1).
Proof.
  intros H Hp. apply (chain_of_prefix (be_spec q) lim); [exact H|apply ngx_relay_close_front, Hp| |].
  - eapply is_prefix_trans; [apply is_prefix_map, ngx_relay_close_prefix|apply ngx_relay_prefix].
  - intros ws. apply pair_ngx_rfc_sp.
Qed.

(** ** The close flag cuts the relay *)

Import String.StringSyntax.
Local Open Scope string_scope.

Definition b2 (s : String.string) : bytes := String.list_byte_of_string s.

Definition w_close : qwrite :=
  mkQw hex (b2 "GET") (b2 "/") [(b2 "Host", b2 "a"); (b2 "Connection", b2 "close")] QLen [].
Definition w_next : qwrite :=
  mkQw hex (b2 "GET") (b2 "/n") [(b2 "Host", b2 "a")] QLen [].

Definition never (_ _ : bytes) : bool := false.

Theorem ngx_relay_close_stops :
  Forall qw_ok [w_close; w_next] /\
  length (ngx_relay 1000 (b2 "b") true (fun d => [d]) 3 (qstream [w_close; w_next])) = 2 /\
  length (ngx_relay_close 1000 never (b2 "b") true (fun d => [d]) 3 (qstream [w_close; w_next])) = 1.
Proof.
  split; [|split; vm_compute; reflexivity].
  assert (K : forall w, w = w_close \/ w = w_next -> qw_ok w).
  { intros w [-> | ->]; (split; [apply hex_hx_ok|split; [vm_compute; reflexivity|]]);
      cbn [qfr_ok qw_fs qw_fr qw_body]; vm_compute; split; reflexivity. }
  constructor; [apply K; auto|constructor; [apply K; auto|constructor]].
Qed.
