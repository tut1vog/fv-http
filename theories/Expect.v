(** * HTTP/1.1 early responses and Expect: 100-continue on one connection

    [EarlyResponse.v] has the early final response on the HTTP/2 and
    HTTP/3 stream state machines.  On an HTTP/1.1 connection the same
    event touches framing, because the content that was not waited for
    is still on the connection.  Two hops are involved and each has one
    RFC-conforming choice and one deviation.

    - *The back end answers before reading the content* (a 417, 401,
      redirect or error to an [Expect: 100-continue] request, or any
      early answer).  RFC 9110 §10.1.1 and RFC 9112 §9.6: it either
      closes the connection or goes on reading (and discarding) the
      content.  [be_eclose] is the first, [be_spec] already is the
      second; [pair_ngx_eclose] and [pair_ngx_rfc]: neither desyncs.
      The deviation -- answer and read the next request where the head
      ended -- is [BodyDev.cl0_paths]; [early_skip_smuggles] computes it.
    - *The front end stops sending the content* (it saw a final response
      to an Expect request, RFC 9112 §9.5: a client that sees an error
      response stops sending content).  The request it wrote is then a
      strict prefix of a forwarded request, and the connection has to be
      closed.  [abort_then_close]: if it is, the back end reads a prefix
      of what the front end forwarded.  [abort_then_reuse_desyncs]: if
      the front end reuses the connection, the back end reads the next
      forwarded request as the aborted one's content (the Expect-based
      0.CL shape). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete
  Prefix Main Stream Ambiguity NgxReq H1Ser FwdSer ReqFwd Pair Kettle ReqFwdDev BodyDev.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The back end answers early *)

(** Faithful, or stops: the back end reads the forwarded request exactly
    and then either goes on at the boundary or closes the connection. *)
Definition faithful_close_on (P : qwrite -> Prop) (be : backend) : Prop :=
  be [] = None /\
  forall w y, P w ->
    match be (qw_bytes w ++ y) with
    | Some (m, t, b, r) => m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ (r = y \/ r = [])
    | None => True
    end.

Lemma faithful_close_wider P be : faithful_on P be -> faithful_close_on P be.
Proof.
  intros [Hn Hf]. split; [exact Hn|]. intros w y Hw. specialize (Hf w y Hw).
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|]; [|exact I].
  destruct Hf as (H1 & H2 & H3 & H4). auto.
Qed.

Theorem be_stream_prefix_close (P : qwrite -> Prop) be fuel : forall ws,
  faithful_close_on P be -> Forall P ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  induction fuel as [|fuel IH]; intros ws [Hnil Hf] Hok.
  - exists 0. split; [lia|reflexivity].
  - destruct ws as [|w ws].
    + exists 0. split; [lia|]. cbn [qstream flat_map be_stream]. rewrite Hnil. reflexivity.
    + inversion Hok as [|? ? Hw Hws]; subst.
      cbn [qstream flat_map be_stream].
      pose proof (Hf w (qstream ws) Hw) as Hstep. unfold qstream in *.
      destruct (be (qw_bytes w ++ flat_map qw_bytes ws)) as [[[[m t] b] r]|] eqn:E.
      * destruct Hstep as (-> & -> & -> & [->| ->]).
        -- destruct (IH ws (conj Hnil Hf) Hws) as (k & Hk & Hrec).
           exists (S k). split; [cbn; lia|]. cbn [firstn map]. unfold qw_view. rewrite Hrec. reflexivity.
        -- exists 1. split; [cbn; lia|]. cbn [firstn map]. unfold qw_view.
           destruct fuel; cbn [be_stream]; [reflexivity|]. rewrite Hnil. reflexivity.
      * exists 0. split; [lia|reflexivity].
Qed.

(** Answer the requests [early] picks before reading their content, and
    close the connection. *)
Definition be_eclose (early : bytes -> bytes -> bool) (q : Profile) : backend := fun x =>
  match be_spec q x with
  | Some (m, t, b, r) => if early m t then Some (m, t, b, []) else Some (m, t, b, r)
  | None => None
  end.

Lemma faithful_eclose early q : faithful_close_on qw_ok_ctl (be_eclose early q).
Proof.
  destruct (faithful_ctl_spec q) as [Hn Hf]. split.
  - unfold be_eclose. rewrite Hn. reflexivity.
  - intros w y Hw. specialize (Hf w y Hw). unfold be_eclose.
    destruct (be_spec q (qw_bytes w ++ y)) as [[[[m t] b] r]|]; [|exact I].
    destruct Hf as (-> & -> & -> & ->). destruct (early (qw_m w) (qw_t w)); auto.
Qed.

Theorem pair_ngx_eclose early q fuel ws :
  Forall ngx_front_ctl ws ->
  exists k, k <= length ws /\ be_stream (be_eclose early q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_close qw_ok_ctl); [apply faithful_eclose|].
  eapply Forall_impl; [|exact H]. exact ngx_front_ctl_ok.
Qed.

(** Answer early and read (discard) the content: the reading is the RFC
    one, so [ReqFwdDev.pair_dev_ngx_rfc] is this case. *)
Theorem pair_ngx_rfc q fuel ws :
  Forall ngx_front_ctl ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_dev_ngx_rfc. Qed.

(** Answer early and read the next request where the head ended: the
    CL.0 deviation, restricted to the targets answered early. *)
Definition early_x (t : bytes) : bool := bytes_eqb t (s2b "/x").

Theorem early_skip_smuggles :
  be_stream (be_xspec (cl0_paths early_x) strict) 3 w_cl =
    [(s2b "POST", s2b "/x", []); (s2b "GET", s2b "/evil", [])] /\
  be_stream (be_spec strict) 3 w_cl = [(s2b "POST", s2b "/x", w_prefix)].
Proof. split; vm_compute; reflexivity. Qed.

(** ** The front end stops sending the content *)

(** Whatever the front end wrote last is a strict prefix of a forwarded
    request; an RFC back end does not accept it. *)
Lemma spec_strict_prefix_none q w a s :
  qw_ok_ctl w -> qw_bytes w = a ++ s -> s <> [] -> be_spec q a = None.
Proof.
  intros Hw Ha Hs. unfold be_spec.
  destruct (spec q a) as [r rest c| |] eqn:E; try reflexivity.
  exfalso. apply (spec_prefix_accept q a s) in E.
  destruct (faithful_ctl_spec q) as [_ Hf]. specialize (Hf w [] Hw).
  unfold be_spec in Hf. rewrite app_nil_r, Ha, E in Hf.
  destruct Hf as (_ & _ & _ & Hr). apply (f_equal (@length _)) in Hr.
  rewrite length_app in Hr. destruct s; [congruence|cbn in Hr; lia].
Qed.

(** The front end aborts the last request it forwarded and closes the
    connection: the back end reads a prefix of the complete requests. *)
Theorem abort_then_close q fuel : forall ws w a s,
  Forall qw_ok_ctl ws -> qw_ok_ctl w -> qw_bytes w = a ++ s -> s <> [] ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws ++ a) = map qw_view (firstn k ws).
Proof.
  induction fuel as [|fuel IH]; intros ws w a s Hws Hw Ha Hs.
  - exists 0. split; [lia|reflexivity].
  - destruct ws as [|w1 ws].
    + exists 0. split; [lia|]. cbn [qstream flat_map app be_stream].
      rewrite (spec_strict_prefix_none q w a s Hw Ha Hs). reflexivity.
    + inversion Hws as [|? ? Hw1 Hws']; subst.
      destruct (faithful_ctl_spec q) as [_ Hf].
      cbn [qstream flat_map]. rewrite <- app_assoc. cbn [be_stream].
      pose proof (Hf w1 (flat_map qw_bytes ws ++ a) Hw1) as Hstep.
      destruct (be_spec q (qw_bytes w1 ++ flat_map qw_bytes ws ++ a)) as [[[[m t] b] r]|] eqn:E.
      * destruct Hstep as (-> & -> & -> & ->).
        destruct (IH ws w a s Hws' Hw Ha Hs) as (k & Hk & Hrec).
        exists (S k). split; [cbn; lia|]. cbn [firstn map]. unfold qw_view.
        unfold qstream in Hrec. rewrite Hrec. reflexivity.
      * exists 0. split; [lia|reflexivity].
Qed.

(** The front end aborts and reuses the connection.  It sent the head of
    an Expect POST, saw a final response, did not send the content, and
    forwarded the next request ([GET /evil], [w_prefix]) on the same
    connection.  The RFC back end reads that request as the POST's
    content: it never sees a [GET /evil], and the front end will take
    the POST's response as the GET's. *)
Definition w_expect_head : bytes :=
  req_of ["POST /x HTTP/1.1"; "Host: a"; "Expect: 100-continue"; "Content-Length: 31"] [].

Theorem abort_then_reuse_desyncs :
  be_stream (be_spec strict) 3 (w_expect_head ++ w_prefix) = [(s2b "POST", s2b "/x", w_prefix)] /\
  be_stream (be_spec strict) 3 w_prefix = [(s2b "GET", s2b "/evil", [])].
Proof. split; vm_compute; reflexivity. Qed.
