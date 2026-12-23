(** * TD-Σ v0.6 (TD-L2-I): the CL.0 explanation, premise by premise

    The first complete L2 report ([docs/td-sigma-v0.6.md]) takes one
    published claim of the CL.0 family: the front end frames a request by
    Content-Length and forwards the content, the back end ignores the
    Content-Length, and the content becomes the start of the next request;
    the request itself is valid.  [Kettle] and [BodyDev] already state the
    family on Kettle's payload with a back end that skips the content of
    every request ([BodyDev.cl0_all]).  This file states what the
    explanation needs and no more:

    - [kw]: the request nginx forwards for the payload [Kettle.w_cl], as
      [BodyDev.cl0_backend_smuggles] builds it;  [kw_front]: it is one of
      [Pair.ngx_front];
    - [cl0_iff_skip]: on the bytes of [kw], a back end with any body
      deviation [d] reads two requests, the second being the payload's
      prefix, exactly when [d] skips the content of this one method and
      target; otherwise it reads the one request with its content.  So
      the over-approximation [cl0_all] is not needed: the premise is that
      the back end ignores the Content-Length of this request, which is
      what the published claim says;
    - [cl0_iff_skip_sp]: the same on the bytes with "name: value" field
      lines ([ReqFwdSp.qstream_sp]), the form nginx's C code writes
      ([BridgeProxyRequest.create_request_bridge]);
    - [w_cl_valid], [kw_valid_sp]: the client's request and the forwarded
      request are each one strict request, its content the prefix: the
      claim's "the request itself is valid", on both hops.

    Nothing here is about a deployment: the payload is one fixed string,
    the connection carries one forwarded request, and the back end reads
    with [strict]. *)

From Stdlib Require Import List Bool.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Main FwdSer NgxReq ReqFwd ReqFwdDev Pair ReqFwdSp Kettle BodyDev.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The forwarded request *)

Definition kw : qwrite :=
  match ngx_req lim0 w_cl with
  | NAccept m t _ fs b _ _ => ngx_fwd ph true one_chunk m t fs false b
  | _ => mkQw (fun _ => []) [] [] [] QLen []
  end.

Theorem kw_front : ngx_front kw /\ qw_view kw = (s2b "POST", s2b "/x", w_prefix).
Proof.
  unfold kw. destruct (ngx_req lim0 w_cl) as [m t v fs b r c| |] eqn:E;
    [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  split.
  - exists ph, true, one_chunk, m, t, fs, false, b. split; [reflexivity|]. split.
    + vm_compute in E. injection E as <- <- <- <- <- <- <-. vm_compute. reflexivity.
    + cbn. discriminate.
  - vm_compute in E. injection E as <- <- <- <- <- <- <-. vm_compute. reflexivity.
Qed.

(** ** The back end's reading depends on one bit *)

Definition two : list (bytes * bytes * bytes) :=
  [(s2b "POST", s2b "/x", []); (s2b "GET", s2b "/evil", [])].
Definition one : list (bytes * bytes * bytes) := [(s2b "POST", s2b "/x", w_prefix)].

(** The reading of any byte string that [strict] reads as the POST with
    the prefix as content and nothing after it. *)
Lemma reads_post x d r c :
  spec strict x = OAccept r [] c -> req_method r = s2b "POST" -> req_target r = s2b "/x" ->
  req_body r = w_prefix -> field_values s_transfer_encoding (req_fields r) = [] ->
  be_stream (be_xspec d strict) 3 x = if bd_skip d (s2b "POST") (s2b "/x") then two else one.
Proof.
  intros E Hm Ht Hb Hte.
  assert (E0 : spec strict [] = ONeedMore) by (vm_compute; reflexivity).
  destruct (spec strict w_prefix) as [r2 rest2 c2| |] eqn:E2; [|vm_compute in E2; discriminate E2|vm_compute in E2; discriminate E2].
  assert (H2 : req_method r2 = s2b "GET" /\ req_target r2 = s2b "/evil" /\ req_body r2 = [] /\ rest2 = [])
    by (vm_compute in E2; injection E2 as <- <- <-; repeat split).
  destruct H2 as (Hm2 & Ht2 & Hb2 & Hr2).
  cbn [be_stream]. unfold be_xspec at 1. rewrite E. unfold skips at 1. rewrite Hm, Ht, Hte.
  replace (negb (bytes_eqb (s2b "POST") s_CONNECT)) with true by (vm_compute; reflexivity).
  cbn [is_nil_list]. rewrite !andb_true_r.
  destruct (bd_skip d (s2b "POST") (s2b "/x")).
  - rewrite Hb, app_nil_r. cbn [be_stream]. unfold be_xspec at 1. rewrite E2, Hm2, Ht2, Hb2, Hr2.
    cbn [app]. destruct (skips d _ _ _); cbn [be_stream]; unfold be_xspec; rewrite E0; reflexivity.
  - rewrite Hb. cbn [be_stream]. unfold be_xspec. rewrite E0. reflexivity.
Qed.

Theorem cl0_iff_skip d :
  be_stream (be_xspec d strict) 3 (qstream [kw]) =
    if bd_skip d (s2b "POST") (s2b "/x") then two else one.
Proof.
  destruct (spec strict (qstream [kw])) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  assert (rest = []) as -> by (vm_compute in E; injection E; intros; subst; reflexivity).
  apply (reads_post _ d r c E); vm_compute in E; injection E; intros; subst; vm_compute; reflexivity.
Qed.

Theorem cl0_iff_skip_sp d :
  be_stream (be_xspec d strict) 3 (qstream_sp [kw]) =
    if bd_skip d (s2b "POST") (s2b "/x") then two else one.
Proof.
  destruct (spec strict (qstream_sp [kw])) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  assert (rest = []) as -> by (vm_compute in E; injection E; intros; subst; reflexivity).
  apply (reads_post _ d r c E); vm_compute in E; injection E; intros; subst; vm_compute; reflexivity.
Qed.

(** ** Both hops see a valid request *)

Theorem w_cl_valid : exists r c, Req strict w_cl r [] c /\ req_body r = w_prefix.
Proof.
  destruct (spec strict w_cl) as [r rest c|s|] eqn:E; try (vm_compute in E; discriminate).
  pose proof (spec_accept _ _ _ _ _ E) as HR.
  vm_compute in E. injection E as <- <- <-.
  eexists; eexists; split; [exact HR|vm_compute; reflexivity].
Qed.

Theorem kw_valid_sp : be_stream (be_spec strict) 3 (qstream_sp [kw]) = one.
Proof. vm_compute. reflexivity. Qed.

(** ** Ignoring the Content-Length is reading it as zero

    The claim's own gloss: a back end that skips the content of this
    request reads the payload as it reads the same bytes with
    Content-Length: 0 ([Kettle.w_cl0]). *)

Theorem skip_is_cl0 d : bd_skip d (s2b "POST") (s2b "/x") = true ->
  be_xspec d strict w_cl = be_spec strict w_cl0.
Proof.
  intros H. destruct d as [f]. cbn [bd_skip] in H.
  replace (be_spec strict w_cl0) with (Some (s2b "POST", s2b "/x", @nil byte, w_prefix)) by (vm_compute; reflexivity).
  unfold be_xspec. destruct (spec strict w_cl) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  assert (Hr : req_method r = s2b "POST" /\ req_target r = s2b "/x" /\ req_body r = w_prefix /\ rest = [] /\
               field_values s_transfer_encoding (req_fields r) = [])
    by (vm_compute in E; injection E; intros; subst; vm_compute; repeat split).
  destruct Hr as (Hm & Ht & Hb & -> & Hte).
  unfold skips. cbn [bd_skip]. rewrite Hm, Ht, Hte, H, Hb.
  replace (negb (bytes_eqb (s2b "POST") s_CONNECT)) with true by (vm_compute; reflexivity).
  reflexivity.
Qed.
