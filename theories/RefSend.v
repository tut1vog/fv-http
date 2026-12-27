(** The request actually sent, including optional OPTIONS content,
    Expect and Upgrade. The plain serialization used by ClientReq
    cannot carry transfer codings or trailers. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Abnf Server Proxy Origin Conditional Cache ClientReq
  SenderRules HFClient HFResource HFTargetUri HFProxy HFRequestFields
  HFField HFTrailer HFSend HFAccess RefClient RefServer RefFields RefOutbound.
Import ListNotations String.StringSyntax.

Theorem outbound_trailers m t h b chunk expect up :
  let q := cli_req m t h b chunk expect up in
  TrailerGen Should ref_defs chunk (fun _ => false) (req_fields q) (req_trailers q).
Proof.
  intros q. unfold q,cli_req,extras,cli_frame. destruct chunk.
  - apply ref_announcement.
    + apply lines_ok_iff. destruct expect,up,(option_type m b); vm_compute; reflexivity.
    + destruct expect,up,(option_type m b); left; reflexivity.
  - apply no_trailers,lines_ok_iff. destruct expect,up,(option_type m b),
      (is_nil_list (ua_cl m b)); vm_compute; reflexivity.
Qed.

(** The peer capability is an explicit premise of --chunk. The CLI
    buffers b, so ahead=true there. Only an application that actually
    lacks the length at header time can claim the stronger level. *)
Theorem chunk_length m t h b expect up ahead :
  let fs := req_fields (cli_req m t h b true expect up) in
  ReqFraming Should true ahead fs <-> ahead = false.
Proof.
  intros fs. split.
  - intros F. destruct ahead; [|reflexivity].
    exfalso. apply (qf_length _ _ _ _ F I eq_refl).
    unfold fs,cli_req,extras. destruct expect,up,(option_type m b); reflexivity.
  - intros ->. destruct (cli_framing m t h b true expect up) as [A B C D _].
    constructor; auto. discriminate.
Qed.

(** All other named header values agree with the plain request. *)
Lemma common_field m t h b chunk expect up n :
  n <> s_content_length -> n <> s_transfer_encoding -> n <> s_trailer ->
  field_values n (req_fields (cli_req m t h b chunk expect up)) =
  field_values n (req_fields (cli_req m t h b false expect up)).
Proof.
  intros L T R. destruct chunk; [|reflexivity].
  change (field_values n (((s_host,cli_host m t h) :: extras m b expect up) ++ cli_frame m b true) =
    field_values n (((s_host,cli_host m t h) :: extras m b expect up) ++ cli_frame m b false)).
  rewrite !H1Ser.field_values_app. f_equal.
  assert (E : forall x, n <> x -> bytes_eqb x n = false).
  { intros x N. destruct (bytes_eqb x n) eqn:A; [apply bytes_eqb_eq in A; congruence|auto]. }
  unfold cli_frame,frame_fields. destruct (is_nil_list (ua_cl m b));
    unfold field_values; cbn [filter fst];
    change (lower s_content_length) with s_content_length;
    change (lower s_transfer_encoding) with s_transfer_encoding;
    change (lower (String.list_byte_of_string "trailer")) with s_trailer;
    rewrite (E _ T), (E _ R), ?(E _ L); reflexivity.
Qed.

(** ClientReq obligations apart from the representation of the body.
    TE is absent. A request advertising Upgrade names it in Connection. *)
Record RequestChecks (q : request) : Prop := {
  co_fields : forallb field_ok (req_fields q) = true;
  co_host : host_ok 1 (req_fields q) = true;
  co_absolute : forall a, uri_authority (req_target q) = Some a ->
    field_values s_host (req_fields q) = [a];
  co_te : field_values s_te_n (req_fields q) = [];
  co_upgrade : field_values s_upgrade (req_fields q) <> [] ->
    In s_upgrade (conn_options (req_fields q));
  co_trace : req_method q = s_TRACE -> req_body q = [];
  co_connect : req_method q = s_CONNECT -> req_body q = [];
  co_expect : expects q = true -> req_body q <> [];
  co_lists : sender_lists_ok (req_fields q) = true;
  co_range : if_range_ok (req_fields q) = true;
  co_content : ContentOk Should cli_user q;
  co_sensitive : TraceOk cli_user q;
  co_options : OptionsOk q;
  co_max : MaxForwardsOk q
}.

Lemma wire_checks m t h b chunk expect up :
  HFClient.ClientReq Should cli_user (cli_req m t h b false expect up) ->
  RequestChecks (cli_req m t h b chunk expect up).
Proof.
  intros (O & C & S & P & M).
  pose proof (client_ok_ser _ O) as A. unfold ser_ok in A. rewrite !andb_true_iff in A.
  destruct A as [[[[[[_ F] H] _] _] _] K].
  pose proof O as V. unfold client_ok in V. cbv zeta in V. rewrite !andb_true_iff in V.
  destruct V as [[[[ _ U] T] E] [[_ L] R]].
  constructor.
  - cbn [cli_req req_fields] in F |- *. cbn [forallb] in F |- *.
    rewrite forallb_app, !andb_true_iff in F |- *. destruct F as [F [G B]].
    split; [exact F|]. split; [exact G|].
    destruct chunk; [reflexivity|exact B].
  - unfold host_ok. rewrite common_field by discriminate. exact H.
  - intros a D. rewrite common_field by discriminate. exact (client_host_is_authority _ a O D).
  - unfold cli_req,extras,cli_frame. destruct chunk,expect,up,(option_type m b),
      (is_nil_list (ua_cl m b)); reflexivity.
  - unfold conn_options. rewrite !(common_field m t h b chunk expect up) by discriminate.
    intros N. apply orb_true_iff in U as [U|U]; [apply is_nil_list_true in U; contradiction|].
    apply HFStatus.mem_In. exact U.
  - cbn [cli_req req_method req_body] in T |- *. intros ->. destruct b; [reflexivity|discriminate T].
  - cbn [cli_req req_method req_body] in K |- *. intros ->. destruct b; [reflexivity|discriminate K].
  - unfold expects,elems_lower. rewrite common_field by discriminate.
    intros J N. unfold elems_lower in E. rewrite J in E.
    change (b = []) in N. subst b. discriminate E.
  - unfold cli_req,extras,cli_frame. destruct chunk,expect,up,(option_type m b),
      (is_nil_list (ua_cl m b)); reflexivity.
  - unfold if_range_ok. rewrite !(common_field m t h b chunk expect up) by discriminate. exact R.
  - exact C.
  - intros _ f _. reflexivity.
  - unfold OptionsOk. rewrite common_field by discriminate. exact P.
  - unfold MaxForwardsOk. rewrite common_field by discriminate. exact M.
Qed.

(** The remaining RequestContext obligations for a user who supplies
    neither credentials nor a referring page or contact address. *)
Lemma silent_fields m t h b chunk expect up u :
  let q := cli_req m t h b chunk expect up in
  let a := about q u expect in
  FromOk (ac_mailbox a) Should (ac_sender a) q /\
  RefererOk Should (ac_source a) u (field_values s_referer (req_fields q)) /\
  (exists ts, TeSent ts (field_values s_te_n (req_fields q))) /\
  forall pl, pl = at_origin \/ pl = at_proxy -> field_values (pl_gives pl) (req_fields q) = [].
Proof.
  intros q a.
  assert (N : forall n, In n [s_from;s_referer;s_te_n;pl_gives at_origin;pl_gives at_proxy] ->
    field_values n (req_fields q) = []).
  { intros n [<-|[<-|[<-|[<-|[<-|[]]]]]]; unfold q; rewrite common_field by discriminate;
      unfold cli_req,extras,cli_frame; destruct expect,up,(option_type m b),
        (is_nil_list (ua_cl m b)); reflexivity. }
  split.
  - unfold FromOk. rewrite N by (left; reflexivity). split; [left; reflexivity|].
    split; [auto|discriminate].
  - rewrite (N s_referer), (N s_te_n) by (cbn; auto). split; [apply referer_silent|].
    split.
    + exists []. split; [exists []; split; constructor|split; [constructor|right; constructor]].
    + intros pl [->| ->]; apply N; cbn; auto 6.
Qed.

(** One witness for all the checks, on the decoded request recovered
    from the actual outgoing octets. No projection to fixed framing. *)
Theorem build_safe_send m t h b chunk expect up w n :
  build_safe m t h b chunk expect up = Some (w,n) ->
  let q := cli_req m t h b chunk expect up in
  check_q w = Some q /\ (exists c, ReqOctets strict w q c) /\
  RequestChecks q /\
  TrailerGen Should ref_defs chunk (fun _ => false) (req_fields q) (req_trailers q) /\
  ReqFraming (if chunk then Must else Should) chunk true (req_fields q) /\
  (chunk = true -> forall ahead, ReqFraming Should true ahead (req_fields q) <-> ahead = false) /\
  exists u, let a := about q u expect in
    target_of clear_conn q = Some u /\ HttpUri false u /\ TargetSaid a q /\
    WaitOk Should q (ac_waiting a) /\
    (exists es, ExpectSent es (field_values s_expect (req_fields q))) /\
    UserAgentOk Should (ac_silent a) (ac_ad a) (ac_need a) q /\
    FromOk (ac_mailbox a) Should (ac_sender a) q /\
    RefererOk Should (ac_source a) u (field_values s_referer (req_fields q)) /\
    (exists ts, TeSent ts (field_values s_te_n (req_fields q))) /\
    forall pl, pl = at_origin \/ pl = at_proxy -> field_values (pl_gives pl) (req_fields q) = [].
Proof.
  intros H q. destruct (build_safe_ok _ _ _ _ _ _ _ _ _ H)
    as (Q & O & _ & C & F & u & T & U & S & W & E & A).
  split; [exact Q|]. split; [exact O|]. split; [apply wire_checks; exact C|].
  split; [apply outbound_trailers|]. split; [exact F|]. split.
  - unfold q. intros -> ahead. apply chunk_length.
  - exists u. split; [exact T|]. split; [exact U|]. split; [exact S|].
    split; [exact W|]. split; [exact E|]. split; [exact A|]. apply silent_fields.
Qed.
