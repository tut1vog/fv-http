(** * IV62: the request's HTTP state, shared by the functions that handle it

    nginx's functions pass one [ngx_http_request_t] along.  The local
    relations of the connection model ([SpecHostCheck.HostP],
    [SpecHeadersIn.Lines], [SpecPrhCall.PrhP], the target and the
    keep-alive decision) each speak of a part of it.  This file says which
    fields they share and how one request goes through all of them.

    - [req]: the fields that two or more of the functions use, or that
      one leaves for the connection model, and nothing else of the C
      struct: the parser's fields of the request line ([rq_p], with the
      line [rq_line] that its pointers point into), [http_version],
      [headers_in.server.len], the header fields and [connection_type]
      ([rq_hin]), [content_length_n], [chunked], [keep_alive_n] and
      [r->keepalive];
    - [Fresh]: the values [ngx_http_alloc_request] and the zeroed
      allocation leave;
    - the stages, one relation each, over relations of single calls that
      are parameters.  A stage names the state before and the state
      after; what it leaves unchanged is part of what it says, and is what
      a contract of the C function has to give (e2e/StateMem.v, StateMem2.v,
      StateLink.v).  No
      stage names a decision;
    - [Rec q x]: the record of a call of
      [ngx_http_process_request_header] in the state [q]: every field is
      read from [q];
    - [Env x]: the environment's part of that call: a virtual server that
      is asked for is found, and [allow_connect] is off for a CONNECT;
    - [JRun s ls out]: one request, with the line [s] and the header
      lines [ls], through the stages: each stage starts in the state in
      which the one before ended.  [out] says where it was refused, or
      what it was accepted with.

    This file knows neither [NgxReq] nor the profile.  No axiom. *)
From Stdlib Require Import ZArith List Bool String.
From compcert.lib Require Import Integers.
From NginxFV Require SpecRequestLine SpecHeadersIn SpecHostCheck SpecPrhHeader SpecKeepalive.
Import ListNotations.
Local Open Scope Z_scope.

Module RL := NginxFV.SpecRequestLine.
Module S := NginxFV.SpecHeadersIn.
Module P := NginxFV.SpecPrhHeader.
Module K := NginxFV.SpecKeepalive.

(** ** The state *)

Record req : Type := mkReq {
  rq_line : list Z;      (* the bytes that [rq_p]'s pointers point into *)
  rq_p    : RL.st;       (* method and the pointers of the request line *)
  rq_ver  : Z;           (* http_version *)
  rq_srv  : Z;           (* headers_in.server.len *)
  rq_hin  : S.hst;       (* headers_in: the header fields, connection_type *)
  rq_cl   : Z;           (* headers_in.content_length_n *)
  rq_ch   : Z;           (* headers_in.chunked *)
  rq_ka   : Z;           (* headers_in.keep_alive_n *)
  rq_keep : Z            (* r->keepalive *)
}.

Definition rq_method (q : req) : Z := RL.s_method (rq_p q).

Definition with_line (q : req) (s : list Z) (m : RL.st) (ver : Z) : req :=
  mkReq s m ver (rq_srv q) (rq_hin q) (rq_cl q) (rq_ch q) (rq_ka q) (rq_keep q).
Definition with_srv (q : req) (n : Z) : req :=
  mkReq (rq_line q) (rq_p q) (rq_ver q) n (rq_hin q) (rq_cl q) (rq_ch q) (rq_ka q) (rq_keep q).
Definition with_hin (q : req) (h : S.hst) : req :=
  mkReq (rq_line q) (rq_p q) (rq_ver q) (rq_srv q) h (rq_cl q) (rq_ch q) (rq_ka q) (rq_keep q).
Definition with_prh (q : req) (o : P.prh_out) : req :=
  mkReq (rq_line q) (rq_p q) (rq_ver q) (rq_srv q) (rq_hin q)
    (P.out_content_length_n o) (P.out_chunked o) (P.out_keep_alive_n o) (rq_keep q).

(** [ngx_http_alloc_request]: the request is zeroed; [content_length_n]
    and [keep_alive_n] are set to -1. *)
Record Fresh (q : req) : Prop := mkFresh {
  fr_hin : rq_hin q = S.hst0;
  fr_srv : rq_srv q = 0;
  fr_cl : rq_cl q = -1;
  fr_ch : rq_ch q = 0;
  fr_ka : rq_ka q = -1;
  fr_keep : rq_keep q = 0 }.

(** ** The record of the header processing *)

Definition mem_bytes (b : list byte) : list Z := map Byte.unsigned b.
(** The value of the first line stored in a field. *)
Definition first (h : S.hst) (f : string) : option (list Z) := option_map snd (hd_error (S.slots h f)).

Record Rec (q : req) (x : P.prh_in) : Prop := mkRec {
  rc_srv : P.in_server_len x = rq_srv q;
  rc_host : P.in_has_host x = match S.slots (rq_hin q) "host"%string with [] => false | _ => true end;
  rc_ver : P.in_http_version x = rq_ver q;
  rc_cl : option_map mem_bytes (P.in_content_length x) = first (rq_hin q) "content_length"%string;
  rc_cl_n : P.in_content_length_n x = rq_cl q;
  rc_te : option_map mem_bytes (P.in_transfer_encoding x) = first (rq_hin q) "transfer_encoding"%string;
  rc_ch : P.in_chunked x = rq_ch q;
  rc_ctype : P.in_connection_type x = S.ctype (rq_hin q);
  rc_ka : option_map mem_bytes (P.in_keep_alive x) = first (rq_hin q) "keep_alive"%string;
  rc_ka_n : P.in_keep_alive_n x = rq_ka q;
  rc_method : P.in_method x = rq_method q }.

Definition Env (x : P.prh_in) : Prop :=
  (P.in_server_len x = 0 -> P.in_vs_ok x = true) /\
  (P.in_method x = P.NGX_HTTP_CONNECT -> P.in_allow_connect x = 0).

(** The fields that [ngx_http_handler] reads for the keep-alive decision. *)
Definition ka_of (q : req) : K.ka_in := K.mkKaIn (rq_method q) (S.ctype (rq_hin q)) (rq_ver q) (rq_keep q).

(** ** The stages *)

Inductive jout : Type :=
| RefHost                                    (* the Host check of the request line: 400 *)
| RefHand                                    (* a header handler: NGX_ERROR *)
| RefPrh (o : P.prh_out)                     (* the header processing: NGX_ERROR *)
| Acc09 (t : list Z)                          (* an HTTP/0.9 request: no header, no body *)
| Acc (q : req) (t : list Z) (o : P.prh_out) (closes : bool).

Section Stages.
  Variable V : list Z -> bool -> Prop.                 (* ngx_http_validate_host *)
  Variable Call : S.CallR.                             (* the header handlers *)
  Variable Disp : S.DispR.                             (* the table lookup *)
  Variable PCall : P.prh_in -> P.prh_out -> Prop.      (* ngx_http_process_request_header *)
  Variable TgtR : list Z -> list Z -> Prop.            (* the target's bytes, of a line *)
  Variable KR : K.ka_in -> Z -> Prop.                  (* ngx_http_handler *)

  (** The request line is parsed: the parser's fields and [http_version]. *)
  Definition LineStep (s : list Z) (q q' : req) : Prop :=
    exists ver, RL.r_rc (RL.parse s 0 RL.fresh) = RL.NGX_OK /\ RL.r_version (RL.parse s 0 RL.fresh) = Some ver /\
      q' = with_line q s (RL.r_st (RL.parse s 0 RL.fresh)) ver.

  (** The Host check, on the pointers and the bytes that the parser left;
      it may set [server]. *)
  Definition HostStep (q : req) (o : option req) : Prop :=
    exists b n, SpecHostCheck.HostP V (rq_line q) (rq_p q) b /\ o = if b then Some (with_srv q n) else None.

  (** The header lines, from the fields as they are; the Host handler may
      set [server]. *)
  Definition HeadStep (ls : list S.line) (q : req) (o : option req) : Prop :=
    exists o' n, S.Lines Call Disp ls (rq_hin q) o' /\ o = option_map (fun h => with_srv (with_hin q h) n) o'.

  Definition PrhStep (q : req) (o : P.prh_out) (q' : req) : Prop :=
    exists x, Rec q x /\ Env x /\ PCall x o /\ q' = with_prh q o.

  Inductive JRun (s : list Z) (ls : list S.line) : jout -> Prop :=
  | JHost q0 q1 : Fresh q0 -> LineStep s q0 q1 -> HostStep q1 None -> JRun s ls RefHost
  | JAcc09 q0 q1 q2 t : Fresh q0 -> LineStep s q0 q1 -> rq_ver q1 < 1000 -> HostStep q1 (Some q2) -> TgtR (rq_line q2) t ->
      JRun s ls (Acc09 t)
  | JHand q0 q1 q2 : Fresh q0 -> LineStep s q0 q1 -> 1000 <= rq_ver q1 -> HostStep q1 (Some q2) ->
      HeadStep ls q2 None -> JRun s ls RefHand
  | JPrh q0 q1 q2 q3 o q4 : Fresh q0 -> LineStep s q0 q1 -> 1000 <= rq_ver q1 -> HostStep q1 (Some q2) ->
      HeadStep ls q2 (Some q3) -> PrhStep q3 o q4 -> P.out_ret o <> P.NGX_OK -> JRun s ls (RefPrh o)
  | JAcc q0 q1 q2 q3 o q4 t k : Fresh q0 -> LineStep s q0 q1 -> 1000 <= rq_ver q1 -> HostStep q1 (Some q2) ->
      HeadStep ls q2 (Some q3) -> PrhStep q3 o q4 -> P.out_ret o = P.NGX_OK -> TgtR (rq_line q4) t -> KR (ka_of q4) k ->
      JRun s ls (Acc q4 t o (k =? 0)).
End Stages.
