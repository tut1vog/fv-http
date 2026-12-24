(** * IV228: the parser's fields of a new request give the loop's invariant

    [Verif_process_line_hand.line_inv_init] has a premise on the parser's
    fields of [*r]: they are those of [fresh].  Here that premise is
    replaced by the record of a new request,
    [SpecRequestInit.new_request], which the unit
    ngx_http_create_request-proof proves of every request that the C
    function returns ([CreateRun.init_model]).  The two units have their
    own struct definitions, so the record is what they share.

    - [LineInit i P]: the fields [P] hold what the record [i] says;
    - [fresh_fields]: at [new_request] they are the fields of [fresh];
    - [line_inv_new]: hence [line_inv] at the start of a request, at any
      offset [p0].  What is left to assume is about the buffer, the
      connection and the event, not about the parser's fields. *)

From Stdlib Require Import String.
Require Import VST.floyd.proofauto.
Require Import NginxFV.ngx_http_process_request_line.
Require Import NginxFV.SpecRequestLine.
Require Import NginxFV.SpecProcessLine.
Require Import NginxFV.Verif_process_line_defs.
Require Import NginxFV.Verif_process_line_hand.
From NginxFV Require SpecRequestInit.

Module SI := NginxFV.SpecRequestInit.
Local Open Scope Z_scope.

(** A pointer that the record does not name is NULL. *)
Definition ptr_ok (i : SI.req_init) (f : string) (v : val) : Prop := ~ In f (SI.ri_set i) -> v = nullval.

Record LineInit (i : SI.req_init) (P : pf) : Prop := mkLineInit {
  li_method : p_method P = vl (SI.ri_method i);
  li_ver : p_ver P = vl (SI.ri_version i);
  li_state : p_state P = vl (SI.ri_state i);
  li_cx : p_cx P = vi (SI.ri_complex i);
  li_qu : p_qu P = vi (SI.ri_quoted i);
  li_pl : p_pl P = vi (SI.ri_plus i);
  li_em : p_em P = vi (SI.ri_empty i);
  li_minor : p_minor P = vi (SI.ri_minor i);
  li_major : p_major P = vi (SI.ri_major i);
  li_hp : ptr_ok i "http_protocol.data" (p_hp P);
  li_us : ptr_ok i "uri_start" (p_us P);
  li_ue : ptr_ok i "uri_end" (p_ue P);
  li_ux : ptr_ok i "uri_ext" (p_ux P);
  li_as : ptr_ok i "args_start" (p_as P);
  li_rs : ptr_ok i "request_start" (p_rs P);
  li_re : ptr_ok i "request_end" (p_re P);
  li_me : ptr_ok i "method_end" (p_me P);
  li_ss : ptr_ok i "schema_start" (p_ss P);
  li_se : ptr_ok i "schema_end" (p_se P);
  li_hs : ptr_ok i "host_start" (p_hs P);
  li_he : ptr_ok i "host_end" (p_he P) }.

Lemma fresh_fields P b : LineInit SI.new_request P -> P = pf_rep P b (vl 0) (p_ver P) fresh.
Proof.
  intros [M V St C1 C2 C3 C4 Mi Ma P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12].
  unfold ptr_ok in *. cbn [SI.ri_set SI.new_request In] in *.
  specialize (P1 (fun x => x)). specialize (P2 (fun x => x)). specialize (P3 (fun x => x)). specialize (P4 (fun x => x)).
  specialize (P5 (fun x => x)). specialize (P6 (fun x => x)). specialize (P7 (fun x => x)). specialize (P8 (fun x => x)).
  specialize (P9 (fun x => x)). specialize (P10 (fun x => x)). specialize (P11 (fun x => x)). specialize (P12 (fun x => x)).
  destruct P. cbn in *. subst. reflexivity.
Qed.

Theorem line_inv_new S s p0 :
  LineInit SI.new_request (x_P S) ->
  pre_buffer S -> 0 < x_cap S -> Zlength s = q_last (x_q S) ->
  sublist 0 (Zlength s) (q_cts (x_q S)) = map Vubyte s -> q_pos (x_q S) = p0 ->
  flag (q_err (x_q S)) -> flag (q_rdy (x_q S)) -> flag (q_ts (x_q S)) ->
  (exists sl sd, l_srv (x_L S) = (vl sl, sd)) ->
  line_inv S s p0 PNull fresh (x_P S).
Proof.
  intros LI Pb Hc Hl Hs Hp F1 F2 F3 Hv.
  apply line_inv_init; try assumption.
  - exact (fresh_fields (x_P S) (x_st S) LI).
  - exact (li_cx _ _ LI).
  - exact (li_qu _ _ LI).
  - exact (li_pl _ _ LI).
  - exact (li_em _ _ LI).
Qed.
