(** * The request as ngx_http_process_request_header and
    ngx_http_set_virtual_server see it

    The two verified copies are separate programs: c/ngx_http_vserver.c
    declares [struct ngx_http_request_s] with the four fields
    {connection, srv_conf, loc_conf, http_connection};
    c/ngx_http_process_request_header.c declares it with those four first,
    then {headers_in, method, http_version}.  Their other shared structs
    (ngx_str_t, ngx_log_t, ngx_connection_t, ngx_module_t) are member for
    member the same ([CCE] below).  [req4_split] shows that the first four
    fields are the same memory in both layouts. *)

Require Import VST.floyd.proofauto.
From NginxFV Require ngx_http_vserver VsHash.
From NginxFV Require Import ngx_http_process_request_header.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(** From the layout of c/ngx_http_vserver.c to this one. *)
#[export] Instance CCE : change_composite_env VsHash.CompSpecs CompSpecs.
  make_cs_preserve VsHash.CompSpecs CompSpecs. Defined.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation tconn := (Tstruct _ngx_connection_s noattr).
Notation thc := (Tstruct _ngx_http_connection_s noattr).
Notation tstr := (Tstruct _ngx_str_s noattr).
Notation tlog := (Tstruct _ngx_log_s noattr).
Notation ttable := (Tstruct _ngx_table_elt_s noattr).
Notation theaders_in := (Tstruct _ngx_http_headers_in_s noattr).
Notation tcscf := (Tstruct _ngx_http_core_srv_conf_s noattr).
Notation tmod := (Tstruct _ngx_module_s noattr).

(** The first four fields as ngx_http_set_virtual_server's copy declares them. *)
Definition req4 (sh : share) (r : val) (c sc lc hc : val) : mpred :=
  @data_at VsHash.CompSpecs sh treq (c, (sc, (lc, hc))) r.

Lemma tptr_preserve t : cs_preserve_type VsHash.CompSpecs CompSpecs (@coeq _ _ CCE) (tptr t) = true.
Proof. reflexivity. Qed.

Lemma req4_local sh r c sc lc hc :
  req4 sh r c sc lc hc |-- !! @field_compatible VsHash.CompSpecs treq [] r.
Proof. unfold req4. entailer!. Qed.

Lemma req4_split sh r c sc lc hc :
  @field_compatible VsHash.CompSpecs treq [] r ->
  field_compatible treq [] r ->
  req4 sh r c sc lc hc =
  (field_at sh treq (DOT _connection) c r * field_at sh treq (DOT _srv_conf) sc r *
   field_at sh treq (DOT _loc_conf) lc r * field_at sh treq (DOT _http_connection) hc r)%logic.
Proof.
  intros Hv Hp. unfold req4.
  unfold_data_at (@data_at VsHash.CompSpecs sh treq _ r).
  rewrite !(@field_at_data_at VsHash.CompSpecs), !(@field_at_data_at CompSpecs).
  rewrite !(@field_address_offset VsHash.CompSpecs) by auto with field_compatible.
  rewrite !(@field_address_offset CompSpecs) by auto with field_compatible.
  simpl.
  rewrite !(@data_at_change_composite VsHash.CompSpecs CompSpecs CCE sh (tptr _) _ _ (JMeq_refl _) (tptr_preserve _)).
  rewrite !sepcon_assoc. reflexivity.
Qed.
