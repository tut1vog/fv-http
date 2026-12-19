(** * ngx_http_alloc_large_header_buffer: the relocations of the request line, part 1. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib Verif_alloc_large_steps.

Lemma set_request_start : set_spec _request_start.
Proof. set_tac. Qed.

Lemma reloc_request_end : reloc_spec [StructField _request_end] (e_fld _request_end) _t'32 _t'33.
Proof. reloc_tac. Qed.

Lemma reloc_method_end : reloc_spec [StructField _method_end] (e_fld _method_end) _t'30 _t'31.
Proof. reloc_tac. Qed.

Lemma reloc_uri_start : reloc_spec [StructField _uri_start] (e_fld _uri_start) _t'28 _t'29.
Proof. reloc_tac. Qed.

Lemma reloc_uri_end : reloc_spec [StructField _uri_end] (e_fld _uri_end) _t'26 _t'27.
Proof. reloc_tac. Qed.

Lemma reloc_schema :
  nest_spec [StructField _schema_start] (e_fld _schema_start) _t'22 _t'25
            [StructField _schema_end] (e_fld _schema_end) _t'23 _t'24.
Proof. nest_tac. Qed.
