(** * ngx_http_alloc_large_header_buffer: the relocations of the request line, part 2. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib Verif_alloc_large_steps.

Lemma reloc_host :
  nest_spec [StructField _host_start] (e_fld _host_start) _t'18 _t'21
            [StructField _host_end] (e_fld _host_end) _t'19 _t'20.
Proof. nest_tac. Qed.

Lemma reloc_uri_ext : reloc_spec [StructField _uri_ext] (e_fld _uri_ext) _t'16 _t'17.
Proof. reloc_tac. Qed.

Lemma reloc_args_start : reloc_spec [StructField _args_start] (e_fld _args_start) _t'14 _t'15.
Proof. reloc_tac. Qed.

Lemma reloc_http_protocol_data : reloc_spec [StructField _data; StructField _http_protocol] e_hp_data _t'12 _t'13.
Proof. reloc_tac. Qed.
