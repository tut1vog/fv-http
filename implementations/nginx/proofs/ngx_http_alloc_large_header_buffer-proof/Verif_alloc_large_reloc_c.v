(** * ngx_http_alloc_large_header_buffer: the relocations of the header line. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib Verif_alloc_large_steps.

Lemma set_header_name_start : set_spec _header_name_start.
Proof. set_tac. Qed.

Lemma reloc_header_name_end : reloc_spec [StructField _header_name_end] (e_fld _header_name_end) _t'10 _t'11.
Proof. reloc_tac. Qed.

Lemma reloc_header_start : reloc_spec [StructField _header_start] (e_fld _header_start) _t'8 _t'9.
Proof. reloc_tac. Qed.

Lemma reloc_header_end : reloc_spec [StructField _header_end] (e_fld _header_end) _t'6 _t'7.
Proof. reloc_tac. Qed.
