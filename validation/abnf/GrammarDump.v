(** Extraction of the hand-written ABNF rules, so that
    validation/abnf/abnf_check.py can compare each one with the rule of the
    same name extracted mechanically from the RFC sources.  Nothing here is
    part of the spec. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlChar List.
From FvHttp Require Import Bytes Abnf Grammar Response.
Import ListNotations.

Definition http_rest_noui := http_rest false.
Definition http_rest_ui := http_rest true.

Extraction Language OCaml.
Set Warnings "-extraction-default-directory".
Extraction "Grammar_dump.ml"
  ALPHA DIGIT HEXDIG SP_r HTAB_r DQUOTE VCHAR CRLF WSP OWS RWS BWS tchar token
  obs_text qdtext quoted_pair quoted_string field_name field_vchar field_content
  field_value field_line_rest HTTP_name HTTP_version method_r unreserved
  pct_encoded sub_delims pchar segment segment_nz query scheme_r userinfo
  dec_octet IPv4address h16 ls32 IPv6address IPvFuture IP_literal reg_name
  uri_host port authority path_abempty path_absolute path_rootless hier_part
  absolute_URI absolute_path origin_form absolute_form authority_form
  connect_authority host_value host_ne http_rest_noui http_rest_ui asterisk_form
  request_target chunk_size chunk_ext_val chunk_ext zeros transfer_parameter
  transfer_coding content_length status_code reason_phrase.
