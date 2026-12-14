(** Extraction of the executable layer to OCaml (test harness only).
    [nat] goes to arbitrary-precision [Z.t] (zarith), so Content-Length and
    chunk sizes cannot overflow. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlChar Arith.
From FvHttp Require Import Spec Exec Response RStream H1Ser RSer Proxy Server Client LastHop Conditional Range Cache CacheMore Origin Sender Client206 TomcatProfile CurlProfile EnvoyProfile.

Extract Inductive nat => "Z.t" ["Z.zero" "Z.succ"]
  "(fun fO fS n -> if Z.sign n <= 0 then fO () else fS (Z.pred n))".
Extract Constant Init.Nat.add => "Z.add".
Extract Constant Init.Nat.mul => "Z.mul".
Extract Constant Init.Nat.sub => "(fun a b -> Z.max Z.zero (Z.sub a b))".
Extract Constant Init.Nat.eqb => "Z.equal".
Extract Constant Init.Nat.leb => "Z.leq".
Extract Constant Init.Nat.ltb => "Z.lt".
(* PeanoNat.Nat re-exports these as separate constants. *)
Extract Constant PeanoNat.Nat.add => "Z.add".
Extract Constant PeanoNat.Nat.mul => "Z.mul".
Extract Constant PeanoNat.Nat.sub => "(fun a b -> Z.max Z.zero (Z.sub a b))".
Extract Constant PeanoNat.Nat.eqb => "Z.equal".
Extract Constant PeanoNat.Nat.leb => "Z.leq".
Extract Constant PeanoNat.Nat.ltb => "Z.lt".
Extract Inlined Constant Byte.to_nat => "(fun c -> Z.of_int (Char.code c))".
Extract Inlined Constant Byte.of_nat =>
  "(fun n -> if Z.lt n (Z.of_int 256) then Some (Char.chr (Z.to_int n)) else None)".
Extraction Language OCaml.
Set Warnings "-extraction-default-directory".
Extraction "Http_spec.ml" spec spec_resp ser ser_ok fwd rser rser_ok rfwd proxy_fwd server_ok offers_upgrade client_ok origin_target rfwd_client rfwd_up http_date etag_list precondition range_decision content_range parse_content_range partial_body cc cc_view lifetime current_age may_store reuse serve_fields stored_fields cache_date update_fields invalidates select validation_fields cache_eval inm_union after_304 cache_range update_targets head_update may_store_incomplete from_piece render_dir imf_render add_date origin_date_fields lm_gen etag_render client_if_range gen_304 resp_206 recombine_ok request_content_range accept_ranges merge_fields conn_gen tunnel_on_close on_expect normalize client_ranges host_field client_part combine combinable combined_kind complete_fields combined_fields spec_exchange rstream strict lenient lenient_req tomcat_profile envoy_profile mkProfile rstrict rlenient mkRProfile rfloor curl_rprofile.
