#!/usr/bin/env bash
# Fails unless every claimed result is proved without Admitted or extra axioms.
set -euo pipefail
cd "$(dirname "$0")/.."

if grep -nE '\b(Admitted|admit|Axiom|Parameter|Conjecture)\b' theories/*.v; then
  echo "error: unfinished proof or axiom in theories/" >&2
  exit 1
fi

dune build theories
tmp=$(mktemp -d)
cat > "$tmp/Check.v" <<'V'
From FvHttp Require Import SpRun Main Prefix Catalogue Ambiguity Stream Deviation NgxChunked NgxHeaders H2Wire H2Msg H2Trans H3Wire H2Stream NgxReqLine Locality Hpack Response RStream H1Ser RSer Proxy HapReqLine HapHeaders HapChunked HapReq Server Client LastHop Conditional Range Cache CacheMore.
Print Assumptions spec_sound.
Print Assumptions spec_complete.
Print Assumptions spec_prefix_accept.
Print Assumptions spec_prefix_reject.
Print Assumptions view_build.
Print Assumptions build_view.
Print Assumptions allowed_accept_iff.
Print Assumptions req_unique.
Print Assumptions Cl_transfer_coding.
Print Assumptions list_elems_sq.
Print Assumptions no_rfc_framing_ambiguity.
Print Assumptions allowed_reject_not_complete.
Print Assumptions stream_comparable.
Print Assumptions agree_all.
Print Assumptions stream_wait_is_real.
Print Assumptions xchunked_rfc_iff.
Print Assumptions ngx_refines.
Print Assumptions ext_skip_needed.
Print Assumptions trailer_skip_needed.
Print Assumptions nginx_rfc_agree.
Print Assumptions xfields_rfc_iff.
Print Assumptions ngx_headers_refines.
Print Assumptions ngx_ignore_bad_names_needed.
Print Assumptions ngx_value_ctl_rfc.
Print Assumptions ngx_cr_run_rfc.
Print Assumptions ngx_trim_sp_only_needed.
Print Assumptions nginx_fields_agree.
Print Assumptions ngx_reqline_refines.
Print Assumptions ngx_target_bytes_needed.
Print Assumptions ngx_version_digits_needed.
Print Assumptions ngx_http09_needed.
Print Assumptions ngx_leading_crlf_needed.
Print Assumptions frames_limit_irrelevant.
Print Assumptions glue_verify_irrelevant.
Print Assumptions units_profile_free.
Print Assumptions assemble_profile_free.
Print Assumptions accept_profile_free.
Print Assumptions accept_monotone.
Print Assumptions accept_cl_consistent.
Print Assumptions accept_body_is_data.
Print Assumptions h3_frames_reject_irrelevant.
Print Assumptions h3_front_profile_free.
Print Assumptions h3_at_most_one_request.
Print Assumptions h3_rejects_sp_path.
Print Assumptions guards_split.
Print Assumptions at_end_forwards_nothing.
Print Assumptions pipeline_profile_free.
Print Assumptions tagree_stricter.
Print Assumptions m_slice_irrelevant.
Print Assumptions rigid_points.
Print Assumptions rfc_slice_matters.
Print Assumptions slice_needs_body_framing.
Print Assumptions huff_prefix_free.
Print Assumptions huff_pad_irrelevant.
Print Assumptions int_cap_irrelevant.
Print Assumptions decode_max_monotone.
Print Assumptions hpack_adds_no_point.
Print Assumptions f_layer_adds_no_point.
Print Assumptions spec_resp_sound.
Print Assumptions spec_resp_complete.
Print Assumptions Resp_mono.
Print Assumptions resp_unique.
Print Assumptions exchange_exec_sound.
Print Assumptions exchange_exec_complete.
Print Assumptions exchange_unique.
Print Assumptions rstream_comparable.
Print Assumptions rstream_bounded.
Print Assumptions dec_ok.
Print Assumptions ser_roundtrip.
Print Assumptions ser_all_profiles.
Print Assumptions fwd_ser_ok.
Print Assumptions no_smuggling_through_proxy.
Print Assumptions rser_roundtrip.
Print Assumptions rser_all_profiles.
Print Assumptions rfwd_ser_ok.
Print Assumptions no_response_splitting_through_proxy.
Print Assumptions proxy_host_agrees.
Print Assumptions mf_decrements.
Print Assumptions mf_not_generated.
Print Assumptions mf_chain_ends.
Print Assumptions hap_reqline_refines.
Print Assumptions hap_rl_agree.
Print Assumptions hap_target_bytes_needed.
Print Assumptions hap_headers_refines.
Print Assumptions ext_refines.
Print Assumptions hap_chunked_refines.
Print Assumptions hap_chunked_spec.
Print Assumptions hap_chunked_agree.
Print Assumptions hap_req_agree.
Print Assumptions hap_dev_target.
Print Assumptions hap_dev_asterisk.
Print Assumptions hap_dev_host_value.
Print Assumptions hap_dev_host_missing.
Print Assumptions hap_dev_host_dup.
Print Assumptions connect_body_agrees.
Print Assumptions Req_connect_nobody.
Print Assumptions server_exchange_roundtrip.
Print Assumptions no_1xx_to_http10.
Print Assumptions switch_only_offered.
Print Assumptions client_host_is_authority.
Print Assumptions persistent_sim.
Print Assumptions pipeline_roundtrip.
Print Assumptions fwd_end_to_end.
Print Assumptions target_rest_authority.
Print Assumptions options_star.
Print Assumptions no_persistence_with_http10.
Print Assumptions rfwd_up_keeps_upgrade.
Print Assumptions rfc850_year_window.
Print Assumptions strong_weak.
Print Assumptions ius_ignored_with_im.
Print Assumptions ims_ignored_with_inm.
Print Assumptions ims_ignored_unless_get.
Print Assumptions dates_ignored_without_lm.
Print Assumptions ir_ignored_without_range.
Print Assumptions not_modified_only_get.
Print Assumptions im_false_fails.
Print Assumptions im_weak_never.
Print Assumptions preconditions_not_for_connect.
Print Assumptions resolve_in.
Print Assumptions range_ignored_unless_get.
Print Assumptions range_unknown_unit_ignored.
Print Assumptions partial_ranges_in_bounds.
Print Assumptions unsatisfiable_iff.
Print Assumptions partial_order.
Print Assumptions partial_body_exact.
Print Assumptions unknown_directive_ignored.
Print Assumptions max_age_overrides_expires.
Print Assumptions s_maxage_overrides.
Print Assumptions explicit_no_heuristic.
Print Assumptions invalid_expires_expired.
Print Assumptions current_age_mono.
Print Assumptions current_age_ge_age_value.
Print Assumptions no_store_not_stored.
Print Assumptions private_not_shared.
Print Assumptions shared_authorization.
Print Assumptions partial_needs_range.
Print Assumptions store_only_get_head.
Print Assumptions unsafe_write_through.
Print Assumptions vary_star_never.
Print Assumptions no_cache_validates.
Print Assumptions no_clock_validates.
Print Assumptions must_revalidate_no_stale.
Print Assumptions stale_served_only_if_allowed.
Print Assumptions disconnected_must_revalidate_504.
Print Assumptions serve_one_age.
Print Assumptions update_replaces.
Print Assumptions update_keeps.
Print Assumptions unsafe_success_invalidates.
Print Assumptions no_cross_origin_invalidation.
Print Assumptions select_most_recent.
Print Assumptions select_finds.
Print Assumptions validation_sends_etag.
Print Assumptions validation_sends_lm.
Print Assumptions cache_only_inm_ims.
Print Assumptions cache_date_for_missing_lm.
Print Assumptions inm_union_no_partial.
Print Assumptions after_304_not_listed.
Print Assumptions update_targets_stored.
Print Assumptions update_targets_strong.
Print Assumptions head_update_matches.
Print Assumptions incomplete_needs_range.
Print Assumptions from_piece_exact.
Print Assumptions piece_answer_206.
Print Assumptions render_delta_token.
Print Assumptions render_list_quoted.
Print Assumptions fwd_keeps_cache_control.
Print Assumptions rfwd_keeps_cache_control.
Print Assumptions content_range_roundtrip.
V
log=$(rocq c -R _build/default/theories FvHttp "$tmp/Check.v" 2>&1)
rm -rf "$tmp"
n=$(grep -c 'Closed under the global context' <<<"$log" || true)
if [ "$n" -ne 168 ]; then
  echo "$log" >&2
  echo "error: expected 168 assumption-free theorems, got $n" >&2
  exit 1
fi
echo "ok: 168 main theorems closed under the global context"
