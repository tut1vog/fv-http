# Shared cache implementation notes

The implementation uses the supplied interface and standalone theories. All state is local to one Cache instance. There is no network or library HTTP parser.

## Declaration map

- Parsing and key selection follow Cache.cc, vary_names, method_ok, HFVary.rfc_eq, HFCacheValidate.guarded, variant, grants, authorized, initial, recommended and select. Requests must match the stored Vary dimensions, including absence. Matching variants with Vary outrank those without it. Date breaks ties, then insertion order.
- Admission uses HFCachePolicyStore.post_rule, method_rule, basis, limited, release, admission and store, HFCacheStorage.override_ready and enforced, HFCacheRangeHeaders.excluded and store_headers, and HFStatus.standard_status. Qualified private fields are dropped. Storing is declined if that would lose Cache-Control or Vary. Recognized statuses support must-understand. Unsupported statuses are forwarded. Request no-store prevents new storage and permits an existing hit.
- Conditional.http_date_civil, civil_ok, rfc850_year and Cache.cache_date guide UTC calendar handling. HFCacheAge.ordinary, initial and current give first Age member and conservative age including delay. HFCacheAgeFresh.priority, choose, expires, determine and fresh_at give shared lifetime precedence and strict freshness. Repeated selected lifetimes and bad values yield zero. Without an explicit lifetime the estimate is one tenth of time since Last-Modified, or zero if absent. No local override. HFCacheAgeServe.preferred, gate, forbids_stale and offline_duty and HFCachePolicyUse.all_no_cache, through and only_cached govern serving.
- CacheMore.cache_conds and stored_rep, Conditional.step34 and step5, Origin.keep304, HFCacheValidateRequest.generating, eligible_tag and union, HFCacheValidateUpdate.targets, validation, answer_304, outcome and head_effect, HFCacheRangeHeaders.refresh and HFCacheReview.persist304 guide conditional reuse. A validation selects one candidate, combines client and cache tags, and includes Last-Modified on ordinary requests when the client has no date condition. A matching strong tag refreshes all eligible matches. A weak validator refreshes the latest match. A validator-free 304 can refresh a sole validator-free candidate. Content-Length is skipped during refresh. Direct reuse replaces Age. Validated reuse uses merged headers. Validation errors in the 5xx class pass through.
- HFCacheRangeInvalidation.fires, suggested and event guide removal after successful unsafe operations, including same-origin Location and Content-Location. Range.range_decision, HFCacheRange.retain, partial_use, byte_answer and HFCacheRangeUnion.compatible and overlay guide byte intervals and combining compatible fragments.

## Choices, gaps and limits

- The interface omits version and framing. I assume 1.1 in Via with the name edge, generate a missing Date at receipt following HFProxy.fr_dated, and leave framing and Host to the caller. Header values are parsed as bytes. No locale or timezone state is consulted. The date reader tolerates extra whitespace. Arbitrarily large integer arithmetic is used within Python conversion limits.
- The interface gives no confidence about synchronized validator clocks. Last-Modified acts as a weak validator. A date If-Range therefore does not authorize partial delivery. The formal definitions leave heuristic duration, semantic field equality, optional stale service, duplicate handling and many choices of retention open. The cache honors request freshness preferences and only-if-cached, ignores deprecated Pragma as a directive, and has no extension permissions. A disconnected fetch permits otherwise eligible stale use subject to request bounds. Failed mandatory stale revalidation and only-if-cached misses produce 504. Other unavailable results yield None, including a cache-generated 304 that cannot identify a usable stored response.
- Keys compare path and query bytes exactly. Link resolution handles relative paths, dot segments, the specified origin and its default port. It does not normalize all percent-encoded equivalents. Vary comparison supports exact trimmed values, selected list fields and case-insensitive language and coding tokens. No general semantic preference ranking.
- Single byte ranges and contiguous strong-tag fragments with known total length are supported. Multipart ranges can receive a full cached response. Multipart 206 and unknown-length fragments are passed through without storage. Fragment assembly is opportunistic and does not exhaustively search combinations. No transport-level or concurrent operations are modeled.
- Independently checked UTC round trips, old date formats, Age with delay, freshness boundaries, weak client tags, 304 validation, HEAD reuse and refresh, only-if-cached, qualified exclusions, stale use, successful invalidation, POST reuse, Vary selection, suffix ranges and two-fragment reconstruction. These checks do not establish formal equivalence.

## Two-digit year boundary revision

The first implementation used Conditional.rfc850_year through the calendar described by Cache.cache_date and HFCacheAgeFresh.standard_calendar. That path supplies only a year. Tests of the three date forms and four-digit round trips missed the within-year boundary. For a receipt at 2023-11-14 22:13:20 UTC this initially parsed the two-digit year 73 with November 14 at 22:13:21 as 2073 and incorrectly reused the response.

HFFieldPolicyDate.ReadDate additionally applies resolve, beyond and calendarKey to the complete civil time after rfc850_date succeeds. The revised reader uses this more precise rule with receipt time for Expires, rechecks dates after moving back a century and leaves four-digit years unchanged. In the example the result is 1973. Independently tested seconds 19, 20 and 21 with the same receipt time. Only 21 required another fetch on the next second.

There is a specification mismatch at this boundary. HFCacheAgeFresh.date_policy requires agreement with standard_calendar when it returns a value, and allows an exception only for None. The year-only calendar returns a valid 2073 here. The implementation prioritizes ReadDate, so it cannot also satisfy that successful-read equality for this input. A shared calendar parameterized by the full reference instant would resolve the discrepancy.

## Supplement review

The five replacement theories resolve the freshness conflict described above. HFCacheAgeFresh.standard_calendar now calls HFFieldPolicyDate.ReadDate with a full UTC civil instant and optional case normalization. The decoded_date theorem makes its successful result binding. Both HFCacheAgeServe.hit and HFCachePolicyUse.direct supply received_utc, and HFCacheAgeEx.old_expires fixes the 1973 result. HFFieldPolicyDate.rank_correct preserves the original calendar ordering. The Python reader already uses that ordering and the response receipt instant, so no additional implementation change was necessary. The adapter supplies receipt as request start plus elapsed time. The date_policy predicate checks the civil instant and configured year but does not itself relate received_utc to the numeric response timestamp.

Retested the three boundary seconds, a mixed-case expired value, a one-second fetch delay moving the receipt to the exact limit, and the leap-century example (2050 reading February 29 of 2000). All six date and callback-count assertions passed with a second request ten seconds after receipt. This review covers the freshness reader, without asserting that all other uses of Cache.cache_date have changed.

## Final timestamp review

The final replacement set closes the receipt-time gap noted above. HFCacheAgeServe.dated requires to_seconds (received_utc ctx) = s_resp_time st alongside date_policy. Both hit and HFCachePolicyUse.direct use dated. HFCacheAgeEx.wall uses year 0 so that ten formal seconds correspond to 0000-01-01 00:00:10.

The interface uses Unix seconds. Conditional.days_before_year counts from year 0 including its leap day, so Conditional.unix_offset is 62,167,219,200 seconds. For an interface start t and elapsed e, the formal request and response timestamps are t + unix_offset and t + e + unix_offset. The same offset maps the observation instant and parsed absolute dates. Age, delay, residence and freshness durations are differences or relative quantities and require no offset. The Python implementation consistently works in Unix seconds, so the previous implementation already satisfies this mapping for representable dates. Adding the offset to only one timestamp would be incorrect.

Independently summed the formal leap rule and verified the translated start of every year 0 through 9999. Checked twelve timestamp round trips and translated civil values including Unix zero, 1971 rollover, February 2000, February 2100 and the final second of 9999. Five cache exchanges with one second of fetch delay also verified synthesized Date, Age 2 on a hit and another fetch at the exact expiry threshold. All checks passed. No source change was needed.

## Independent receipt and condition review

HFCacheReceipt.initial, replace, update, changed, unchanged and retained_lm distinguish the time of a field from the latest response time. Entry keeps separate clocks for Date, Last-Modified and Expires. The clock moves even for an identical replacement. Missing fields keep their original clocks through multiple validations. The 304 input to refresh includes the generated Date when missing, following the receipt supplement below. Reference and lifetime follow HFCacheReceipt.reference, series and lifetime. The saved request and response times move with the validation. Fragment overlays and matching HEAD updates use the same clock rule. HFCacheReceipt.targets, single_weak and all_strong compare new validators read at receipt with old validators read at their respective clocks. For HEAD I apply HFCacheValidateDate.head_equal to instants decoded at each field's own receipt.

HFCacheAdmission.local_result, ignored_iff, cached_error and recommended_date together with HFConditional.Admit and HFContext.pre_ok give a local GET or HEAD hit a condition decision for 2xx and 412. For other statuses the stored response passes through. Range slicing remains restricted to 200 and held 206 data. HFCacheValidateRequest.received_conditions excludes origin-only If-Match and If-Unmodified-Since. If-None-Match precedes If-Modified-Since and missing Last-Modified falls back to Date. HFConditionalDate.single_date uses a single request value. I use the client's request arrival time even when evaluating after a delayed fetch. This extends HFCacheValidateDate.decision_at by giving stored fields their own HFCacheReceipt clocks.

HFCacheValidateDate.generating_at and include_modified motivate rendering the stored instant in four-digit form for a generated date condition. A forwarded client date already present is preserved. In that case a different client date alone does not validate the cache entry. A listed tag preserves weakness exactly for HFCacheValidateRequest.carries, while a client match uses weak comparison. HEAD with Range is outside subrange. Candidate filtering for validation uses the actual forwarded conditions. If adding conditions would break the selected Vary match, the original request is forwarded instead.

### Receipt supplement and resolution of the three questions

The additional declarations resolve the three implementation decisions for this experiment. No RFC lookup was required or performed.

1. HFCacheReceiptGenerate.dated_list, dated_append and refreshed_clock use HFFieldPolicyDate.MissingDate. The original implementation treated the generated Date as outgoing only. The revised adapter appends a missing Date at response receipt before updating storage or forwarding, including 304 and HEAD. A supplied Date is left as received. In the delayed 304 check the request starts at T+2, receipt and generated Date are T+4, and a hit at T+5 has Age 3 including the two-second delay. Retained Last-Modified and Expires still use their own earlier clocks.
2. HFCacheReceiptGenerate.cannot_answer_from_parts rules out answering a cache-only tag from exclusively incomplete updates. HFCacheValidateRequest.eligible_tag permits some fragment tags but no_added_tags allows declining the union. For a selected fragment and a present client If-None-Match list this adapter forwards the original conditions unchanged, even when the fragment covers the requested interval. A fresh fragment may still answer a covered range directly. The full 200 GET control case adds the stored tag to the client list and returns the complete refreshed body on a cache-only match.
3. HFCacheReceiptGenerate.generating and conflicting_date separate the received client's condition from a generated validator. Preserving the client's original condition is the reason for omitting a different stored modification time. With a stored tag, the outgoing list carries that tag. Without a tag, this is ordinary client forwarding and makes no claim of generated validation. A generated date uses the field's original reading rendered with a four-digit year. HFCacheReceiptDecision.rep_at, tests, evaluate and validation_result use field-specific receipts for the representation and a separate now for client conditions. The adapter binds now to exchange start. HFCacheReceiptServe.served permits observation at or after that time. Response delay does not move the interpretation of a client's date.

HFCacheReceiptDecision.choice, applied and ignores_redirect and HFCacheReceiptServe.duration_at, reuse, direct_slot and binding support the existing selection, status gate and age calculations on that same entry. The new checks exercise the interface choices and do not prove equivalence of every possible exchange.

Run `python3 -B proxy_clock.py` in this directory. Checks passed for generated and supplied Date, retained and replaced Expires and Last-Modified, same-byte replacement, delayed client conditions, status applicability, tag precedence, date fallback, generated validators, weak targeting, HEAD date equality, conflicting conditions with and without a tag, fragment forwarding with a client list and ordinary fragment validation without one, and a complete response after tag union. The fixtures with a very old Last-Modified use explicit freshness controls to avoid accidental heuristic hits.

### Client list presence revision

HFCacheValidateRequest.present_list checks field presence before invoking Conditional.etag_list. The raw parser still maps no values to an empty list, but absence_distinct and absent_not_combined now exclude absent fields from combined_request. The adapter tests the list of field values before splitting members. A single empty value is present and permits a union. For a fragment the adapter declines that union, preserving the original empty field. Absence permits ordinary generated validation under HFCacheReceiptGenerate.generating. For a covered interval the cache can now send its own tag, refresh on a matching 304 and serve just the held 206 interval. A subsequent full only-if-cached request still misses. On a fresh hit an empty list suppresses If-Modified-Since whereas an absent field leaves that test active. These cases passed in proxy_clock.py.

## Latest response and Age

The revised HFCacheReceipt.initial and update distinguish latest from fields.
HFCacheReceiptServe.reuse interprets Age from latest. In absent_after_update
the input is zero when an update omits Age. The former Entry constructor
read merged fields, so the previous Age 50 survived a 304 without Age.
With one second of validation delay and one second of residence it produced
52 instead of 2 and advanced the next expiry by 50 seconds.

Entry now calculates initial age at construction using the latest message
for Age on updates, including the stored copy and combined fragments. The
conservative calculation still takes the maximum of apparent age and incoming
Age plus delay. The field-specific clocks and merged headers remain intact.
HFCacheValidateUpdate.answer_304 still uses the merged fields for the immediate
full answer to a cache-only validation. Direct reuse emits one recalculated
Age. This distinction matters when the merged headers retain a previous Age.

The new proxy_clock.py check failed before the change and passed afterward.
It exercises GET and HEAD 304, matching HEAD 200, omitted and supplied Age,
the final fresh second, exact expiry, repeated updates, earlier Date and
adjacent 206 fragments. The stream proxy's nine version pairs passed too.

## Civil ordering at a leap second

HFCacheInstant.field, modified, evaluate, before and latest use
HFConditionalInstant.order. The previous integer projection conflated
23:59:60 with the following midnight. A representation modified at midnight
incorrectly yielded 304 for an earlier leap-second If-Modified-Since.
The added proxy_clock.py assertions reproduced the failure before the change.

Date now decodes to an ordered tuple of year, zero-based month, day, hour,
minute and second. This preserves second 60 for comparison and generated
validators. The weekday comes from the start of that minute. Date fallback
uses the receipt clock when needed. Only arithmetic such as Age and lifetime
uses projected seconds. The integer interface cannot express a leap-second
arrival distinctly. A numeric arrival at the overlap means the next minute.
The tests include synthetic civil labels accepted by the grammar, without
assuming an external leap-second schedule.

HFCacheInstant covers hit decisions and selection. HFCacheValidateDate.head_equal
and HFCacheReceipt.same_time still compare projected seconds. For a collision
I choose stricter civil equality for HEAD refresh and date-based 304 targeting
to avoid associating an older body with a different modification instant.
This diverges from those projected comparisons at the collision. Strong tag
targeting is unchanged. The interface still supplies no trusted modification
clock, so a date If-Range cannot trigger a partial response.

The full proxy_clock.py suite passed for GET and HEAD conditions, supplied and
generated Date, generated validators, matching and distinct HEAD and 304
updates, equal-score variants, date If-Range and Age. An independent round
trip checked second 60 at all 1,440 minute boundaries of 31 December 2016.

## Civil update and generation review

The latest distribution closes the civil comparison gap above for this
adapter. HFCacheInstantUpdate.head_equal reads the two Last-Modified fields
at their respective receipts. Removing a GET entry on unequal civil times is
the Invalidated outcome of head_changed. For a 304, same_time compares civil
values and newest ranks weak matches by civil Date. Under the adapter's
untrusted modification clock, strong matches still require a strong tag.
The previous seconds-only comparison is applicable under the compatibility
conditions in targets_same and head_same.

HFCacheInstantGenerate.supplies, exact_date and changed_date require the
exact civil instant and IMF rendering when a date is newly supplied.
render_civil preserves second 60 in generated If-Modified-Since and in
If-Unmodified-Since on an untagged range request. Forwarding an existing
conflicting client date alone makes no claim of generated validation.

No Python change was needed. The full proxy_clock.py suite passed. Additional
in-memory checks confirmed that a weak tag shared by two variants refreshed
the midnight variant even when the leap-second variant was inserted last,
and that generated range validation retained 23:59:60.
