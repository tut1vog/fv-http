# Clocked origin

StoreServer inherits the transport and error handling described in server-notes.md.
The shared server now retains initial request fields until the content length
has been checked and dispatches through respond. The default implementation
still calls the original service. The reason phrases for 304 and 412 are local
choices. No transport parser or compression state is shared across instances.

* CACHE.md supplies the application rules. Exact routed /item selects the
  mutable representation. A query changes the target. Each instance starts
  with alpha at revision 1. An accepted POST increments even on identical
  bytes, consistent with HFValidator.TagsMarked. Empty POST is outside the
  contract and returns 400. Successful POST echoes the bytes with no-store
  and omits a validator. GET and HEAD use max-age=10 for both cache types
  (Cache.lifetime, HFCacheAgeFresh.lifetime_source). HEAD retains GET length.
* Conditional.read_etag, read_tags and etag_list determine list syntax.
  In the revised etag_list the only comma allowed after a wildcard is
  the synthetic final separator. Joining lines with commas between them
  therefore requires exactly one star after trimming spaces and tabs.
  A trailing comma or an extra empty line invalidates the wildcard.
  Empty members around quoted tags remain valid (HFConditional.wildcard_only,
  comma_after_star, extra_line_after_star and empty_around_tag).
  Conditional.eval_pre and step34, HFConditional.StrongEq and WeakEq give
  If-Match priority and strong comparison, then weak If-None-Match comparison.
  Malformed lists match nothing, including a valid prefix followed by junk.
  This follows Conditional's empty-list fallback. With no modification time,
  date comparisons do not apply. The origin always has a representation.
  Failed writes have no side effects. There is no duplicate-write evidence.
* Origin.gen_304 and keep304 retain Date, Cache-Control and ETag here.
  A 304 has no content or length. For 412 the local policy chooses empty
  content, no-store and no validator. No error representation is prescribed.
* Conditional.imf_fixdate supplies the date shape. Unix day zero as Thursday
  and the conversion from epoch seconds are implementation assumptions.
  The leap-year shortcut is valid from 1970 through 2099. Date is added to
  ordinary application responses including fallback paths. Early transport
  rejects retain the default behavior outside the reliable exchange scope.
* No calendar library, persistence, range handling, date validators or
  concurrent transaction policy. The bundle supplies separate decisions,
  while the per-instance mutation, epoch conversion, application mapping and
  response field choices above are executable glue without an end-to-end proof.

Run python3 -B server_store_selftest.py for byte-split requests and expected
wire replies in all three versions. The checks reuse the role's framing and
literal encoders and therefore do not independently verify those encoders.
