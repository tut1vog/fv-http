# StoreClient

The original Client handles framing, connection setup, parsing, and errors. The
limits in client-notes.md still apply. Only final, complete replies for exact
/item targets affect the private slot. The reply list always comes directly
from Client. Even after validation a wire 304 has empty content.

* Every read sends GET. HFCacheValidateRequest.listed and carries allow the
  stored tag in If-None-Match. Conditional.etagc supplies the opaque byte
  grammar. I use one valid ETag and no date fallback because the resource
  has no reliable modification time. The clock is writable but no decision
  serves a response locally, so neither elapsed time nor freshness suppresses
  validation. Ordinary requests carry only caller-selected conditions.
* I chose to let any complete GET 200 for /item populate current, including
  ordinary requests. A missing or malformed tag leaves bytes available for
  display only. HFCacheStorage.enforced and HFCachePolicyStore motivate
  respecting request and response no-store. I evict on a blocked GET or
  HEAD 200/304. Directive splitting assumes the simple application policies
  and does not interpret quoted extensions containing commas.
* HFCacheValidateUpdate.targets, same_header, head_matches and head_effect
  inform metadata updates. A strong 304 must identify the existing tag.
  A weak 304 can match its opaque bytes. I discard on an unidentified 304,
  conflicting HEAD tag or conflicting representation length. HEAD never
  seeds bytes. There is one variant with no Last-Modified. Only the validator
  affects subsequent requests, so no other metadata is retained.
* HFCacheRangeInvalidation.fires permits dropping the target on POST 2xx
  or 3xx. I drop it even if POST returns bytes. Failed writes and unrelated
  targets leave the slot alone. Errors pass through without serving stale
  bytes or changing the last confirmed copy. No retry or speculative update.
* CACHE.md leaves the application-visible lifetime of current and the
  interaction of ordinary requests with read unspecified. These choices
  assume a single outstanding transaction, one representation and no
  aliases. General variant selection, date validators, partial responses,
  cache extensions and recovery after reset are outside this experiment.

Run `python3 -B client_store_selftest.py` for synthetic byte-split exchanges
on all three versions. These tests reuse the client codecs, so they cannot
establish independent wire interoperability.
