# Clocked proxy

Run `PYTHONPATH=../cache python3 -B proxy_store_selftest.py` from streams.
StoreProxy is opt-in. It inherits the two independent transport legs, stream
mapping, validation and error handling documented in proxy-notes.md. The clock
is set before use. Cache state belongs to one gateway across its transactions.

## Boundaries and decisions

- HFProxy.HopOk, ViaOk, FwdReq and FwdResp and HFCacheRangeHeaders.store_headers
  inform the boundary. Message.forward with no added Via supplies the same
  filtering as the ordinary gateway. Remove generated pseudo-fields and request
  length before Cache.exchange. Response length is representation metadata for
  GET and HEAD comparison. Use the actual decoded byte count for content and
  preserve a supplied hypothetical length on HEAD or 304. No chunk coding,
  Host routing field, connection options or stream IDs enter cache selection.
  Replace only the cache's final synthetic Via with the receiving leg's version
  through the normal serializer. A direct hit uses the stored response's
  upstream protocol, fixed for this connection. A local 504 has no such Via.
- HFCacheReceiptDecision.choice and evaluate, HFCacheReceiptServe.direct_slot,
  HFCacheValidateRequest.received_conditions and combined_request,
  HFCacheValidateUpdate.targets and HFCacheRangeInvalidation.fires guide reuse
  through the supplied Cache. Its decisions cover ordinary and conditional
  hits, stale checks, validation, HEAD, and invalidation. In particular a
  cache-added tag can cause an upstream 304 to produce downstream 200. A
  client's matching weak tag can instead yield a bodyless 304. Origin-only
  conditions are left to Cache's forwarding and local evaluation rules.
- The interface has asynchronous events and a synchronous fetch callback.
  The current exchange implementation never mutates storage before calling
  fetch. Suspend by raising NeedOrigin there. Keep the original request,
  timestamp and exact proposed fetch. Once the upstream message passes all
  framing checks, replay exchange against unchanged state, checking that
  the proposal agrees. Return the parsed response to this callback with zero
  elapsed seconds. Only the first proposal emits request events. Hits skip
  upstream stream allocation entirely. This depends on one outstanding
  transaction, a fixed clock during it and the current single-fetch Cache.
  A future mutating or multi-fetch implementation would need a resumable API.

## Limits and checks

No extra calendar, cache policy or external protocol source was used. A None
result after validation maps to local 502. The bundle and contracts do not
specify the callback suspension mechanism or a unique response for that
failure. The opt-in bridge covers complete GET, HEAD and POST requests in
the stated experiment. Expect handshakes, overlapping transactions, aborts,
ranges, upgrades and interim responses are outside its cache guarantees.
Transport and cache limitations from the two proxy notes still apply.

The self-test feeds bytes one at a time for all nine version pairs. Fourteen
transactions per pair include seven actual upstream requests, fresh GET and
HEAD, conditional hits, expiry at ten seconds, validation with a client list,
failed and successful writes, cache-only miss and replacement data. All passed.
A separate H1 check passed for HEAD before GET, Connection-nominated field
removal, Age 9 and HEAD validation preserving the stored GET body and length.
These are proxy-side checks using its own wire helpers, without cross-role
testing or a proof of correspondence.
