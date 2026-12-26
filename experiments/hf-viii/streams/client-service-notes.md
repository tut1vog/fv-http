# Integrated client

ServiceClient selects the existing RangeClient application stack with DrainClient
on HTTP/2 or CancelClient on HTTP/3 inserted before the base Client in Python's
method resolution order. HTTP/1.1 uses RangeClient alone. Each connection has
one request counter and one parser. The two lifecycle classes use different keys
for completion, so only one participates per version. Final replies update
observations in delivery order. Range parts retain the original request number.
The caller serializes mutable transactions. Ordinary requests may overlap them.

HFH2Push.guarantees, HFH2DetailCodes.refused_only, HFGoaway.refused and
HFH3Session.not_processed_above guide inherited knowledge. HTTP/2 excludes
IDs above the last possible stream and HTTP/3 excludes IDs at or above the
first refused stream. A first notice blocks new requests. HTTP/2 keeps its
connection-level parsing and credit accounting for late frames. On HTTP/3 I
retire excluded readers immediately, without sending a STOP for GOAWAY alone.
A later cancel on such a reader is a no-op. For cancellation of any remaining
pending reader, including during drain, emit STOP 268 once. Under
HFH3StopDelivery.defer_fin and retired, lossless delivery allows Adapter to
emit nothing on peer STOP because every request already emitted FIN. STOP
alone leaves the response readable. HFH3CancelWire.hear and rejection_evidence
allow a late 267 on either action to refine knowledge even after abandonment.
As in client-cancel-notes.md, assume truthful peers and prioritize observed
completion if contradicted. Late bytes after abandonment are ignored.

Abandonment drops pending item and range tracking without synthesizing final
replies, trailers or parts. An uncertain POST could have changed the origin.
If no successful status reached this client, keep the last confirmed copy. Every read goes to the peer and uses the held validator if available.
No inference from elapsed time, retries, reconnection, dynamic QPACK or loss
handling. Existing client notes apply, including strong tag only for /file
If-Range, the restricted multipart profile, and the absence of a general
policy for contradictory peer evidence. The interface does not define a
separate result for an abandoned transaction or require automatic cancellation
of streams excluded by GOAWAY.

Run `python3 -B client_service_selftest.py` from streams. Synthetic checks
cover all versions, both cancellation and shutdown orders, either order of
distinct coded signals, delayed FIN, duplicate events, and independent
completion and cache preservation. The prior client store, session, ranges,
drain and cancellation checks also passed with ServiceClient substituted in
memory. No peer implementation or evaluator was used.

## Interrupted writes

HFCacheStatusDelivery.project, received_status and cancelled_write separate
the cache's status observation from completion of the body. On an unsafe
/item response with status 200 through 399, evict the private bytes and tag
immediately. HFMethod.classify and standard_table exclude GET, HEAD, OPTIONS
and TRACE from this rule. Treat unregistered methods as unsafe. A later
reset or local cancellation does not restore the slot. Only complete replies
can populate the copy or add application observations.

I take StatusAtCache to mean the first accepted complete final header section.
The projection does not specify a parser boundary. For HTTP/1.1 the existing
parser retains that section while waiting for content. For HTTP/2 and HTTP/3
the callback runs on header decoding, including before a reset in the same
input batch. A gateway may see an origin status that this client never sees.
In that case read still requires a peer response and the client cannot
independently guarantee gateway freshness. Partial headers alone, interim
replies and error statuses do not trigger this eviction.

The synthetic service test splits a write response before the end of its
headers and interrupts its body by TCP loss, HTTP/2 reset, HTTP/3 reset or
local HTTP/3 cancellation with late bytes. Checks cover 200, 302 and 412,
including the next request's validator and replacement content where the
connection survives. The earlier StoreClient test helper assumes a stable
copy through every pre-final byte. That assumption no longer applies to
ServiceClient writes. Earlier experiments are unchanged.

## Acceptance review

* For HTTP/1.1 responses use Spec.F_obs_fold with one space between trimmed
  fragments in each initial or trailer section. Require a preceding field.
  Parse chunk payloads by size without unfolding their bytes. The integrated
  reader now handles the header section directly so it can invalidate on
  status and close admission before content is complete. Use
  HFH1CloseAudit.cease_on_head and final_after_own_close. A request carrying
  close may be queued behind earlier requests, so remember its number. Emit
  one empty FIN after the matching final, on a terminal framing failure
  (including bad Content-Length), or in response to transport FIN. Drop
  incomplete and outstanding messages without trailer observations. Preserve
  previously completed replies in the same input. Transport reset is already
  terminal, so no FIN follows it. Close-delimited bodies still require clean
  FIN. No extra wait for Expect, no replacement connection.
* HFH2Fields.non_h2_cookies, HFH3Fields.cookie_export OtherContext and
  HFField.cookies_not_combined guide the generic application view. Join
  repeated Cookie values with semicolon and space at the first occurrence
  within each section. Keep Set-Cookie lines separate. Invalid names or
  values remain subject to ordinary validation.
* HFQpackWire.oversize, HFQpackAudit.numeric_overflow and range_62 distinguish
  integer resource limits from ordinary malformed sections. Keep the existing
  ten-octet prefixed-integer budget, covering the required 62 bits. On a
  decompression exception recheck field frames for a prefixed integer
  exceeding that budget. Report QPACK_DECOMPRESSION_FAILED scoped to the
  request stream and retire its reader in that case. Other decompression
  failures remain connection errors. HFQpackInput.instruction_fault selects
  the connection error for the actual encoder or decoder stream. The probe
  covers the accepted static-only grammar. It does not support dynamic
  references or recover a malformed field section.

Run `python3 -B client_accept_selftest.py` for synthetic fragmented inputs,
HTTP/1.1 close ordering and invalid framing, application cookie views and
QPACK scopes including continued work after stream failure.

## Final formal recheck

HFRelayScope.conditions and no_conflicting_option govern relay output.
This client preserves caller condition lines individually and generates no
Connection nomination for them. Explicit caller nominations remain possible
on HTTP/1.1 for conflict tests. The receiving gateway decides whether it can
forward them. HTTP/2 and HTTP/3 prohibit Connection in the request.

HFDrainHistory.honest, ordered and no_new agree with the existing first
notice admission stop and nonincreasing limits. Keep assuming an honest
sender. HFH3SignalPolicy.reject_only_before_work and unknown_closes agree
with accepting 267 from the server on either signal and taking unknown
codes as closure of just the addressed direction without rejection evidence.
The client's own actions supply no such evidence. Lossless deferred_stop
precludes a later loss-driven reset in this service.

No repair needed. Both integrated client scripts passed again. Additional
client-only checks passed for repeated If-Match lines in every version,
unknown and recognized signals during drain, and the earlier drain suite
run against ServiceClient in HTTP/2 and HTTP/3.

## Informational close

HFClientConn.K_interim and close_got_shut make a peer's explicit close
terminal even on a 103. Deliver the informational reply to its current
owner and emit FIN immediately. Discard subsequent bytes, including any
coalesced final. A locally requested close followed by an ordinary 103
remains quiet until that request's final under K_final and
HFH1CloseAudit.final_after_own_close. The acceptance script tests every
two-slice boundary across a prior reply, hints and a final in both cases.
It also checks a closing 103 with two requests outstanding and no local
close. No informational reply creates a final trailer observation.
