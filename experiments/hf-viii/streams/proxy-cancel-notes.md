# HTTP/3 cancellation at edge

Run `python3 -B proxy_cancel_selftest.py` in this directory. The class inherits
the proxy role's framing, validation, Via, fixed authority, local handling of
CONNECT and exhausted Max-Forwards, and control stream setup. See
proxy-notes.md for those choices and limits. Only version pair (3, 3) is
accepted. The following decisions override the base proxy where applicable.

## Boundaries and processing

* HFH3RequestPath.finished_message and fin_boundary motivate waiting for
  validation and FIN, including for Expect. CANCEL.md specifies a caller that
  sends through FIN. A caller waiting for an interim reply could stall here.
  Interim origin responses pass through immediately. A final response waits
  for completion. The gateway never retries.
* HFH3Shutdown.processed and cannot_reject, HFH3Lifecycle.server_code and
  HFH3SessionPolicy.message_wire guide code selection. Before handoff, bytes
  in buffers cannot affect the application. A downstream cancellation then
  gets RequestRejected (267). Once the request is emitted to the origin I
  count it as passed to a capable component, including while in flight.
  A downstream cancellation then gets RequestCancelled (268), regardless
  of the client's code. The route identifies both stream IDs. A local final
  already sent also counts as acted upon.
* HFH3Lifecycle.server_preference and HFH3Shutdown.prefer_response motivate
  sending a local empty 502 when the origin aborts and the client can still
  receive. This choice applies even to an explicit origin rejection. It
  sacrifices the retry information on that hop and makes no guarantee about
  absence of side effects. No buffered partial final is used
  (HFH3Lifecycle.after_cancel). A client asking us to stop cannot use a 502.

## Delivery assumptions and gaps

* I apply HFH3Shutdown.cancel_actions and HFH3Lifecycle.terminate_open to
  local directions. A returned FIN closes writing, even before delivery.
  An incoming FIN or reset ends reading. STOP requests termination of local
  writing. Either client signal abandons a pending transaction, including
  a reset racing an already received request FIN. Reset the open response
  direction and stop reading if the request direction is still open.
  On a mapped origin stream only reading remains open, so send STOP with
  268 under HFH3Lifecycle.client_code. No automatic transport action is
  assumed. Late bytes, FINs and duplicate signals cannot reopen a retired
  request. The first cancellation wins. A completed reply stays complete.
* Origin RESET always ends an outstanding reply. I interpret origin STOP
  with 267 or 268 as notice of cancellation even if RESET is delayed, and
  stop the open reply direction with 268. Other STOP codes leave the reply
  pending because the origin may still supply an early response
  (HFH3Lifecycle.early, discard, mapped_error). No timeout is modeled.
  A legacy unnumbered reset is treated as a reset without a guarantee.
* The package gives predicates on open directions, processing history and
  permitted choices. I found no complete transition rule connecting separate
  QUIC deliveries to those predicates, no acknowledgment boundary in the
  API, and no unique gateway rule for STOP alone, races after FIN, conflicting
  codes, or translating an origin rejection. Those decisions would need
  independent transport and HTTP review. Signals may precede any downstream
  bytes. Origin signals must name an allocated request. Invalid stream or
  framing input may raise ValueError. Critical streams remain separate
  (HFH3Control.critical_duty). No push or dynamic QPACK is enabled. With
  zero table capacity and no blocked sections, abandoning partial frames
  needs no dynamic feedback under HFH3Audit.stop_reading and reset_pending.
* The synthetic checks use the proxy's own serializers. They cover both
  signal orders, cancellation during buffering, local 502, incomplete and
  interim replies, FIN races, duplicates, ordinary and unknown STOP codes,
  crossed IDs and sibling completion. They do not establish interoperability
  or test actual QUIC transport state.

## Second pass with HFH3CancelWire

The first signal still determines the local response when it triggers
cancellation. Previously that also discarded any later evidence. Now
`origin_rejections` records upstream IDs for which either signal carried
267, even after retirement. This follows decode_message, hear,
repeat_signal, reorder and rejection_evidence. Only trusted_rejection's
server premise licenses inferring no processing. Downstream claims do not
supply that premise. The gateway never sends 267 upstream and never sends
267 downstream after handoff (echo_requires_peer, rejected_unseen).
A late 267 leaves a delivered reply intact. A locally generated 502 does
not represent a completed origin reply (no_completion_by_signal).

The revised view distinguishes hearing STOP from losing the read side.
When STOP carries 267 or 268 I still choose to abandon the response locally
and explicitly send STOP. The view does not prescribe that gateway choice
or the transport RESET used to implement a peer's STOP request. The
self-test now also checks mixed codes, late evidence in both orders,
duplicates, isolation from downstream claims and completion preservation.

## Third pass with HFH3StopDelivery

The existing gateway matches Adapter. A downstream STOP before a final
reply finds Ready or Sending (including after 103). The proxy emits exactly
one RESET itself, as required by adapter_must_emit. The separate STOP when
the request is still arriving is our own abandonment decision because
open_reset leaves reading unchanged. Retiring the route and remembering
the cancelled ID prevents duplicate resets (no_double_reset).

For on_stop's reason to change a code, the proxy reports its own processing
history. While buffering, 267 positively communicates that no capable
component received the request. After handoff, 268 communicates cancellation
without making an unsupported promise, even on incoming 267
(processed_no_rejection). The proxy never relies on automatic QUIC output.
For DataSent we choose defer_fin. Every forwarded request already carries
FIN, and completed downstream replies also carry FIN. The adapter has no
loss or acknowledgment notifications to trigger deferred_loss. We preserve
the FIN and avoid resetting completed writes. A real transport exposing
loss would require a separate decision there.

No implementation change was needed. Added checks for STOP before the
first request byte, after a 103, repeated delivery, and origin STOP after
request FIN, each with incoming codes 256, 267, 268 and 900.
