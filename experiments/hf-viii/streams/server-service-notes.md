# Persistent origin

Run `python3 -B server_service_selftest.py` from streams. The test temporarily substitutes ServiceServer in the origin's own range, session, HTTP/2 drain and HTTP/3 cancellation tests. Additional cases exercise abort before, between and after notices, both peer signal orders, delayed bodies, completed responses, split initial sections and independent work below the final limit.

ServiceServer keeps one RangeServer application, clock, parser and codec. Multiplexed traffic also uses DrainServer's admission, control frames, compression and completion hooks. HTTP/3 adds CancelServer's transport adapter. The earlier server notes on ranges, sessions, drain, cancellation and underlying protocols apply. The reliable clock is supplied by the caller. Mutable requests are serialized externally. No new timing, concurrent write policy, retries, dynamic QPACK, push, acknowledgment processing or final transport teardown is implemented.

## Processing and drain

I retain the highest admitted initial section across aborts. HFH3Shutdown.two_notices and shrink constrain processed IDs but do not prescribe how far to reduce the limit after abandonment. Keeping the watermark covers work that may already have started. Lower out-of-order requests remain eligible. The largest encodable request ID stays reserved as in DrainServer. HTTP/2 still decodes refused sections and maintains flow credit per HFH2EnvelopeSignals.after_goaway.

I interpret SHUTDOWN's list of targets passed to the application as including a passed=True abort, recorded at the abort call since there is no earlier dispatch notification. HFH3Shutdown.processed counts this handoff. CANCEL leaves the identity and side effects of that component unspecified. I model work starting without committing any changes. Canceled bodies never update a resource or append to observed. For ordinary requests the dispatch point remains validated request completion. A final response already emitted remains complete.

## Transport choices

At final notice a partially buffered request beyond the cut still has both directions open. I replace each legacy refusal with RESET and STOP using RequestRejected (267). A newly refused request arriving with FIN or RESET only needs RESET. STOP first requires an adapter RESET and I stop reading as well. These choices follow HFH3Shutdown.continued, cancel_actions and server_reject, plus HFH3StopDelivery.adapter_must_emit. As in CancelServer, local nonprocessing guarantees justify choosing 267 even on incoming STOP with another code. Passed work uses RequestCancelled (268) under server_partial. Repeated signals and late data after cancellation are ignored. After sending FIN I rely on lossless delivery and defer_fin. No response is retracted and no duplicate RESET is generated. The interface has no deferred loss or acknowledgment events. Calls are serialized in delivery order with no timing inference.
