# HTTP/3 cancellation at the origin

Run `python3 -B server_cancel_selftest.py` in this directory. The server subclasses the existing server role and uses its parser, SETTINGS, codec, and application unchanged. The HTTP/3 limitations in server-notes.md still apply. In particular the server uses empty SETTINGS, zero QPACK capacity, no dynamic references or blocked sections, and no push. HFQpackDecode.mandatory_cancel has a positive maximum premise, so I send no decoder feedback on abandonment. Protocol errors still use ValueError with scope, code name and stream.

## Local policy

HFH3Shutdown.processed counts passing to a component that may act. I treat parsing, buffering, and an optional 100 Continue as preceding this boundary. Ordinary application dispatch and final response FIN happen together on request FIN. Only an explicit abort with passed=True models prior dispatch and partial work. Under CANCEL.md no response is possible on abort, so HFH3Shutdown.prefer_response does not require one. I take the recommendations in HFH3Lifecycle.server_code without exceptions, following HFH3Shutdown.server_reject and server_partial and HFH3SessionPolicy.message_wire. Both directions use 267 for buffered work and 268 after dispatch. An abort outside the stated window of a pending request with parsed fields is ignored. The existing early CONNECT refusal has already finished sending, so cancellation only retires its remaining input.

## Transport assumptions and gaps

* For a client request ID (HFH3Transport.request_pair), I treat even the first transport signal as evidence of an allocated stream. A reset ends peer sending immediately. A stop leaves the request arriving and ends the writing direction in the revised formal view. The adapter emits a reset for the previously open send direction and applies HFH3Shutdown.cancel_actions to the remaining directions. The legacy bare reset means the same as coded reset and discards any attached request bytes.
* I interpret either signal on pending work as abandoning the exchange, independent of peer code. I choose the server code from local progress. HFH3Lifecycle.client_code limits the peer's choices, but enforcement and whether one signal alone must cancel the entire ordinary exchange remain policy choices. Critical streams remain separate. I map a stop on our control stream to a connection error by analogy with HFH3Control.critical_duty and critical_end. The transport is assumed to deliver valid directions and integer codes.
* Calls are serialized. The first cancellation retires the stream and drops all partial frames and application buffers. IDs are never reused. I retain retired IDs for the connection and ignore repeated signals, racing bytes and FIN on canceled requests. If FIN won and the final response was sent, late signals produce no output. HFH3Lifecycle.terminate_open and discard guide these choices alongside the revised observation rules below. A transport specification would be needed to distinguish impossible deliveries from harmless races. No asynchronous response progress, rollback, retry or connection migration is modeled.

## Revised package check

HFH3CancelWire.hear sets writing false on STOP and reading false on RESET. My first revision used the post-observation view alone and emitted only STOP on receipt of STOP. The subsequent delivery check below corrects this omission.

HFH3CancelWire.server_signal, decode_message and rejected_unseen apply to each output independently. The existing local abort codes already agree. Only server-side processing history determines those codes. repeat_signal, reorder and no_completion_by_signal support idempotent final state and no application dispatch on either signal. Reordering can affect the immediate output because each receive acts before the next event. The updated self-test passed for both orders at every request split, including a separate unknown-code case with late 267 echoes.

## Adapter delivery correction

HFH3StopDelivery.adapter_must_emit resolves who sends the RESET. Our transport supplies no replies. On an incoming STOP in Ready or Sending (including after 100 Continue), the adapter emits one RESET, then one STOP to cancel outstanding input. On incoming RESET first only RESET is needed. no_double_reset supports suppressing duplicates. After response FIN I choose defer_fin for DataSent. The interface supplies no acknowledgment or deferred loss events.

on_stop prefers the incoming code unless there is a reason to change it. For buffered work I choose 267 even when the peer sent 268 or an unknown code, to convey the origin's specific guarantee of no processing under server_stop and HFH3Lifecycle.server_code. After a passed abort the reset already sent used 268 and no subsequent signal changes that decision. The corrected self-test passed for every split, both signal orders, repeated STOP after 100 Continue, and late signals after FIN and abort.
