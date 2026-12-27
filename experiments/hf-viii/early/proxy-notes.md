# Gateway

I used INTERFACE.md and the supplied stripped Rocq declarations. I ran the
independent assertions with `python3 -B proxy_selftest.py`.

- HFH3SessionEarly.v (`gateway`, `no_blind_forward`) blocks forwarding an
  inbound early request before handshake completion when origin support
  is unknown. I used the configured delay option. The caller presents the
  request again after completion, so this policy never needs immediate 425.
- `marked`, `invalid_mark`, `outbound`, `forward` and `mark_preserved` count
  any incoming occurrence. I append one canonical field after the unrelated
  fields when marked, incomplete, or both replay and prior are possible.
  The implication allows extra marks. I omit them in all other cases.
- HFH2Early.v (`relay`, `via_evidence`) supplies the earlier-hop evidence
  for HFH3SessionEarly.v (`intermediary_early`). I choose early output when
  available and supported by inbound early receipt, an incoming mark or
  independent replay safety. An added outgoing mark supplies no evidence.
- `proxy_response`, `marked_passback`, `wait_then_retry` and `retry_425`
  inform the 425 decision. I prefer a late local retry for unmarked early
  receipt, deferring until completion. Otherwise I pass the response back.

## Limits and open questions

I use the same evidence for both versions. The H3 intermediary predicate
leaves earlier-hop evidence abstract. Is there a separate H3 instantiation?
I rely on the surrounding stack for connection options, settings, and
section validation. The interface has no input for failed or expired
deferral, so no timeout action is specified. The caller must retain the
original fields for response handling and enforce late transmission on retry.
