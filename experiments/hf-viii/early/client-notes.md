# Client decisions

Sources are INTERFACE.md and the supplied stripped Rocq files. The implementation uses Python bytes, integers and built-in collections. The self-test imports only client.py. Run it with `python3 -B client_selftest.py`.

- HFMethod.v (`classify`, `standard_table`), HFH2Early.v (`direct`) and HFH3SessionEarly.v (`permitted`) allow early transmission for GET, HEAD, OPTIONS and TRACE or with explicit per-request permission. The registry is empty. Matching is exact. When available, the client exercises this permission.
- HFH2Early.v (`annotated`, `belongs`, `tag`) assigns the entire frame its starting level. HFH2Envelope.v (`receive_header`, `to_block`) and HFH2Control.v (`stream_id`) give the header layout, frame mapping and 31-bit stream number. A positive remaining cut counts types 0, 1 and 9, even inside a split header. Control bytes consume the cut. The test GET uses HFH2DetailWire.v (`req_bytes`).
- HFH3ControlSettings.v (`default_value`, `interpreted`, `resumption_check`) and HFH3BaseResume.v (`all_limits`) give the general check. For 1 and 7, omission of a nonzero value already reduces the limit. For 6, adding a bound reduces an unbounded limit and removing any explicit bound fails the repetition requirement. Either failure gives 265. HFH3Resumption.v (`diagnostic`, `capacity`) and HFQpackAudit.v (`server_setting`) independently give 514 for any change to a positive remembered capacity, including an increase or omission.
- HFH2Early.v (`agent_result`) and HFH3SessionEarly.v (`restart`, `retry_425`) require a fresh start and resend on rejection of early bytes, or a non-early retry after an early request gets 425. The caller excludes abandonment.

## Limits and open question

The predicates leave retries for ordinary requests receiving 425 optional and impose no restart for a request with no rejected early bytes. I return `done` in both cases, meaning no early-data recovery action. Should an independent ordinary-request retry policy apply? The interface supplies no such policy. A late retry followed by another 425 therefore stops. The caller supplies well-formed frames, valid cuts and base settings. This interface cannot enforce default HTTP/2 settings on early sends, validate outbound marker placement, or actually reconnect and resend.
