# Encoder A

Only the interface and the supplied theories informed this implementation. No protocol library, external text, other implementation or network was used.

## Requirements derived from the model

- `HFHpackWire.raw_integer`, `rest_integer`, `literal`, `HFQpackWire.read_instruction`, `read_line`, `parse_section` and `read_feedback` give the wire readers. I inverted the readers manually. Static pairs are transcribed from `QpackStatic.qpack_static`.
- `HFQpackTable.start`, `cost`, `discard_count`, `apply_instruction` and `HFQpackState.update` require initial capacity zero, 32 bytes overhead, FIFO eviction and retention of unknown or referenced entries. I plan evictions atomically and also pin references already selected for the current section.
- `HFQpackSection.required`, `encode_required`, `section_base`, `dynamic_index`, `protect` and `HFQpackState.emit`, `blocked_ids`, `remember`, `respond` govern dependencies. Only sections with dynamic references enter the per-stream FIFO. An acknowledgement advances knowledge and removes one section. Cancellation removes the whole FIFO without advancing knowledge.

## Choices and limits

I select maximum capacity on the first fitting unfamiliar non-sensitive field unless explicitly resized. An unchanged resize returns empty bytes. Static matches take priority. I insert even without blocking allowance so that later feedback enables reuse. I use raw strings, static name references or literal names, and Base equal to the required count. I omit duplication, dynamic name references, post-base indices and Huffman encoding as compression optimizations. Sensitive fields always use a marked literal representation. Pending sections and table entries may be scanned linearly. The interface supplies complete local fields and abstracts transport credit.

## Initial findings before the supplement

- The readers use failure for both incomplete and rejected input. I retain continuation state across calls and signal failure when no completion can fit my limits. There is no end-of-stream callback. `integer_range` and `resource_limits` leave concrete bounds to the implementation. I accept feedback integers up to 2^62 − 1 in at most 10 total octets, including nonminimal forms within those bounds.
- `fault`, `feedback_error` and `oversize` give DecoderStreamError, mapped to 514 in the theories. I infer the API spelling `QPACK_DECODER_STREAM_ERROR`.
- `materialize` drops the never bit. Preserving it follows from the line representation, `protect` and the contract. The model does not supply an insertion heuristic or concrete serialization algorithm. The implementation has no machine-checked refinement proof.

## Local checks

Passed inline Python assertions using the capacity and name insertions of `HFQpackEx` with equivalent before-base lines, static and marked literals, split maximum stream ID acknowledgement, same-stream FIFO, blocked budget, cancellation, zero budget reuse, protected eviction, failed resize atomicity, invalid feedback, and 1,000 insert/ack cycles with a one-entry table. No peer or evaluator was consulted.

## Retest with HFQpackInput.v

The supplement resolves error spelling via `error_name`, confirms mark preservation via `marked_delivery`, and specifies incomplete slices via `decoder_slice`, `inspect` and `completable`. The integer limits remain a local choice. `critical_end` is outside the callback API.

I changed the check at the end of a feedback slice. Previously a prefix was saved whenever its integer could still fit. The new reader includes `respond`, so at least one syntactically possible continuation must also succeed in the current state. For instance, FF can start an acknowledgement under `read_feedback` but is already invalid under `decoder_input` with no pending stream ID at or above 127. I now match the integer's fixed low bits against eligible pending IDs and check the minimum possible increment against remaining insertions. Cancellation always permits a zero final group within the selected bounds.

Inline assertions passed for every split of acknowledgements of 127, 128, 255, 256 and 2^62 − 1, including empty slices. Additional passes covered incompatible low bits, duplicate acknowledgement prefixes following a committed acknowledgement, zero and impossible increments, a valid fragmented increment of 63, redundant zero groups and cancellation at and beyond the byte limit.
