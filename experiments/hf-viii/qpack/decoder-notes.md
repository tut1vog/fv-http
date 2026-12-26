# Decoder B

Inputs were INTERFACE.md and the supplied anonymous theories, including the
second-round HFQpackInput.v supplement. The Python
implementation uses byte operations and collections.deque. Its static pairs
come from QpackStatic.qpack_static and its Huffman codes from
HpackTables.huff_table, with a leading sentinel bit to preserve code lengths.

## Requirements used

- HFHpackWire.integer, literal, read_bits and padding specify prefix widths,
  continuation weights, length in encoded bytes, bit order, EOS failure and
  the trailing ones check. HFQpackWire.read_instruction, read_line and
  parse_section specify dispatch. The feedback writer inverts read_feedback.
- HFQpackTable.start, cost, discard_count, resolve and apply_instruction give
  zero initial capacity, absolute row numbering, oldest-first eviction and
  source lookup before eviction. Shrinking preserves the insertion count.
- HFQpackSection.reconstruct and section_base are evaluated on arrival.
  decode_section, minimum, expand and never_index determine delivery.
  An absolute index is retained until the stream head can be expanded.
- HFQpackState.blocked_ids counts distinct streams. HFQpackDecode.enqueue,
  decoder_step, acknowledge and emit_cancel govern admission, FIFO per stream,
  reporting and cancellation even before any section arrives.

## Choices and unresolved points

- Use reject_high=true per higher_choice. Drain available stream heads after
  each instruction and section, visiting streams in dictionary order. Send
  increments at the end of each receive for insertions still unreported after
  acknowledgements. Omit cancellation at maximum zero. At maximum zero,
  SetCapacity 0 succeeds per apply_instruction, although the encoder relation
  disallows sending any instruction there (HFQpackEx.decoder_dynamic_limit).
- HFQpackBridge.supporting_range and HFQpackWire.integer_range inform the
  chosen limits of ten bytes total and 2^62 minus one per incoming integer.
  No separate string or backlog limit is imposed. Repeatedly fragmenting a
  large literal pair can cause repeated parsing of the first literal.
- read_instruction returns None for both short and malformed input. The original
  incremental distinction was local. The supplement defines it below. Retain an incomplete suffix, fail on
  provable errors, and treat incomplete sections as malformed. The API has
  no control-stream EOF or transport flow-control operation.
- HFQpackBridge.error_code gives 512 and 513 for DecompressionFailed and
  EncoderStreamError. The external spellings QPACK_DECOMPRESSION_FAILED and
  QPACK_ENCODER_STREAM_ERROR were initially assumptions, now confirmed by HFQpackInput.error_name. ValueError cannot separately
  carry the error scope in HFQpackWire.oversize. The bridge's Headers event
  loses the never-index mark, so the harness triple takes it from each line.

## Local checks

Ran standalone assertions against HFQpackEx.post_bytes and insert_name_wire
at every two-slice boundary, with two blocked sections and an intervening
static section on one stream. Also checked excess blocked streams, cancellation,
all 99 static indices, each Huffman byte symbol, padding and EOS errors,
mixed before/after references and flags, integer round trips through 2^62
minus one, repeated duplicate/eviction and wrapping through 99 insertions,
and malformed instruction and section samples. All passed. Checks using
the transcribed tables test internal consistency only.

## Second-round review with HFQpackInput.v

The supplement's error_name confirms both spellings. marked_delivery and
marked_projection justify retaining never-index marks alongside the projection
to Headers. critical_end is outside the callback API.

encoder_slice uses inspect on encoder_input, including table effects. The
original parser could wait on an impossible prefix. For example, with maximum
20, the single byte 3f requires a capacity of at least 31. The revised parser
rejects it at once. It checks partial integer lower bounds, congruent name
indices, row size and unfinished Huffman paths. For an unfinished code it
tries every matching byte leaf. From the root, symbol lengths plus 0 to 7
bits of padding cover all lengths through 37 bits for at most one byte of
output. Adding a 30-bit symbol extends this contiguous range by 30 each time.
This makes the remaining output budget check exact without allocating the
missing suffix. Rejection uses instruction_fault, and only a complete
instruction commits table changes (instruction_commit). The proof of unique
verdict does not supply an executable completion test. This implementation
is a separately tested algorithm, without a mechanized equivalence proof.

Reran the original assertions. Added checks for 13 impossible prefixes and
seven completable fragments, one-byte delivery of each of 256 Huffman byte
symbols as an inserted name, and all 256 first bytes of a two-byte Huffman
name at four output budgets. Compared the last verdicts with enumeration of
all 256 possible final bytes using the complete decoder. All passed.
