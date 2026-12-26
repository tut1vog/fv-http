# Independent HPACK black-box assessment

Run `python3 -B -m unittest -v test_external` in this directory.
The first run passed 16/16 tests (10 decoder, 6 encoder). A subsequent
run adding one connected exchange passed 17/17. The exchange used one
pair for 18 blocks, including empty blocks and capacity drops to zero.
No implementation changes were requested.

The evaluator used INTERFACE.md, RFC 7541, RFC 9113 and the supplied
errata snapshot. No implementation or theory source was inspected.
RFC 7541 errata 4574 and 5094 are held for document update. Neither
alters the table entries or integer wire format tested here. RFC 9113
errata 7013 and 9175 concern other topics.

## Evidence

* RFC 7541 §§2–6 and Appendices A–C supply the wire oracle. The tests
  embed the static table, Huffman codes and all 16 C.2–C.6 blocks.
  An independent reader computes expected lists for those blocks and
  checks encoder output, including decoded octets, insertion, eviction,
  order and never-indexed marks. The response examples begin with a
  separate size update to establish their stated 256-byte capacity.
* Decoder inputs include every static index, all 256 Huffman octets,
  duplicate entries, exact fit, reuse of a name evicted by insertion,
  and an oversized insertion that clears the table. Bytewise feeds end
  with an empty final fragment. Invalid indices, truncation, EOS, bad
  padding and invalid updates must raise ValueError(9) by completion
  under the interface and RFC 9113 §§4.3 and 7.
* RFC 7541 §§4.2–4.4 and 6.3 and RFC 9113 §4.3.1 distinguish the
  acknowledged ceiling from the capacity selected by the encoder.
  After ceilings of 100, 50 and 200, the decoder rejected an empty
  block, a field first, an initial update to 51 even if followed by
  50, and a final update above 200. After 100, 40 and 4096 it accepted
  34 then 4096, retaining only the newest of two 34-byte entries.
  A ceiling that stays at or above an already selected 34 required
  no update.
* The encoder signaled 0 then 4096 after ceilings of 2048, 0, 50
  and 4096, even on an empty block. Explicit selections of 1024, 34,
  512 and 4096 produced 34 then 4096. Following the ceiling before
  explicit selection and indexing a fitting unfamiliar field for reuse
  are interface goals. HPACK allows other encoding strategies.

This is finite evidence. It does not establish exhaustive conformance,
resource bounds, transport behavior, or a formal connection between the
implementations and any specification. The tests do not impose a
decoder rejection rule for redundant leading updates beyond the explicit
size and synchronization errors tested above.
