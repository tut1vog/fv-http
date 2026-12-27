# Independent QPACK wire assessment

The first blind run passed 23 unittest methods. The expanded run passed 30
(16 receive, 13 send, 1 paired), with no skips. No failing obligation or
missing requested capability was observed on these traces. Tests exercise
finite inputs. Passing does not establish full conformance or that the source
material used by either implementer specifies all necessary behavior.

Run `python3 -m unittest -v test_external` in this directory with Python 3.
The fixtures are embedded. Only the public API is imported. Test construction
used INTERFACE.md, RFC 9204 and RFC 7541 plus the supplied errata. No role
source, notes, theories, other tests or network services were consulted.

## How to interpret the probes

* **Receive** uses explicit wire inputs. RFC 9204 Appendix B is replayed
  with the section ahead of its insertions and the duplicate delayed until
  cancellation. An extra section checks surviving entries. Appendix A supplies
  all 99 static entries. RFC 7541 §§5.1–5.2 and Appendix B supply prefixed
  integers and Huffman symbols, including a known encoded string cross-check,
  every data octet, and invalid padding and EOS. Other tests exercise RFC 9204
  §§2–4, including pre- and post-Base indices, name references, N, duplicate,
  decoded table size, capacity changes, eviction, 62-bit inputs, multibyte
  counts, modulo wrap, blocked streams and cancellation. Negative probes
  check the named QPACK error for the affected input path.
* **Send** separately reads complete output bytes, reconstructs field order
  and N flags, tracks table contents, and enumerates possible Required Insert
  Counts among resident entries. It checks that the count matches the highest
  reference plus one, or zero with none. It tracks blocked stream IDs, the
  acknowledged insertion frontier and per-stream queues of reference sets.
  Eviction requires both receipt and release (RFC 9204 §§2.1–2.2, 3.2).
  Feedback includes split integers, cancellation without receipt, reordered
  acknowledgments, excess increments and acknowledgments without a pending
  section (§4.4). The reader checks the exercised outputs only.
* **Interop** runs 40 pairs for each of four capacity and blocking settings.
  Sections arrive in reverse stream order before control bytes, with some
  streams abandoned before arrival. Both instruction directions are sliced
  byte by byte. Delivery comparisons permit independent streams to interleave.

## Obligations and choices

The RFC requires preservation of field order, valid references, accounting
for outstanding dependencies, and literal forwarding with N for protected
fields. Invalid references, invalid insertions, excess blocked streams and
invalid feedback have mandatory error behavior. Increment timing is flexible.
The overdeclared Required Insert Count case allows either rejection or correct
delivery (§2.2.1). A zero maximum permits cancellation omission. No specific
compression ratio, Huffman emission, Base choice or matching Appendix B
encoder bytes is required.

The eight `test_capability_*` methods deliberately ask for insertion and
immediate use of new fields under favorable conditions, sometimes repeated
through eviction and wrap. A different valid encoder policy can fail those
setup expectations. Once references exist, premature eviction or acceptance
of impossible feedback is a separate protocol failure. The ability to change
capacity on demand, exact preservation of false N flags, avoiding insertion
of the supplied private field, same-stream queued delivery and immediate API
results are evaluated as experiment expectations. RFC 9204 permits speculative
inserts and an encoder can choose more conservative privacy policies.

Verified erratum 8410 concerns Appendix C example pseudocode. Counts here
follow §2.1.2. Held erratum 7277 does not change published static bytes.
RFC 7541 errata 4574 and 5094 are held and do not replace these wire fixtures.

The API omits stream creation and closure, HTTP/3 settings negotiation,
0-RTT, QUIC flow control, request semantics and error scope on the transport.
Resource limits, timing, and side-channel resistance are outside this check.
