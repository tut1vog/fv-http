# HPACK encoder

I used INTERFACE.md and the anonymous theories only. I extracted the 61
byte pairs from HpackTables.v (static_table) in order. I inverted the integer
and raw literal readers in HFHpackWire.v and used the field tags, ordering,
context and forwarding rules in HFHpack.v. HFHpackTable.v supplies the cost,
eviction, lookup and size signalling rules.

## Choices and assumptions

- The interface requests dynamic indexing. I reuse an exact unmarked match,
  insert a fitting unmarked miss and send oversized misses without indexing.
  Marked occurrences always use Never, including exact matches. Only the
  name may be referenced in that form. The caller supplies sensitivity marks.
- I emit raw strings throughout. HFHpackWire.literal accepts these directly.
  There is no compression ratio target in the interface.
- I interpret history as actual capacity changes. Selecting the current
  capacity leaves the pending signals unchanged. Even a same-size explicit
  resize ends automatic tracking. The interface leaves recovery after a clamp
  open. I keep the clamped size until another explicit resize.
- Eviction happens on each change. Between blocks there are no insertions,
  so signalling the minimum changed size and then the final size if distinct
  reproduces the same surviving prefix. Empty blocks also carry pending updates.
- Legal settings and typed fields are assumed. An out-of-range local resize
  raises ValueError as API misuse. No transport or HTTP field validation.
  The encoder buffers one block and linearly scans the combined table per
  field. Python memory and sequence size constrain inputs. There are no
  additional integer or literal bounds.

## Independent checks

Compared bytes with HpackTables.v vectors c21, c23 (marked), c24 and the
successive c31–c33 requests. Compared the successive c51–c53 responses in
HFHpackEx.v after signalling capacity 256 separately. All matched. Additional
assertions passed for marked dynamic matches, shrink to zero and recovery,
explicit selection and clamping, exact fit, oversized bypass, and the
127 boundary for both indexed fields and literal lengths.

## Replay review

The later supplied HFHpackReplay.v confirms in choices that only changes
to actual capacity enter the log. Local maps to resize, and Confirmed maps
to settings with the selected size from the tracking policy above. The
theory permits any legal selection and leaves that policy open. The pending
minimum and current capacity suffice for signals. Immediate trimming agrees
with same_eviction, and subsequent insertions use that trimmed table as in
encode_replay. No implementation change was needed.

Rechecked clamp_restore (0 then 64 yields 20 3f 21 in hex). Enumerated all
35,953 legal four-event sequences of Local and Confirmed over 0, 33, 34,
67, 68, 102, 4096 and 8192. Starting with three 34-byte entries, checked
the update bytes against an explicit change log, the absence of repeated
signals, the final capacity and ceiling, the surviving rows and the rows
after another 34-byte field. All passed.
