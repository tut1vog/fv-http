# Decoder notes

I used INTERFACE.md and the supplied anonymous Rocq sources only. The Python file embeds the two tables mechanically transcribed from HpackTables.v. It needs no source files at runtime.

* HFHpackWire.v supplies prefix integers, literal lengths in encoded octets, bit order, the non-byte leaf rejection and the all-ones padding rule.
* HFHpackTable.v supplies one-based lookup, newest-first insertion and retention of the longest prefix that fits. Oversize insertion clears the table. Name lookup happens before insertion.
* HFHpack.v supplies the four forms, context, acknowledge, parse, obeys and receive. The output uses the marked fields with only Never projected to true, since plain would discard that information. I mapped connection_fault to integer 9 via HFH2Frames.v and HFH2DetailCodes.v.
* HFHpackLimits.v requires finite bounds for accepts. I chose the example limits16 from HFH2Compression.v for each integer, including indexes and encoded literal lengths. The maximum is 4294967295 and the representation can occupy up to 16 bytes including the prefix. Redundant zero groups within those bounds are accepted.

## Decisions and limits

I buffer a complete block until final and retain the table between calls. Memory must accommodate the block, decoded fields and table. There is no additional field count or aggregate size cap. A failed context must be discarded. I assume synchronized settings between blocks and leave HTTP message validation to the caller.

I follow receive for update acceptance. A minimum acknowledged ceiling below the previous actual capacity requires the first update to be at most that minimum, even for an otherwise empty block. Every update must precede all fields and respect the latest ceiling. The encoder's scheduled predicate is separate. I found no corresponding count or ordering check beyond those conditions in receive, so extra leading updates are accepted. Whether a stricter receiver should enforce sender scheduling is left to independent evaluation.

## Independent checks

I decoded the 16 blocks in HFHpackEx.v one octet per fragment with an empty final fragment, comparing against the supplied fields and the Never occurrence. For the response sequences I established capacity 256 with a setting and an update. I also checked rotations of all 256 byte codes, malformed padding and forbidden leaf, truncated data, invalid indexes, update placement, shrink followed by recovery, integer bounds, dynamic name reuse and oversize eviction.

## Replay follow-up

After the initial implementation I also read the supplied HFHpackReplay.v. Its choices_valid keeps the receiver's current table unchanged between blocks. parse_replay applies all wire resizes before incremental insertions, and same_eviction and synchronized explain why scheduled signals reproduce the sender's table. These match the existing settings and feed behavior. They add no receiver check on the number of leading updates.

I reran the original checks and the clamp_restore example (settings 0 then 64, block 20 3f 21 in hex). I also tested all 1,296 four-step local size histories over {0, 33, 34, 68, 102, 120} with three 34-byte entries. After sending the minimum and, when different, final size, indexed reads, a fresh insertion, final capacity and retained rows matched direct stepwise eviction in every case. No decoder change was needed.
