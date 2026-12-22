# Synthetic relay: source audit (PC125)

Not an HTTP implementation: the synthetic component of
[`docs/pc-method.md`](../../../docs/pc-method.md) (PC125), used only to
check that the method's tools take a new component without a change.

| 编号 | 发现 |
| --- | --- |
| FA | none |

`relay_recv` refuses a chunk only when more than `RELAY_CAP` bytes would be
held; under S7 (`max <= RELAY_CAP`) the run never gets there, so `SStep`
has no refusal.  `relay_move` and `relay_flush` do nothing when their
condition fails, which is no step.
