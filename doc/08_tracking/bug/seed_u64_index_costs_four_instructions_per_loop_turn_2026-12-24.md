# Seed: a `u64` index costs four more instructions

**Status:** open, accepted for correctness, to be won back. **Severity:** P3 (speed). **Date:** 2026-12-24

`position_of_index` keeps a `u64` of 2^60 and more from being read as a negative position
(`seed_loses_struct_store_at_u64_index_2026-12-23`). It is not a compare: two masks, a shift and an `or`, shared by a read and a
store at the same index.

Copy loop `dst[i] = src[i]`, `i: u64`, 246 million elements, `native-build`, aarch64, pinned to one fast core, the seed
without and with the rule alternating, 15 runs each, processor time:

| Elements | without | with |
| --- | --- | --- |
| `[u8]` | 0.38 s (0.37 to 0.38) | 0.38 s (0.37 to 0.38) |
| `[u64]` | 0.69 s (0.69 to 0.70) | 0.78 s (0.78 to 1.09) |

The two seeds come from release 2d6841e1801 and 3abb0d3631a, so other changes between them are in the numbers too; the
machine code of both loops differs by the four instructions only, apart from moves and saved registers.

## Repair

The inlined readers already compare the index unsigned with the length and need no rule. The native bounds step gives the
stores such a check as well; then only the calls into the runtime keep the rule.
