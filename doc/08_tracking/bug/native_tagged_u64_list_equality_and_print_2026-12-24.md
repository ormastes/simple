# Native: a `[u64]` from an `if` or `match` arm compares unequal and prints signed above 2^63

**Status:** open
**Severity:** P2, silent wrong value
**Found:** 2026-12-24, review 127 (probe d, cases 9 and 10), wrong on release d55e108d5c0 as well

```
val packed: [u64] = [5u64, 18446744073709551615]
val branch: [u64] = if packed.len() == 2: [5u64, 18446744073709551615] else: []
print "{branch == packed} {packed == branch}"   # false false, expected true true
print "{branch}"                                # [5, -1], expected [5, 18446744073709551615]
print "{branch[1]}"                             # 18446744073709551615, right
```

The declared type does not reach a literal in an arm, a dict value or an inner
list of `[[u64]]`. The list is tagged, and a number without a suffix that is
2^63 or more is stored in a signed box. The runtime compares and prints the box
as a signed number. Values below 2^63 are right.

Repair: give the literal in these places the declared element type, as
`int_slot_value_v1` (`src/compiler/50.mir/mir_lowering_stmts.spl`) does for the
narrow integer types. The list is then packed, or has unsigned boxes.
