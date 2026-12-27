# Native: a u64 above 2^63 in a `list` is calculated and ordered as a signed number

**Status:** VERIFICATION_PENDING (2026-12-27; C runtime fixed, awaiting rebuilt Stage-4 RC binary)
**Date:** 2026-12-24

`d: list` holding `[9223372036854775818 as u64, 8 as u64]`:

| Program | Release 2f27e95dcbb | With `work/rel100-list-any-land-c21f` | Interpreter |
| --- | --- | --- | --- |
| `d[0] - 1` | -9223372036854775799 | -9223372036854775799 | 9223372036854775817 |
| `d[0] / 2` | -4611686018427387899 | -4611686018427387899 | 4611686018427387909 |
| `d[0] > d[1]` | true | false | true |

The `true` of release is chance: it compared the address of the box with the word of 8. The helpers `rt_any_sub`, `rt_any_div` and the
ordered `rt_any_*` (runtime_any_ops.c, core_any_ops.spl) read both sides with `rt_value_as_int`, so the unsigned box is taken as signed.
Decision 22 (u64 beside a narrower unsigned type is u64) is the rule to follow; the helpers have to ask for the kind of the box.
