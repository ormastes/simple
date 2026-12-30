# A binding from an `if` with a narrow integer arm and a literal arm is not narrow

**Status:** FIXED (P2, verified 2026-12-27 wave1a-vp-verify)
**Found:** 2026-12-24, while checking the arm join (reviews 86 and 89)

## What is wrong

```simple
fn keep8(n: i8, c: bool) -> i64:
    val s = if c: n else: -1
    (s + s) as i64
```

`keep8(100i8, true)` gives 200 on both lanes. With two i8 arms (`if c: n else: m`) the same sum gives -56: an i8 wraps. The same with a plain literal arm (`else: 1`).

The binding `s` has no type when one arm is a literal, so `s + s` is done in 64 bits. By decision 22 the literal takes the type of the other arm, so `s` is an i8.

Both lanes agree, and the value is the same on release before the arm join branch (old release `63914034d07`: 200 200 -56).

## Not repaired

Found beside the arm join; the join itself converts nothing here, because the arms have one type. The repair is in the binding's type (`binding_branch_join`): a literal arm beside one integer type gives that type.

## Related

- `native_if_match_value_takes_first_arm_type_2026-12-23`
