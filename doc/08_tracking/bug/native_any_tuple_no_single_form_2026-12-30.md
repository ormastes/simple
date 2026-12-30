# A tuple in an `any` has no one form in native code

- Status: open. The crash of rc.90 is removed by undoing the boxing; the wrong values of rc.87 stay.
- Severity: P1: wrong values without an error. Date: 2026-12-30.
- Spec: `test/01_unit/compiler/50.mir/any_tuple_call_form_spec.spl` (the call and `v.N` use the same form)

## Symptom

```
fn kind(v: any) -> text:
    v.0
fn mk() -> any?:
    ("string", "x")
fn main() -> i64:
    print kind(("string", "x"))     # rc.90: 139; rc.87, rc.89: right
    print kind(mk())                # rc.87, rc.89: 139, also for nil
    0
```

## Cause

A native tuple is a block without length or member types. A runtime tuple (`rt_tuple_new`) has both.

1. ed314b9d209 (in rc.90, not in rc.87) made a runtime tuple at calls with an `any` parameter, so that `==` could
   compare members. `v.0` still read a native block: a crash or a wrong value. A dict, a list, a `val`, a return,
   an `any?` and an `any` slot of a tuple kept the native block.
2. Without that commit an `any` holds the bare address. `v.N` has no member type, so where the place that takes the
   value does not name one, text and bool come out as numbers and an f64 as its bits. `==` compares two addresses.
3. An `any?` goes into an `any` parameter as the Option object: the JSON crash of rc.87.

## What was done

The tuple boxing of ed314b9d209 is undone in the compiler. Its other part stays: a method call turns an optional or a
unit into its plain value for an `any` parameter. Its two specs stay as they are and are red, see
`native_spec_matcher_aggregate_equality_and_truthiness_2026-12-24`.

## Measured, natively on Linux

448 cells: a way in, a place it goes to, read as `any` or as the tuple type;
members text, i64, f64, bool, nil, record.

| | rc.87 | rc.90 | without the boxing |
|---|---|---|---|
| right | 206 | 207 | 207 |
| wrong value, no error | 223 | 229 | 238 |
| crash | 17 | 12 | 3 |
| refused | 2 | 0 | 0 |
| right in rc.87, lost here | - | 0 | 0 |
| crash that rc.87 does not have | - | 9 | 0 |
| `==` of two `any` (18 checks), right | 9 | 18 | 13, the 5 others are tuples |

rc.87 and rc.90 are the released compilers. The last column is commit ad23d5ff7f6: its compiler run by the seed, the IR
linked and run on Linux.

## Known faults that stay

- Text, f64 and bool out of an `any` tuple come out as raw numbers where the reading place names no type. An f64 is
  wrong even with a declared result (`fn f(v: any) -> f64: v.1`).
- Two equal tuples compare as unequal through `any`, without an error.
- A tuple inside a tuple crashes when it is read back through `any` (139), as in rc.87.
- An `any?` handed to an `any` parameter arrives as the Option object: exit 139 in programs that read
  `std.common.json` values, as in rc.87.

## What a proper fix needs

A first attempt is on the local branch `work/r4-any-tuple-wip-20261230` (e93a9763bf7). It got most places right and
failed at the arms of an `if`: `val p: (text, i64) = if yes: v else: ("no", 0)` was right in rc.87 and wrong there.

- One form for a tuple in an `any` everywhere: the runtime tuple. A native block cannot be compared or read
  without its type. A half conversion is worse than none.
- The form is decided at the entry, by one helper that every way in calls (`enter_any_v1`): call, method call, dict,
  list, push, store, `val`, assignment, return, field, `any?`, `Ok`/`Err`, enum payload, closure, slot of a tuple.
- One helper for the way out into a typed place (`leave_any_v1`), which makes a native block again.
- Arms included: each arm of an `if` and a `match` is converted to the type of the place, before the join.
  `lower_if` does not send its first arm through `adapt_join_arm_v1`; that is the likely place where the
  attempt broke, not proven.
- Then the readers: `v.N`, `val (a, b) = v`, `match`, `==`, printing.
- The 448 cells are the test. No cell that is right today may become wrong.

Related: `2026-11-13_any_positional_tuple_read_routed_to_rt_index_get`, `native_dict_any_tuple_ptr_shift_2026-12-07`.
