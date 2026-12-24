# Native: `fold` with a tuple, optional or dictionary accumulator gives wrong values

Status: open. Severity: P1, silent wrong values or a crash.
Found in review 157 on release/1.0.0, native LLVM, linux aarch64.

| program | wanted | native |
|---|---|---|
| `["a", "bc"].fold((0, "z"), \a, x: (a.0 + x.len(), a.1 + x))`, then `r.1` | `zabc` | an address |
| `[1.5, 2.5].fold((0.0, 0), \a, x: (a.0 + x, a.1 + 1))`, then `r.0` | `4.0` | an address |
| `val s: text? = None`, `["a", "bc"].fold(s, \a, x: if a == None: Some(x) else: a)` | `a` | an address |
| the same with `f64?` over `[2.5, 1.5]` | `2.5` | `0` |
| `d: Dict<text, i64> = {}`, `["a", "b"].fold(d, \a, x: ...)` that sets `a[x]` | two entries | crash |
| `d: Dict<i64, i64>` over `[4, 5]` | two entries | wrong |

`fold_needs_types_v1` does not name these accumulators, so they go through the
lifted callback, whose words carry no type.

A list accumulator over integers with a `return` in the callback had the same
defect (an address, or length 0). It is a compile error since the change for
native_list_callbacks_wrong_for_slices_and_f64_fold_2026-12-24; it can be allowed
when native_return_in_inlined_callback_leaves_caller_2026-12-24 is repaired.
