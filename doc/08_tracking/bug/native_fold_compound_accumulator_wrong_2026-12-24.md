# Native: `fold` with a tuple, optional or dictionary accumulator gives wrong values

Status: CLOSED (2026-12-27). Severity: P1, silent wrong values or a crash.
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

## Repair, 2026-12-25 (verification pending)

A start value that is a tuple, an option or a dictionary is lowered as the loop the
fold stands for: `var a = start`, then `a = body` for each element
(`lower_array_fold_var_v1`, `fold_start_is_compound_v1` in
`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`). The declaration
and the assignment are the statements of a written loop, so the accumulator has
what a variable of its type has. A named function with such a start value is a
compile error, as before for lists. For a callback that can leave early, see below.

### Correction, 2026-12-26: a callback with `return` or `?`

The first form of the repair (db78fedf6eb) refused every such callback over a
compound start value, and its description said these folds were wrong before.
That is not so for integers: with an integer option or a tuple of integers as
start, the lifted callback was right (`[1, 2, 3].fold(Some(0), \a, x: Some(a? + x))`
printed 6, a `return a` in the callback printed 3 and `3 2`). The loop form has no
place for the early exit, so these folds take the lifted callback again
(`fold_callback_stays_v1`). Only a start value with text or a dictionary stays a
compile error (`fold_start_bears_text_v1`): there the lifted callback printed an
address or crashed. The right value for those needs the loop form to call the
callback as a typed function; not done.

Measured with the compiler sources on the seed (LLVM, C runtime), spec
`test/01_unit/compiler/mir/list_callback_types_native_spec.spl`, fixture
`test/fixtures/compiler/list_callback_types/fold_compound.spl`.

Not repaired here, and not a fold fault: an option that is a member of a tuple and
comes from an `if` (`(if a.0 == None: Some(x) else: a.0, n)`) prints an address in
a written loop too. See
`native_tuple_optional_member_from_branch_is_address_2026-12-25`.

A real `native-build` with a compiler that contains this change has not been run.
