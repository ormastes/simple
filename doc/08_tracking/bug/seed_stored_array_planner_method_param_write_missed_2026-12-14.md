# Seed copy planner misses writes through a user method's array parameter

**Filed:** 2026-12-14 (release/1.0.0, follow-up to the #16816 review P1s)
**Status:** fix-implemented-verification-pending
**Area:** Rust seed MIR lowering, `src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`
**Related:** `seed_shares_stored_arrays_value_semantics_2026-12-13.md`,
`seed_stored_array_planner_holder_names_blowup_2026-12-13.md`

## Symptom

The stored-array copy planner (from #16816) copies a stored array only when a
later write may reach the source or the holder. A write through a by-value
parameter of an in-module **free function** counted (`set_at(a, 0, 9)`), but
the same write through a **user method** did not:

```
class Writer:
    n: i64

    fn put(data: [i64]):
        data[0] = 9

fn main() -> i64:
    var a = [1, 2]
    val rows = [a]
    val w = Writer(n: 0)
    w.put(a)                       # or w.put(rows[0])
    return rows[0][0] * 10 + a[0]  # expected 19, JIT returned 99
```

The snapshot in `rows` saw the 9, on both the source side (`w.put(a)`) and
the holder side (`w.put(rows[0])`).

## Re-check of the other #16816 review P1s at 72a279fbf2f

All were already closed on the tip and are pinned by existing tests:

- a parameter source with the holder written:
  `holder_write_is_visible_to_parameter_caller_without_a_local_read`;
- a write through a non-`mut` free-function callee:
  `writing_through_a_by_value_parameter_preserves_earlier_stores` and the JIT
  test `by_value_writer_changes_the_argument_but_not_a_stored_snapshot`;
- a `me` method on the source's owner:
  `method_on_source_owner_can_write_the_stored_field`;
- a rebinding ending the scan: `self_rebinding_does_not_end_the_mutation_scan`.

## Fix

`expr_hits` treats a method-call argument that reaches the watched place as a
write unless the call is proven not to write it:

- **Builtin receivers** (array, dict, string, numbers, bool, char, tuples,
  SIMD, nil): their methods never write an argument, so these are not writes.
- **A single resolvable in-module method** (`Type.method`): a write when the
  parameter is `mut`, or when its body writes it (the same memoized
  `param_written` scan used for free functions).
- **Everything else counts as a write:** a trait-typed or type-parameter
  receiver, a receiver type with no name, a method not found in this module
  (another module, a trait default), same-named overloads, a trait
  declaration, or a position past the declared parameters.

Free-function calls get the same rule for **imported callees with no body in
this module** (`imported_function_names`): a write.

This is conservative. Where the planner cannot see a body, it copies, which
is the behaviour before #16816.

The first version of this fix (commit 1) still treated an unresolved method
as "no write". An Opus review found the trait/type-parameter counterexample,
`fn f(p: Putter): ... p.put(a)`, which the seed lowered with 0 copies and the
JIT ran as 99. Commit 2 closes it.

## Evidence

- New tests, failing before the fix and passing after (trait and generic cases added in commit 2):
  - MIR: `method_writing_its_parameter_copies_the_store` (0 -> 1 copy, source
    and holder sides); `method_reading_its_parameter_does_not_copy` stays 0;
  - JIT: `method_writing_its_parameter_keeps_a_stored_snapshot`,
    `method_writing_the_holder_slot_keeps_the_source` (99 -> 19).
- Pending: a Stage 2 build with this seed.
- Commit 2 tests (0 copies / JIT 99 before, passing after):
  - MIR: `trait_receiver_method_argument_counts_as_a_write`,
    `generic_receiver_method_argument_counts_as_a_write`;
  - JIT: `trait_receiver_method_write_keeps_a_stored_snapshot`,
    `generic_receiver_method_write_keeps_a_stored_snapshot`.

## Not claimed

This is not proof that the planner has no other missed copies. It closes the
method-call and imported-callee shapes named here. Closure-value calls
(`cb(a)` through a local function value) are still not counted as writes.
