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

`expr_hits` now treats a `MethodCall` argument that reaches the watched place
as a write when `Type.method` resolves to an in-module function whose
parameter is `mut`, or whose body writes the parameter (`param_written`, the
same memoized scan used for free functions). Several same-named bodies count
as a write. An unresolved method keeps the previous behaviour (no write).

## Evidence

- New tests, failing before the fix and passing after:
  - MIR: `method_writing_its_parameter_copies_the_store` (0 -> 1 copy, source
    and holder sides); `method_reading_its_parameter_does_not_copy` stays 0;
  - JIT: `method_writing_its_parameter_keeps_a_stored_snapshot`,
    `method_writing_the_holder_slot_keeps_the_source` (99 -> 19).
- Pending: a Stage 2 build with this seed.
