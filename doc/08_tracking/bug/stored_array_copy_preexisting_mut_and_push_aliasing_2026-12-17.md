# Stored-array copy: pre-existing mut-param and struct-push aliasing cases

- **Date:** 2026-12-17
- **Status:** CLOSED (P2), fixed in the seed JIT on 2026-12-18; red and green in `doc/08_tracking/evidence/rel100_c21f_stage4_rows_2026-12-23.md`
- **PR:** #17960 (`work/rel100-copy-planner-fixfwd-20261216`) review finding
- **Component:** `src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`

## Summary

Four same-as-base (`49f747e0fc7`) compiled-lane (JIT) mismatches vs the interpreter identified during the independent review of PR #17960 that did not yet have a dedicated bug record:

1. **`g(b, b)` with overwritten `mut xs`:** passing the same array/struct twice where a `mut` parameter is overwritten (`xs = ...`) while the other parameter still aliases or reads the original buffer.
2. **`h.absorb(h.items)`:** passing a field of a receiver as an argument to a `me` method on the same receiver (`h`), where the receiver and argument alias the same underlying array.
3. **Reassigned `mut` parameter not reaching caller:** reassigning a `mut` array/struct parameter inside a callee fails to propagate the new binding back to the caller on the compiled lane in cases where writeback is not wired.
4. **Pushing a struct then mutating the source:** pushing a value struct holding an array field onto an array (`out.push(v)`), then mutating `v`'s array field (or `out[0]`'s array field), shares the array buffer on the compiled lane (related to `value_struct_array_push_keeps_no_copy_2026-12-16`).

## Scope

All four cases reproduce identically on base `49f747e0fc7` and PR #17960 (not regressions introduced by PR #17960).
