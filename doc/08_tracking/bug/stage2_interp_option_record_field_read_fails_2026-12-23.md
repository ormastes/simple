# Stage 2 `run` cannot read a field of a record returned as `T?`

**Status:** VERIFICATION PENDING (P2): fixed in source, no Stage 2 built from it yet
**Date:** 2026-12-23

`test/fixtures/repro/bugclose_c2/option_record_field.spl` prints `true true` on the seed and as a native program. Stage 2
`run` stops with `field access on non-struct value`.

The interpreter wraps the result of a `-> T?` function in `Some`. The field read did not open it. The fix opens a present
option before the read, in `src/compiler/70.backend/backend/interpreter_expr.spl`. A field read of `None` is still an error.

Spec: `test/01_unit/compiler/backend/interpreter_option_record_field_spec.spl`, 1/3 before and 3/3 after.

Found through `persistent_sorted_map_spec.spl`, which compiles under Stage 2 now and stopped at its first `get`.

## What is left

The fix covers field reads only. In Stage 2 `run`, on a `C?` local after a `!= None` test, these still stop with an error; the
seed runs them:

| Statement | Error |
|---|---|
| `s.n = 9` | field assignment target must be a class instance |
| `s.bump()` | unresolved method call: bump (receiver kind option) |
| `s.items.push(3)` | field access on non-struct value |

The write error comes from `exec_assign_stmt` in `interpreter_places.spl` (line 1135, found by reading).
`assign_compound_place` (near line 718) and `store_place` (near line 878) have the same gap. The builds used are from before
the field read fix, so `s.items.push(3)` may get further with it.

What native code does for these on a `None` value is unverified. The native method call gives a wrong value without an error:
`native_optional_class_local_method_gets_option_box_2026-12-23`.
