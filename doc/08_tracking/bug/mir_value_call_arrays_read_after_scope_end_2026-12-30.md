# A program of several modules crashes the compiler: value-call arrays read after their scope ended

- **Date:** 2026-12-30
- **Severity:** High. `native-build` of a program with imports dies at random.
- **Area:** `src/compiler/50.mir/_MirLoweringExpr/expr_call_return_v1.spl`,
  `src/compiler/50.mir/_MirLowering/module_lowering.spl`
- **Introduced by:** 5a0b92b5808

## Symptom

`native-build` of the 7-module JSON test program ends in one of:

- a worker SIGSEGV in `MirLowering.unit_value_settle_v1`
- `error: semantic: array index out of bounds: index is 78 but length is 1`

With the release compiler about 1 build in 8 succeeded.

## Root cause

`_mir_value_call_keys_v1` and `_mir_value_call_places_v1` are module variables.
A push or a slice allocates their storage in the transient scope of the module
that is lowered. The scope frees it at its end. The next user of the variables
reads freed memory. The scope ends after a module and also at each per-function
checkpoint inside a module.

## Fix

PR #22462. `unit_value_done_v1` removes entries with `pop` and does not assign a
slice. A push changes the array in place, and its buffer grows with a plain
`realloc`. So the variables keep the arrays made at program start, and no scope
owns them. Each `unit_value_expect_*` has its `unit_value_done_v1` on every path,
so no freed text stays in the arrays after a scope.

Do not make the arrays new (`= []`) inside a scope: that gives their storage to
the scope again.

PR #22462 also promotes `rsf_body_flags_cache` at the checkpoint. That part is
probably needed too: a compiler that made the arrays new but did not have it
failed 1 of 4 builds with one process per file, with the same out-of-bounds
error in `serializer.spl` (19 functions).

## Result

Native build of the JSON test program, one process per file, 6 GB limit:

| Compiler | Builds that crashed |
| --- | --- |
| before the fix | 3 of 8 |
| with PR #22462 | 0 of 25, and 0 of 1 with a 14 GB limit |

Before the fix, with all modules in one process: 5 of 8. That mode was not run
with the fix.

## The same flaw in a module table, fixed 2026-12-30

`_rsf_fresh_scalar_prim_array_returns_v1` (`returned_struct_free_arrays_v1.spl`)
is filled before the functions of a module are lowered and read while they are
lowered. A module with more than 16 functions ends the scope between the two,
and nothing promoted the table. Counted with gdb in the release compiler
(1c3b393158c, one process) on a program with 24 functions that each store a
fresh `[i64]` into a `list` field: 24 reads, the last 9 after the first
checkpoint, on a freed table (length -1).

Effect: functions after the checkpoint do not free the replaced boxed numbers.
4.2 M stores of two floats kept 388 MB; the same loops in functions before the
checkpoint kept 1 MB. No crash was observed.

Fix: `rsf_module_tables_promote_v1`, called at the function checkpoint. With the
fix all 24 reads see the live table.

Still open: `_rsf_owned_struct_array_fields_v1` (`SIMPLE_NATIVE_TEXT_RC=3` only)
is filled in the prescan scope of the driver (`driver_pipeline_lowering.spl`),
which ends without keeping it, so it is freed before any module is lowered. Found
by reading in the review, not measured. The checkpoint is too late to keep it.

Test: `sh test/01_unit/compiler/50.mir/native/peak_memory.shs <simple>`, program
`peak_list_field_numbers_late_function`: 98 MB before, 1.6 MB after.
