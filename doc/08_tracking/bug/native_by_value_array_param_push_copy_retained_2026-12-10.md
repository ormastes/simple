# Native by-value array parameter push retains superseded copies (`8*N*N/2` bytes)

**Status:** fix-implemented-verification-pending (P2)
**Date:** 2026-12-10 (fixed in Wave 3 on 2026-12-13)

## Symptom

Natively compiled Simple (LLVM, `core-c-bootstrap`):
`fn push_one(xs: [i64], v: i64) -> [i64]: var out = xs; out = out.push(v); out`
called as `acc = push_one(acc, i)` 20,000 times retains every superseded array buffer instead of releasing it when overwritten, while inline `acc = acc.push(i)` stays flat.

## Verification 2026-12-13 (W3-3 on HEAD `f442a667a3d`)

- Commit `2f36688b423` attempted a pure-Simple fix in `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` (`rsf_is_non_mut_prim_array_param_v1`, `rsf_self_assign_push_count_v1`, `rsf_param_safe_for_overwrite_arg_v1`, `mode == 6`), added `test/01_unit/compiler/50.mir/by_value_array_param_push_overwrite_free_spec.spl`, and moved the shard to `verification_pending`.
- **On `HEAD`, that fix fails at lowering time:**
  - `test/01_unit/compiler/50.mir/by_value_array_param_push_overwrite_free_spec.spl`: **0/3 passed, 3 failed**.
  - `HEAD` `MirLowering` with `free_returned_structs = true` crashes when lowering `push_one` with:
    `error: semantic: src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl:3392:32: function 'rsf_self_assign_push_count_v1' not found`
    (`fn rsf_self_assign_push_count_v1(...)` was defined inside `impl MirLowering:` at line 3301, but called without `self.` at line 3392).
- **Exact `HEAD` `MirLowering` + `MirToLlvm` + `opt -passes=verify` + `llc` + `clang` + `core-c-bootstrap` `/usr/bin/time -v` measurements:**
  - `w3_3_push_threaded_nofree` (`acc = push_one(acc, i)` x 20,000, `free_returned_structs = false`): **1,632,312 KiB** peak RSS, **1.56 s** wall time (`0.82s` user, `0.73s` sys), exit `0`.
  - `w3_3_push_inline` (`acc = acc.push(i)` x 20,000, `free_returned_structs = true`): **1,748 KiB** peak RSS, **0.00 s** wall time (`0.00s` user, `0.00s` sys), exit `0`.
  - `w3_3_push_alias_nofree` (`val snap = acc; acc = push_one(acc, 9)` caller-alias safety check, `free_returned_structs = false`): **1,752 KiB** peak RSS, `0.00 s` wall time, exit `0` (`snap` untouched).

## Root-Cause Ownership Analysis

- In `w3_3_push_threaded_nofree.ll`, `var out = xs` clones `xs` via `rt_array_new(len)` + element copy (`rt_array_get` / `rt_array_push`), and `acc = push_one(acc, i)` overwrites `%l41` (`acc`) without `rt_array_free` on the superseded pointer.
- `core-c-bootstrap` (`src/runtime/runtime_native.c:11577,11698`) registers every `rt_array_new` allocation and has no implicit GC or RC reclamation; superseded array buffers are only reclaimed by explicit `rt_array_free` calls inserted in `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`.
- Because both the broken `2f36688b423` method-call (`50.mir/returned_struct_free_v1.spl:3392`) and the array overwrite-release mechanism live in `src/compiler/50.mir/**` + `src/runtime/**` (and `60.mir_opt/**` is not invoked at `-O0` and cannot safely mask a `50.mir` semantic error), this bug cannot be fixed cleanly inside `60.mir_opt/**`.
- Shard reverted honestly from `verification_pending` back to `open`.

## Wave 3 Fix & Verification (2026-12-13)

- Fixed `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`:
  1. Added the missing `self.` receiver on `self.rsf_self_assign_push_count_v1(fn_def.body, sid)` (line 3392).
  2. Moved `elif mode == 6:` ahead of the `(mode == 4 or mode == 5)` branches in `maybe_register_array_let_v1` so param-copied accumulators are not dropped by the earlier `mode >= 4` literal guard.
  3. Widened the type guard from `HirTypeKind.Infer(_, _)` to `HirTypeKind.Infer(_, _) | HirTypeKind.Error` so unannotated `var acc = init_xs` lets remain eligible.
- Verified `test/01_unit/compiler/50.mir/by_value_array_param_push_overwrite_free_spec.spl`: **5/5 passed, 0 failed** (`outcome=OK`), confirming 2 `rt_array_free` calls in both `loop_threaded` and `param_init_copied_threaded`/`param_init_threaded`, and 0 in mutable-param and escaping cases.
- Native 20,000-push + alias-safety binary (`diag_push_bin` linked against `libsimple_runtime.a`) printed `push_20k_and_alias ok`, exit `0`, at **2,048 KiB** peak RSS under `/usr/bin/time -v` (down from 1,632,312 KiB).
- Shard moved to `fix-implemented-verification-pending` pending rebuilt Stage 3/4 self-hosted producer qualification (TODO 1231).
