# `var b = a` for a Dict copies on the interpreter and aliases in native code

**Status:** verification_pending (P2)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`var b = a` for a Dict followed by a store into `b`: the interpreter leaves `a` unchanged (a copy), native code changes `a` too (an alias). Found by review 82. Same on the base. Related, not repaired here: the session working on record copies (130327) has the same topic for records.

## Repair, 2026-12-29

Added package-private `mir_copy_dict_value_v1` in `src/compiler/50.mir/_MirLoweringExpr/calls_lambda_capture_v1.spl` using universal runtime primitives (`rt_dict_len`, `rt_dict_new`, `rt_dict_keys`, `rt_array_len`, `rt_array_get`, `rt_dict_get`, `rt_dict_set`, `rt_array_free`) bound directly to an SSA local so M6 drop analysis classifies the copy as `M6_DROP_DICT_SHALLOW`. Hooked into `src/compiler/50.mir/mir_lowering_stmts.spl` (when target or source variable is reassignable, keeping read-only `val` aliases zero-copy) and `src/compiler/50.mir/_MirLoweringStmts/assignments_v1.spl`. Verified by `test/01_unit/compiler/mir/dict_var_copy_native_spec.spl` (4/4 PASS via seed interpreter, LLVM IR, M6 shallow-drop check, `ae_run`, and `native_program_output`); awaiting rebuilt Stage-3a self-hosted compiler verification.
