# Lane VP-L2 — Common Essential VP Bug Closure Evidence (Unclassified Native Batch)

- **Date:** 2026-12-27
- **Lane:** `VP-L2` (`work/rel100-vp-l2-unclassified-20261227`)
- **Host / Environment:** `linux_aarch64`
- **Base Source SHA:** `1224139c659904c737009910f86a85f791d1b580`
- **Local Test Runner Binary:** `/home/yoon/dev/simple/bin/local/simple` (`sha256=8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`) with `CLANG=/usr/lib/llvm-18/bin/clang`, `SIMPLE_FILE_WORKERS=1`, `SIMPLE_LIB=src`
- **Admitted Stage-2 Compiler Binary:** `/home/yoon/.cache/rel100-boot/out/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple` (`sha256=058249da04f49b2f6206e256aa301aa6cf440cb0d9f674a5cc67857a14352779`, admitted from `b4765dcc2d56fc09a4574cf05ff552e1090870c7` via `admission.env` `simple-bootstrap-stage2-admission-v2`, LLVM 23.1.0 + `core-c-bootstrap` runtime authority)

---

## 1. Compiler Merge-Skew Repair Required for MIR Inline Struct Lambda Lowering

During SSpec verification of `test/01_unit/compiler/mir/list_callback_types_native_spec.spl`, example 1 (`folds with outer variables and every kind of start value`) failed on current `HEAD` with:
- `semantic: src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl:7930:9: in call to struct_param_builtin_operand_v1: function expects argument for parameter 'depth', but none was provided`
- Root cause: `f31da5912560` updated `struct_param_let_inits_v1` in `src/compiler/50.mir/_MirLowering/function_lowering.spl:191` to return `(Dict<i64, HirStmt>, Dict<i64, bool>)` and added `builtin_for_vars: Dict<i64, bool>` to `struct_param_builtin_operand_v1` (`function_lowering.spl:224`), while `rsf_inline_lambda_param_is_readonly_v1` and `rsf_inline_lambda_operand_ok_v1` in `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl:7929-8010` still unpacked a single `Dict` and passed 4 arguments.
- Fix: forwarded `(lets, builtin_for_vars)` and added the `HirExprKind.For` loop-symbol guard in `returned_struct_free_v1.spl` (zero overlap with `T1-L5` or sibling `VP-L*` lanes). After the fix, `list_callback_types_native_spec.spl` passes **8/8**.

---

## 2. Summary of Assigned Shards (8 Closed, 2 Classified & Held `verification_pending`)

| # | Bug ID | Final Status | Classification (`applicability` / `component_id` / `work_kind` / `confidence`) | SSpec Results (Local) | Admitted Stage-2 Result |
|---|---|---|---|---|---|
| 1 | `interp_optional_read_binder_loses_u64_width_2026-12-24` | `closed` | `common` / `compiler.hir` / `implementation` / `reviewed` | Repro `15/15` PASS; Prev `3/3` PASS | `stage2-admitted run`: `true true 18446744073709551615 \| true 18446744073709551615 \| 18446744073709551615 5 \| 18446744073709551615` (exit 0) |
| 2 | `native_cast_of_optional_read_gives_discriminant_2026-12-24` | `closed` | `common` / `compiler.mir` / `implementation` / `reviewed` | Repro `3/3` PASS; Prev `3/3` PASS | `stage2-admitted native-build` `uses.spl` -> exact `VALUES` output (exit 0) |
| 3 | `native_fold_compound_accumulator_wrong_2026-12-24` | `closed` | `common` / `compiler.mir` / `implementation` / `reviewed` | Repro `8/8` PASS; Prev `3/3` PASS | `stage2-admitted native-build` `fold_compound.spl` + `fold_compound_more.spl` -> exact `COMPOUND` + `COMPOUND_MORE` outputs (exit 0) |
| 4 | `native_fold_with_capturing_callback_crashes_2026-12-24` | `closed` | `common` / `compiler.mir` / `implementation` / `reviewed` | Repro `8/8` PASS; Prev `2/2` PASS | `stage2-admitted native-build` `fold.spl` -> `captured 105 35 42 3.75 ...` (exit 0) |
| 5 | `native_generic_filter_predicate_over_i64_gives_empty_list_2026-12-24` | `verification_pending` | `common` / `compiler.mir` / `implementation` / `reviewed` | Held (fenced fix site) | **FAILS** on `stage2-admitted native-build`: `false true false 0` (root-caused to double `rt_value_as_int_wide` in fenced `method_calls_literals.spl:11669`) |
| 6 | `native_list_callbacks_wrong_for_slices_and_f64_fold_2026-12-24` | `closed` | `common` / `compiler.mir` / `implementation` / `reviewed` | Repro `8/8` PASS; Prev `3/3` PASS | `stage2-admitted native-build` `fold.spl` + `slices.spl` -> exact `FOLD` + `SLICES` outputs (exit 0) |
| 7 | `native_packed_u64_array_ops_wrong_2026-12-24` | `closed` | `common` / `compiler.mir` / `implementation` / `reviewed` | Repro `7/7` PASS; Prev `2/2` PASS | `stage2-admitted native-build` `callbacks.spl` + `places.spl` -> exact `CALLBACKS` + `PLACES` outputs (exit 0) |
| 8 | `native_same_name_function_in_two_modules_wrong_result_2026-12-24` | `closed` | `common` / `compiler.mir` / `implementation` / `reviewed` | Repro `6/6` PASS; Prev `2/2` PASS | `stage2-admitted native-build` 2-module `other.spl` + `app.spl` (`calc` + `extern fn labs`) -> `6 3 12 5` (exit 0) |
| 9 | `typecheck_assign_to_narrowed_module_optional_rejected_2026-12-24` | `closed` | `common` / `compiler.types` / `implementation` / `reviewed` | Repro `6/6` PASS; Prev `3/3` PASS | `stage2-admitted native-build` 82-module closure of `reverse_reference_facts.spl` (`reverse_reference_module_seal_v1`) -> `rev_ref true 1 true true` (exit 0); `compiler_cli_build.log` 0 `E-OPTION-UNGUARDED-ASSIGN` |
| 10 | `mcp_server_ctx_tools_retain_store_per_call_2026-12-23` | `verification_pending` | `common` / `developer_tools.mcp` / `performance` / `reviewed` | `mcp_ctx_cache_scope_reclaim_spec` `2/2` PASS; `ctx_index_cache_spec` `7/7` PASS; `ctx_append_recheck_spec` `7/7` PASS | Held on active `blk_r2c3_server_build` (requires ~6 h / 75 GB 978-module `src/app/mcp/main.spl` native build + 40x `VmRSS` probe) |

---

## 3. Exact SSpec Execution Counts

All specs run via:
```bash
PATH="/usr/lib/llvm-18/bin:$PATH" CLANG=/usr/lib/llvm-18/bin/clang SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=src \
  /home/yoon/dev/simple/bin/local/simple test --no-session-daemon <spec>
```

- `test/01_unit/compiler/backend/interpreter_accessor_place_spec.spl`: **15/15 PASS**
- `test/01_unit/compiler/backend/interp_optional_read_binder_u64_width_prevention_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/optional_read_cast_native_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/optional_read_cast_scalar_widths_native_prevention_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/list_callback_types_native_spec.spl`: **8/8 PASS**
- `test/01_unit/compiler/mir/fold_compound_accumulator_native_prevention_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/fold_capturing_callback_native_prevention_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/mir/list_slice_callbacks_and_f64_fold_native_prevention_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/packed_u64_array_ops_native_spec.spl`: **7/7 PASS**
- `test/01_unit/compiler/mir/packed_u64_array_ops_native_prevention_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/mir/same_name_result_native_spec.spl`: **6/6 PASS**
- `test/01_unit/compiler/mir/same_name_result_cross_module_native_prevention_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/driver/option_unguarded_assign_advisory_gate_spec.spl`: **6/6 PASS**
- `test/01_unit/compiler/driver/option_narrowed_module_var_reassign_prevention_spec.spl`: **3/3 PASS**
- `test/01_unit/app/mcp/mcp_ctx_cache_scope_reclaim_spec.spl`: **2/2 PASS**
- `test/01_unit/app/mcp/ctx_index_cache_spec.spl`: **7/7 PASS**
- `test/01_unit/app/mcp/ctx_append_recheck_spec.spl`: **7/7 PASS**

Total across 17 verified SSpec files: **82/82 examples PASS (0 failures)**.

---

## 4. Detailed Notes on the 2 Held `verification_pending` Shards

### 4.1 `native_generic_filter_predicate_over_i64_gives_empty_list_2026-12-24`
- Compiled and ran on `linux_aarch64` using the admitted Stage-2 compiler (`058249da04f49b2f6206e256aa301aa6cf440cb0d9f674a5cc67857a14352779`):
  - `has([1, 2], \x: x > 1)` printed `false` (expected `true`).
  - `has(["a", "bc"], \s: s.len() > 1)` printed `true`.
  - `keep_matching([10, 20, 30, 40], \x: x >= 20)` returned `[]` (`len == 0`).
- Root cause from AArch64 object disassembly (`objdump -dr`):
  - Lifted callback `__lambda_lift_0` for generic `p: fn(T) -> bool` uses the tagged RuntimeValue word ABI (`bl rt_value_as_int_wide` on incoming `x1`).
  - Inside `has<T>`, `hof_element_is_pointer_word_v1` (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:11669`) does not match `HirTypeKind.TypeParam(_, _)`, so `hof_element_value_v1` calls `rt_value_as_int_wide` on `rt_index_get`'s tagged word before invoking `p` (`0x10 -> 2 -> 2 >> 3 == 0`).
- Blocker `blk_vpl2_method_calls_literals_fence`: `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl` is fenced to `T1-L5`; recorded exact 1-arm fix (`HirTypeKind.TypeParam(_, _) | HirTypeKind.Any -> true`), `bug_classification`, `bug_acceptance`, and `fail` receipt so closure remains fail-closed until `T1-L5` lands.

### 4.2 `mcp_server_ctx_tools_retain_store_per_call_2026-12-23`
- Unit request-scope reclaim and generation-cache specs pass (`2/2`, `7/7`, `7/7`).
- Active blocker `blk_r2c3_server_build` requires a full 978-module Stage-2 `native-build` of `src/app/mcp/main.spl` (~6 hours / `timeout 21600`, ~75 GB free disk) plus 40x `simple_ctx_execute` `VmRSS` measurement over a ~5 MB `.simple/ctx/chunks.sdn` store, while the host is concurrently running `phase2.shs` (`stage2-compiler-tests`) under a 58 GB RSS watchdog. Retained `blk_r2c3_server_build` and added reviewed `common` classification (`developer_tools.mcp`, `performance`), criteria, and unit pass receipts.
