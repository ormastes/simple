# Wave 4O Seed Follow-Ups Verification Evidence (2026-12-27)

- **Branch:** `work/fix-seed-followups-wave4o-20261227`
- **Code Commit (`source_sha`):** `8e457f3e598e89d2fcda12264a57eea126d3fea5`
- **Host Environment:** `linux_x86_64`
- **Seed Binary SHA-256 (`artifact_digest`):** `586f409f94ab6dc63875951e0f36a477ad76280581c541c0ddcce0bf13fab590`

## Closed Bugs (4/4 fixed)

### 1. `seed_exit_method_gets_one_argument_2026-12-25`
- Aligned all five 3-arg `__exit__` methods in `src/lib/nogc_sync_mut/src/core/context_manager.spl` (`TimerContext`, `Lock`, `TransactionContext`, `ContextManagerWrapper`, `SuppressContext`) and their docstring examples to the 1-arg `__exit__(exc)` contract.
- Updated `test/01_unit/lib/common/context_spec.spl` and added live `with`-statement and 1-arg `__exit__` behavioral assertions for `Lock`, `TransactionContext`, `TimerContext`, and `SuppressContext`.
- Verification on seed `586f409f...`:
  - `test/01_unit/lib/common/context_spec.spl`: 4/4 PASS (interpreter), 4/4 PASS (cranelift-jit)
  - `test/01_unit/bugs/seed_with_exit_arity_spec.spl`: 1/1 PASS (interpreter), 1/1 PASS (cranelift-jit)

### 2. `std_init_bare_export_of_reexported_name_unbound_2026-12-22`
- Restored the 7 missing `export` lines in `src/lib/nogc_sync_mut/sanitizer/mod.spl` and `src/lib/nogc_async_mut/sanitizer/mod.spl` matching `src/lib/gc_async_mut/sanitizer/mod.spl`.
- Extended `test/01_unit/bugs/std_init_bare_export_reexport_repro_spec.spl` (`std.nogc_sync_mut.sanitizer`) and `test/01_unit/bugs/std_init_bare_export_reexport_prevention_spec.spl` (`std.nogc_async_mut.sanitizer`).
- Verified `SIMPLE_DEBUG_DUPDISPATCH=1 SIMPLE_EXECUTION_MODE=interpret` bind traces: all probed `asan_*`, `lsan_*`, `ubsan_*`, `tsan_*`, `msan_*` names bind directly in both `nogc_sync_mut/sanitizer/__init__.spl` and `nogc_async_mut/sanitizer/__init__.spl`.
- Verification on seed `586f409f...`:
  - `test/01_unit/bugs/std_init_bare_export_reexport_repro_spec.spl`: 2/2 PASS (interpreter), 2/2 PASS (cranelift-jit)
  - `test/01_unit/bugs/std_init_bare_export_reexport_prevention_spec.spl`: 2/2 PASS (interpreter), 2/2 PASS (cranelift-jit)

### 3. `kernel_relocation_module_resolution_test_outdated_2026-12-25`
- Updated `test/01_unit/compiler/plugin_arch/kernel_relocation_module_resolution_test.shs` to verify both canonical `layer_call_scan` owners (`src/compiler/90.tools/verify/layer_call_scan.spl` for `kernel_dependency_boundary_spec.spl` and `src/compiler/35.semantics/layer_call_scan_core.spl` for `layer_call_wiring.spl`), resolve all 25 transferred owners' direct imports and all 15 consumers' canonical owners via `resolve_repo_module`, and check the `>= 65` unique canonical owner invariant with strict parsing.
- Verification:
  - `sh test/01_unit/compiler/plugin_arch/kernel_relocation_module_resolution_test.shs`: exit 0 (`KERNEL_RELOCATION_MODULE_RESOLUTION_PASS`, 1/1 Rust strict-parse test PASS)
  - `test/01_unit/compiler/plugin_arch/kernel_dependency_boundary_spec.spl`: 4/4 PASS (interpreter + cranelift-jit)
  - `test/01_unit/compiler/plugin_arch/kernel_closure_spec.spl`: 2/2 PASS (interpreter + cranelift-jit)

### 4. `core_interpreter_function_call_keeps_17_lists_in_seed_jit_2026-12-26`
- Eliminated `expr_get(...)` and `decl_get(...)` from `src/compiler/10.frontend/core/interpreter/eval_calls.spl` and `expr_get(...)` from `src/compiler/10.frontend/core/interpreter/value_places.spl`.
- Added direct-mapped `_decl_has_mut_param` cache, scalar-slot leaf inline fast path, and re-entrant `call_arg_stack` fast path for plain positional non-mut function calls (bypassing per-call `decl_get_param_muts`, `eval_argument_targets`, `InterpreterCallArguments`, and `InterpreterValuePlace` array allocations), with `eval_call_stack_reset()` kept separate from mid-call `eval_call_cache_reset()` so deferred module loading during argument evaluation preserves live `call_arg_stack`.
- Measured per-1000-call live array delta on seed Cranelift JIT (`rt_heap_live_count_by_kind(2)`):
  - 0-arg leaf: 12,996 -> 0
  - 1-arg leaf: 17,000 -> 0
  - 2-arg leaf: 20,000 -> 0
  - 1-arg non-leaf: 17,000 -> 0
- Extended `test/01_unit/compiler_core/interpreter/stmt_eval_zero_array_leak_spec.spl` to pin zero `expr_get(` / `decl_get(` in `eval_calls.spl`, bound nested non-leaf calls, and verify mid-call deferred module load preserves live `call_arg_stack`.
- Verification on seed `586f409f...`:
  - `test/01_unit/compiler_core/interpreter/stmt_eval_zero_array_leak_spec.spl`: 6/6 PASS (interpreter), 6/6 PASS (cranelift-jit)
  - `test/01_unit/compiler_core/interpreter/env_scope_ops_no_array_leak_spec.spl`: 5/5 PASS (cranelift-jit)
  - `test/01_unit/compiler_core/interpreter/val_struct_rows_sparse_spec.spl`: 13/13 PASS (cranelift-jit)
  - `test/01_unit/compiler_core/interpreter/{duplicate_eval_call_single_owner,eval,intensive,interrupted_initializer,ops,type_checking}_spec.spl`: all PASS (0 failures)
