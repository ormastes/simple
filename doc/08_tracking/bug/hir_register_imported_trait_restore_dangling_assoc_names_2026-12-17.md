# HirLowering.register_imported_symbol_inner restores dangling current_trait_assoc_names handle across transient module scope (P2, fixed)

- **Status:** FIXED (P2)

## Observed facts (Windows, 2026-12-17)
- Observed on multi-module closures importing a trait with methods (e.g., `use std.spec` via `min_spec.spl` or `min_import.spl`) on the natively built Windows P4 (`simple-debug-nostage4.exe`) or P5 (`simple-debug.exe`) debug CLI: HIR lowering of the module following import registration prints a non-fatal runtime error:
  `[simple-runtime][error] rejected invalid array handle before dereference; probable compiler/FFI ABI mismatch (value_bits=0x...)`
- LLDB breakpoint on `rt_core_report_invalid_array_once` (`lldb_watch2.log`, `lldb_watch3.log`) captures the backtrace:
  `rt_core_report_invalid_array_once` <- `rt_core_as_array_checked` <- `rt_core_as_array` <- `rt_core_array_ptr` <- `rt_array_len` <- `HirLowering.lower_named_kind + 6941` (`src/compiler/20.hir/hir_lowering/types.spl:1900` on `release/1.0.0`, `:1858` on bootstrap lane base `6bcef3485fe`), when evaluating `self.current_trait_assoc_names.len() > 0`.
- LLDB hardware write watchpoint on `&self.current_trait_assoc_names` (`$rax + 0x7d0`, 0-based slot 250 of `HirLowering` on LLDB trace base `6bcef3485fe`; `lldb_watch.log`, `lldb_watch4.log`) shows:
  1. `hirlowering_new_with_diagnostics` initializes offset `0x7d0` to a valid empty array handle (e.g. `0x000001a3909a7451`).
  2. Inside `HirLowering.register_imported_symbol_inner`, the save/swap/restore sequence (`+100659` / `+101988`, `movq %rcx, 0x7d0(%rax)` restored from stack slot `0x2d30`) writes back a copied array handle (e.g. `0x000001a391096f01`) allocated inside the per-module transient HIR scope.
  3. After that module finishes and its transient HIR scope ends, the copied handle is reclaimed/invalidated, leaving `self.current_trait_assoc_names` (`self + 0x7d0` on `6bcef3485fe`) dangling when `lower_named_kind` runs on the next module (`lib.nogc_async_mut.spec`).
- Currently non-fatal because `rt_array_len` rejects the invalid handle and returns `0`, which matches the expected empty state of `current_trait_assoc_names` outside a trait body.

## Code (verified against release/1.0.0 283cdc5d3bf)
- Field declaration: `src/compiler/20.hir/hir_lowering/types.spl:808` (`current_trait_assoc_names: [text] = []`; 0-based slot 254 / byte offset `0x7f0` on `release/1.0.0 283cdc5d3bf`, vs line `803` / slot 250 / byte offset `0x7d0` on LLDB trace base `6bcef3485fe`).
- Read site: `HirLowering.lower_named_kind`, `src/compiler/20.hir/hir_lowering/types.spl:1900` (`if self.current_trait_assoc_names.len() > 0 and name.starts_with("Self."):`; line `1858` on bootstrap lane base `6bcef3485fe`).
- Primary save/swap/restore site: `HirLowering.register_imported_symbol_inner`, `src/compiler/20.hir/hir_lowering/_Items/module_import_registration.spl:1063-1076` (lines `1060-1073` on `6bcef3485fe`):
  - `val saved_imp_trait_assoc_names = self.current_trait_assoc_names` (`:1063`)
  - `self.current_trait_assoc_names = imp_assoc_names` (`:1065`)
  - `self.current_trait_assoc_names = saved_imp_trait_assoc_names` (`:1076`)
- Sibling save/swap/restore sites using the same field-rebinding pattern on `self.current_trait_assoc_names` (not individually traced in LLDB, same pattern by code inspection):
  - `src/compiler/20.hir/hir_lowering/_Items/module_declarations_bootstrap.spl:475-493` (`saved_trait_assoc_names` -> `pre_assoc_names` -> restore)
  - `src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl:190-230` (`saved_assoc_names` -> `declared_names` -> restore)

## Related
- `native_method_call_hir_lowering_invalid_array_handle_2026-11-07` (closed): same defect class (`convert_decl_fn` swapped process-global `g_pending_defers` to a fresh/copied array inside a streaming transient scope; fixed by mutating in place).
- `mir_transient_owner_unpromoted_release_fields_2026-12-07` and `native_codegen_scope_frees_bootstrap_llvm_name_index_2026-11-09`: transient scopes reclaiming array handles stored on longer-lived compiler structs.

## Possible fixes
- Mutate `self.current_trait_assoc_names` in place across all three save/swap/restore sites (save prior length/elements and restore in place via `pop()`/`push()` rather than rebinding the field to a transient local/copied array handle).
- Or promote/reset `current_trait_assoc_names` across the per-module transient HIR scope boundary.

### 2026-12-17: fixed by mutating current_trait_assoc_names in place
- `HirLowering.swap_current_trait_assoc_names_in_place` (`src/compiler/20.hir/hir_lowering/types.spl`) and the three save/swap/restore sites (`module_import_registration.spl`, `module_declarations_bootstrap.spl`, `trait_impl_lowering.spl`) mutate `self.current_trait_assoc_names` in place via `pop()`/`push()`, preserving the constructor-owned array handle across per-module transient HIR scopes.
- `HirLowering.clear_current_trait_assoc_names_in_place` (`src/compiler/20.hir/hir_lowering/context_helpers.spl`) clears `self.current_trait_assoc_names` in place inside `HirLowering.begin_module`.
- Verified by `test/01_unit/compiler/hir/trait_assoc_names_inplace_restore_spec.spl`, `test/01_unit/compiler/hir/trait_assoc_names_transient_scope_spec.spl` (4 examples, 0 failures), and a native LLVM AOT probe (`rt_transient_array_scope_begin` / `rt_transient_array_scope_end` returning `PROBE_OK len=0` with zero invalid-array-handle errors).

### 2026-12-17: verification and §9 closure on release/1.0.0 tip (`f7bbffe2a51`)
- Repo-wide grep of `current_trait_assoc_names` across `src/` confirms zero remaining direct field-rebinding assignments (`self.current_trait_assoc_names = ...`).
- All three trait save/restore sites use `swap_current_trait_assoc_names_in_place` (`src/compiler/20.hir/hir_lowering/types.spl:1828-1836`):
  - `src/compiler/20.hir/hir_lowering/_Items/module_import_registration.spl:1063-1075`
  - `src/compiler/20.hir/hir_lowering/_Items/module_declarations_bootstrap.spl:479-492`
  - `src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl:193-229`
- `HirLowering.begin_module` (`src/compiler/20.hir/hir_lowering/context_helpers.spl:115`) calls `clear_current_trait_assoc_names_in_place` (`src/compiler/20.hir/hir_lowering/context_helpers.spl:70-73`).
- Regression specs verified on `f7bbffe2a51` (`linux_x86_64`, Rust seed interpreter, `--no-session-daemon`):
  - `test/01_unit/compiler/hir/trait_assoc_names_inplace_restore_spec.spl`: 3 total, 3 passed, 0 failed (`9534ms`, wall `14.097s`)
  - `test/01_unit/compiler/hir/trait_assoc_names_transient_scope_spec.spl`: 4 total, 4 passed, 0 failed (`9266ms`, wall `12.185s`)
- Closed as `fixed` under §9 `allowed_common_global` (`PR #18095`, `PR #18116`).
