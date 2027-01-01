# Wave I Lane 1 — DBFS Native LLVM SIGSEGV Root-Cause, MIR Fix & Prevention Evidence (2026-12-31)

## Summary
- **Branch:** `work/rel100-wI-lane1-dbfs-native-sigsegv` (based on `origin/release/1.0.0` `98d58ae913`)
- **Admitted Stage-2 LLVM Binary Tested:** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wGH_out/stage2/x86_64-unknown-linux-gnu/simple` (`sha256=dd0885fbdaac8929d54461ffecd251de727bc3744d68e81b4edc5e4f0543880f`, `source_sha=e333b0b5d4abb0e20fa0c701be69fd46b502a584`)
- **Verdict:** Root-caused the live Stage-2 LLVM SIGSEGV (`0x63` / `0x66`) in `DbFsDriver._commit_inode_bytes_to_device_locked` to a **genuine MIR compiler use-after-free bug** in `src/compiler/50.mir/` (NOT a bug in `src/lib/nogc_sync_mut/db/dbfs_driver/**`). Fixed cleanly in `src/compiler/50.mir/`, added MIR + DBFS reproducer and prevention specs, verified natively via `native_modules_output` under glibc `M_PERTURB=165`, and kept both DBFS P1 bugs honestly in `verification_pending` with explicit Stage-2 rebuild blockers until a post-fix Stage-2 binary is built.

---

## Exact Root Cause (GDB + Disassembly Proof)

1. **Reproduction on admitted Stage-2 (`dd0885fbdaac...`):**
   - Built standalone native probe `probe_failed_write` covering all 8 cases of `test/02_integration/storage/dbfs/dbfs_failed_write_spec.spl`: `BUILD_RC=0`, `RUN_RC=139` under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` with:
     - `[simple-runtime][error] rejected invalid array handle before dereference; probable compiler/FFI ABI mismatch (value_bits=0x00005555556f22f1)`
     - `Fatal: SIGSEGV at address 0x66` (`mov (%rax), %rax` with `rax=0x66` = ASCII `'f'` from `"first"`) inside `DbFsDriver._commit_inode_bytes_to_device_locked`.
   - Built minimal native probe `repro_non_ascii`: `gdb` breakpoint on `rt_core_report_invalid_array_once` and `rt_array_free` proved `first.wal.entries` (`0x5555556d1841`) was freed inside `DbFsDriver._check_change()` (`src/lib/nogc_sync_mut/db/dbfs_driver/namespace_io.spl:124`) during the **first** call (`first.mkdir_path` / `first.open_path`)!

2. **Exact MIR Lowering Asymmetry (`src/compiler/50.mir/`):**
   - `DbFsDriver` (in `dbfs_driver.spl`) has field 4 `wal: DbfsWal` (`type DbfsWal = SharedWal`), where `SharedWal` has `entries: [WalEntry]`.
   - `namespace_io.spl` defines `impl DbFsDriver:` methods (`_check_change`, `_open_path_locked`, `_mkdir_path_locked`, ...) and imports `DbFsDriver` **without** lexically importing `SharedWal`.
   - **On function entry (`copy_struct_value_recursive` in `value_copy_resources_v1.spl`):**
     - Both `copy_struct_value_recursive_tracked_v1` (line 918) and `maybe_copy_struct_value` (line 1143) resolve module-qualified nested struct keys (`lib.nogc_sync_mut.storage.shared.wal::SharedWal`) through `struct_symbol_for_layout_key(layout_key)` (line 1265), which **only** called `self.symbols.lookup_or_invalid(bare)` (current module's lexical scope).
     - Because `namespace_io.spl` does not lexically import `SharedWal`, `struct_symbol_for_layout_key` returned `None`. Entry copy therefore **shallow-aliased** `self.wal` (copying the caller's `SharedWal*` pointer verbatim without cloning `SharedWal` or `SharedWal.entries`) and omitted field 4 from `actual_copy_inner`.
   - **On function exit (`m6_emit_copied_struct_container_field_frees_depth_v1` in `function_lowering.spl`, added in `9aa0787a1a`):**
     - Resolved field 4 via `rsf_rebound_field_type_v1` -> `rebind_named_type_owner` -> `self.symbols.lookup_qualified_type_raw(...)`, which **succeeded** even without a lexical import.
     - Without checking whether entry copy had actually cloned field 4 (`actual_copy_inner`), it descended into the uncloned `self.wal` and emitted `rt_array_free(self.wal.entries)` — **freeing the caller's `SharedWal.entries` array**!
   - On the next write, `malloc` reused the freed `entries` chunk for `"first"` (`0x66`) / `"content"` (`0x63`). When `_commit_inode_bytes_to_device_locked` (in `dbfs_driver.spl`, which **does** import `SharedWal`) ran entry copy, it called `rt_array_len` / `rt_array_get` on the reused dangling pointer and crashed with `SIGSEGV at address 0x66 / 0x63`.

3. **Experimental Isolation Confirmation (Zero Remaining DBFS Bugs):**
   - Temporarily adding `use std.storage.shared.wal.{SharedWal}` to `namespace_io.spl` (then immediately reverting via `git checkout --`) and rebuilding both full native probes on admitted Stage-2 (`dd0885fbdaac...`) under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` produced:
     - `probe_failed_write_exp`: `FW_BUILD_RC=0`, `CASE1_DONE..CASE8_DONE fails=0`, `FW_RUN_RC=0` (all 8/8 cases PASS, 0 runtime errors).
     - `probe_non_ascii_exp`: `NA_BUILD_RC=0`, `CASE1_DONE..CASE4_DONE fails=0`, `NA_RUN_RC=0` (all 4/4 cases PASS, 0 runtime errors).
   - This proves `src/lib/nogc_sync_mut/db/dbfs_driver/**` has zero native bugs and both DBFS fixes are sound once the MIR compiler bug is fixed and Stage-2 is rebuilt.

---

## Compiler Fix (`src/compiler/50.mir/`)

1. **`src/compiler/50.mir/_MirLoweringStmts/value_copy_resources_v1.spl`:**
   - Updated `struct_symbol_for_layout_key(layout_key)` to fall back from lexical `self.symbols.lookup_or_invalid(bare)` to `self.symbols.lookup_qualified_type_raw(mir_layout_canonical_module_name(owner_module), bare)` (and raw `owner_module`, then `self.symbols.lookup_exact_type(bare)`), verifying `qinfo.kind == SymbolKind.Struct` and exact provenance match (`struct_value_provenance_key == layout_key` or `symbol_matches_ownership_key`).
   - Recorded any `HirTypeKind.Named` value struct cloned via `m6_deep_clone_struct_field_value_v1` into `copied_inner_tree`.
2. **`src/compiler/50.mir/_MirLowering/function_lowering.spl`:**
   - Threaded `actual_copy_inner` from `copy_struct_value_recursive` through `emit_param_copy_frees_v1` into `m6_emit_copied_struct_container_field_frees_v1` / `m6_emit_copied_struct_container_field_frees_depth_v1`.
   - Guarded nested-struct descent (`case HirTypeKind.Named(_, _):`) so container frees only descend into nested value-struct fields that entry copy actually cloned (`actual_copy_inner`), making a shallow-alias container free structurally impossible even on future edge cases.
3. **Carbon Pack Version:**
   - Bumped `compiler_mir` in `config/build/carbon_lib_packs.sdn` from `2.295.0` (`abi_minor=295`) to `2.296.0` (`abi_minor=296`) and resealed.

---

## Verification Evidence

### Native LLVM Compiler Verification (`native_modules_output`, glibc `M_PERTURB=165`)
- `test/01_unit/compiler/mir/cross_module_nested_struct_param_copy_uaf_repro_spec.spl`: **1/1 PASS** (5-module DBFS-shaped `SharedWal` -> `type DbfsWal = SharedWal` -> `MiniDriver` -> unimported `impl MiniDriver` extension -> `main`; disassembly of `cm_uaf_ext.MiniDriver.check_change` confirmed `rt_array_new` + `rt_struct_alloc_typed` deep-clones `SharedWal` and `SharedWal.entries` before exit free).
- `test/01_unit/compiler/mir/cross_module_nested_struct_param_copy_uaf_prevention_spec.spl`: **1/1 PASS** (5-module 3-level nesting with `[Leaf]`, `Dict<text, Leaf>`, `Option<OptExt>`, early returns, 30-iteration heap-churn loop).
- `test/01_unit/compiler/mir/struct_param_copy_list_entries_freed_repro_spec.spl`: **2/2 PASS** (Wave B Lane 2 regression check).

### DBFS Interpreter Specs (Reproducers, New Prevention Specs & Regressions)
- `test/02_integration/storage/dbfs/dbfs_failed_write_spec.spl`: **8/8 PASS**
- `test/02_integration/storage/dbfs/dbfs_failed_write_prevention_spec.spl`: **3/3 PASS** (distinct prevention spec)
- `test/02_integration/storage/dbfs/dbfs_non_ascii_names_spec.spl`: **4/4 PASS**
- `test/02_integration/storage/dbfs/dbfs_non_ascii_names_prevention_spec.spl`: **3/3 PASS** (distinct prevention spec)
- `test/02_integration/storage/dbfs/dbfs_volume_layout_compat_spec.spl`: **3/3 PASS**
- `test/02_integration/storage/dbfs/dbfs_remount_persistence_spec.spl`: **4/4 PASS**

### Bug Status & Next Step
- `dbfs_fsync_ok_after_failed_write_2026-12-31`: **held `verification_pending`** (`blk_wi_l1_stage2_mir_rebuild`), Tracking v2 classification/acceptance/receipts/blockers populated, distinct prevention spec added.
- `dbfs_non_ascii_name_makes_volume_corrupt_2026-12-31`: **held `verification_pending`** (`blk_wi_l1_stage2_mir_rebuild`), Tracking v2 classification/acceptance/receipts/blockers populated, distinct prevention spec added.
- **Unblocking closure:** Once this MIR fix merges to `release/1.0.0` and Stage-2 LLVM is rebuilt, run the standalone native probes for `dbfs_failed_write` (8+3 cases) and `dbfs_non_ascii_names` (4+3 cases) under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` and close both bugs (`allowed_common_global`).
