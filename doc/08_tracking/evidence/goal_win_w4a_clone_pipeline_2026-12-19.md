# Goal Windows W4-A Verification Evidence (TODO #935 & TODO #1369)

- **Date:** 2026-12-19
- **Branch:** `work/goal-win-w4-clone-pipeline-20261219` (rebased onto `origin/release/1.0.0` `727843f59c5`)
- **Code Commit SHA:** `dd8b0951845b7778255ff308f4bd18236127c702`
- **Host:** Windows x86_64 (`vcvars64.bat`, LLVM-MinGW `20260908-ucrt-x86_64`, Rust seed + `bootstrap-rc-1.0.0-rc.76`)

---

## 1. TODO #935 — `rt_file_clone_extents`, MIR Lowering, and `readonly_share_v1_spec.spl`

### Diagnosis & Fixes
1. **Live `rt_file_clone_extents` native ABI check:**
   - Verified `extern fn rt_file_clone_extents(source: text, destination: text) -> bool` (`src/lib/nogc_sync_mut/io/file_ops.spl:68`) matches `text_extern_abi.spl:96` (`"rt_file_clone_extents"` in `(ptr, len)` arg indices `[0, 1]`) and `src/runtime/runtime_native.c:24592` (`rt_file_clone_extents(const char* source, int64_t source_len, const char* destination, int64_t destination_len)`). Earlier `0x10` SIGSEGV reports came from pre-`rc76` binaries predating `text_extern_abi.spl:96`; on `rc76`, a direct `native-build` probe calling `file_clone_extents` runs cleanly (`exit 0`).
2. **`readonly_share_v1_spec.spl` MIR lowering failure (`unresolved method call: to_equal`):**
   - `test/01_unit/lib/nogc_sync_mut/sosix/readonly_share_v1_spec.spl` imported `use std.spec.{describe, it, expect, only_on_windows}` without `ExpectScalarMatcher` (`impl ExpectScalarMatcher for i64` supplies `.to_equal` on `expect(...) -> i64`). Added `ExpectScalarMatcher` to the spec's import list.
   - Hardened MIR lowering in `src/compiler/50.mir/` while preserving `mir_data.spl`'s bare-name ambiguity contract (`registry_ambiguity_no_copy/main.spl`):
     - `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` (`enum_match_expr_type` Call arm): fall back to `self.resolved_call_hir_return_type(call_sym)` when `module_fn_declared_returns` lacks an imported free function, guarded to callable symbol kinds (`SymbolKind.Function | SymbolKind.Method | SymbolKind.ExternFunction`) so local variables/closures cannot inherit global function metadata.
     - `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl` (`try_lower_scalar_trait_method_v1` call site): fall back to `self.find_local_hir_type(unresolved_receiver_local.id)` when static `trait_receiver_type` is absent.
   - Added unit regression `test/01_unit/compiler/mir/scalar_trait_imported_call_receiver_spec.spl` (verifies duplicate bare-name return ambiguity, local `SymbolKind.Variable` isolation, and imported `SymbolKind.Function` recovery).

### Verification Outputs
- **Registry ambiguity contract fixture (seed):**
  - Command: `SIMPLE_LIB=C:/dev/wt-goal-w4-clone-pipeline/src C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe run test/fixtures/compiler/registry_ambiguity_no_copy/main.spl`
  - Result: `REG_EXIT=0` (`registry ambiguity: 256 duplicate names rejected; unrelated metadata retained`).
- **Seed interpreter (`test/01_unit/compiler/mir/scalar_trait_imported_call_receiver_spec.spl`):**
  - Result: `2 passed, 0 failed`, `outcome=OK`, exit `0`.
- **Seed interpreter (`test/01_unit/lib/nogc_sync_mut/sosix/readonly_share_v1_spec.spl`):**
  - Result: `12 passed, 0 failed`, `outcome=OK`, exit `0`.
- **C selfcheck (`src/runtime/test/rt_win_excl_file_selfcheck.c`):**
  - Result: `21 ok:` assertions + `note: block clone unsupported on this volume (fallback expected)`, `fails=0`, exit `0`.
- **Rust runtime test (`simple-runtime --lib file_clone_extents_matches_the_share_contract`):**
  - Result: `1 passed; 0 failed` (`0.01s`).
- **Live Windows `native-build` (`bootstrap-rc-1.0.0-rc.76/simple.exe`, LLVM-MinGW `20260908-ucrt-x86_64`):**
  - Standalone `file_clone_extents` probe (`probe_935_rc76.exe`): printed `before`, `after ok=false`, `probe_exit=0` (no SIGSEGV).
  - Direct `native-build` of `test/01_unit/lib/nogc_sync_mut/sosix/readonly_share_v1_spec.spl` (`build/readonly_share_v1_spec_p1fix.exe` at `dd8b0951845`): compiled 116/116 modules (`0` failed), all 12 examples printed `... ok`, `NATIVE_RUN_RC=0`.
  - Host caveat: NTFS volume does not support `FSCTL_DUPLICATE_EXTENTS_TO_FILE`, so positive block-clone extent sharing on ReFS / Windows Dev Drive remains volume-dependent.

---

## 2. TODO #1369 — Windows MSVC `pipeline::execution::tests::native_*` & Link Config

### Diagnosis & Fixes
1. `src/compiler_rust/common/src/platform/link_config.rs` (`default_libraries_for_target`, `TargetOS::Windows` arm): updated to emit `PlatformLinkConfig::windows().libraries` + `"simple_runtime"`, with sibling unit test `standalone_windows_msvc_covers_runtime_imports_for_each_architecture` covering `x86_64-pc-windows-msvc` and `aarch64-pc-windows-msvc`.
2. `src/compiler_rust/compiler/src/linker/native.rs` (`NativeLinker::extract_undefined_symbol`): strips `"__declspec(dllimport) "` before extracting the symbol name, with regression assertion in `test_extract_undefined_symbol`.
3. Added CU-015 closure spec pair `test/01_unit/compiler/linker/win_msvc_runtime_bundle_repro_spec.spl` and `test/01_unit/compiler/linker/win_msvc_runtime_bundle_prevention_spec.spl`.

### Verification Outputs (VS2022 `vcvars64.bat`, `SIMPLE_RUNTIME_PATH=` unset)
- `cargo test --manifest-path src\compiler_rust\Cargo.toml --locked --offline -p simple-common --lib platform::link_config`: `11 passed; 0 failed` (`0.00s`).
- `cargo test --manifest-path src\compiler_rust\Cargo.toml --locked --offline -p simple-compiler --lib linker::native::tests`: `12 passed; 0 failed; 2 ignored` (`0.08s`).
- `cargo test --manifest-path src\compiler_rust\Cargo.toml --locked --offline -p simple-compiler --lib pipeline::execution::tests::native_` (`MSYSTEM=""`): `5 passed; 0 failed` (`1.81s`).
- `cargo test --manifest-path src\compiler_rust\Cargo.toml --locked --offline -p simple-compiler --lib pipeline::execution::tests::native_` (`MSYSTEM=MINGW64`): `5 passed; 0 failed` (`1.56s`).
- `win_msvc_runtime_bundle_repro_spec.spl --mode=interpreter`: `2 passed, 0 failed`, `outcome=OK`, exit `0`.
- `win_msvc_runtime_bundle_prevention_spec.spl --mode=interpreter`: `2 passed, 0 failed`, `outcome=OK`, exit `0`.
- Closed and resealed `doc/08_tracking/bug/db/pipeline_execution_native_tests_missing_win_runtime_bundle_2026-12-13.sdn`.
