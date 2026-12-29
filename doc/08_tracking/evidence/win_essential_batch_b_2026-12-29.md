# Windows Essential Verification — Batch B (2026-12-29)

- Worktree: `C:\dev\wt-win-lane3-verify-b`
- Branch: `work/rel100-win-essential-close-batch-b-20261229`
- Base HEAD: `c05dab4de91d29c9aa77f7595ca7a24e4357decc` (originally branched from `origin/release/1.0.0` at `c05dab4de91`; rebased onto `ff42df2ebbd0f6a97e64eb05f9844f531bc42bc3`)
- Host: Windows x86_64 (`DESKTOP-VMF96U6`), bare-metal `ASRock B660M-STX` (`TotalPhysicalMemory=68470026240`, `HypervisorPresent=True`, NOT a Hyper-V dynamic-memory balloon guest), `makensis` NOT installed.
- Pure-Simple Stage-2 binary (pin `56e6b9de0c24ab443f89b455d635a7e7f13d0e71`):
  - Path: `C:\dev\wt-win-bootstrap-restart\build\bootstrap\pinned-src\pinned-56e6b9de0c24\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc\simple.exe`
  - SHA-256: `f23ef5b5f33f7bb67af88bd0732d094ff0ba3e46acf0316987044e7e3d20ace5`
  - Version: `Simple v1.0.0-rc.1` (slim-core; `simple.exe test` exits `2` with `CORE-E-OPTIONAL-TOOL` because `simple_test_runner.exe` is not installed in the Stage-2 dir)
- Rust bootstrap seed binary (pin `56e6b9de0c24ab443f89b455d635a7e7f13d0e71`):
  - Path: `C:\dev\wt-win-bootstrap-restart\build\bootstrap\pinned-src\pinned-56e6b9de0c24\src\compiler_rust\target\bootstrap\simple.exe`
  - SHA-256: `d806cbe85e7275669650aa903554da341f6acc337402cdb17cbd8a3b4e0144dc`
- Toolchains: LLVM `23.1.1` (`C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin`), `llvm-mingw-20260908-ucrt-x86_64`, Python `3.12` (`C:\dev\tool\Python312`).
- Fix ancestry check vs `56e6b9de0c24`: `45a730ca99f=True`, `d40a1373f53=True`, `df1f1430e6ad=True`, `dff7a2909642=True`, `52dcf608d55a=True`, `4aa06de1ed2=True`.

## Summary

| # | Bug ID | Action | Reason |
|---|--------|--------|--------|
| 1 | `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` | HELD `verification_pending` | Stage-2 `test` exits `2` (`CORE-E-OPTIONAL-TOOL`); Stage-2 `run ctx_parse_string_array_spec.spl` fails (`CtxWallMs.ms` type mismatch at `src/app/mcp/main_lazy_ctx_tools.spl:1155:18`); Stage-2 `run interpreter_observed_run_extern_binding_spec.spl` leaked >31.35 GiB WS / 46.93 GiB PM and was terminated. |
| 2 | `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` | HELD `verification_pending` | Stage-2 `test` exits `2` (`CORE-E-OPTIONAL-TOOL`); shared spec `interpreter_observed_run_extern_binding_spec.spl` leaked >31.35 GiB WS / 46.93 GiB PM on Stage-2 `run` (terminated). Remaining `ctx_capture_*` specs were not re-run under Stage-2 `run` after the leak; all 5 pass on pinned seed. |
| 3 | `windows_host_os_depends_on_os_env_variable_2026-12-25` | HELD `verification_pending` | With `OS` env var unset (`Remove-Item Env:OS`; toolchain env preserved, NOT full `env -i` stripped), Stage-2 `simple.exe run` passed both repro (`2/2`, `82.2s`) and prevention (`4/4`, `83.3s`), and Stage-2 `native-build` succeeded (`rc=0`, `346s`). Reopened from `fixed` to `verification_pending` per PR #21984 review P1 #1: `environment=stripped` (`env -i` with `OS` unset) and `bin/release/x86_64-pc-windows-msvc/simple.exe` release-binary verification remain pending. |
| 4 | `windows_core_http_client_unavailable_2026_10_27` | HELD `verification_pending` | C selfchecks + link completeness PASS (`390/4807/0`, closure-strict `86/6030/0`). Stage-2 `native-build` of `native_minio_binary_put/main.spl` succeeded (`rc=0`, `278.7s`); `verify_loopback.py` passed `direct.bin` and `file.bin` (`stage-a`, `stage-c`, `stage-b`, `failures=[]`), **but failed `empty.bin`**: `native binary empty accepted=false detail=invalid HTTP v2 argument` (`src/runtime/runtime_native.c:23328-23331`). |
| 5 | `llvm_plugin_specs_windows_surface_missing_and_timeout_2026-12-24` | HELD `verification_pending` | Stage-2 `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 simple.exe run llvm_lib_ssa_phi_nary_join_spec.spl` failed at `phase=hir` (`phase 3 FAILED`, `rc=1`, `1027.7s`) with 18 `error[E1003] [E-RETURN-TYPE]` cross-type mismatches in `compiler.hir.*`. Both specs pass on pinned seed (`2/2`, `9/9`). |
| 6 | `resume_stage3_materialized_links_dir_junction_refusal_2026-11-14` | HELD `verification_pending` (classified v2) | `materialized-consumer-junction-and-crossvol-test.shs` PASS (`5 checks`, `rc=0`), repro/prevention specs PASS on seed (`1/1`, `1/1`). Requires live resumed MSVC Stage-3 replay (`blk_stage3_resume_replay`). |
| 7 | `windows_balloon_memory_headroom_false_refusal_2026-11-13` | HELD `verification_pending` (classified v2) | `build_memory_reserve_spec.spl` PASS on seed (`18/18`, `rc=0`). Host is bare-metal `ASRock B660M-STX`, not a Hyper-V dynamic-memory balloon guest (`blk_hyperv_balloon_guest`). |
| 8 | `windows_package_compiler_has_no_asset_root_2026-12-23` | HELD `verification_pending` (classified v2) | `cli_bundled_source_path_spec.spl` (`8/8`, `rc=0`) and `windows_nsis_installer_contract_spec.spl` (`5/5`, `rc=0`) PASS on seed. `makensis` is not installed (`blk_nsis_makensis_verify`). |

## Detailed Evidence

### 1. `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16`

- Stage-2 `simple.exe test test/01_unit/lib/spec/bdd_atomic_probe_nil_handle_prevention_spec.spl`:
  - First invocation warmed SCV cold-init (`115337` lines, `58365` events/entries, ~27m35s).
  - Result: `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary` (`rc=2`).
- Stage-2 `simple.exe run`:
  - `test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`: `17 total, 17 passed, 0 failed` (`rc=0`, `102.7s`).
  - `test/01_unit/lib/spec/bdd_atomic_probe_nil_handle_prevention_spec.spl`: `3 total, 3 passed, 0 failed` (`rc=0`, `470.8s`).
  - `test/01_unit/app/mcp/ctx_parse_string_array_spec.spl`: **FAIL** (`rc=1`, `125.2s`):
    ```
    it parses an element with many escaped quotes correctly and fast ... FAILED
    Runtime error in test/01_unit/app/mcp/ctx_parse_string_array_spec.spl: Interpret error in test.01_unit.app.mcp.ctx_parse_string_array_spec: field 'CtxWallMs.ms' is declared as i64, but got a value of type MetricDurationMs at src/app/mcp/main_lazy_ctx_tools.spl:1155:18
    ```
  - `test/01_unit/compiler/backend/interpreter_observed_run_extern_binding_spec.spl`: **TERMINATED** (`rc=-1`, `360.7s`): Stage-2 PID `30516` ballooned to **31.35 GiB WS / 46.93 GiB PM** (host free RAM dropped to `0.1 GiB`) and was terminated by the coordinator to prevent an OS-wide OOM.
- Pinned Rust seed `simple.exe test --mode=interpreter`:
  - `resource_governor_avail_fallback_spec.spl`: `17/17` (`rc=0`).
  - `ctx_parse_string_array_spec.spl`: `3/3` (`rc=0`).
  - `bdd_atomic_probe_nil_handle_prevention_spec.spl`: `3/3` (`rc=0`).
  - `interpreter_observed_run_extern_binding_spec.spl`: `4/4` (`rc=0`).

### 2. `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout`

- Stage-2 `simple.exe test`: `rc=2` (`CORE-E-OPTIONAL-TOOL`: slim-core binary lacks `simple_test_runner.exe`).
- Stage-2 `simple.exe run` on shared criterion `interpreter_observed_run_extern_binding_spec.spl`: **TERMINATED** (`rc=-1`, `360.7s`, runaway memory leak >31.35 GiB WS / 46.93 GiB PM). Remaining 4 `ctx_capture_*` specs were cancelled before Stage-2 `run` to avoid repeating the runaway leak.
- Pinned Rust seed `simple.exe test --mode=interpreter` (with Git+MSYS2 `usr/bin` on `PATH`):
  - `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: `4/4` (`rc=0`).
  - `test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl`: `2/2` (`rc=0`).
  - `test/01_unit/app/mcp/ctx_capture_bounded_run_prevention_spec.spl`: `4/4` (`rc=0`).
  - `test/01_unit/app/mcp/ctx_capture_cap_boundary_prevention_spec.spl`: `5/5` (`rc=0`).
  - `test/01_unit/compiler/backend/interpreter_observed_run_extern_binding_spec.spl`: `4/4` (`rc=0`).

### 3. `windows_host_os_depends_on_os_env_variable_2026-12-25` (HELD `verification_pending`)

- Environment: `Remove-Item Env:OS` (`OS=''`); toolchain env (`PATH`, `SIMPLE_LIB=src`, `SIMPLE_LLVM_MINGW_ROOT=C:\dev\tool\llvm-mingw-20260908-ucrt-x86_64`) remained configured.
- Stage-2 `simple.exe run` (`OS=''`):
  - `test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_unset_env_repro_spec.spl`: `SPEC FILE VERDICT: ... outcome=OK declared>=2 executed=2 passed=2 failed=0 in_development=0 blocked=0 dropped=0` (`rc=0`, `82.2s`).
  - `test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_runtime_parity_prevention_spec.spl`: `SPEC FILE VERDICT: ... outcome=OK declared>=4 executed=4 passed=4 failed=0 in_development=0 blocked=0 dropped=0` (`rc=0`, `83.3s`).
- Stage-2 `simple.exe native-build` (`OS=''`):
  - `--entry test/fixtures/devhub/native_minio_binary_put/main.spl -o <temp>\hello_win.exe` (note: SCV requires native-build entry to be inside the checkout; external `%TEMP%` entry returned `SCV-E-ADMISSION: source-inventory-scope-unsupported: native entry must be inside the checkout`).
  - Compiled Windows modules cleanly (`windows_redirected_process.spl`, `windows_process_owner.spl`, `windows_process_owner_abi.spl`, `windows_process_text.spl`, `windows_memory_headroom_v1.spl`), `rc=0`, `elapsed=346s`, `exists=True`.
- Pinned Rust seed `simple.exe test --mode=interpreter` (`OS=''`):
  - `env_ops_host_os_unset_env_repro_spec.spl`: `2/2` (`rc=0`).
  - `env_ops_host_os_runtime_parity_prevention_spec.spl`: `4/4` (`rc=0`).
- Close evidence:
  - `reproducer=test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_unset_env_repro_spec.spl`
  - `prevention=test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_runtime_parity_prevention_spec.spl`

### 4. `windows_core_http_client_unavailable_2026_10_27`

- `sh scripts/check/check-runtime-link-completeness.shs --jobs 4 --windows-http-fixture --keep <tmp>` (`llvm-mingw-20260908-ucrt-x86_64`):
  ```
  PASS actual WinHTTP async lifetime: 2 cases
  rt_http_winhttp_loopback_selfcheck: PASS
  runtime-link-completeness: required=390 defined=4807 missing=0
  runtime-link-completeness: closure-strict host=windows required=86 defined=6030 missing=0
  PASS — 390 distinct required runtime symbol(s) checked (4807 defined, 0 missing)
  RLC_EXIT=0
  ```
- Stage-2 `native-build --entry test/fixtures/devhub/native_minio_binary_put/main.spl -o <temp>\minio_put.exe`:
  - First run without `SIMPLE_LLVM_MINGW_ROOT` compiled all 140 modules then failed link (`cc-detect` rejects MSVC-flavoured LLVM for the default GNU lane).
  - Second run with `SIMPLE_LLVM_MINGW_ROOT=C:\dev\tool\llvm-mingw-20260908-ucrt-x86_64`: `native_build_rc=0 elapsed=278.7s exists=True`.
- `C:\dev\tool\Python312\python.exe test/fixtures/devhub/native_minio_binary_put/verify_loopback.py <temp>\minio_put.exe`:
  ```
  panic: assertion failed
  PASS native binary canonical typed SHA256
  native binary direct accepted=true detail=uploaded
  native binary file stage-a read ok len=5
  native binary file stage-c hash=27041e6e01b219382c3f088ed30b721653d18a97734e7bad9ad05c97fcdff0fb
  native binary file stage-b put start
  native binary file accepted=true detail=uploaded
  native binary empty accepted=false detail=invalid HTTP v2 argument
  loopback native_exit=1 request_attempts=[('/bucket/dir/../direct.bin', 5, '27041e6e01b219382c3f088ed30b721653d18a97734e7bad9ad05c97fcdff0fb'), ('/bucket/file.bin', 5, '27041e6e01b219382c3f088ed30b721653d18a97734e7bad9ad05c97fcdff0fb')] verified_requests=[('/bucket/dir/../direct.bin', 5, '27041e6e01b219382c3f088ed30b721653d18a97734e7bad9ad05c97fcdff0fb'), ('/bucket/file.bin', 5, '27041e6e01b219382c3f088ed30b721653d18a97734e7bad9ad05c97fcdff0fb')] failures=[]
  verify_loopback_rc=1
  ```
  - Root error site: `src/runtime/runtime_native.c:23328-23331` (`rt_http_request_v2` rejects `body` failing `!body || !(body->flags & RT_CORE_ARRAY_FLAG_BYTES) || body->len < 0 || (body->len > 0 && !body->data)`). Both `direct.bin` and `file.bin` uploaded byte-exact with valid SigV4!
- Pinned Rust seed `simple.exe test --mode=interpreter`:
  - `test/01_unit/runtime/http/windows_core_http_client_provider_spec.spl`: `3/3` (`rc=0`).
  - `test/01_unit/runtime/http/windows_core_http_client_prevention_spec.spl`: `3/3` (`rc=0`).
  - `test/01_unit/app/devhub/minio_put_object_bounded_read_spec.spl`: `4/4` (`rc=0`).
- Temp compiled binary removed before commit.

### 5. `llvm_plugin_specs_windows_surface_missing_and_timeout_2026-12-24`

- Stage-2 `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 simple.exe run test/01_unit/compiler/backend/llvm_lib_ssa_phi_nary_join_spec.spl`:
  - **FAIL** (`rc=1`, `elapsed=1027.7s`), `phase=hir` (`phase 3 FAILED`, 18 `[typecheck]` `error[E1003] [E-RETURN-TYPE]` cross-type mismatches on the 447-module closure):
    - `compiler.hir.hir_symbol_table_methods:285:32`: `GpuIntrinsicKind?` vs `SymbolId?` (`lookup_exact_type`)
    - `compiler.hir.hir_symbol_table_methods:776:32,778:32`: `GpuIntrinsicKind` vs `SymbolId?` (`lookup_method_in_type_raw`)
    - `compiler.hir.hir_symbol_table_methods:802:32`: `GpuIntrinsicKind` vs `SymbolId?` (`lookup_trait_method_raw`)
    - `compiler.hir.hir_symbol_table_methods:825:32`: `GpuIntrinsicKind` vs `SymbolId?` (`lookup_static_method_raw`)
    - `compiler.hir.hir_symbol_table_methods:842:9`: `HirAttrAccessV1?` vs `HirType?` (`get_symbol_type_raw`)
    - `compiler.hir.hir_codec:368:5`: `Dict<Backend, compiler.hir.hir_codec_support.HirCodecWriter::account_key_snapshot>` vs `Dict<SymbolId, HirStruct>`
    - `compiler.hir.hir_codec:371:5`: `Dict<Backend, compiler.hir.hir_codec_support.HirCodecWriter::reserve>` vs `Dict<SymbolId, HirClass>`
    - `compiler.hir.hir_codec:374:5`: `Dict<Backend, Device>` vs `Dict<SymbolId, HirFunction>`
    - `compiler.hir.function_cold_attrs_v1:85:16`: `HirAssociatedBinding?` vs `HirContractBlock?`
    - `compiler.hir.hir_lowering.types:2430:24,2453:20`: `HirAttrAccessKindV1` vs `HirTypeKind`
    - `compiler.hir.hir_lowering.type_aliases:201:20`: `HirPatternKind` vs `HirTypeKind`
    - `compiler.hir.hir_lowering._Items.module_build:1292:40,1296:40,1297:32`: `SymbolKind?` vs `HirType?`
    - `compiler.hir.hir_lowering._Expressions.expression_support:226:36`: `Device` vs `SymbolId?`
    - `compiler.hir.tile_cooperative_binding:46:16`: `AsmConstraintKind?` vs `HirExpr?`
- Pinned Rust seed `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 simple.exe run`:
  - `test/01_unit/compiler/backend/llvm_lib_ssa_phi_nary_join_spec.spl`: `2 passed, 0 failed, 0 skipped` (`rc=0`, `cranelift-jit`).
  - `test/01_unit/compiler/backend/call_origin_plugins_spec.spl`: `9 passed, 0 failed, 0 skipped` (`rc=0`, `cranelift-jit`).

### 6. `resume_stage3_materialized_links_dir_junction_refusal_2026-11-14`

- `sh scripts/bootstrap/tests/materialized-consumer-junction-and-crossvol-test.shs`:
  - `PASS — 5 checks (dir-junction+file-link, cross_vol=1, in-repo-output, junction-parent/retarget/escape refusals)` (`EXIT=0`).
- Pinned Rust seed `simple.exe test --mode=interpreter`:
  - `test/01_unit/scripts/stage3_materialized_consumer_junction_crossvol_repro_spec.spl`: `1/1` (`rc=0`).
  - `test/01_unit/scripts/stage3_materialized_consumer_junction_crossvol_prevention_spec.spl`: `1/1` (`rc=0`).
- Held `verification_pending` (`blk_stage3_resume_replay`): requires live resumed MSVC Stage-3 replay after full Stage-2 admission.

### 7. `windows_balloon_memory_headroom_false_refusal_2026-11-13`

- Host check: `Win32_ComputerSystem`: `Manufacturer=ASRock Model=B660M-STX TotalPhysicalMemory=68470026240 HypervisorPresent=True`; `Win32_OperatingSystem`: `TotalVisibleMemorySize=66865260 FreePhysicalMemory=31926720 TotalVirtualMemorySize=121369800 FreeVirtualMemory=80292152`. Bare-metal host, NOT a Hyper-V dynamic-memory balloon guest.
- Pinned Rust seed `simple.exe test --mode=interpreter`:
  - `test/01_unit/app/cli/build_memory_reserve_spec.spl`: `18/18` (`rc=0`).
- Held `verification_pending` (`blk_hyperv_balloon_guest`): requires an actual Hyper-V dynamic-memory guest under balloon pressure.

### 8. `windows_package_compiler_has_no_asset_root_2026-12-23`

- Tool check: `Get-Command makensis` returned empty (not installed on this host).
- Pinned Rust seed `simple.exe test --mode=interpreter`:
  - `test/01_unit/app/io/cli_bundled_source_path_spec.spl`: `8/8` (`rc=0`).
  - `test/01_unit/packaging/windows_nsis_installer_contract_spec.spl`: `5/5` (`rc=0`).
- Held `verification_pending` (`blk_nsis_makensis_verify`): requires a host with `makensis` installed.
