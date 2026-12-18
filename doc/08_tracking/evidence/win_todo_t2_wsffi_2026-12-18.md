# Win TODO T2 WSFFI Verification Evidence (`1442`, `1292`)

Date: 2026-12-18  
Lane: `Win TODO T2 WSFFI` (`windows_x86_64`)  
Base SHA: `d0816f32fa730b03851892c56c85e3d73c30720b` (`origin/release/1.0.0`)

## Summary

| TODO | Scope | Verdict |
|---|---|---|
| `1442` | `wsffi_backend_plugin_bridge_lld_link_subsystem_undefined_win_2026-12-13` | `CLOSABLE` (`bug` closed, executable SSpec added & verified) |
| `1292` | `src/compiler/70.backend/backend_plugin/abi/provider_entry_v1.c` (production Windows LLVM + Cranelift provider DLLs) | `NOT_CLOSABLE_YET` (bridge & unit wiring pass; production Windows DLL build/execution missing) |

---

## TODO `1442` — WSFFI Backend Plugin Bridge Windows SSpec & Closure

### Artifact Added
- Executable SSpec: `test/02_integration/compiler/wsffi_backend_plugin_bridge_windows_spec.spl` (SHA-256: `4e0cc1ec094a645e04eaa44e1fc79020536931d1a74d0f24b202ba6e748d0380`)
- Closed bug DB: `doc/08_tracking/bug/db/wsffi_backend_plugin_bridge_lld_link_subsystem_undefined_win_2026-12-13.sdn`

### Verification Runs (Windows x86_64)
1. `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe test test/02_integration/compiler/wsffi_backend_plugin_bridge_windows_spec.spl --mode=interpreter` (with `SIMPLE_LIB=src`):
   - **PASS** (`3 examples, 0 failures`, `outcome=OK declared>=3 executed=3 passed=3 failed=0`)
   - Verified:
     - `src/compiler_rust/compiler/src/interpreter_extern/wsffi.rs` retains `is_msvc_c_driver`, `"/LD"`, `"/link"`, `"/IMPLIB:"`, and canonical `SBP1` envelope checks (`BACKEND_BRIDGE_MAGIC_V1`, `b"object-ok"`, `b"fixture-diagnostic"`).
     - `test/01_unit/compiler/backend_plugin/backend_plugin_v1_windows_bridge_test.shs` passes exit `0` (`PASS Windows backend bridge: real DLL path/retained handle, session/buffer ownership, failure cleanup, descriptor and input rejection`).
     - `clang-cl.exe /nologo /std:c11 /LD /DSBP_REQUIRE_CONFIG ... /link /IMPLIB:...` compiles and links `backend_plugin_v1_fixture.c` to `fx.dll` + `fx.lib` cleanly without `lld-link` `/subsystem` failure, and `backend_plugin_v1_bridge_host.exe` executes against `fx.dll` returning `PASS backend-plugin-v1 native bridge` (exit `0`).
     - WSFFI `load_backend` (`spl_backend_plugin_describe_v1`) admits the `clang-cl /LD`-linked DLL descriptor (`provider_identity="fixture"`, `provider_version="1.0.0"`, `targets=["x86_64-pc-windows-msvc"]`).
     - Canonical `SBP1` bridge envelope encoding/decoding verifies `status=0`, `result_kind=2`, payload `"object-ok"`, diagnostic `"fixture-diagnostic"`.
2. `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple_test_runner.exe test/02_integration/compiler/wsffi_backend_plugin_bridge_windows_spec.spl --mode=interpreter` (with `SIMPLE_LIB=src`, `SIMPLE_BINARY=C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe`):
   - **PASS** (`3 passed`, `45820ms`).
   - Note: `C:\dev\simple\bin\simple.exe` (build-commit `1343b77b`, 2026-12-05) predates `@representation_boundary` in `src/app/test_runner_new/test_runner_client.spl` and could not parse the test runner; the 2026-12-10 bootstrap seed `src/compiler_rust/target/bootstrap/simple.exe` (`3643a5c5`) and 2026-12-15 `simple_test_runner.exe` ran cleanly.

### Acceptance Criterion & Receipt Recorded
- `criterion_id`: `windows_x86_64_wsffi_bridge_sspec`
- `receipt_id`: `win_t2_wsffi_20261218_sspec`
- `result`: `pass`, `executed_count`: `3`, `environment_id`: `windows_x86_64`, `execution_mode`: `interpreter`, `backend`: `rust_seed`, `stage`: `seed`
- `source_sha`: `d0816f32fa730b03851892c56c85e3d73c30720b`
- `artifact_digest`: `4e0cc1ec094a645e04eaa44e1fc79020536931d1a74d0f24b202ba6e748d0380`
- `evidence_ref`: `doc/08_tracking/evidence/win_todo_t2_wsffi_2026-12-18.md`

---

## TODO `1292` — Production LLVM & Cranelift Provider DLLs on Windows

### Verification Runs (Windows x86_64)
1. `C:\dev\tool\Git\bin\bash.exe -lc 'sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_windows_bridge_test.shs'`:
   - **PASS** (exit `0`, LLVM 23.1.1 `clang.exe -Wall -Wextra -Werror`).
   - Output: `PASS Windows backend bridge: real DLL path/retained handle, session/buffer ownership, failure cleanup, descriptor and input rejection`.
2. Pure-Simple unit specs (`test/01_unit/compiler/backend_plugin/*_spec.spl`, 25 files, `--mode=interpreter` with `SIMPLE_BINARY=C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe`):
   - Default shell PATH (where MSYS2 `mingw64/bin/clang.exe` exits `-1073741515` `STATUS_DLL_NOT_FOUND`): **19/25 PASS**, 6 FAIL.
   - With `. scripts/setup/windows-msvc-bootstrap-env.shs` and `CC="$SIMPLE_LLVM_WIN_ROOT_23/bin/clang.exe"`: **3 additional files PASS** (`dynamic_real_descriptor_spec.spl` 2/2, `dynamic_aot_admitted_parity_spec.spl` 3/3, `m6_frontend_backend_pairing_spec.spl` 7/7), including `portable_object_provider_wiring_spec.spl` (5/5, though its C-stub dynamic load block is gated by `if host_os() != "windows":`), bringing Windows unit spec status to **22/25 PASS**.
   - Remaining 3 failures:
     - `collection_run_context_spec.spl` (4/5 passed, 1 failed: expected `Value::Int(0)` to equal `Value::Int(11)` — pre-existing)
     - `kpf_worker/worker_placement_parity_spec.spl` (4/5 passed, 1 failed: `Result::Err(trailing-envelope-bytes)` vs `Result::Ok(9)` — pre-existing)
     - `dynamic_loader_spec.spl` (2/7 passed, 5 failed: `resolve_shell_argv("true")` failure invoking `build_dynamic_loader_fixtures.shs` on Windows)

### Why `1292` is `NOT_CLOSABLE_YET`
1. **No Windows production provider DLL build/qualification script exists:** `scripts/check/check-real-backend-provider-linux.shs` exists for Linux only; no Windows counterpart or standalone Windows DLL build script exists in `scripts/`.
2. **Phase 4 bootstrap explicitly excludes LLVM & Cranelift dynlibs:** `scripts/bootstrap/phase4.shs:464,484` (`resolve_needed_backends`) skips `llvm`, `llvm_lib`, `native`, and `cranelift` (`note: phase4 excludes static host CPU backend ... from dynlibs`).
3. **Local prebuilt pure-Simple compiler predates portable object provider wiring:** Commit `0862213b7b0` (2026-12-18) added `src/plugins/backend_llvm/provider_entry.spl`, `src/plugins/backend_cranelift/provider_entry.spl`, `abi/provider_portable_object_entry_v1.c`, `portable_object_callback_v1.spl`, and `driver_object_provider_backend_v1` in `driver_source_provider_shared_link_v1.spl`, whereas the local `bin/release/bootstrap-rc-1.0.0-rc.76/simple.exe` is from 2026-12-15 and `src/compiler_rust/target/bootstrap/simple.exe` (`3643a5c5`) is from 2026-12-10. Producing real `libbackend_llvm-*.dll` and `libbackend_cranelift-*.dll` and verifying object output from identical frontend MIR without fallback requires a source-matched Stage 3/4 pure-Simple bootstrap compiler on Windows plus a Windows qualification harness.
