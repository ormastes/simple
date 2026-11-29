# macOS Host-Match Static-Primitives + Dynlib Backend Policy & Gate

* **Executable Spec:** `test/03_system/app/compiler/feature/backend_host_static_dynlib_macos_spec.spl`
* **Requirements:** `REQ-HOST-DYN-MACOS-001`, `REQ-HOST-DYN-MACOS-002`, `REQ-HOST-DYN-MACOS-003`, `REQ-HOST-DYN-MACOS-004`
* **Verification Host & Runtime:** macOS arm64 (`Darwin`) running Simple interpreter test runner in isolated overlay (`outcome=OK`, `declared>=4`, `executed=4`, `passed=4`, `failed=0`, `skipped=0`, `blocked=0`, `dropped=0`, exit `0`)

## Scenario Matrix

| Requirement | Describe Block | Verified Pass Count |
|---|---|---|
| `REQ-HOST-DYN-MACOS-001` | Stage 3 macOS host-match static-primitive + dynlib policy | 1 example, 0 failures |
| `REQ-HOST-DYN-MACOS-002` | Phase 3/4 macOS path-check and ad-hoc codesign contract | 1 example, 0 failures |
| `REQ-HOST-DYN-MACOS-003` | Live Darwin Mach-O `.dylib` build, codesign, `nm` symbol, and `provider_gate` | 1 example, 0 failures |
| `REQ-HOST-DYN-MACOS-004` | Mach-O `@when` gating and Darwin spy-debug runtime contracts | 1 example, 0 failures |

## Operator Scenarios

### 1. `REQ-HOST-DYN-MACOS-001`: Stage 3 macOS Host-Match Static-Primitive + Dynlib Policy
1. Run `sh scripts/bootstrap/stage3-native-host-link-policy.shs --simulate-host=macos-aarch64 --check` and `--print-env`; verify `aarch64-apple-darwin`, `libsimple-primitive-darwin-aarch64.a`, `SIMPLE_STAGE3_HOST_TAG="darwin-aarch64"`, and `SIMPLE_STAGE3_LIB_DYNLIB="1"`.
2. Run `--simulate-host=macos-x86_64 --check`; verify `x86_64-apple-darwin` and `libsimple-primitive-darwin-x86_64.a`.
3. Verify cross-arch host-match refusals in both directions (`x86_64-apple-darwin` on `macos-aarch64`, and `aarch64-apple-darwin` on `macos-x86_64`) exit non-zero with `STAGE3-E-NATIVE-HOST-MISMATCH`.
4. Verify `resolve_backend_composition_mode_v1("", "1")` resolves `"host-only"` and `format_backend_composition_receipt_v1` reports `composition_mode: host-only`.

### 2. `REQ-HOST-DYN-MACOS-002`: Phase 3/4 macOS Path-Check and Ad-Hoc Codesign Contract
1. Run `sh scripts/bootstrap/build-phase3-phase4.sh --path-check --phase=all --simulate-host=macos-aarch64` and `--simulate-host=macos-x86_64`; verify exit `0`, `actions=16`, `status=PASS`, and presence of `verify-dynlib-units-no-extra-backends`, `cli-debug-xray`, `cli-release`, `internal-linker-gate`, and `cli-internal-linker`.
2. Inspect `scripts/bootstrap/build-phase3-phase4.sh` to verify `sign_stage_outputs()` applies `codesign -s - --force` to `*.dylib` and binaries on `darwin`, and `verify_stage3_dynlibs()` forbids extra `libbackend_*` / `*cuda*` / `*vulkan*` dynlibs.

### 3. `REQ-HOST-DYN-MACOS-003`: Live Darwin Mach-O `.dylib` Build, Codesign, `nm` Symbol, and `provider_gate`
1. Detect host OS via `uname -s`. On `Darwin`, compile `src/compiler/70.backend/backend_plugin/abi/provider_entry_v1.c` via `clang -dynamiclib -fvisibility=hidden` to a temporary `.dylib` under `build/tmp/macos_provider_dylib_spec` (portable fallback fixture check on non-Darwin hosts).
2. On `Darwin`, sign the `.dylib` with `codesign -s - --force`, verify signature with `codesign -v`, and inspect exported symbols with `nm -gU` verifying `_simple_backend_plugin_v1`.
3. Emit `<dylib>.provider.sdn` for `aarch64-apple-darwin` via `emit_provider_sidecar` and verify `provider_gate` admits `aarch64-apple-darwin` (`""`) while failing closed (`SPL-PROVIDER-ABI-001`, `triple-mismatch`) on `x86_64-apple-darwin`.
4. Validate `BackendPluginRequestV1` via `validate_backend_plugin_request` and remove temporary scratch artifacts.

### 4. `REQ-HOST-DYN-MACOS-004`: Mach-O `@when` Gating and Darwin Spy-Debug Runtime Contracts
1. Inspect `src/compiler/70.backend/backend/native/mod.spl` for `@when(os = "macos" or feature = "macho"):`, `compile_native_macho_aarch64`, `compile_native_macho_x86_64`, and `MACHO_NOT_BUILT_ERROR`.
2. Inspect `src/runtime/xray/xray_llvm_runtime_darwin.c` (`(__DATA,__xray_fn_slots)`, `"__DATA", "__xray_fn_slots"`, `SIMPLE_XRAY_DARWIN_LLVM_SUPPORTED`, `__simple_darwin_xray_edge_v1`) and `src/compiler/80.driver/driver_xray_llvm_link.spl` (`xray_llvm_target_is_darwin_v1`, `aarch64-apple-darwin`, `x86_64-apple-darwin`, `xray_llvm_runtime_darwin.c`).
3. Verify `trace_build_route_v1` currently rejects `aarch64-apple-darwin` and `x86_64-apple-darwin` fail-closed with `TraceFailureV1.UnsupportedTarget` (tracked Darwin observer routing gap).

## Scope & Limitations

* On `Darwin`, `REQ-HOST-DYN-MACOS-003` compiles, ad-hoc codesigns, inspects symbols on, and gates a real Mach-O `.dylib` built from `provider_entry_v1.c`. Full end-to-end Phase 3/4 compiler execution and `x86_64-apple-darwin` host execution remain outside this single-file SSpec run.
