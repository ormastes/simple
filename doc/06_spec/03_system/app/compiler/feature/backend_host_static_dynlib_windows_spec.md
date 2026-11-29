# Windows Host-Match Static-Primitives + Dynlib Backend Policy & Gate

* **Executable Spec:** `test/03_system/app/compiler/feature/backend_host_static_dynlib_windows_spec.spl`
* **Requirements:** `REQ-HOST-DYN-WIN-001`, `REQ-HOST-DYN-WIN-002`, `REQ-HOST-DYN-WIN-003`, `REQ-HOST-DYN-WIN-004`
* **Verification Host & Runtime:** Updated 2026-11-29 for unified `build-phase3-phase4.shs` (`actions=17`, `x86_64` `xray=1` vs `aarch64` plain debug `xray=0`, Tier 1 `gnu` UCRT / Tier 2 `aarch64` `msvc`); pending shared runner execution.

## Scenario Matrix

| Requirement | Describe Block | Verified Pass Count |
|---|---|---|
| `REQ-HOST-DYN-WIN-001` | Stage 3 Windows host-match static-primitive + dynlib policy | Updated / Pending Shared Runner |
| `REQ-HOST-DYN-WIN-002` | Phase 3/4 Windows `.shs` path-check, dry-run, and cross-CPU refusal | Updated / Pending Shared Runner |
| `REQ-HOST-DYN-WIN-003` | Windows `.dll` provider sidecar and CRT/arch isolation | Updated / Pending Shared Runner |
| `REQ-HOST-DYN-WIN-004` | Windows spy-debug routing and PE/DLL loader contracts | Updated / Pending Shared Runner |

## Operator Scenarios

### 1. `REQ-HOST-DYN-WIN-001`: Stage 3 Windows Host-Match Static-Primitive + Dynlib Policy
1. Simulate `windows-x86_64` with `--win-config=mingw` via `scripts/bootstrap/stage3-native-host-link-policy.shs --print-env` and verify `STAGE3_RESOLVED_TARGET="x86_64-pc-windows-gnu"`, `SIMPLE_STAGE3_STATIC_PRIMITIVE_ARCHIVE="libsimple-primitive-windows-x86_64.a"`, `SIMPLE_WINDOWS_ABI="gnu"`, `SIMPLE_LINKER_FLAVOR="gnu"`, and `SIMPLE_STAGE3_LIB_DYNLIB="1"`.
2. Simulate `windows-x86_64` with `--win-config=msvc` and verify `STAGE3_RESOLVED_TARGET="x86_64-pc-windows-msvc"`, `SIMPLE_STAGE3_STATIC_PRIMITIVE_ARCHIVE="libsimple-primitive-windows-x86_64.a"`, `SIMPLE_WINDOWS_ABI="msvc"`, and `SIMPLE_LINKER_FLAVOR="msvc"`.
3. Simulate `windows-aarch64` with `--win-config=mingw` and verify `STAGE3_RESOLVED_TARGET="aarch64-pc-windows-gnu"`, `SIMPLE_STAGE3_STATIC_PRIMITIVE_ARCHIVE="libsimple-primitive-windows-aarch64.a"`, `SIMPLE_WINDOWS_ABI="gnu"`, and `SIMPLE_LINKER_FLAVOR="gnu"`.
4. Simulate `windows-aarch64` with `--win-config=msvc` and verify `STAGE3_RESOLVED_TARGET="aarch64-pc-windows-msvc"`, `SIMPLE_STAGE3_STATIC_PRIMITIVE_ARCHIVE="libsimple-primitive-windows-aarch64.a"`, `SIMPLE_WINDOWS_ABI="msvc"`, and `SIMPLE_LINKER_FLAVOR="msvc"`.
5. Verify `resolve_backend_composition_mode_v1("", "1")` resolves `"host-only"` and `format_backend_composition_receipt_v1` reports `composition_mode: host-only` and `optional_static_backends_installed: false`.

### 2. `REQ-HOST-DYN-WIN-002`: Phase 3/4 Windows Path-Check, Dry-Run, and Cross-CPU Refusal
1. Run `sh scripts/bootstrap/build-phase3-phase4.shs --path-check --phase=all` for `windows-x86_64` (`mingw` & `msvc`, spy `xray=1`) and `windows-aarch64` (`mingw` Tier 1 & `msvc` Tier 2, plain debug `xray=0`); verify exit `0`, `script=build-phase3-phase4.shs`, `actions=17`, `status=PASS`, `P3 link_mode=one-binary`, and `P4a` (`cli-debug-xray` `one-binary` -> `dynlib-backends-debug` `dynlib` -> `dynlib-backends-sanity`) preceding `P4b` (`cli-release` `one-binary` -> `dynlib-backends-release` `dynlib`).
2. Run `--dry-run --phase=all` for `windows-x86_64` (`msvc` & `mingw`) and `windows-aarch64` (`msvc`); verify `P4_LINK_MODE=one-binary`, `P4_NEEDED_BACKENDS=c,wasm,vulkan,cuda,hip,opencl,lean,lua,vhdl`, `export CL="/TC"` and `export MSYS2_ENV_CONV_EXCL="CL="` are emitted for `msvc` and omitted for `mingw`, and verify `scripts/bootstrap/build-phase3-phase4.bat` forwards to `build-phase3-phase4.shs`.
3. Run `--path-check --phase=all --simulate-host=windows-x86_64 --target=aarch64-pc-windows-msvc` and verify non-zero fail-closed exit with `STAGE3-E-NATIVE-HOST-MISMATCH`.

### 3. `REQ-HOST-DYN-WIN-003`: Windows `.dll` Provider Sidecar and CRT/Arch Isolation
1. Create temporary `.dll` provider fixtures under `build/tmp/win_provider_gate_spec` and parse a `backends_c` opt-in `TargetSet` via `parse_targets_text` / `find_target`.
2. Emit `<artifact>.provider.sdn` sidecars via `emit_provider_sidecar` for `x86_64-pc-windows-msvc`, `x86_64-pc-windows-gnu`, `aarch64-pc-windows-msvc`, and `aarch64-pc-windows-gnu`, verifying `BACKEND_PROVIDER_ABI_VERSION == BACKEND_PLUGIN_ABI_VERSION_V1`.
3. Verify `provider_gate` admits matching `x86_64-pc-windows-msvc` and `aarch64-pc-windows-gnu` `.dll` providers (`""`).
4. Verify `provider_gate` refuses `x86_64-pc-windows-gnu` `.dll` on an `x86_64-pc-windows-msvc` host (`SPL-PROVIDER-ABI-001`, `triple-mismatch`), proving `gnu` vs `msvc` CRT isolation.
5. Verify `provider_gate` refuses `aarch64-pc-windows-msvc` `.dll` on an `x86_64-pc-windows-msvc` host (`SPL-PROVIDER-ABI-001`, `triple-mismatch`), proving `x86_64` vs `aarch64` arch isolation.
6. Validate `BackendPluginRequestV1` via `validate_backend_plugin_request` and remove temporary scratch artifacts.

### 4. `REQ-HOST-DYN-WIN-004`: Windows Spy-Debug Routing and PE/DLL Loader Contracts
1. Verify `trace_build_route_v1` resolves `TraceBuildRouteKindV1.WindowsLlvmFlagGuardCandidate` (`TraceBackendV1.Llvm`) for both `x86_64-pc-windows-gnu` and `x86_64-pc-windows-msvc` under `TraceInstrumentationV1.Dynamic`.
2. Verify `trace_build_route_v1` currently rejects `aarch64-pc-windows-msvc` fail-closed with `TraceFailureV1.UnsupportedTarget` (`windows-aarch64` runs plain debug `--profile=dev --debug --no-strip`, `xray=0`, until ARM64 spy lands).
3. Inspect `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl` (`class XrayWinEdgeSourceV1:`, `static fn windows(`), `src/runtime/runtime_dynload.c` (`LoadLibraryW`), `src/compiler/70.backend/backend_plugin/dynamic_loader.spl` (`/provider.dll`), and `src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h` (`__declspec(dllexport)`).

## Scope & Limitations

* Windows host/ABI matrix and Phase 3/4 build behavior were verified via `--simulate-host` policy scripts, in-process `.dll` sidecar/gate execution, and source/contract checks on macOS arm64; live execution on a Windows host is a separate runner obligation.
