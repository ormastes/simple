# Host-Only Static/Dynlib Backend Composition & Common Contracts Specification

> Executable SPipe specification covering Stage-3 `host-only` vs `full` backend composition, backend plugin ABI v1 admission, opt-in `backends_*` / `cross_targets` / `cpu_tier_artifacts` build groups, and common spy-debug and host-link policy contracts.

| Tests | Active | Skipped | Pending | Passed | Failed |
|-------|--------|---------|--------:|-------:|-------:|
| 4 | 4 | 0 | 0 | 4 | 0 |

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application / Compiler |
| Status | Verified (`outcome=OK`, macOS arm64) |
| Source | `test/03_system/app/compiler/feature/backend_host_static_dynlib_common_spec.spl` |
| Requirements | `REQ-HOST-DYN-COMMON-001` .. `REQ-HOST-DYN-COMMON-004` |

## Overview

Verifies cross-platform invariants for separating the default Stage-3 host-only compiler composition from optional/dynamic backend providers:
- `REQ-HOST-DYN-COMMON-001`: Stage-3 `host-only` default selection, explicit `full` override, invalid mode rejection, canonical SDN composition receipt formatting, and zero `plugins.backend_*` imports in the host-only registry overlay.
- `REQ-HOST-DYN-COMMON-002`: V1 ABI alignment (`BACKEND_PROVIDER_ABI_VERSION == BACKEND_PLUGIN_ABI_VERSION_V1 == 1`), `validate_backend_plugin_request` admission/rejection rules, and `simple_backend_plugin_v1.h` entry + 6-function vtable export contract.
- `REQ-HOST-DYN-COMMON-003`: Opt-in build group parsing (`default: false`) across `config/build/backends_{c,cuda,rocm,vhdl,vulkan}.sdn`, `cross_targets.sdn`, and `cpu_tier_artifacts.sdn`, plus fail-closed `provider_gate` refusals (`SPL-PROVIDER-ABI-001`) and `emit_provider_sidecar` admission.
- `REQ-HOST-DYN-COMMON-004`: Common spy-debug `Off` routing with zero target restrictions, `--release` / `shared` XRay prohibitions in `driver_xray_policy.spl` / `driver_xray_llvm_link.spl`, and Stage-3 mismatched OS/CPU rejection in `stage3-native-host-link-policy.shs`.

<details>
<summary>Full Scenario Manual</summary>

## Scenarios

### Host-only static/dynlib backend composition & common contracts

#### REQ-HOST-DYN-COMMON-001: resolves Stage-3 host-only default, formats SDN receipt, and keeps host-only overlay free of optional backend imports

1. Resolve Stage-3 composition mode defaults, overrides, and invalid mode rejection
   - `resolve_backend_composition_mode_v1("", "1")` equals `"host-only"`
   - `resolve_backend_composition_mode_v1("", "0")` and `("", "")` equal `"full"`
   - `resolve_backend_composition_mode_v1("full", "1")` equals `"full"`
   - `resolve_backend_composition_mode_v1("  HOST-ONLY  ", "0")` equals `"host-only"`
   - `resolve_backend_composition_mode_v1("invalid-mode", "1")` equals `""`
2. Format `BackendCompositionReceiptV1` as canonical SDN for `host-only` and `full` modes
   - Expected: contains `schema: simple.backend_composition_receipt/1`, `composition_mode`, `k1_policy`, and `optional_static_backends_installed`.
3. Verify `src/compositions/backends_host_only/plugins/backend_registry/full_static_backend_registry.spl` imports zero optional `plugins.backend_*` modules
   - Expected: `_has_import_containing(reg_src, "plugins.backend_")` equals `false`; defines `install_host_only_static_backend_composition_v1`.

#### REQ-HOST-DYN-COMMON-002: aligns backend plugin ABI v1, validates requests, and verifies C ABI header exports

1. Verify `BACKEND_PROVIDER_ABI_VERSION == BACKEND_PLUGIN_ABI_VERSION_V1 == 1`.
2. Admit host (`aarch64-apple-darwin`) and cross-target (`aarch64-unknown-linux-gnu` with `BackendCapability.CrossTarget`) `BackendPluginRequestV1` via `validate_backend_plugin_request`.
3. Reject blank target (`target: ""`) and explicit selection with blank plugin path (`has_plugin_path: true`, `plugin_path: ""`) with `BACKEND_PLUGIN_PROVIDER_REJECTED`.
4. Verify `src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h` exports `simple_backend_plugin_v1` at ABI v1 and declares all 6 vtable function pointers (`open_session`, `compile_module`, `finalize_object`, `diagnostics`, `close_session`, `release_buffer`).

#### REQ-HOST-DYN-COMMON-003: parses opt-in build groups with default false and enforces fail-closed provider_gate

1. Parse `config/build/backends_{c,cuda,rocm,vhdl,vulkan}.sdn`, `config/build/cross_targets.sdn`, and `config/build/cpu_tier_artifacts.sdn` via `parse_targets_text`:
   - Expected: `errors.len() == 0`, `groups.len() == 1`, `groups[0].is_default == false`, and member target present.
2. Verify `provider_gate` fails closed with `SPL-PROVIDER-ABI-001`:
   - Missing sidecar -> contains `provider-missing`
   - Wrong `abi_version: 99` -> contains `abi-mismatch`
   - Wrong `host_triple: x86_64-pc-windows-gnu` -> contains `triple-mismatch`
3. Emit a matching sidecar via `emit_provider_sidecar("backends_c", artifact_path, "aarch64-apple-darwin")`, verify `parse_provider_descriptor`, confirm `provider_gate` returns `""`, and clean up scratch artifacts under `build/tmp/backend_host_static_dynlib_common_spec`.

#### REQ-HOST-DYN-COMMON-004: enforces common spy-debug Off route, release/shared XRay prohibitions, and Stage-3 OS/CPU mismatch rejection

1. Verify `trace_build_route_v1(target, TraceInstrumentationV1.Off, TraceBackendV1.Auto)` returns `TraceBuildRouteKindV1.Off` and `TraceBackendV1.None` across Linux, macOS, RISC-V, and custom triples.
2. Inspect `src/compiler/80.driver/driver_xray_policy.spl` for `TARGET-PROFILE-E-CONFLICT: release forbids XRay instrumentation` and `src/compiler/80.driver/driver_xray_llvm_link.spl` for the `if shared:` main-executable-only restriction (`XRAY-E-LLVM-IMAGE: LLVM observer supports the main executable only`).
3. Run `scripts/bootstrap/stage3-native-host-link-policy.shs --check` with mismatched OS (`darwin-aarch64` vs `x86_64-unknown-linux-gnu`) and mismatched CPU (`linux-x86_64` vs `aarch64-unknown-linux-gnu`):
   - Expected: non-zero exit code and `STAGE3-E-NATIVE-HOST-MISMATCH`.

</details>

## Scenario Summary

| Scenario | Requirement | Status |
|----------|-------------|--------|
| Stage-3 host-only default, SDN receipt, zero optional backend imports | `REQ-HOST-DYN-COMMON-001` | Passed |
| Plugin ABI v1 alignment, request validation, C header exports | `REQ-HOST-DYN-COMMON-002` | Passed |
| Opt-in build groups (`default: false`) and fail-closed `provider_gate` | `REQ-HOST-DYN-COMMON-003` | Passed |
| Common spy-debug Off route, release/shared XRay guard, Stage-3 mismatch | `REQ-HOST-DYN-COMMON-004` | Passed |
