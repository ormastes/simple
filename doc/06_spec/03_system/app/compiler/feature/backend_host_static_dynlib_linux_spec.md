# Linux Static/Dynlib Backend Composition & Spy-Debug Contracts Specification

> Executable SPipe specification covering Linux `x86_64`, `aarch64`, and `riscv64` Stage-3 native-host link policy, Phase 3/4 `--path-check` traversal, `.so` host-ABI vs cross-target isolation, and Linux spy-debug / ELF / `dlopen` runtime contracts.

| Tests | Active | Skipped | Pending | Passed | Failed |
|-------|--------|---------|--------:|-------:|-------:|
| 4 | 4 | 0 | 0 | 4 | 0 |

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application / Compiler (Linux Target Matrix) |
| Status | Verified (`outcome=OK`, executed via simulation on macOS arm64) |
| Source | `test/03_system/app/compiler/feature/backend_host_static_dynlib_linux_spec.spl` |
| Requirements | `REQ-HOST-DYN-LINUX-001` .. `REQ-HOST-DYN-LINUX-004` |

## Overview

Verifies Linux architecture coverage across `x86_64`, `aarch64`, and `riscv64`:
- `REQ-HOST-DYN-LINUX-001`: `stage3-native-host-link-policy.shs --simulate-host linux-<cpu> --print-env` target triple resolution, per-CPU static primitive archive selection, `SIMPLE_STAGE3_LIB_DYNLIB="1"`, and cross-CPU mismatch failure.
- `REQ-HOST-DYN-LINUX-002`: `build-phase3-phase4.sh --path-check --phase=all --simulate-host=linux-<cpu>` PASS traversal including `verify-dynlib-units-no-extra-backends`, `cli-debug-xray`, and `cli-release`.
- `REQ-HOST-DYN-LINUX-003`: Linux `.so` provider admission (`emit_provider_sidecar` + `provider_gate`) across `x86_64`, `aarch64`, and `riscv64gc`, verifying host-ABI rejection (`aarch64` `.so` refused on `x86_64` host) alongside cross-target emission acceptance (`x86_64` `.so` cross-targeting `aarch64` in `BackendPluginRequestV1`).
- `REQ-HOST-DYN-LINUX-004`: Linux spy-debug `trace_build_route_v1` routing (`LinuxLlvmCandidate`, `LinuxSimpleCandidate`, `UnsupportedTarget` for `riscv64`), `emit_elf_{x86_64,aarch64,riscv64}` in `native/mod.spl`, `dlopen(..., RTLD_NOW | RTLD_LOCAL)` in `runtime_dynload.c`, and unique-path fd reservation in `dynlib_snapshot_registry_v1.spl`.

<details>
<summary>Full Scenario Manual</summary>

## Scenarios

### Linux static/dynlib backend composition & spy-debug contracts

#### REQ-HOST-DYN-LINUX-001: verifies stage3-native-host-link-policy.shs --print-env across Linux CPUs and cross-CPU mismatch failure

1. Run `sh scripts/bootstrap/stage3-native-host-link-policy.shs --simulate-host linux-<cpu> --print-env` for `x86_64`, `aarch64`, and `riscv64`:
   - `x86_64` -> `STAGE3_RESOLVED_TARGET="x86_64-unknown-linux-gnu"`, `SIMPLE_STAGE3_STATIC_PRIMITIVE_ARCHIVE="libsimple-primitive-linux-x86_64.a"`, `SIMPLE_STAGE3_LIB_DYNLIB="1"`
   - `aarch64` -> `STAGE3_RESOLVED_TARGET="aarch64-unknown-linux-gnu"`, `SIMPLE_STAGE3_STATIC_PRIMITIVE_ARCHIVE="libsimple-primitive-linux-aarch64.a"`, `SIMPLE_STAGE3_LIB_DYNLIB="1"`
   - `riscv64` -> `STAGE3_RESOLVED_TARGET="riscv64gc-unknown-linux-gnu"`, `SIMPLE_STAGE3_STATIC_PRIMITIVE_ARCHIVE="libsimple-primitive-linux-riscv64.a"`, `SIMPLE_STAGE3_LIB_DYNLIB="1"`
2. Verify cross-CPU overrides (`linux-x86_64` targeting `aarch64-unknown-linux-gnu`, `linux-aarch64` targeting `riscv64gc-unknown-linux-gnu`) fail non-zero with `STAGE3-E-NATIVE-HOST-MISMATCH`.

#### REQ-HOST-DYN-LINUX-002: executes build-phase3-phase4.sh --path-check across all 3 Linux CPUs

1. Run `sh scripts/bootstrap/build-phase3-phase4.sh --path-check --phase=all --simulate-host=linux-<cpu>` for `x86_64`, `aarch64`, and `riscv64`:
   - Expected: exit code `0`
   - Expected: includes `step=verify-dynlib-units-no-extra-backends`, `step=cli-debug-xray`, `step=cli-release`
   - Expected: `PATH_SUMMARY|script=build-phase3-phase4.sh|platform=linux|cpu=<cpu>|target=<triple>...status=PASS`

#### REQ-HOST-DYN-LINUX-003: enforces Linux .so host-ABI admission vs cross-target emission isolation

1. Emit provider sidecars under `build/tmp/backend_host_static_dynlib_linux_spec` for `x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu`, and `riscv64gc-unknown-linux-gnu` and verify `provider_gate` admits each matching host triple.
2. Present the `aarch64` `.so` sidecar to `provider_gate` with `host_triple = "x86_64-unknown-linux-gnu"`:
   - Expected: refused with `SPL-PROVIDER-ABI-001` (`triple-mismatch`).
3. Validate `BackendPluginRequestV1` using the `x86_64` `.so` (`plugin_path`) cross-targeting `aarch64-unknown-linux-gnu` with `BackendCapability.CrossTarget`:
   - Expected: `validate_backend_plugin_request` returns `Ok`.
4. Clean up scratch artifacts under `build/tmp/backend_host_static_dynlib_linux_spec`.

#### REQ-HOST-DYN-LINUX-004: verifies Linux spy-debug routes, native ELF emitters, RTLD_LOCAL dlopen, and dynlib snapshot uniqueness

1. Verify `trace_build_route_v1` in `Dynamic` mode:
   - `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu` with `Llvm`/`Auto` -> `TraceBuildRouteKindV1.LinuxLlvmCandidate`
   - `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu` with `Simple` -> `TraceBuildRouteKindV1.LinuxSimpleCandidate`
   - `riscv64gc-unknown-linux-gnu` with `Llvm` or `Simple` -> `Err(TraceFailureV1.UnsupportedTarget)`
2. Inspect `src/compiler/70.backend/backend/native/mod.spl` for `emit_elf_x86_64`, `emit_elf_aarch64`, and `emit_elf_riscv64`.
3. Inspect `src/runtime/runtime_dynload.c` for `dlopen(path, RTLD_NOW | RTLD_LOCAL)`.
4. Inspect `src/lib/nogc_sync_mut/sffi/dynlib_snapshot_registry_v1.spl` for `dynlib_snapshot_pin_process_v1`, `/proc/self/fd/<number>` uniqueness protection, and `_DYNLIB_SNAPSHOT_CAPACITY_V1`.

</details>

## Scenario Summary

| Scenario | Requirement | Status |
|----------|-------------|--------|
| Stage-3 link policy `--print-env` across `x86_64`/`aarch64`/`riscv64` and mismatch guard | `REQ-HOST-DYN-LINUX-001` | Passed |
| Phase 3/4 `--path-check` across all 3 Linux CPUs | `REQ-HOST-DYN-LINUX-002` | Passed |
| Linux `.so` host-ABI admission vs cross-target emission isolation | `REQ-HOST-DYN-LINUX-003` | Passed |
| Linux spy-debug routes, ELF emitters, `RTLD_LOCAL`, snapshot fd uniqueness | `REQ-HOST-DYN-LINUX-004` | Passed |
