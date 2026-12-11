# Host-Default Static Binary Gen & Highly-Dynloadable Codegen Policy Specification

- **Source Spec:** [highly_dynloadable_codegen_policy_spec.spl](../../../../test/01_unit/compiler/backend/highly_dynloadable_codegen_policy_spec.spl)
- **Source Hash (SHA-256):** `1c5fccbe487b8694d1c18f06c0844ff2a0fac15da0c47668d495ccf433a0f82d`
- **Status:** Active

## Purpose & Audience

This manual documents the Track 3 residency split (`HostDefaultStaticResident` vs `DynloadRequired`), strict dynload admission, ELF/Mach-O/COFF in-memory magic and stub rejection, deterministic codegen cache keys, static/dynamic provider parity, fast-or-equal hot-path invariants, and zero-leak soak verification for compiler backend and plugin loader engineers.

## Scope & Preconditions

- Modules covered: `src/lib/common/rt_base/codegen_contracts_v1.spl`, `src/compiler/00.common/backend_plugin/dynload_policy_v1.spl`, `src/compiler/70.backend/backend_plugin/highly_dynloadable_v1.spl`.
- Preconditions: pure `std-rt-base` / `c-common` / `c-backend` evaluation with zero new synchronous file I/O in `src/compiler/**`.

## Primary Workflow

1. Compute the host default target with `host_default_binary_target_v1` and classify every request via `classify_codegen_residency_v1`.
2. Admit built-in static residency ONLY for host-default `native` `compiler_aot`; require explicit `plugin_path` and non-bridge-projected provider-attested descriptors for every `DynloadRequired` provider/target (`llvm`, `cranelift`, `cuda`, `vulkan`, `opencl`, `hip`, `wasm`, `c`, `lua`, `vhdl`, cross-ISA, `interpreter_jit`).
3. Validate emitted object bytes with `validate_native_object_bytes_v1` before publishing via `publish_native_artifact_checked_v1`, preserving the prior good receipt on any failure.
4. Compute epoch-invariant cache keys with `compute_codegen_cache_key_v1` and verify static/dynamic parity, fast-or-equal hot-path invariance, and 1,200-cycle zero-leak soak stability.

## Scenarios

- Step 1: Classify host x86-64 `native` `compiler_aot` (`host_default_static_resident`) vs `llvm`, `cranelift`, `cuda`, `wasm`, cross-ISA `aarch64`, and `interpreter_jit` (`dynload_required` with `simple_backend_plugin_v1`).
- Step 2: Exercise `admit_highly_dynloadable_request_v1` and `admit_or_reject_codegen_provider_v1` under `strict_dynload_policy=true`, rejecting built-in non-host-default providers and synthetic bridge descriptors, and confirming `publish_native_artifact_checked_v1` rejects `compile_native_stub` and bad magic while keeping the prior good receipt intact.
- Step 3: Verify `compute_codegen_cache_key_v1` ignores `session_epoch_ignored` and varies on `target_isa`, `check_profile_digest`, and `driver_rev`, check `verify_static_dynamic_provider_parity_v1` for cross-compile vs missing host feature, and run `verify_codegen_fast_or_equal_v1` + `verify_codegen_zero_leak_soak_v1(1200)`.

## Verification & Expected Outcomes

Only host-default `native` `compiler_aot` is statically resident; all non-default providers require attested dynloadable plugins; bare `ret` stub ELFs and bad object magics fail closed without clobbering prior receipts; epoch-only changes hit the cache; 1,200 open/rollback/cancel/close soak cycles retain zero leases, directories, or bytes.

## Evidence & Provenance

```text
residency: host_default_static_resident|dynload_required
publish_good=true; stub_publish=false; prior_receipt_preserved=true
epoch_key_eq=true; fast_or_equal=true; zero_leak_soak_1200=true
```

## Requirements Traceability

- `REQ-CG-001` · `REQ-CG-002` · `REQ-CG-006` · `REQ-CG-009` · `REQ-CG-024`

## Unsupported Modes & Limitations

- In-memory magic validation checks header, class, section-header bounds, and `compile_native_stub` single-`ret` signatures without invoking an external disassembler or linker.

## Troubleshooting & Recovery

- On `strict dynload policy` rejection, provide an explicit `plugin_path` and a provider-attested `BackendPluginDescriptorV1` (not `dynamic-bridge-projected-v1`) matching `mir_abi_digest`, target, and requested features.
- On `compile_native_stub` rejection, route the target through a real selector/encoder or an admitted dynloadable provider rather than falling through to `compile_native_stub`.

## Generation History

- Generated and verified against SHA-256 `1c5fccbe487b8694d1c18f06c0844ff2a0fac15da0c47668d495ccf433a0f82d` on 2026-12-11.
