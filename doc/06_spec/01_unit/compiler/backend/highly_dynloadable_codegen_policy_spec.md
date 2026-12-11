# highly_dynloadable_codegen_policy_spec

> Validates Track 3 host-default static binary generation vs highly-dynloadable provider

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# highly_dynloadable_codegen_policy_spec

Validates Track 3 host-default static binary generation vs highly-dynloadable provider

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/backend/highly_dynloadable_codegen_policy_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates Track 3 host-default static binary generation vs highly-dynloadable provider
admission, in-memory ELF/Mach-O/COFF object validation, deterministic cache keys,
static/dynamic provider parity, fast-or-equal hot-path invariants, and zero-leak soak
behavior for compiler backend engineers.

Scope: std.common.rt_base.codegen_contracts_v1, compiler.common.backend_plugin.dynload_policy_v1, compiler.backend.backend_plugin.highly_dynloadable_v1
Requirements: REQ-CG-001, REQ-CG-002, REQ-CG-006, REQ-CG-009, REQ-CG-024
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/01_unit/compiler/backend/highly_dynloadable_codegen_policy_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### classifies host-default native AOT as static resident and all other providers/targets as dynload-required

_Section: Primary workflow_

- Classify host x86_64 native AOT vs llvm, cranelift, gpu, source-emit, cross-ISA, and JIT
   - Expected: host.default_target_triple equals `x86_64-unknown-linux-gnu`
   - Expected: host.object_format equals `elf`
   - Expected: codegen_load_residency_name_v1(d_host.residency) equals `host_default_static_resident`
   - Expected: codegen_load_residency_name_v1(d_llvm.residency) equals `dynload_required`
   - Expected: codegen_load_residency_name_v1(d_cl.residency) equals `dynload_required`
   - Expected: codegen_load_residency_name_v1(d_cuda.residency) equals `dynload_required`
   - Expected: codegen_load_residency_name_v1(d_wasm.residency) equals `dynload_required`
   - Expected: codegen_load_residency_name_v1(d_arm.residency) equals `dynload_required`
   - Expected: codegen_load_residency_name_v1(d_jit.residency) equals `dynload_required`
   - Expected: d_llvm.plugin_entry_symbol equals `CODEGEN_PLUGIN_ENTRY_SYMBOL_V1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CG-001
step("Classify host x86_64 native AOT vs llvm, cranelift, gpu, source-emit, cross-ISA, and JIT")
val host = host_default_binary_target_v1("linux", "x86_64")
val d_host = classify_codegen_residency_v1(host, "native", "host", "compiler_aot", false, false, false)
val d_llvm = classify_codegen_residency_v1(host, "llvm", "x86_64", "compiler_aot", false, false, false)
val d_cl = classify_codegen_residency_v1(host, "cranelift", "host", "compiler_aot", false, false, false)
val d_cuda = classify_codegen_residency_v1(host, "cuda", "cuda-ptx", "compiler_aot", true, false, false)
val d_wasm = classify_codegen_residency_v1(host, "wasm", "wasm32", "compiler_aot", false, true, true)
val d_arm = classify_codegen_residency_v1(host, "native", "aarch64", "compiler_aot", false, false, true)
val d_jit = classify_codegen_residency_v1(host, "native", "host", "interpreter_jit", false, false, false)

val capture_residency = (
    codegen_load_residency_name_v1(d_host.residency) + "|" +
    codegen_load_residency_name_v1(d_llvm.residency) + "|" +
    codegen_load_residency_name_v1(d_cuda.residency) + "|" +
    codegen_load_residency_name_v1(d_arm.residency)
)
expect(host.default_target_triple).to_equal("x86_64-unknown-linux-gnu")
expect(host.object_format).to_equal("elf")
expect(codegen_load_residency_name_v1(d_host.residency)).to_equal("host_default_static_resident")
expect(codegen_load_residency_name_v1(d_llvm.residency)).to_equal("dynload_required")
expect(codegen_load_residency_name_v1(d_cl.residency)).to_equal("dynload_required")
expect(codegen_load_residency_name_v1(d_cuda.residency)).to_equal("dynload_required")
expect(codegen_load_residency_name_v1(d_wasm.residency)).to_equal("dynload_required")
expect(codegen_load_residency_name_v1(d_arm.residency)).to_equal("dynload_required")
expect(codegen_load_residency_name_v1(d_jit.residency)).to_equal("dynload_required")
expect(d_llvm.plugin_entry_symbol).to_equal(CODEGEN_PLUGIN_ENTRY_SYMBOL_V1)
expect(capture_residency).to_contain("host_default_static_resident|dynload_required")
```

</details>

#### enforces strict dynload admission and preserves prior good artifact receipt on stub or bad magic failure

- Admit static host-default native, reject unattested/builtin dynload providers, and verify ELF stub rejection
   - Expected: v_host.ok is true
   - Expected: v_llvm_rej.ok is false
   - Expected: v_bridge_rej.ok is false
   - Expected: v_llvm_ok.ok is true
   - Expected: pub_good.published is true
   - Expected: pub_fail.published is false
   - Expected: pub_fail.active_receipt_opt.is_some() is true
   - Expected: bad_magic.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CG-001
# @req REQ-CG-002
step("Admit static host-default native, reject unattested/builtin dynload providers, and verify ELF stub rejection")
val host = host_default_binary_target_v1("linux", "x86_64")
val req_host = _make_request(BackendRole.CompilerAot, "native", "host", [], [BackendCapability.ObjectEmit], "", false)
val v_host = admit_or_reject_codegen_provider_v1(host, req_host, None, true)
expect(v_host.ok).to_equal(true)

val req_llvm_builtin = _make_request(BackendRole.CompilerAot, "llvm", "x86_64", [], [BackendCapability.ObjectEmit], "", false)
val v_llvm_rej = admit_highly_dynloadable_request_v1(host, req_llvm_builtin, None, true)
expect(v_llvm_rej.ok).to_equal(false)
expect(v_llvm_rej.reason).to_contain("strict dynload policy")

val bridge_desc = BackendPluginDescriptorV1(
    abi_version: BACKEND_PLUGIN_ABI_VERSION_V1,
    descriptor_size: BACKEND_PLUGIN_DESCRIPTOR_MIN_SIZE_V1,
    provider_identity: "llvm",
    provider_version: "dynamic-bridge-v1",
    build_id: "b1",
    mir_abi_digest: "simple-mir-v1",
    roles: [BackendRole.CompilerAot],
    targets: ["x86_64"],
    capabilities: [BackendCapability.ObjectEmit],
    vtable: backend_plugin_vtable_v1_all_operations(),
    attestation: backend_capability_attestation_bridge_projected_v2()
)
val req_llvm_dyn = _make_request(BackendRole.CompilerAot, "llvm", "x86_64", ["avx2"], [BackendCapability.ObjectEmit], "/plugins/libllvm.so", true)
val v_bridge_rej = admit_or_reject_codegen_provider_v1(host, req_llvm_dyn, Some(bridge_desc), true)
expect(v_bridge_rej.ok).to_equal(false)

val good_desc = _make_attested_descriptor("llvm", ["x86_64"], [BackendCapability.ObjectEmit], ["avx2"])
val v_llvm_ok = admit_or_reject_codegen_provider_v1(host, req_llvm_dyn, Some(good_desc), true)
expect(v_llvm_ok.ok).to_equal(true)

val valid_elf = _minimal_valid_elf64_with_func()
val stub_elf = _compile_native_stub_elf64()
val pub_good = publish_native_artifact_checked_v1(None, v_host, valid_elf, "elf64")
expect(pub_good.published).to_equal(true)
val pub_fail = publish_native_artifact_checked_v1(pub_good.active_receipt_opt, v_host, stub_elf, "elf64")
val bad_magic = validate_native_object_bytes_v1([0, 1, 2, 3], "elf64")
val capture_pub = "good={pub_good.published}|fail_pub={pub_fail.published}|kept={pub_fail.active_receipt_opt.is_some()}"
expect(pub_fail.published).to_equal(false)
expect(pub_fail.active_receipt_opt.is_some()).to_equal(true)
expect(bad_magic.is_err()).to_equal(true)
expect(capture_pub).to_contain("kept=true")
```

</details>

#### verifies cache-key epoch invariance, static/dynamic parity, fast-or-equal hot-path, and zero-leak soak

- Check cache-key sensitivity vs session_epoch_ignored, CG09 parity, fast-or-equal, and 1200-cycle zero-leak soak
   - Expected: k_base equals `k_epoch`
   - Expected: k_base != k_isa is true
   - Expected: k_base != k_prof is true
   - Expected: k_base != k_drv is true
   - Expected: p_cross.ok is true
   - Expected: p_host_missing.ok is false
   - Expected: fast_ok is true
   - Expected: fast_slow is false
   - Expected: soak_ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CG-006
# @req REQ-CG-009
# @req REQ-CG-024
step("Check cache-key sensitivity vs session_epoch_ignored, CG09 parity, fast-or-equal, and 1200-cycle zero-leak soak")
val k_base = compute_codegen_cache_key_v1("mir-a", "dep-1", "x86_64", "sysv", ["sse2", "avx2"], "drv-1", "prov-1", "chk-off", 1, 10)
val k_epoch = compute_codegen_cache_key_v1("mir-a", "dep-1", "x86_64", "sysv", ["avx2", "sse2"], "drv-1", "prov-1", "chk-off", 1, 999)
val k_isa = compute_codegen_cache_key_v1("mir-a", "dep-1", "aarch64", "aapcs", ["avx2", "sse2"], "drv-1", "prov-1", "chk-off", 1, 10)
val k_prof = compute_codegen_cache_key_v1("mir-a", "dep-1", "x86_64", "sysv", ["avx2", "sse2"], "drv-1", "prov-1", "chk-on", 1, 10)
val k_drv = compute_codegen_cache_key_v1("mir-a", "dep-1", "x86_64", "sysv", ["avx2", "sse2"], "drv-2", "prov-1", "chk-off", 1, 10)

expect(k_base).to_equal(k_epoch)
expect(k_base != k_isa).to_equal(true)
expect(k_base != k_prof).to_equal(true)
expect(k_base != k_drv).to_equal(true)

val host = host_default_binary_target_v1("linux", "x86_64")
val p_cross = verify_static_dynamic_provider_parity_v1(
    host, "native", "aarch64", 1, 1, "mir-a", "mir-a", 64, 64,
    ["neon"], ["neon"], ["neon"], ["sse2"], false
)
val p_host_missing = verify_static_dynamic_provider_parity_v1(
    host, "native", "x86_64", 1, 1, "mir-a", "mir-a", 64, 64,
    ["avx512f"], ["avx512f"], ["avx512f"], ["sse2", "avx2"], true
)
expect(p_cross.ok).to_equal(true)
expect(p_host_missing.ok).to_equal(false)

val valid_elf = _minimal_valid_elf64_with_func()
val fast_ok = verify_codegen_fast_or_equal_v1(host, valid_elf, valid_elf, 1000, 950)
val fast_slow = verify_codegen_fast_or_equal_v1(host, valid_elf, valid_elf, 1000, 1200)
val soak_ok = verify_codegen_zero_leak_soak_v1(1200)
val capture_soak = "epoch_eq={k_base == k_epoch}|fast={fast_ok}|soak={soak_ok}"
expect(fast_ok).to_equal(true)
expect(fast_slow).to_equal(false)
expect(soak_ok).to_equal(true)
expect(capture_soak).to_contain("soak=true")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

## Provenance

Source: `test/01_unit/compiler/backend/highly_dynloadable_codegen_policy_spec.spl`; SHA-256: `b0e957408d6b5e21056aca61631b13f72cce022febe526271865ebffab373865`.
