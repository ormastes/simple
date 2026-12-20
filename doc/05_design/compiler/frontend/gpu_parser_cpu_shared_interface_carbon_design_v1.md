# Carbon Design v1 — Shared CPU/GPU Parser Interface Contract

**Date:** 2026-12-07 KST  
**Branch Base:** `origin/release/1.0.0`  
**Umbrella Design:** [gpu_frontend_and_portable_simd_plan_2026-12-07.md](gpu_frontend_and_portable_simd_plan_2026-12-07.md)  
**Carbon Delivery Plan:** [gpu_frontend_portable_simd_vulkan_carbon_plan_2026-12-07.md](../../../03_plan/compiler/frontend/gpu_frontend_portable_simd_vulkan_carbon_plan_2026-12-07.md)

---

## 1. Objective & Non-Duplication Rule

All frontend execution backends — **CPU Reference**, **Cross-ISA CPU SIMD (`W8-LEX-SIMD`)**, **NVIDIA CUDA Hybrid (`W8-GPU-PARSER`)**, and **AMD Vulkan 1.3 Compute (`W9-VULKAN-AMD`)** — MUST consume and produce the **exact same CPU base parser library contracts** in `src/lib/common/structural/parse/` and `src/lib/nogc_async_mut/structural/parse/`.

No GPU or SIMD backend may invent parallel AST, token-arena, error, or dialect structs. Instead:
- **`simple_common` (`src/lib/common/structural/parse/`) remains ABI-frozen** (flat data descriptors, zero vtables, `PARSE_SCHEMA_ID = 1`).
- **`simple_nogc_async_mut` (`src/lib/nogc_async_mut/structural/parse/`) hosts additive backend adapters** sharing `ParseRuntime`, `StructuralIndex`, `ParallelLexPlan`, and `LexicalAdvisoryProviderOfferV1`.

```mermaid
flowchart TB
    CALLERS["Compiler Frontend / Driver / Build Runner"] --> SWITCH["FrontendOffloadSwitch + OffloadDecision"]
    SWITCH --> COMMON["CPU Base Parser Contracts (src/lib/common/structural/parse/*)"]
    COMMON -->|"ParseDialect, SourceSnapshot, ParseRequest, ParseResult, StageReceipt"| RUNTIME["ParseRuntime + StructuralIndex + LexicalAdvisory (nogc_async_mut/structural/parse/*)"]

    RUNTIME -->|CpuReference| CPU["parse_run_cpu_reference + lexical_candidate_masks_scalar_v1"]
    RUNTIME -->|CPU SIMD| SIMD["lexical_simd_provider_v1 (NEON / SSE2 / AVX2 / AVX-512BW / RVV 1.0)"]
    RUNTIME -->|CUDA Hybrid| CUDA["gpu_hybrid_scanner_v1 -> lexical_gpu_provider_v1 (PTX Warp Ballot)"]
    RUNTIME -->|AMD Vulkan Hybrid| VK["lexical_vulkan_provider_v1 -> sffi_vulkan (SPIR-V 1.5 Wave32/64)"]

    SIMD --> PARITY["Shared Parity & Receipt Gate: parse_results_equal == true & divergence_bits == 0"]
    CUDA --> PARITY
    VK --> PARITY
```

---

## 2. Exact Shared CPU Base Parser Interfaces

### 2.1 Frozen Common Data Contracts (`simple_common`)

| Module | Shared Symbols | Role Across CPU / SIMD / CUDA / Vulkan |
|---|---|---|
| [`parse_types.spl`](../../../../src/lib/common/structural/parse/parse_types.spl) | `ParseDialect`, `ParseRequest`, `ParseResult`, `ParseTokenArena`, `ParseDiagnosticArena`, `ParseSourceBlob`, `PARSE_MODE_CPU_REFERENCE`, `PARSE_MODE_HYBRID_VECTOR_GPU`, `PARSE_MODE_RESIDENT_GPU` | Data-only dialect & columnar token/diagnostic arenas; zero text keys inside hot loops; `0xffffffffu32` absent-id sentinel. |
| [`contracts.spl`](../../../../src/lib/common/structural/parse/contracts.spl) | `SourceSnapshot`, `SourceSpan`, `ParseError`, `ParseErrorCode`, `ParseExecutionMode`, `FallbackPolicy`, `TagDemand`, `ParseOutputMask` | Snapshot-pinned byte views, structured error codes (`RequiredModeUnavailable`, `ExecutorFailed`), and fail-closed fallback policy. |
| [`dialect.spl`](../../../../src/lib/common/structural/parse/dialect.spl) | `validate_parse_dialect`, `GrammarProgram`, `ActionProgram` | Versioned flat lexical/grammar/action tables validated before CPU or device dispatch. |
| [`parse_cpu_reference.spl`](../../../../src/lib/common/structural/parse/parse_cpu_reference.spl) | `parse_run`, `parse_run_cpu_reference` | Canonical deterministic oracle for tokens, diagnostics, and hashes (`parse_result_fingerprint`). |

### 2.2 Shared Structural Runtime & Lexical Advisory Interfaces (`simple_nogc_async_mut`)

1. **Runtime Dispatch Contract ([`runtime.spl`](../../../../src/lib/nogc_async_mut/structural/parse/runtime.spl)):**
   - Every backend adapter exposes the `ParseRuntime` / `ParseRequest` -> `Result<ParseResult, ParseError>` contract alongside CPU `parse_request(runtime, request)`:
     - `parse_request_cpu_reference(runtime, request)` (existing CPU baseline)
     - `parse_request_gpu_hybrid(runtime, request, min_gpu_bytes)` (CUDA / Vulkan accelerated structural pre-index + canonical CPU grammar oracle + truthful `StageReceipt`)
   - Every parity test MUST assert **`parse_results_equal(cpu_ref, accelerated) == true`**, guaranteeing identical `ParseTokenArena`, `ParseDiagnosticArena`, `tags_emitted`, and `deterministic_hash`.

2. **Structural Index Contract ([`structural_index.spl`](../../../../src/lib/nogc_async_mut/structural/parse/structural_index.spl)):**
   - Wave-1 `structural_index.spl` remains intact (preserving fail-closed `parser_framework_spec.spl` / `gpu_parser_readiness_property_spec.spl` gates).
   - Accelerated lanes implement identical signatures returning the exact `StructuralIndex` (`positions: [i64]`, `kinds: [i64]`, `blocks: [StructuralBlockState]`):
     - `build_structural_index_simd(dialect: ParseDialect, snapshot: SourceSnapshot) -> Result<StructuralIndex, ParseError>`
     - `build_structural_index_gpu_hybrid(dialect: ParseDialect, snapshot: SourceSnapshot, min_gpu_bytes: i64, policy: FallbackPolicy) -> Result<StructuralIndex, ParseError>`
     - `build_structural_index_vulkan_hybrid(dialect: ParseDialect, snapshot: SourceSnapshot, min_gpu_bytes: i64, policy: FallbackPolicy) -> Result<StructuralIndex, ParseError>` (`W9-VULKAN-AMD`)

3. **9-Mask Lexical Candidate & Differential Oracle ([`lexical_candidate_resolution_v1.spl`](../../../../src/lib/nogc_async_mut/structural/parse/lexical_candidate_resolution_v1.spl), [`lexical_advisory_wrapper_v1.spl`](../../../../src/lib/nogc_async_mut/structural/parse/lexical_advisory_wrapper_v1.spl)):**
   - Both CPU SIMD (`lexical_simd_provider_v1`), CUDA (`lexical_gpu_provider_v1`), and Vulkan (`lexical_vulkan_provider_v1`) produce identical per-32B-block `LexicalCandidateMasksV1` fields:
     - `byte_count` (`1..32`), `single_quote` (`'`), `double_quote` (`"`), `backslash` (`\`), `hash` (`#`), `newline` (`\n`), `slash` (`/`), `star` (`*`), `braces` (`{}`), `structural_delimiters` (`()[]{}:,`).
   - All native masks pass through `LexicalAdvisoryProviderOfferV1` -> `lexical_advisory_scan_v1` in differential suites and MUST satisfy `divergence_bits == 0u64`.
   - 22-state lexical transitions (`lexical_transition_table_v1.spl`) compose in source order strictly within each file's `[start_byte, byte_len)` boundary descriptor; states NEVER flow across concatenated files.

4. **Parallel Lex Contract ([`parallel_lex.spl`](../../../../src/lib/nogc_async_mut/structural/parse/parallel_lex.spl)):**
   - Reuses `LexChunkSummary`, `LexChunkState`, `ParallelLexPlan`, and `ParallelLexOutput` directly without defining parallel chunk descriptor structs.

---

## 3. Unified Native Provider & Receipt Contract

All native provider libraries share a single platform-neutral batch boundary:

| Field / Requirement | Contract |
|---|---|
| **Small-Input Bypass** | When `total_bytes < min_accel_bytes`, neither CUDA (`dlopen("libcuda.so.1")`) nor Vulkan (`dlopen("libvulkan.so.1")`) may be loaded or probed; execute CPU/SIMD directly. |
| **Per-Block Layout** | `40` bytes (`10 x u32`) per 32-byte input block matching `LexicalCandidateMasksV1` order (`byte_count` + 9 masks), tail lanes strictly zeroed (`lane >= valid_bytes`). |
| **Multi-File Boundary Descriptor** | `file_starts[f]`, `file_lengths[f]`, `start_block[f]`, `block_counts[f]` guarantee independent per-file state resets. |
| **Fail-Closed Policy** | `FallbackPolicy.RequireRequested` returns `Err(ParseErrorCode.RequiredModeUnavailable)` when the requested device provider is absent or fails; `FallbackPolicy.AllowScalar` demotes to CPU/SIMD and records non-empty `fallback_reason`. |
| **Truthful Stage Receipt** | Records `requested_mode`, `selected_mode`, `backend` (`scalar_reference` / `simd_neon` / `simd_avx2` / `cuda_warp_ballot_v1` / `vulkan_spirv_wave32` / `vulkan_spirv_wave64`), `device_name`, `h2d_us`, `kernel_us`, `d2h_us`, `sync_us`, `compose_us`, `divergence_blocks`. A CPU fallback NEVER emits a GPU `backend` ID. |

---

## 4. Carbon Pack & Verification Gates

1. **Zero `simple_common` ABI Churn:** `src/lib/common/structural/parse/*` stays untouched unless a formal `v2` schema version is approved.
2. **Additive `simple_nogc_async_mut` Minor Versioning:** New provider adapters (`lexical_simd_provider_v1.spl`, `gpu_hybrid_scanner_v1.spl`, `lexical_vulkan_provider_v1.spl`) verify cleanly under `sh scripts/build/build-carbon-libs.shs --check-versions` (`version_bump_required: 0` or exact minor increment in `config/build/carbon_lib_packs.sdn`).
3. **Baseline Specs Preserved:** [`parser_framework_spec.spl`](../../../../test/03_system/app/compiler/feature/parser_framework_spec.spl) and [`gpu_parser_readiness_property_spec.spl`](../../../../test/03_system/app/compiler/feature/gpu_parser_readiness_property_spec.spl) stay 100% green and semantically unchanged.
4. **Cross-Backend Equivalence Gate:** Every new backend integration spec MUST assert `divergence_bits == 0` and `parse_results_equal(cpu_ref, accel) == true`.
