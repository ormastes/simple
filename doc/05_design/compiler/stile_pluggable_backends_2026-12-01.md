# STile Pluggable Backends — Design Addendum (2026-12-01)

Addendum to `simple_tile_dsl_2026-11-29.md` (rev 1.2). Scope: route every
STile (Simple Tile) backend through the **existing** provider admission
machinery instead of the hard-wired routes found on `origin/release/1.0.0`.
No new admission mechanism is proposed.

## 1. Properties checked

P1 new backend/attribute/intrinsic needs no frontend rebuild ·
P2 missing/unsupported backend fails early and explicitly, never emits invalid code ·
P3 no domain plugin load / per-node cost on non-tile builds ·
P4 direct CUDA Tile IR, CUDA Tile C++, portable, HW-specific routes all expressible ·
P5 TileLang is one adapter among many.

## 2. Gap table

| Producer | Hard-wiring (origin/release/1.0.0) | Violates |
|---|---|---|
| Profile vocabulary | `src/lib/common/processing/backend_profile.spl:3-8` closed enum `CpuReference/CudaHybrid/CudaStrict/VulkanHybrid/VulkanStrict`; `:10` `processing_backend_uses_vulkan_ring` | P1, P4, P5 |
| CUDA native tile GEMM | `src/lib/gc_async_mut/processing/prepared_backend.spl:24-25` static import of `cuda_tile_gemm`; `:182` direct `processing_tile_gemm_execute_cuda_with_executor` in `match` on `ProcessingCpuOperation` | P1, P4 |
| Vulkan ring / tile shader | `src/lib/gc_async_mut/processing/configured_sosix.spl:79-87` `if processing_backend_uses_vulkan_ring(profile)` picks `_SosixProfileOwner.Vulkan` vs `.Synchronous`; `vulkan_tile_shader.spl`, `vulkan_ring_tile_gemm.spl` imported directly by `vulkan_ring_dispatch.spl` and `vulkan_ring_sosix.spl` | P1 |
| Legacy SPIR-V pipeline | `src/lib/gc_async_mut/processing/backend_pipeline.spl:9,24` fixed `spirv_clear`/`spirv_rect_filled` | P1, P4 |
| Scoped vendor dialect | `src/lib/common/tile/stile_domain.spl:54` parser knows `nv{ ... }` literally (`:46` is a docstring) (frontend vocabulary) | P1, P5 |
| CUTLASS AOT | `src/runtime/sffi/cutlass_aot/simple_cutlass_aot_v1.cu`, `scripts/build/build_simple_cutlass_aot.shs`: built/registered outside any `BackendProviderDescriptor`; no Simple caller | P2, P4 |
| CuTe AOT / cuBLAS tile AOT | `src/runtime/sffi/cute_aot/`, `src/runtime/sffi/cublas_tile_aot/`: same, receipts only in `doc/03_plan/evidence/` | P2, P4 |
| TileLang | no adapter (`70.backend/processing/tilelang_adapter.spl` planned TL2-F) | P5 risk if added as a profile variant |
| Capability vocabulary | `src/app/build/targets/build_targets.spl:559` `backend_provider_capability_names` = 6 generic caps; no tile op/dtype/layout caps, so `admit_backend_provider` cannot refuse an unsupported tile op | P2 |
| Backend origin vocabulary | `src/lib/gc_async_mut/processing/prepared_backend.spl:29` `ProcessingBackendOrigin` is a closed, vendor-enumerated enum (`Host/Cuda/CudaThenHost/...`, plus `Vulkan`/`VulkanThenHost` at `configured_sosix.spl:191`). Plan: open it (a provider-id/receipt-identity origin label carrying a `then_host` flag) in PL1; until then new providers must reuse the existing labels or a receipt-identity label, and the enum is kept closed only for the legacy CUDA/Vulkan paths | P1 |

P3 holds today only because nothing tile-specific is admitted at all; it must be
preserved by the design below.

## 3. Producers that become providers

`cpu-reference` (portable oracle, always built-in), `cuda-native-ptx`
(current CUDA sync executor), `vulkan-ring`, `cuda-tile-ir` (direct), `cuda-tile-cpp`,
`cutlass-aot`, `cute-aot`, `cublas-tile-aot`, `tilelang`. Each is a peer;
TileLang gets no special status (P5).

## 4. Descriptor and capabilities (reused types)

- Build/link side: `BackendProviderDescriptor` (`group`, `abi_version`,
  `host_triple`, `capabilities`) — `src/app/build/targets/build_targets.spl:553`,
  admitted by `admit_backend_provider` (:576) / `select_backend_group` (:601);
  receipts via `issue_provider_receipt[_with_identity]`,
  `verify_provider_receipt`, `admit_provider_with_receipt` —
  `src/app/build/targets/provider_receipt.spl:71-234`; descriptor text parsed by
  `parse_provider_descriptor` — `src/app/build/targets/provider_gate.spl:33`.
- Compiler plugin side: `BackendPluginDescriptorV1` / `BackendPluginRequestV1`
  (`src/compiler/00.common/backend_plugin/model.spl:54,111`), admitted by
  `admit_backend_plugin` (`src/compiler/70.backend/backend_plugin/admission.spl:12`)
  returning `BackendProviderReceipt` (`00.common/backend_plugin/receipt.spl:202`).
- Package/load side: `ProviderDescriptorV1` + `ProviderAdmissionAuthorityV1`
  (`src/compiler/99.loader/provider_admission/state.spl:31,40`), admitted by
  `provider_admit_metadata_v1` (`admission.spl:60`) — one-shot claim, ABI and
  dependency-digest checked, receipt published once.

Only extension: a tile capability namespace added to
`backend_provider_capability_names`, e.g. `tile.op.gemm`, `tile.op.reduce_row`,
`tile.dtype.f16f32`, `tile.layout.row_major`, `tile.route.cuda_tile_ir`,
`tile.route.cuda_tile_cpp`, `tile.route.portable`, `tile.hw.sm121`. Capability
names are data in the provider descriptor SDN, so a new backend, attribute or
intrinsic (TL1-G ids) adds capabilities, not frontend code (P1).

## 5. Admission and fallback

1. Front end lowers `stile{}` to portable Tile IR and computes the **required
   capability set**; it loads no provider (P3: non-tile builds compute an empty
   set and never touch the tile group).
2. Build planning selects providers for group `tile` via `select_backend_group`
   with that set; plugin load goes through `admit_backend_plugin` →
   `provider_admit_metadata_v1`. Results are cached per build by receipt
   identity — no per-node cost.
3. `configured_sosix` / `prepared_backend` dispatch on the **admitted receipt's
   provider identity**, replacing the profile `match`.
4. Fallback rule: if the config asked for a *portable* route and no provider
   covers the set, use `cpu-reference` and label origin `Host` (existing
   `ProcessingBackendOrigin`). If the config names a **strict/HW-specific route**
   (`*_strict`, `tile.route.*`, `tile.hw.*`) and admission refuses, fail before
   submission with the `SPL-PROVIDER-ABI-001: ... missing-capability` code —
   never emit code (P2). Partial-effect operations never fall back (design §4).

## 6. Lanes (one producer each)

Avoid: `src/lib/gc_async_mut/gpu/tile.spl`, `src/lib/common/processing/tile_contracts.spl`,
TL1-C `src/lib/common/processing/tile_layout.spl`, TL1-G
`src/compiler/70.backend/gpu_intrinsics.spl` (no TL1 PRs open as of today).

| Lane | Files touched |
|---|---|
| PL0 capability vocab | `src/app/build/targets/build_targets.spl` (cap list), `test/01_unit/app/build/backend_provider_admission_spec.spl` |
| PL1 provider-id dispatch | `src/lib/common/processing/backend_profile.spl`, `src/lib/gc_async_mut/processing/configured_sosix.spl`, new `test/01_unit/lib/processing/tile_provider_dispatch_spec.spl` |
| PL2 cuda-native-ptx | `src/lib/gc_async_mut/processing/prepared_backend.spl`, `cuda_tile_gemm.spl`, new `config/providers/tile_cuda_native_ptx.sdn` |
| PL3 vulkan-ring | `vulkan_ring_tile_gemm.spl`, `vulkan_tile_shader.spl`, `backend_pipeline.spl` (all `src/lib/gc_async_mut/processing/`), `config/providers/tile_vulkan_ring.sdn` |
| PL4 cutlass-aot | new `src/compiler/70.backend/processing/cutlass_operator_adapter.spl`, `scripts/build/build_simple_cutlass_aot.shs` (emit descriptor+receipt) |
| PL5 cute-aot / cublas-tile-aot | new `src/compiler/70.backend/processing/cute_adapter.spl`, `src/runtime/sffi/{cute_aot,cublas_tile_aot}/` build scripts |
| PL6 cuda-tile-ir / cuda-tile-cpp | new `src/compiler/70.backend/processing/cuda_tile_ir_adapter.spl`, `cuda_tile_cpp_adapter.spl` |
| PL7 tilelang | new `src/compiler/70.backend/processing/tilelang_adapter.spl` (TL2-F), `config/providers/tile_tilelang.sdn` |
| PL8 vendor dialect | `src/lib/common/tile/stile_domain.spl` (`nv{}` → generic `vendor(<provider>){}` capability tag) |
