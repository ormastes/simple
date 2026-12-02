# STile (Simple Tile) — implementation plan and lane split

**Date:** 2026-11-30
**Baseline:** `origin/release/1.0.0` at `474cfd38818` (committed content only; nothing compiled or run on a device for this plan)
**Design authority:** [STile design](../../../05_design/compiler/simple_tile_dsl_2026-11-29.md) (revision 1.2; §1 decisions are binding, §23 is the shared Processing Execution V1 revision, §24 is the reconciliation summary)
**Shared contract:** [DataFrame and Tile processing contract](../../../04_architecture/compiler/dataframe_tile_processing_contract.md) · sibling plan: [DataFrame and STile delivery](../../dataframe_tile_processing_delivery.md)
**Glossary:** [`doc/glossary.md` § STile (Simple Tile)](../../../glossary.md#stile-simple-tile)
**Status:** Fable plan. It keeps the owner's central decisions (one typed tile API, backend selection outside `.spl`, extend the ProcessingIR/SOSIX owners, no second scheduler or compiler stack) and re-derives the phase status against the current branch.

Related slim-frontend plan: `doc/03_plan/release/1.0.0/slim_frontend_extensible_backends_plan_2026-11-30.md` is **not on `origin/release/1.0.0`** at the baseline above; the cross-link is deferred until it lands.

## 1. Reconciliation against release/1.0.0

Statuses: **done** = exists and tested at the baseline; **partial** = a subset exists; **missing** = nothing tile-specific exists; **current** = the design doc's observation still holds; **stale** = the design doc's statement no longer describes the branch.

### 1.1 Design-doc R-claims (§2, §22)

| Ref | Design-doc claim | Status | Evidence |
|---|---|---|---|
| R01 | Pinned to `main` `e4ce64e` | stale | Doc is landed with §23 on `release/1.0.0`; this plan and revision 1.2 pin `474cfd38818`. |
| R02 | `processing_ir.spl` holds only `FillU32`/`FillRectU32`; a tile IR "requires real extension work" | current, but tile IR exists beside it | `src/lib/common/processing/tile_ir.spl`: `ProcessingTileF16View`, `ProcessingTileGemmIr`, `ProcessingTileOutputRegion`, `ProcessingTileGemmResult`, `processing_tile_gemm_validate`, `processing_tile_gemm_output_region`, `processing_tile_gemm_cpu_execute`, `processing_tile_pack_f16_view_words`. GEMM only; no version field, fragments, masks, loops, or effects. |
| R03 | `backend_contract.spl` separates artifact, compile evidence, device readback | current, not tile-typed | `ProcessingBackendTarget/Artifact/CompileEvidence/DeviceReadbackEvidence` are `ProcessingIr`-typed. `backend_profile.spl` adds `ProcessingBackendProfile` (5 profiles). |
| R04 | `backend_pipeline.spl` is the processing facade | superseded for tile | Tile route: `src/lib/gc_async_mut/processing/configured_sosix.spl` (`ConfiguredSosixProcessingExecutor`, `PreparedSosixPlan`, `ProcessingDeviceEvidence`), `prepared_backend.spl` (`PreparedProcessingPlan`, `ProcessingBackendOrigin`, `ProcessingBackendOutcome` incl. `Unknown`), contract `src/lib/common/contracts/sosix/processing_execution_v1.spl` (`ProcessingBinding/Ticket/Completion/Observation`). Device executors: `cuda_tile_gemm.spl` (sync CUDA, `ProcessingCudaTileExecutor`), `vulkan_ring_tile_gemm.spl`, `vulkan_tile_shader.spl` (embedded SPIR-V words). |
| R05 | Processing Backend Guide warns against a third planner | current | `doc/07_guide/compiler/backends/processing_backend.md`, `doc/04_architecture/compiler/backend/processing_backend.md` — neither mentions tile yet (§17.3 open). |
| R06 | SIMD/GPU/SOSIX variation design names owners | current | both design files present. |
| R07 | `config/var.sdn` uses a bootstrap-safe line reader | current; selection partial | Header unchanged. Group `processing.backend` with profiles `processing_cuda_hybrid|cuda_strict|vulkan_hybrid|vulkan_strict`; default in `backend_selection.spl`. No producer, lock, or numeric-policy schema (§10). |
| R08 | `TargetHIR` is a read-only target-bound facade | current | `src/compiler/20.hir/target_hir/` has 11 owners (task_overlay, region_slot, constraints, counters, flags, resolution). |
| R09 | MIR symbol writes still allocate in the live table | current | `mir_target_hir_symbol_writes.spl` header: eight writer rows "still allocate", base/overlay split "not yet". |
| R10 | Syntax quick reference governs grammar | current | — |
| R11 | Arrow update has a seed/self-host parity gap | partial | HIR `MethodCall.arrow_update: bool` + `E-ARROW-UPDATE-MISMATCH` checker exist. Keep `acc = acc.mma(x, y)` as the baseline form. |
| §2.2-2 | `@simd` meaning | decided 2026-11-30 (owner); classifier pending TL1-H | Only `case Simd: "simd"` in `src/compiler/50.mir/_MirLowering/function_lowering.spl`. |
| §2.2-1 | `gpu.tiles/fragment/pipeline` not implemented | current | `gpu_intrinsics.spl` has no tile/MMA/fragment identity. Easy form exists as library: `std.gc_async_mut.gpu.tile` (`matrix_f16_bits`, `gemm`, `gemm_region`), spec `test/03_system/feature/processing/tile_source_gemm_spec.spl` (TILE-01..03, PX-01, PX-07). |

### 1.2 §17.1 existing owners to extend

| Owner | Status | Note |
|---|---|---|
| `processing_ir.spl` | done (legacy preserved) | Tile IR lives in `tile_ir.spl`; no compatibility adapter is needed because the two are separate types. |
| `backend_contract.spl` | missing (tile) | No semantic key or artifact record for `ProcessingTileGemmIr`; exhaustive target dispatch still open. |
| `backend_pipeline.spl` | stale as tile route | Keep for fill/rect; route tile producers through `configured_sosix.spl` / `prepared_backend.spl`. |
| `gpu_intrinsics.spl` | missing | Name-recognition utilities only. |
| `target_hir.spl` + siblings | present, reusable | Nothing tile-specific attached. |
| `mir_target_hir_symbol_writes.spl` | present, migration unsplit | Tile symbols must stay isolated as §1.2 demands. |
| `driver_target_hir_cache_v1.spl` | present | Record keyed by snapshot/target/constraints digest; no producer/schedule axis. |
| `environment_variant_build_planner_v1.spl` | missing | No producer admission. |
| `var_resolution.spl` | present | Line reader (H2) at lines 107-181; extension point for lane TL0-D. |
| `config/var.sdn` + `variants/` | partial | `processing.backend` group only. |
| `contracts_v1.spl`, `target_codegen_profile_v1.spl` | missing | No tile or cooperative-matrix capability facts. |
| `provider_loader.spl`, `provider_generation.spl` | present, reusable | — |
| `simple_gpu_provider_abi_v1.h` | present | Not inspected for tile; §23 records the struct-pointer SFFI signature gap. |

### 1.3 §17.2 proposed new files

| Suggested file | Status | Note |
|---|---|---|
| `processing/tile_contracts.spl` | missing | — |
| `processing/tile_ir.spl` | partial (exists) | GEMM-only, unversioned. |
| `processing/tile_layout.spl` | missing | — |
| `processing/tile_validation.spl` | partial | Rules inside `tile_ir.spl` (`tile_view_valid`, `tile_gemm_view_validation`, `clipped_end`). |
| `70.backend/processing/tile_schedule.spl` | missing | Directory `src/compiler/70.backend/processing/` does not exist. |
| `70.backend/processing/tilelang_adapter.spl` | missing | — |
| `70.backend/processing/cutlass_operator_adapter.spl` | partial, outside Simple | `scripts/build/build_simple_cutlass_aot.shs` (Linux AArch64 only, SM121, `--sffi-provider[-relu]`), `src/runtime/sffi/cutlass_aot/`, receipts `doc/03_plan/evidence/cutlass_*_2026-11-{29,30}.sdn`. |
| `70.backend/processing/cute_adapter.spl` | missing | One receipt `cute_ordered_tile_aot_aarch64_2026-11-30.sdn`. |
| `test/03_system/feature/processing/tile_dsl_spec.spl` | partial | `tile_source_gemm_spec.spl` (easy form, 3 cases). |
| `test/03_system/feature/processing/tile_provider_parity_spec.spl` | partial | `vulkan_*_live_spec.spl`, `configured_sosix_profiles_live_spec.spl` (per-provider, not easy-vs-explicit). |
| unit coverage | done for GEMM | `test/01_unit/lib/common/processing/tile_ir_spec.spl`, 8 cases (odd tails, K=0, binary32 rounding, subnormal/NaN+ReLU, overflow, strided views, owned rectangle). |

### 1.4 Phase status

| Phase | Status | Delivered | Open |
|---|---|---|---|
| TL0 | partial | GEMM+ReLU semantics and legacy baseline frozen in code and specs | public API beyond `gemm`, tail/alias/cooperative spec, schema migration design, parser parity inventory |
| TL1 | partial | views, output regions, validation, CPU oracle, `gpu.gemm` library form, legacy routes | versioned IR, fragments/masks/MMA/store, bounded loops, canonical pipeline verifier |
| TL2 | partial (native route, not TileLang) | CUDA sync executor, Vulkan ring GEMM, CUTLASS AOT offline producer with GB10 receipts, origin/unknown-completion states | TileLang adapter, SDN producer selection, artifact manifest/source map, easy-vs-explicit parity, typed SFFI binding for CUTLASS image |
| TL3 | partial | standalone CUTLASS SM121 operator qualified on a Linux GB10 host | Simple-side adapter, AOT/warm cache, LOC/perf harness |
| TL4–TL7 | missing | — | all |

## 2. Design changes in this revision (Fable)

1. **Route correction.** New tile producers are admitted through `configured_sosix.spl` / `prepared_backend.spl`, not `backend_pipeline.spl`. The design doc's §17.1 row is annotated; the owner's rule "extend existing owners" is what forces this.
2. **No IR compatibility adapter.** `tile_ir.spl` already sits beside `processing_ir.spl` as a separate type family; §17.1's "compatibility adapter for fill/rect" is unnecessary and is dropped from the lanes. Legacy routes stay as they are.
3. **Versioning is added to `tile_ir.spl`, not to a new file.** §17.2 keeps the suggested names; where a file exists, the lane extends it.
4. **TL2 recommended route.** The owner recommended TileLang first. The branch has delivered the native CUDA/Vulkan route and the CUTLASS AOT producer first. The plan keeps TileLang as a lane but no longer as the gate for TL2; the TL2 exit gate (device-origin evidence, no mislabeled fallback, pre-submission capability failure) is judged per producer.
5. **Hardware honesty.** Every device lane names the host it needs. This Windows host has clang/lld (llvm-mingw) and `vulkaninfo`, but no `nvcc`, no `nvidia-smi`, no TileLang/TVM/CUTLASS Python package; the CUTLASS producer requires Linux AArch64. Device lanes run on the GB10 Linux host or stay unqualified.
6. **Fence repair.** The landed design doc had 17 code blocks fenced with `~~`, which do not render; revision 1.2 converts them to backtick fences without touching their content.
7. **Zero-frontend-change STile semantic checker plugin (TL1-H / TL1-I alignment with `dsl_frontend_backend_plugin_plan.md` §4.3, §6.1–6.2, §16.2).** Rather than adding a domain-specific `ForLoop` field to `20.hir/hir_definitions.spl` or modifying `10.frontend` parser grammar, TL1-H (`@simd` + `gpu.tiles(...)` cooperative classification and outside-`@simd` diagnostic) and TL1-I (uniform-control `break`/`return` rejection inside `gpu.tiles(...)`) are fulfilled through the declared M7 DSL profile `simple.domain.stile` (`src/compiler/00.common/extension_sdk/dsl_profile_catalog.spl`, `grammar = "simple"`, `level = "E1"`, optional `stile{}` scope) and the M4 domain checker plugin `src/compiler/15.blocks/blocks/stile_semantic_checker.spl` wired into `src/compiler/90.tools/lint/semantic_check.spl` with a zero-cost fast path for non-tile modules.

## 3. Lane split (TL0–TL2, feasible TL3)

Rules for every lane: one PR, under one hour, failing spec first (TDD), `.spl`/`.shs` only, no inheritance, `<>` generics, `None` not `nil`, no `TODO`→`NOTE` conversion. Skipped because already delivered: GEMM CPU oracle, GEMM views/regions, `gpu.gemm` library form, CUDA/Vulkan GEMM executors, `processing.backend` variant group, Processing Execution V1 contract, CUTLASS offline producer.

**Host legend:** `host-neutral` = runs on this Windows host and in CI; `GB10` = needs the Linux AArch64 GB10 host (`nvcc`, driver 580.x, CUTLASS checkout); `vulkan-device` = needs a Vulkan 1.3 device with cooperative matrix or at least compute queue.

### TL0

| Lane | Files | First failing spec | Depends on | Host |
|---|---|---|---|---|
| TL0-A `@simd` decision | `doc/05_design/compiler/simple_tile_dsl_2026-11-29.md` §2.2 (decision record), `src/compiler/50.mir/_MirLowering/function_lowering.spl` (tier label only if the decision renames it) | `test/01_unit/compiler/annotations/simd_tile_annotation_spec.spl` — a `@simd` fn containing `gpu.tiles` is classified as a cooperative kernel; a `@simd` fn without it keeps the CPU-SIMD tier | owner decision recorded 2026-11-30: "One intent, target decides" (`@simd` = CPU SIMD by default, cooperative GPU SIMT inside a `gpu.tiles` domain); classifier spec lands with TL1-H | host-neutral |
| TL0-B public API declarations | `src/lib/gc_async_mut/gpu/tile.spl` (add `TileDomain`, `Fragment<T>`, `PipelineRange`, `PendingCopy` declarations with doc comments; bodies may `fail`-fast) | `test/01_unit/lib/gc_async_mut/gpu/tile_api_surface_spec.spl` — the §6 symbol table resolves and type-checks | — | host-neutral |
| TL0-C tail/alias/cooperative specification | `src/lib/common/processing/tile_contracts.spl` (new: `TileNumericPolicy`, `TileAccessMode`, `TileAliasRule`, `TileTailRule` as data) | `test/01_unit/lib/common/processing/tile_contracts_spec.spl` — alias overlap of output with any input rejected; tail ownership is exactly the valid extent | — | host-neutral |
| TL0-D schema migration design | `config/var.sdn` (comment-only schema sketch), `src/compiler/99.loader/module_resolver/var_resolution.spl` (line reader accepts `processing.producer` and `processing.numeric` keys, ignores unknown keys) | `test/01_unit/compiler/module_resolver/processing_producer_variant_spec.spl` — reader returns the producer key; legacy 4-profile file still resolves identically | — | host-neutral |
| TL0-E parser parity inventory | `doc/03_plan/compiler/tile_dsl/` (inventory table, doc only); no code | n/a (doc lane; lists which §5 examples parse today under seed and self-host) | — | host-neutral |

### TL1

| Lane | Files | First failing spec | Depends on | Host |
|---|---|---|---|---|
| TL1-A versioned tile IR | `src/lib/common/processing/tile_ir.spl` (add `TILE_IR_VERSION`, `ProcessingTileRegion` {shape, mask extent, effects}, `tile_region_from_gemm`) | `test/01_unit/lib/common/processing/tile_ir_region_spec.spl` — a GEMM IR lowers to a region whose mask equals the clipped output; version mismatch rejected | TL0-C | host-neutral |
| TL1-B shared validation | `src/lib/common/processing/tile_validation.spl` (new; move `tile_view_valid`, `tile_gemm_view_validation`, `clipped_end`; add alias check), `tile_ir.spl` imports it | `test/01_unit/lib/common/processing/tile_validation_spec.spl` — M=0, N=0, K=0, overflow, alias; `tile_ir_spec.spl` unchanged and green | TL0-C | host-neutral |
| TL1-C layout descriptors | `src/lib/common/processing/tile_layout.spl` (new: row/col-major, strides, bounded affine normalize, canonical digest) | `test/01_unit/lib/common/processing/tile_layout_spec.spl` — two equal layouts give one digest; non-injective write map rejected | — | host-neutral |
| TL1-D fragment + MMA on CPU reference | `src/lib/gc_async_mut/gpu/tile.spl` (`Fragment<f32>` fill/mma/relu/store), `tile_ir.spl` (`processing_tile_fragment_mma_cpu`) | `test/01_unit/lib/common/processing/tile_fragment_cpu_spec.spl` — explicit fragment loop equals `processing_tile_gemm_cpu_execute` bit-for-bit under the default policy | TL0-B, TL1-A | host-neutral |
| TL1-E masked store + tails | `tile_ir.spl` (`processing_tile_store_masked`) | `test/01_unit/lib/common/processing/tile_store_mask_spec.spl` — stores outside the valid extent never write; duplicate writer rejected | TL1-A, TL1-B | host-neutral |
| TL1-F canonical pipeline verifier | `src/compiler/70.backend/processing/tile_schedule.spl` (new dir; `TileSlotPlan`, `verify_canonical_pipeline`) | `test/01_unit/compiler/backend/tile_schedule_verifier_spec.spl` — read-before-ready, stale slot generation, early exit with pending work each rejected; 3-slot example accepted | TL1-A | host-neutral |
| TL1-G tile intrinsic identities | `src/compiler/70.backend/gpu_intrinsics.spl` (register `gpu.tiles`, `gpu.fragment`, `gpu.pipeline`, `gpu.gemm` semantic ids + arity) | `test/01_unit/compiler/backend/gpu_tile_intrinsics_spec.spl` — identities recognized by semantic id, not name string; wrong arity diagnosed | TL0-B | host-neutral |
| TL1-H STile `@simd` + `gpu.tiles` classification (zero-frontend-change plugin) | `src/compiler/00.common/extension_sdk/dsl_profile_catalog.spl` (`simple.domain.stile`, `grammar="simple"`, `E1`), `src/compiler/15.blocks/blocks/stile_semantic_checker.spl`, `src/compiler/90.tools/lint/semantic_check.spl` (zero `10.frontend` / `20.hir` `ForLoop` changes, aligned with `dsl_frontend_backend_plugin_plan.md` §4.3, §6.1–6.2, §16.2) | `test/01_unit/compiler/blocks/stile_semantic_checker_spec.spl` — `@simd` + `gpu.tiles(c)` classifies `cooperative_gpu_tile`, `@simd` alone keeps `cpu_simd`, `gpu.tiles(c)` outside `@simd` emits `STILE-E-TILES-OUTSIDE-SIMD` | TL0-A, TL1-G | host-neutral |
| TL1-I uniform-control check | `src/compiler/15.blocks/blocks/stile_semantic_checker.spl` + `src/compiler/90.tools/lint/semantic_check.spl` (zero-cost fast path when no `gpu.tiles`/`stile` marker) | `test/01_unit/compiler/blocks/stile_semantic_checker_spec.spl` — divergent `break`/`return` inside a `gpu.tiles(...)` loop body rejected with `STILE-E-DIVERGENT-BREAK` / `STILE-E-DIVERGENT-RETURN` | TL1-H | host-neutral |
| TL1-J easy/explicit CPU parity scenario | `test/03_system/feature/processing/tile_dsl_spec.spl` (new; CpuReference profile) | the file itself — easy `gemm` and explicit fragment form agree on the §5 example incl. odd tails | TL1-D, TL1-E | host-neutral |

### TL2

| Lane | Files | First failing spec | Depends on | Host |
|---|---|---|---|---|
| TL2-A tile-typed backend contract | `src/lib/common/processing/backend_contract.spl` (`processing_backend_tile_semantic_key`, artifact record for `ProcessingTileGemmIr`, exhaustive target match) | `test/01_unit/lib/common/processing/backend_contract_tile_spec.spl` — unsupported target returns reject, never another format's artifact | TL1-A | host-neutral |
| TL2-B producer selection in SDN | `config/var.sdn` (`processing.producer: native|cutlass_aot|tilelang`), `src/lib/gc_async_mut/processing/backend_selection.spl`, `configured_sosix.spl` (admission reads producer) | `test/01_unit/compiler/module_resolver/processing_producer_selection_spec.spl` — a producer whose lock/toolchain is absent fails before submission with a named capability | TL0-D | host-neutral |
| TL2-C capability rows | `src/lib/nogc_sync_mut/composition/environment_variants/contracts_v1.spl`, `target_codegen_profile_v1.spl` (tile f16 GEMM, cooperative matrix, async copy as negotiated facts) | `test/01_unit/lib/composition/tile_capability_rows_spec.spl` — required row missing ⇒ admission rejected; preferred row missing ⇒ admitted with provenance | TL0-C | host-neutral |
| TL2-D planner producer admission | `src/compiler/80.driver/environment_variant_build_planner_v1.spl` | `test/01_unit/compiler/driver/tile_producer_admission_spec.spl` — an explicit output target is admitted independent of build-host capabilities | TL2-B | host-neutral |
| TL2-E artifact manifest + source map | `src/lib/common/processing/tile_contracts.spl` (`TileArtifactManifest`: source digest, producer, lock, span map) | `test/01_unit/lib/common/processing/tile_artifact_manifest_spec.spl` — manifest round-trips through SDN and binds the source digest | TL0-C | host-neutral |
| TL2-F TileLang module generator (text only) | `src/compiler/70.backend/processing/tilelang_adapter.spl` (emit TileLang Python text from `ProcessingTileGemmIr`; no execution) | `test/01_unit/compiler/backend/tilelang_adapter_golden_spec.spl` — golden text for the §5 explicit example | TL1-A | host-neutral (execution: GB10 + pinned TileLang, **hardware-dependent**, not available here) |
| TL2-G typed CUTLASS SFFI binding | `src/lib/nogc_sync_mut/sffi/` extern decls for `rt_tile_aot_gemm_*` struct-pointer signature, admission in `configured_sosix.spl` | `test/01_unit/lib/sffi/tile_aot_binding_spec.spl` — signed ABI mismatch rejected before mapping (CPU, test trust root) | TL2-B | binding: host-neutral; execution: **GB10 only** |
| TL2-H provider parity scenario | `test/03_system/feature/processing/tile_provider_parity_spec.spl` (device-origin evidence, no fallback mislabel) | the file itself; `@tag:in-development` until a device lane runs it | TL1-J, TL2-A | **vulkan-device / GB10** |
| TL2-I unknown-completion / unload-refusal lifetime tests | `src/lib/gc_async_mut/processing/prepared_backend.spl` (only if a gap is found), `fault_injection.spl` | `test/01_unit/lib/processing/tile_lifetime_fault_spec.spl` — lost acceptance, cancel before retirement, unload with live ticket | — | host-neutral |

### TL3 (feasible now)

| Lane | Files | First failing spec | Depends on | Host |
|---|---|---|---|---|
| TL3-A CUTLASS operator recognizer | `src/compiler/70.backend/processing/cutlass_operator_adapter.spl` (match `ProcessingTileGemmIr` + epilogue to the qualified SM121 f16→f32 config; reject others) | `test/01_unit/compiler/backend/cutlass_operator_match_spec.spl` — ReLU-less and ReLU configs matched to the two receipts' images; unsupported dtype rejected | TL2-A | host-neutral (execution GB10) |
| TL3-B LOC + perf harness skeleton | `test/05_perf/processing/tile_gemm_harness_spec.spl` (matched shapes/precision, distributional timing) | the file itself under CpuReference | TL1-J | host-neutral for CPU; device numbers **GB10** |
| TL3-C guide/architecture reconciliation (§17.3) | `doc/07_guide/compiler/backends/processing_backend.md`, `doc/04_architecture/compiler/backend/processing_backend.md` | n/a (doc lane) | TL2-B | host-neutral |

TL4+ (layouts beyond TL1-C, LSP inferred-schedule view, CuTe adapter, cross-target qualification, autotuning) are not split here: they depend on TL1-F/TL1-H and on hardware this plan cannot name.

## 4. Acceptance for this plan

- Reconciliation rows above are re-derived when `release/1.0.0` moves; the baseline commit is stated in every revision.
- A lane may not mark TL0/TL1/TL2 items done without the named spec green under `bin/simple test`.
- Device claims follow the design doc's §19 evidence rule: compile evidence and device readback are separate gates; a Windows-host run never counts as device evidence.
