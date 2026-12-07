# Carbon Update Addendum — Making Simple Competitive with Go on Native Builds

**Date:** 2026-12-07 KST  
**Companion Plan:** `doc/03_plan/compiler/perf/making_simple_competitive_with_go_native_builds_2026-12-07.md`  
**Prior Plans:** `build_performance_to_beat_go_and_bun_2026-12-07.md`, `build_performance_to_beat_go_and_bun_carbon_review_replan_2026-12-07.md`  
**Audit Baseline:** `release/1.0.0` at `aa3759c3c31a` (post Batch 1 merge of `BP-W0` `#15215`, `BP-W4` `#15222`, `BP-W2` `#15225`, `BP-W3` `#15227`, `BP-W1` `#15228`)

---

## 1. Alignment with Carbon Library Packs (`config/build/carbon_lib_packs.sdn`)

The 16 Carbon domain-packed static libraries (`simple_common 1.9.0`, `simple_nogc_*`, `simple_gc_*`, `compiler_front 1.1.0`, `compiler_hir`, `compiler_mir`, `compiler_codegen 1.1.0`, `compiler_interp`, `compiler_driver 1.5.0`) provide the versioned DAG for the three independent linkage axes introduced in §3 and §4:

| Orthogonality Axis | Owner / Resolver Scope | Carbon Pack Interaction |
|---|---|---|
| 1. **Compiler host packaging** (`host_components.{scv,frontend,backend,linker}`: `static \| shared \| auto`) | `src/compiler/00.common/build_mode_resolver.spl` + `driver_library_mode_resolution_v1.spl` + `--p4-link-mode` | Binds `compiler_front`, `compiler_codegen`, `compiler_driver` artifacts with requested + effective mode and loaded provider digests. |
| 2. **Backend & Linker provider + strategy** (`backend: auto\|cranelift\|llvm`, `linker: simple\|lld\|mold\|native`, `link_strategy: auto\|latency\|throughput`) | `src/compiler/70.backend/linker/link_engine_external.spl`, `link_recipe_cache.spl`, `elf_static_link.spl`, `elf_boot_link.spl` | Offline-qualified table per `(target, abi, required_debug, spy)` selects fastest dev backend/linker; explicit flags remain reproducible and record fallback reasons. |
| 3. **Application core vs extensions** (`app_libraries.{core,extensions,overrides}`) | `src/compiler/70.backend/backend/runtime_compiler.spl`, `src/app/build/std_archive/sidecar_main.spl`, `src/compiler/80.driver/libver/prebuilt.spl` | Splits minimal `rt_core` archive from optional GUI/GLFW/SDL/audio/GPU C units and computes real `iface_digest` (replacing `"unknown"`) so consumer semantic reuse and extension closure are verified. |

---

## 2. Execution Wave Integration (Post-Batch 1)

Batch 1 (`W0` `#15215`, `W4` `#15222`, `W2` `#15225`, `W3` `#15227`, `W1` `#15228`) landed core SCV projected decode, Carbon 6-layer cache identities, `PhaseSpanTrackerV1`, `LinkRecipeCacheStoreV1`, `direct_fast_path_v1`, and `CompilerServiceV1` + WAL journal. The companion plan's concrete operational fixes map directly into `W4B`, `W5`/`W6`, and Phase 2:

### Wave `BP-W4B-COMP-LINK-OPT` (Before Stage 3/4 Rebuild)
1. **Real `iface_digest` (`src/app/build/std_archive/sidecar_main.spl`):** compute canonical semantic interface digest instead of `"unknown"`, matching `prebuilt_extract_source_layers_v1` and `scripts/build/build-carbon-libs.shs`.
2. **1-dirty-file inline cutoff + clean no-Git export SCV mode (`src/app/cli/native_build_main.spl`, `src/app/compiler_entrypoint/source_authority.spl`):**
   - `0` dirty files + valid warm witness receipt -> skip compiler and linker via `native_build_warm_try_early_restore_v1`.
   - `1` dirty physical source file -> run inline via `direct_fast_path_decide_v1` without spawning `native_build_worker.spl`.
   - `> 1` dirty files -> assign bounded worker processes; relink-only -> linker without compiler.
   - Clean source export without `.git`: support explicit native SCV root mode (0 Git spawns) without breaking existing `source-inventory-root-not-git` refusal contracts when unconfigured.
3. **3-way orthognality & `PhaseSpanTrackerV1` (`build_mode_resolver.spl`, `driver_aot_native_output.spl`, `runtime_compiler.spl`, `link_engine_external.spl`):**
   - Emit correlated SDN phase spans (`SIMPLE_PHASE_PROFILE=1` / `SIMPLE_BUILD_TRACE=1`) across startup, SCV, parse, HIR, MIR/AOP, codegen, `runtime_objects`, and link.
4. **Runtime `rt_core` vs `rt_glfw` archive split (`runtime_compiler.spl`):**
   - Separate core C runtime (`libsimple_rt_core.a`) from GUI/audio/GPU C owners (`runtime_glfw`, `sdl2`, `sdl3`, `audio`, `renderdoc`, `directx_core`, `rocm`, `framebuffer`, `image`, `font`) keyed by runtime feature set (fail-closed to full on uncertainty).
5. **Linker replay boundary, `latency|throughput` mode selector, and cached ELF GC (`link_engine_external.spl`, `elf_static_link.spl`, `elf_boot_link.spl`):**
   - Persist resolved link-job replay manifests (`SIMPLE_LINK_REPLAY_MANIFEST_OUT`), wire `link_request_recipe_resolve_v1`/`record_v1` and `elf_section_gc_cached` / `elf_archive_closure_with_cache`.

### Waves `BP-W5-BUN-WEB` & `BP-W6-CARBON-VERIFY` (Post-Stage 3/4 Rebuild)
- Add the **2 × 2 × 2 packaging factorial matrix** (`host_components` × `linker_provider` × `app_libraries`) and isolated **compile-only** / **link-only** replay lanes (including GNU/LLD/mold/Simple identical-object controls and Go `1.27.4` `-x -work` replay) alongside Bun `1.4.5` script/bundle/compile/web-app controls.
- Track both the **500 ms every-sample Hello milestone** and the **200 ms cold build / 100 ms actual link** reference budgets (`25 ms startup/SCV + 25 ms FE/HIR/MIR + 30 ms backend + 100 ms link + 20 ms publish`) against Go `1.27.4` (`249.82 ms` build / `11.03 ms` compile / `141.14 ms` link on Linux EPYC reference).

### Phase 2 Follow-Ups (Tracked After Stage 3/4 Qualification)
- **Reentrant Native Parser Pools (`src/compiler/10.frontend/core/flat_pool_codec.spl`):** move ~154 module-level pools under parser-session ownership for concurrent inline multi-file parsing.
- **LSP Incremental Sync (`src/lib/nogc_sync_mut/lsp/lsp_document_sync.spl`):** support range-based incremental edits alongside immutable overlay snapshots.
- **AOP `execution(*)` Selector Fallback Telemetry (`aop_match_cache_driver_v1.spl`):** quantify fallback frequency on wildcard selectors and tighten candidate shard pruning.
