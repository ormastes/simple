# Build Performance Wave 3 (`BP-W3-FASTPATH`) Specification Manual

**Spec:** [direct_fast_path_and_variants_spec.spl](../../../../test/03_system/compiler/build_perf/direct_fast_path_and_variants_spec.spl)  
**Requirements:** `REQ-BP-W3-001`, `REQ-BP-W3-002`, `REQ-BP-W3-003`, `REQ-BP-W3-004`

## Overview

This manual documents the executable specification for Wave 3 (`BP-W3-FASTPATH`) of the build performance optimization program across four owned subsystems:

1. **Direct Fast Path Auto-Routing** (`src/compiler/80.driver/driver_build/direct_fast_path_v1.spl`)
2. **O(V+E) Package SCC Scheduling & Extended TLDR Invalidation** (`src/compiler/80.driver/cache/package_scc_scheduler.spl`, `package_index_route.spl`, `package_module_index.spl`, `package_tldr_metadata.spl`)
3. **Correlated Per-Stage Phase Spans & Link-Recipe Caching** (`src/compiler/80.driver/driver_build/phase_span_profiler_v1.spl`, `src/compiler/70.backend/linker/link_recipe_cache.spl`, `elf/section_gc.spl`, `elf/archive_closure.spl`, `link_engine_external.spl`)
4. **Retained Optimization Variant Registry** (`src/compiler/80.driver/driver_build/retained_variant_registry_v1.spl`)

---

## Scenario Walkthrough

### 1. Direct Fast Path Auto-Routing & Parity (`REQ-BP-W3-001`)

- **Exact cache hit (`direct-cache-hit`)**: After incremental cache prepare reports `dirty_modules == 0` and `cached_output_present == true`, the dispatcher copies/places the cached artifact directly with `worker_launches == 0` and `skip_compile == true`.
- **Small closure in-process (`direct-in-process`)**: When `dirty_modules <= 4` (default crossover) and `dirty_bytes <= 262144` with no explicit pool override, compilation runs in-process (`worker_launches == 0`) with canonicalized flags (`--file-worker=`, `--hir-shard=`, `--mir-shard=`, `--parse-shard=` stripped).
- **Explicit override & parity**: Setting `SIMPLE_FILE_WORKERS=1`, `--threads > 1`, or `SIMPLE_DIRECT_FAST_PATH=0` forces the `worker-pool` route while forwarding the exact same canonical flags and output path. Setting `SIMPLE_FILE_WORKERS=0` opts out to in-process, and `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` selects `whole-program`.

### 2. O(V+E) Package SCC Scheduling & Extended TLDR Metadata (`REQ-BP-W3-002`)

- **Diamond & cyclic package graphs**: Both `package_scc_schedule_with_metrics_v1` and `package_scc_schedule_from_index_v1` execute iterative Tarjan SCC condensation + canonical Kahn wave scheduling in O(V+E) and produce identical canonical wave ordering (`[core]`, `[cycA+cycB, left, right]`, `[app]`).
- **Linear-scan elimination**: `package_index_route.spl` indexes module/source/SCC lookups with `Dict` maps and falls back to Tarjan SCC scheduling on cyclic package graphs instead of failing; `package_module_index_schedule_packages_v1` uses an O((P + E) log P) min-heap.
- **Extended TLDR invalidation**: `package_tldr_admit_extended_v1` verifies:
  - **Negative matches**: A previously absent symbol/module/trait-impl probe that now resolves triggers `negative-match-hit:...`.
  - **New declarations**: Newly added exports notify `wildcard_consumers` and record `new-declaration:...`.
  - **Expanded I/O**: Compile-time `@embed`/`include`/config input changes trigger `expanded-io-changed:...` / `expanded-io-missing:...`.
  - **Generic dependencies**: Generic template body digest changes trigger `generic-dep-changed:...`.

### 3. Correlated Phase Spans & Link-Recipe / Archive / Section-GC Cache (`REQ-BP-W3-003`)

- **10-stage correlated spans**: `PhaseSpanTrackerV1` records monotonic begin/end microseconds across `startup`, `resolution`, `parse`, `type_borrow_effect`, `macro_aop_tldr`, `hir`, `mir`, `codegen`, `object_write`, and `link`, computes merged-interval wall attribution, and enforces `unattributed_bps <= 500` (`<= 5%`). `phase_spans_from_worker_receipts_v1` ingests `NativeFileWorkerReceiptV1` timestamps.
- **Link-recipe caching**: `LinkRecipeCacheStoreV1` keys recipes across `simple-internal`, `lld`, `mold`, and `native`, emits target-appropriate GC flags (`--gc-sections`, `-dead_strip`, `/OPT:REF`), writes SDN receipts, and reports explicit invalidation reasons (`linker-digest-changed`, `archive-digest-changed`, etc.).
- **Archive index & sound section-GC reuse**: `elf_archive_closure_with_cache` reuses parsed archive symbol indices by content digest; `elf_section_gc_cached` reuses live section masks when the structural symbol/relocation/section graph digest matches and recomputes when any relocation or symbol edge changes.

### 4. Retained Optimization Variant Registry (`REQ-BP-W3-004`)

- **Retention instead of deletion**: Superseded or baseline variants (e.g. `bp.legacy_two_pass_shard.v1`) remain registered with `VariantControlModeV1.Off` and reason `mode-off-retained`.
- **Crossover hysteresis**: `AUTO` variants use distinct `enter_threshold` and `exit_threshold` values to avoid flapping (`auto-hysteresis-held-active` / `auto-hysteresis-held-inactive`), while respecting `ON`/`OFF` overrides, target/profile applicability (`target-inapplicable`), and variant dependencies (`dependency-inactive:<id>`).
