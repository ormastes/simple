# Detail Design (v1) — Carbon Large-App Offload Codegen (`1,000+` Modules)

**Feature Slug:** `carbon_large_app_offload_codegen`  
**Date:** 2026-12-08  
**Feature Requirements:** [carbon_large_app_offload_codegen.md](../../../02_requirements/feature/carbon_large_app_offload_codegen.md)  
**NFR Requirements:** [carbon_large_app_offload_codegen.md](../../../02_requirements/nfr/carbon_large_app_offload_codegen.md)  
**Architecture Reference:** [carbon_large_app_offload_codegen.md](../../../04_architecture/compiler/carbon_large_app_offload_codegen.md)  
**Memory, Linker & Existing Plan References:** [carbon_compiler_runner_memory_design_v1.md](../memory/carbon_compiler_runner_memory_design_v1.md), [linker_configured_dispatch.md](../linker/linker_configured_dispatch.md), [true_per_file_src_to_obj_plan.md](../../../03_plan/compiler/build_system/true_per_file_src_to_obj_plan.md), [generic_aop_macro_semantic_cache_plan_2026-10-24.md](../../../03_plan/compiler/cache/generic_aop_macro_semantic_cache_plan_2026-10-24.md)

---

## 1. Startup Path & Unified `--entry` / `--entry-closure` Routing

### 1.1 Current Bottleneck & Divergence
In `src/app/cli/native_build_main.spl`:
- `_run_native_build_worker_request_v1` (line 3196) admits SCV (`compiler_source_authority_acquire_v1`, line 3299) and checks `warm_receipt.hit` (line 3391).
- However, closure publication (`native_build_closure_publish_once_v1`, line 3424) is skipped if `tldr_imports_enabled_v1()` is true, and HIR warm-up (`hir_shard_count`) is explicitly skipped when `--entry-closure` is absent (`worker_hir_pool_skip_without_closure_v1`, line 3465; `worker_hir_pool_skip_unpublished_positional_v1`, line 3470; `native_build_closure_ensure_published_for_shards_v1`, line 4106).
- As a result, ordinary `--entry <file>` builds fall through to in-process HIR lowering or two-pass `run_parse_shards` -> `native_build_hir_ledger_run_v1` -> `run_mir_shards` (lines 2294, 3484–3579) instead of entering `run_file_worker_pool_v1` (line 2613) + `native_file_unit_worker_loop_v1`.

### 1.2 Unified Startup Path
1. **SCV & Exact-Repeat Short-Circuit (`<= 25 ms` target):**
   - `run_native_build_entry_v1` resolves `BuildMode` + `CompilerSourceAuthorityV1` once.
   - `native_build_warm_receipt_prepare_selected_v1` (or `compiler_service_exact_repeat_matches_v1` inside `buildrunner` when `buildrunner` is the outer runner) checks exact-hit restore **before** initializing any worker pool, task graph, or WAL (`0` compile, `0` link, `0` Git spawns in native SCV mode).
2. **Prebuilt Carbon Pack Admission (`parsed=0, typed=0, lowered=0, emitted=0`):**
   - Resolve `config/build/carbon_lib_packs.sdn` (`prebuilt_parse_carbon_packs_sdn_v1`) + transitive pack closure (`prebuilt_transitive_pack_closure_v1`).
   - Admit prebuilt `.a` + `.lib.sdn` archives via `prebuilt_admit_archive_v1` (verifying `iface_digest`, `spec_facts_digest`, `abi_major`, `abi_minor`, `semantic_mode`, `build_profile`, `compiler_identity`, `runtime_identity`, and archive `sha256`).
   - Admitted pack modules are marked `PREBUILT_ZERO_CODEGEN` and registered directly into `LinkerTransportPlanV1` as `OBJ_INPUT_ARCHIVE` + `OBJ_BACKING_PINNED_FILE_RANGE` (`ObjectHandoffDescriptorV1`).
3. **Unified `UnitInventoryManifestV1` Construction (Both `--entry` and `--entry-closure`):**
   - When `--entry-closure` is present: populate `UnitInventoryManifestV1` from `compiler_source_authority_selected_scope_v1` filtered by closure roots (minus `PREBUILT_ZERO_CODEGEN` packs).
   - When `--entry-closure` is absent (positional `--entry` + `--source` roots): populate `UnitInventoryManifestV1` from the same SCV authority source inventory (`selected_scope_paths`), filtered by the published parse closure when the coordinator published one (it does for every pooled build; with none published the whole scope is kept), eliminating the `worker_hir_pool_skip_without_closure_v1` bypass.
4. **Incremental Plan & `DirectFastPathDecisionV1` Cutoff:**
   - Run `file_worker_inc_prepare_with_snapshot_v1` (`native_file_worker_incremental_io_v1.spl`) against `FILE_WORKER_INC_MANIFEST_VERSION_V2`.
   - Pass `(total_modules, reused, dirty_modules, dirty_bytes)` to `direct_fast_path_decide_v1`:
     - `0` dirty + cached output -> `DIRECT_FAST_PATH_ROUTE_CACHE_HIT_V1` (copy/restore only).
     - `1` dirty file (and within byte/cutoff threshold, no explicit pool override) -> `DIRECT_FAST_PATH_ROUTE_IN_PROCESS_V1` (zero worker spawn).
     - `> 1` dirty files (or explicit pool/remote offload) -> `DIRECT_FAST_PATH_ROUTE_WORKER_POOL_V1` entering the unified single-pass unit scheduler.

---

## 2. Hot Paths & Core Algorithms

### 2.1 Deterministic Pre-Dispatch Classifier (`UnitOffloadClassifierV1`)

Every dirty or uncached non-prebuilt unit `u` in `UnitInventoryManifestV1` is evaluated once in `O(|u_bytes|)` lexical/metadata cost before scheduling. The classifier honors the `generic_aop_macro_semantic_cache_plan_2026-10-24.md` & `aop_directory_plan_cache_2026-10-30.md` forward-key separation (`ConcreteTldrKey`, `DirFactsKey`, `PointcutMatchKey`, `MacroDefKey`, `MacroExpandKey`, where `.rr` reverse projections are **never** a forward key input) and produces `UnitOffloadClassV1`:

| Class | Exact Predicate (Fail-Closed) | Execution Route |
|---|---|---|
| `PURE_ORDINARY_OFFLOAD` | Not `/__init__.spl`; `advice_source_may_declare_v1(src) == false`; zero `macro ` / `pub macro ` / macro-use tokens; `MacroForwardCandidateV1.known && MacroForwardCandidateV1.complete` with empty uses/defs (or valid `MacroDefKey`/`MacroExpandKey` with zero contamination); zero legacy `import `; `unit_tldr_plan_with_sources_v1` (`tldr_summary_v1.spl`) reports `fallbacks == 0` (`tldr` + `.hirkey` present for all transitive imports, or imports satisfied by admitted prebuilt Carbon packs); zero unresolved generic-spec `need`/`edge` rows; zero unverified `body_contract` | Eligible for **local `CarbonProcessPoolV1` OR remote BuildRunner host** (`parsed = own`, `import_hir_lowered = 0`) |
| `MACRO_BARRIER_LOCAL` | Declares `macro ` / `pub macro ` or imports a module with `MacroForwardCandidateV1.definitions_hex != ""` / `MacroDefKey` / `MacroExpandKey` or `known == false` / `complete == false` | **Local SCC-ordered barrier** (`PipelineUnitV1.has_macro_barrier = true`) |
| `AOP_WEAVE_LOCAL` | `advice_source_may_declare_v1(src) == true`, or matches an active `PointcutDirChangeV1` / `DirFactsKey` / `PointcutMatchKey` witness (`aop_match_cache_driver_v1.spl` `aop_selector_plan_acquire_v1`) | **Local coordinated weave barrier** (`PipelineUnitV1.has_aop_barrier = true`) |
| `TLDR_FALLBACK_LOCAL` | `/__init__.spl`, missing `.tldr`, `needs_class_hir` / `needs_decl_hir` without `.hirkey` sidecar, unresolved `ConcreteTldrKey` / `generic-spec` `need`/`edge` fixpoint (`true_per_file_src_to_obj_plan.md` `PR4..PR6`), `body_contract`, or legacy `import ` | **Local bounded unit worker** (`native_file_unit_worker_loop_v1`), emitting `[tldr-fallback]` reason + warming `.tldr`/`.hirkey` for next build |

**Fail-Closed Rule:** Any classifier ambiguity (unreadable file, truncated `.tldr`, `core_lexer_next_token` error token `kind == 0 or kind == 191`, unknown `MacroForwardCandidateV1`) downgrades the unit to `TLDR_FALLBACK_LOCAL` / `MACRO_BARRIER_LOCAL` / `AOP_WEAVE_LOCAL` and NEVER misclassifies it as `PURE_ORDINARY_OFFLOAD`.

### 2.2 Hot Path A — Local Single-Pass Unit Worker Pool (`run_file_worker_pool_v1`)
1. Coordinator computes local concurrency via `host_capacity_probe_v1` / `host_limit_i64` (matching `host_slots_v1.spl` arithmetic without statically importing `app.buildrunner.*` into `native_build_main.spl`) combined with `native_codegen_pool_workers_v1` (`native_codegen_pool_v1.spl`), using live cgroup spare + `/proc/meminfo` (or Windows commit headroom) and updated pure-unit worker estimate (`1,200 MiB` default for `PURE_ORDINARY_OFFLOAD`, `3,300 MiB` for `TLDR_FALLBACK_LOCAL`/`AOP_WEAVE_LOCAL`).
2. Workers execute `native_file_unit_worker_loop_v1` (`native_file_unit_loop_v1.spl`) via `CarbonProcessPoolV1` (LPT heavy-first ordering via `parse_fiber_order_lpt_indices_v1`, plus crash failover to dedicated single-unit isolated process via `native_build_exit_is_crash_v1`).
3. Each unit child receives the pre-published `UnitInventoryManifestV1` + pre-indexed TLDR surface lookups (`unit_tldr_surface_index_v1` in `src/compiler/80.driver/driver_unit_tldr_imports_v1.spl:406` and `driver_register_tldr_surfaces_v1` in `src/compiler/80.driver/driver_tldr_surface_register_v1.spl:12`) / frozen `FPT1` views, avoiding the `~450–550 s` repeated `load_sources` + full-inventory walk noted in `native_file_worker_v1.spl:308`.
4. After `compile_to_native` emits `.o`, `SIMPLE_BATCH_MIR_RECLAIM=1` + `rt_rc_release` releases batch MIR (`BatchMemoryCountersV1`), and `.o` is registered into `ObjectHandoffQueueV1`.

### 2.3 Hot Path B — Remote BuildRunner Offload (Subprocess Seam) + Signed Verification + Zero-Copy CAS
1. **Closure-Safe Subprocess Seam (`native_build_main.spl` -> `buildrunner`):** Because `src/app/cli/main.spl:18 -> _CliMain/main_and_help.spl:61` statically imports `native_build_main.spl`, `native_build_main.spl` MUST NOT statically `use app.buildrunner.*`. Instead, `native_build_main.spl` filters `PURE_ORDINARY_OFFLOAD` units exceeding the remote dispatch crossover (`est_bytes >= remote_min_unit_bytes`), computes `UnitActionKeyV1` (`src/compiler/80.driver/driver_build/unit_action_key_v1.spl`, reusing `canon_str`/`canon_nat`/`canon_field`/`canon_seq` from `src/compiler/80.driver/cache/action_key.spl` and aligned with `BinaryObjectActionV1` in `binary_object_action.spl`), writes `unit_offload_dispatch.sdn`, and spawns the external `buildrunner` tool (`simple_buildrunner` / `bin/simple run src/app/buildrunner/main.spl` via `optional_tool_dispatch_v1` / `process_ops` facade).
2. **CAS Read-First Short-Circuit (`unit_offload_cas_lookup_v1`):** Inside `src/app/buildrunner/unit_offload_cas_v1.spl` (`CO-W4`), BuildRunner coalesces units (`compiler_service_coalesce_units_v1`) and queries `cas_store.spl` (`cas_open`, `result_manifest_get`, `result_manifest_closure_complete`) + `binary_object_cas.spl` (`binary_object_cas_verify`, `binary_object_cas_blob_path`) keyed by `UnitActionKeyV1` (`action_digest`). On CAS hit, BuildRunner records an `OBJ_BACKING_PINNED_FILE_RANGE` entry directly (`payload_writes_on_hit == 0`).
3. **Remote Dispatch:** On CAS miss, `distributed_build_submit_v2` / `distributed_build_begin_v2` (`src/app/buildrunner/distributed_submission.spl`) records admission in the append-only WAL (`DistributedOperationJournalV2` / `task_journal_batch_encode_v1`), and `remote_host_start_v1` (`src/app/buildrunner/remote_host_v1.spl`) executes the unit in `"native-process"` isolation on an enrolled BuildHost (`BuildHostV1`).
4. **Cryptographic Completion & Zero-Copy Handoff:**
   - Remote host returns `RemoteCompletionBundleV1` (`BuildResultV1`, `RemoteEvidenceBytesV1`, `RemoteCompletionEnvelopeV1`) plus CAS blob reference `(object_digest, byte_len)`.
   - BuildRunner runs `remote_verify_completion_v1` (`src/app/buildrunner/remote_authority_v1.spl`), enforcing:
     - Valid Ed25519 signature (`pure_ed25519_verify`) under enrolled `DistributedAuthorityKeyV2`;
     - Exact match of `task_identity`, `host_id`, `assignment_digest`, `controller_epoch`, `operation_id`, `request_digest`, `grant_digest`, and `tree_reaped == true`;
     - Revocation epoch & session generation checks (`policy_revision`, `revocation_epoch`, `session_generation`).
   - BuildRunner pulls missing `.o` bytes into `binary_object_cas` (`binary_object_cas_put` + `binary_object_cas_verify`, never copying twice), publishes `ResultManifest` (`result_manifest_put` in `cas_store.spl`), emits `unit_offload_receipt.sdn`, and passes `ObjectHandoffDescriptorV1` entries (`backing_kind: OBJ_BACKING_PINNED_FILE_RANGE`, `logical_position: unit_index`) back to `native_build_main.spl` via `linker_transport_plan.sdn`.

### 2.4 Hot Path C — `object_handoff_link_bridge_v1` (`LinkerTransportPlanV1`) & Prebuilt Pack Link
1. Once all local and offloaded units publish terminal `PASS` descriptors, coordinator reuses the already-landed PR `#15374` bridge (`src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl:108` `linker_transport_plan_from_queue_v1`, `linker_transport_config_external_v1` / `linker_transport_config_embedded_v1`) combining:
   - Ordered app `ObjectHandoffDescriptorV1` entries (`object_handoff_ordered_descriptors_v1`, preserving exact `logical_position` regardless of out-of-order worker completion);
   - Admitted prebuilt Carbon pack `.a` descriptors (`OBJ_INPUT_ARCHIVE`, `OBJ_BACKING_PINNED_FILE_RANGE`) in reverse topological consumer-before-provider order (`prebuilt_transitive_pack_closure_v1`);
   - When ThinLTO/Full LTO is active, producer MIR retirement is gated via `src/compiler/80.driver/driver_build/lto_bitcode_handoff_v1.spl` (`lto_handoff_admit_unit_v1`) before backend jobs run;
   - Selected linker (`simple-internal` / `lld` / `mold` / `native`), strategy (`latency` | `throughput`), and cached `LinkRecipeV1` (`link_recipe_cache.spl`).
2. `object_handoff_link_bridge_v1.spl` indexes object headers through `ObjectWindowSessionV1` (`window_live_bytes_after_index == 0`) and `link_engine_external.spl` / `link_recipe_cache.spl` consume `plan.external_paths` (or embedded buffers) + emit `linker_transport_plan_to_sdn_v1` + `link_replay_manifest_sdn_v1`. Do **not** duplicate `LinkerTransportPlanV1` in `80.driver`.

---

## 3. Canonical `iface_digest` Completion in `std_archive/sidecar_main.spl`

1. **Remove Fallback Masking:** Replace `sha256_text("std-archive-iface-fallback:" + archive_sha)` (`sidecar_main.spl:26`) with fail-closed refusal (`std-archive-refused: missing-unit-sources`) unless explicit `--unit`, `--iface-root`, or `--pack <name>` from `config/build/carbon_lib_packs.sdn` resolves >= 1 `.spl` source.
2. **Emit Full `PrebuiltSidecarV1` & Fix `std_archive.spl` Quote Format:** `libver_emit_prebuilt_sidecar_v1` (`src/compiler/80.driver/libver/sidecar.spl:19-28`) emits double-quoted SDN strings (`name: "libsimple_std"`), whereas `std_archive_parse_sidecar` (`src/app/build/std_archive/std_archive.spl:66-112`) currently does not unquote values and fails with `name-mismatch`. Upgrade `sidecar_main.spl` with `--pack <name> [--packs-config <path>] [--semantic-mode <m>] [--build-profile <p>] [--compiler-id <c>] [--runtime-id <r>]` to call `prebuilt_combine_source_layers_v1` and write full `PrebuiltSidecarV1` via `libver_emit_prebuilt_sidecar_v1` (`source_sha256`, `spec_facts_digest`, `semantic_mode`, `build_profile`, `compiler_identity`, `runtime_identity`, `cache_layer: "archive"`, `exports_index`, `deps`), AND update `src/app/build/std_archive/std_archive.spl` (`CO-W1` owned) to unquote via `sdn_unquote` (`compiler.driver.libver.sidecar`) / migrate `std_archive_admit` + `std_archive_admit_strict_v1` to `libver_parse_prebuilt_sidecar_v1` + `prebuilt_admit_archive_v1`.
3. **Unify Shell Script & Simple Tooling:** Update `scripts/build/build-carbon-libs.shs` (`compute_pack_digests_fs` / `write_pack_sidecar`) to delegate digest & sidecar emission to `sidecar_main.spl --emit-pack` when `$SIMPLE` is present, ensuring 100% identical `iface_digest` and `spec_facts_digest` across shell and driver.
4. **Upgrade Admission (`std_archive_admit_strict_v1`):** Wire `std_archive_admit_strict_v1` to invoke `prebuilt_admit_archive_v1` (`prebuilt.spl:738`), returning `PrebuiltPackAdmitV1` with `parsed=0, typed=0, lowered=0, emitted=0` on admission.

---

## 4. SDN Schemas

All new manifests, transport plans, and offload receipts use **SDN** (JSON is never used for internal compiler/runner artifacts).

### 4.1 `unit_inventory_manifest.sdn`
```sdn
schema: "simple.unit-inventory-manifest/v1"
route_mode: "entry-unified"
entry_path: "src/app/cli/main.spl"
closure_mode: "entry-closure"
scv_generation_digest: "<sha256>"
compiler_identity: "<sha256>"
target_triple: "x86_64-unknown-linux-gnu"
build_profile: "release"

prebuilt_packs |pack, archive_path, archive_sha256, iface_digest, spec_facts_digest, abi_major, abi_minor|
    simple_common, "build/carbon_libs/libsimple_common-1.9.0-x86_64-unknown-linux-gnu-generic.a", "<sha256>", "<sha256>", "<sha256>", 1, 9

units |unit_id, source_path, source_digest, offload_class, scc_id, est_bytes, tldr_digest, hirkey_digest, macro_digest, aop_witness_digest|
    "app.cli.main", "src/app/cli/main.spl", "<sha256>", "PURE_ORDINARY_OFFLOAD", 42, 18432, "<sha256>", "<sha256>", "none", "clean"
```

### 4.2 `unit_offload_receipt.sdn`
```sdn
schema: "simple.unit-offload-receipt/v1"
request_digest: "<sha256>"
total_units: 1200
import_hir_lowered: 0
warm_startup_ms: 18
one_dirty_inline_ms: 190
prebuilt_packs_admitted: 16
prebuilt_parsed: 0
prebuilt_typed: 0
prebuilt_lowered: 0
prebuilt_emitted: 0
pure_ordinary_offload_count: 1110
macro_barrier_local_count: 24
aop_weave_local_count: 18
tldr_fallback_local_count: 48
remote_offload_attempted: 640
remote_offload_verified: 638
remote_local_fallback_count: 2
cas_hits_zero_copy: 470
payload_writes_on_hit: 0
coord_peak_rss_kib: 196608
worker_max_rss_kib: 1048576
unattributed_phase_bps: 310
```

### 4.3 `linker_transport_plan.sdn` (Extends `object_handoff_link_bridge_v1.spl:299` `linker_transport_plan_to_sdn_v1`)
```sdn
linker_transport_plan:
  schema: "simple.linker-transport-plan/v1"
  ok: true
  error: ""
  mode: 2
  linker_kind: "lld"
  link_strategy: "latency"
  recipe_key: "<sha256>"
  output_path: "build/app/my_large_app"
  inputs_ordered: true
  buffer_input_count: 0
  pinned_file_input_count: 1216
  spooled_from_buffer_count: 0
  zero_copy_hit_count: 486
  payload_writes_on_hit: 0
  window_peak_bytes: 65536
  window_live_bytes_after_index: 0
  external_path_count: 1216
  external_paths:
    - ".simple/cas/objects/sha256/ab/ab12...o"
    - "build/carbon_libs/libsimple_common-1.9.0-x86_64-unknown-linux-gnu-generic.a"
  inputs:
    - logical_name: "app.cli.main"
      logical_position: 0
      group_id: 0
      kind: 1
      backing_kind: 1
      file_path: ".simple/cas/objects/sha256/ab/ab12...o"
      range_offset: 0
      range_length: 24576
      is_cache_hit: true
      in_memory_bytes: 0
      uses_buffer_route: false
    - logical_name: "simple_common"
      logical_position: 1200
      group_id: 1
      kind: 3
      backing_kind: 1
      file_path: "build/carbon_libs/libsimple_common-1.9.0-x86_64-unknown-linux-gnu-generic.a"
      range_offset: 0
      range_length: 4194304
      is_cache_hit: true
      in_memory_bytes: 0
      uses_buffer_route: false
```

### 4.4 `unit_action_key.sdn` (`src/compiler/80.driver/driver_build/unit_action_key_v1.spl`)
```sdn
schema: "simple.unit-action-key/v1"
domain: "simple/unit-action-key/v1"
unit_id: "app.cli.main"
action_digest: "<sha256>"
source_digest: "<sha256>"
compiler_identity: "<sha256>"
target_triple: "x86_64-unknown-linux-gnu"
cpu_tier: "generic"
build_profile: "release"
semantic_mode: "checked"
canonical_flags_digest: "<sha256>"

import_deps |module_id, iface_digest, spec_facts_digest|
    "std.common.string_core", "<sha256>", "<sha256>"
```

---

## 5. Cache, Index & Invalidation Strategy

| Layer / Store | Primary Key | Index / Backing | Exact Invalidation Trigger |
|---|---|---|---|
| **Prebuilt Carbon Pack** | `(pack, semver, abi_major, abi_minor, triple, cpu_tier, semantic_mode, build_profile, compiler_id, runtime_id)` | `.a` + `.a.lib.sdn` (`PrebuiltSidecarV1`) | Private body change -> `RELINK_ONLY` (`iface_digest` unchanged); public API change -> `iface_digest` mismatch -> `VERSION_BUMP_REQUIRED` or pack rebuild; inline/generic/macro/const change -> `spec_facts_digest` invalidates dependent packs/consumers. |
| **Pure Unit Object (`UnitActionKeyV1`)** | `unit_action_key_v1.spl` (`canon_str`/`canon_field`/`canon_seq` over `source_digest`, sorted `(module_id, iface_digest, spec_facts_digest)`, `compiler_identity`, `target_triple`, `cpu_tier`, `build_profile`, `semantic_mode`, `canonical_flags_digest`; `.rr` never an input) | `binary_object_cas.spl` + `cas_store.spl` + `FILE_WORKER_INC_MANIFEST_VERSION_V2` | Only when unit's own source, an imported `iface_digest`, or an imported `spec_facts_digest` (inline/generic/const) changes. Private body changes in imported modules do NOT invalidate pure consumers. |
| **Macro Forward (`MacroDefKey` / `MacroExpandKey` / `MacroForwardCandidateV1`)** | `(path, source_digest, complete, definitions_hex, uses_hex)` + `macro_reference_manifest_v1.spl` | `FileWorkerIncRowV1` + `macro_expansion_cache_v1.spl` | Any `definitions_hex` / `MacroDefKey` change invalidates matching `uses_hex` / `MacroExpandKey` importers; `known == false` or `complete == false` triggers conservative `needs_full_recheck` (`MACRO_BARRIER_LOCAL`). |
| **AOP Match (`DirFactsKey` / `PointcutMatchKey` / `PointcutDirChangeV1`)** | `(normalized_selector, DirFactsKey, directory_facts_key_v1)` | `aop_match_cache_driver_v1.spl` (`aop_selector_plan_acquire_v1`) | Any new/edited `advice_source_may_declare_v1` file or `DirFactsKey` / `directory_facts_key_v1` mismatch invalidates cached empty pointcut matches (`AOP_WEAVE_LOCAL`). |
| **Link Recipe (`LinkRecipeV1`)** | `LinkRecipeKeyInputV1` (`linker_digest`, `archive_digests`, `input_graph_digest`, `gc_sections`) | `LinkRecipeCacheStoreV1` | Linker binary change, archive digest change, or live-symbol/GC flag change; archive index cached per `archive_digest`. |

---

## 6. Fail-Closed Error Handling & Rollback Paths

1. **Remote Verification Failure (`remote_verify_completion_v1`):** Any Ed25519 mismatch, stale `controller_epoch`, revoked key (`revocation_epoch`), `tree_reaped == false`, or CAS `sha256` mismatch rejects the remote bundle, emits an explicit WAL `ACCEPT_FAIL` event + diagnostic code, avoids polluting `binary_object_cas`, and re-queues the unit on a local `CarbonProcessPoolV1` worker (bounded by `max_attempts`).
2. **Remote Host Unreachable / Timeout:** `RemoteHostExecutionV1.cancel()` terminates remote attempt cleanly; coordinator transitions remaining pending remote units to local pool slots without failing the build unless local fallback also fails.
3. **Classifier / TLDR Incompleteness:** Missing `.tldr`/`.hirkey` or `CLOSURE-INCOMPLETE` never silently links partial objects; if `--go-to-end` is off, build aborts with non-zero exit and blocks `LinkerTransportPlanV1` execution.
4. **Disk Reserve / Temp Spill Exhaustion:** `ObjectHandoffQueueV1` (`disk_free_reserve_bytes`) aborts new CAS staging, removes incomplete temp files, releases all `pin_lease_id`s, and leaves existing output untouched (`file_atomic_write` / `file_publish_noreplace_raw`).
5. **Prebuilt Sidecar Refusal:** Missing/corrupt sidecar, `iface_digest == "unknown"`, or `abi_major` mismatch fails closed with `std-archive-refused: ...` / `PrebuiltPackAdmitV1.refusal_code`.

---

## 7. Windows & POSIX Portability

- **Paths & Digests:** Normalize `\` -> `/` before hashing `UnitActionKeyV1`, `PrebuiltSourceLayersV1`, and `UnitInventoryManifestV1` so Linux/macOS/FreeBSD/Windows workers produce identical action digests for target-neutral inputs.
- **Process Tree & Reaper:** POSIX uses `rt_process_spawn_session_value` / `rt_process_kill_tree` + `process_arm_parent_death_kill`; on Windows, `windows_worker_spawn_v1` (`src/lib/nogc_sync_mut/io/windows_worker_launcher.spl:1-3`) deliberately creates **no** parent JobObject — each worker independently owns its compiler JobObject and proves cleanup over its protocol, backed by explicit exit receipt publication (`native_file_worker_env_failure_receipt_publish_v1`) when stdio is absent.
- **Object & Archive Formats:** `LinkerTransportPlanV1` respects target format (`ELF` / `Mach-O` / `PE-COFF`), suppresses ELF-only `.smfpart` emission on Mach-O/COFF (`native_file_worker_smf_sidecar_supported_for_target_v1`), and selects `--gc-sections` / `-dead_strip` / `/OPT:REF` via `link_recipe_gc_flags_for_linker_v1`.
- **No Raw Shell/Env Leakage:** All new env/process accesses go through `app.io.{env_ops, process_ops}` / `std.nogc_sync_mut.io` facades (passing `direct-env-runtime-guard.shs`).

---

## 8. Quantitative Targets (Startup, Latency, RSS/PSS, Throughput)

| Metric | Target | Verification Mechanism |
|---|---|---|
| **Warm Exact-Hit Startup (`0` dirty, `1,000+` modules)** | `<= 25 ms` (SCV + warm receipt restore, `0` worker spawns, `0` Git execs) | `PhaseSpanTrackerV1` + `FileWorkerIncReadCountersV1` |
| **Warm `1`-Dirty-File Cutoff (`1,000+` modules)** | `<= 250 ms` compile+link inline (`0` worker spawns) | `direct_fast_path_execute_v1` + `PhaseSpanTrackerV1` |
| **Phase Attribution Accuracy** | `<= 5%` (`500` bps) unattributed wall time | `PhaseSpanTrackerV1.finish(-1, 500)` |
| **Coordinator Peak RSS (`1,000+` modules)** | `<= 256 MiB` | `process_peak_rss_kb()` + `memory_qualification_receipt_v1.spl` + `unit_offload_receipt.sdn` |
| **Pure Unit Worker Peak RSS** | `<= 1.2 GiB` (`SIMPLE_BATCH_MIR_RECLAIM=1` + frozen `FPT1` projection) | `BatchMemoryCountersV1` + `adjudicate_carbon_memory_qual_v1` + worker RSS probe |
| **Pure Ordinary Unit Ratio** | `>= 90%` of app modules (`import_hir_lowered == 0`, `fallbacks == 0`) | `unit_offload_receipt.sdn` + `[unit-tldr]` log counter |
| **Prebuilt Carbon Pack Work** | `parsed=0, typed=0, lowered=0, emitted=0` across `16/16` packs | `PrebuiltPackAdmitV1` + multi-app reuse SPipe spec |
| **CAS Zero-Copy Hit Writes** | `payload_writes_on_hit == 0` | `ObjectHandoffQueueV1` (`object_handoff_stats_sdn_v1`) |
| **Remote Offload Speedup (`4x` remote hosts, `1,000+` cold modules)** | `>= 2.8x` wall-time speedup vs single-host local pool, byte-identical output (`sha256`) | Paired factorial matrix (`local-pool` vs `remote-offload`) |
