# Design: Unified Apple Metal 2D, Web & GUI GPU Offload

**Date:** 2026-11-30  
**Status:** Active

## 1. Shared Offload Contract (`src/lib/common/gpu/metal_2d_web_gui_offload_contract.spl`)

### 1.1 Admission Matrix
| Profile | Device Available | Work Supported | Host Fallback Requested | Admitted | `slot_acquired` | Origin | Fallback Level | Route |
|---|---|---|---|---|---|---|---|---|
| `CpuReference` | any | any | any | `true` | `false` | `Host`/`NoDevice` | L0 | `GPU_ROUTE_CPU_SELECTED` |
| `MetalHybrid` | `true` | `true` | `false` | `true` | `true` | `Device` | L0 | `GPU_ROUTE_GPU` |
| `MetalHybrid` | `true` | `false` / fallback | `true` or unsupported | `true` | `false` | `Host` | L1–L3 | `GPU_ROUTE_GPU_FALLBACK` |
| `MetalHybrid` | `false` | any | any | `true` | `false` | `NoDevice` | L4 | `GPU_ROUTE_GPU_FALLBACK` |
| `MetalStrict` | `false` or unsupported or host-only | — | — | `false` | `false` | `NoDevice` | L4/L5 | `GPU_ROUTE_GPU_FALLBACK` |
| `MetalStrict` | `true` | `true` | `false` | `true` | `true` | `Device` | L0 | `GPU_ROUTE_GPU` |

### 1.2 Artifact Validation Rules
`metal_offload_validate_kernel_artifact(artifact, expected_entry_point, expected_semantic_key)` enforces:
1. `artifact.target == ProcessingBackendTarget.MetalMsl`
2. `artifact.format == "msl"`
3. `artifact.valid and artifact.reason == "ok"`
4. `artifact.entry_point != "" and artifact.entry_point == expected_entry_point`
5. `artifact.source != ""`
6. `artifact.semantic_key != "" and artifact.semantic_key == expected_semantic_key`

## 2. Engine2D Resident-2D (`src/lib/gc_async_mut/gpu/engine2d/metal_resident_2d.spl`)

- **Store Lifecycle:** `DrawIrPackedGenerationStoreV3.bounded(arena_id, slot_count, rows_per_slot, queue_capacity)` exercises `admit -> write -> seal -> publish -> take -> complete`, releasing slots on every failure path via `abort`/`complete`.
- **Snapshot & Deduplication:** `engine2d_metal_resident_scene_identity(rows)` prefilters; exact comparison against `device_scene_rows` prevents hash-collision reuse.
- **MSL Kernel:** `resident_scene_checksum(rows [[buffer(0)]], proof [[buffer(1)]], word_count [[buffer(2)]])` computes 32-bit FNV-1a (`basis=2166136261u, prime=16777619u`) over little-endian `u32` words, matching the host oracle byte-for-byte.
- **Quarantine & Retirement:** Failed `metal_sffi_wait_completed` calls quarantine the command/encoder via `metal_wait_or_quarantine(cmd, encoder, 0, 0)` -> `metal_sffi_quarantine_submission` and reap via `metal_sffi_reap_submission_quarantine`, gating caller-owned device buffer/pipeline/shader release on `metal_offload_quarantine_release_safe` so retired buffers are never double-freed or freed early.

## 3. WebScene Metal Execution (`metal_execution_port.spl`, `metal_line_break.spl`, `manager.spl`)

- **52B/20B/28B Layout ABI:**
  - Input (`52` bytes = `13` `u32` words): `[id, parent_id, profile_code, w, h, ...]` matching `cuda_execution_port.spl`.
  - Output Box (`20` bytes = `5` `i32` words): `[id, x, y, w, h]`.
  - Output Overflow (`28` bytes = `7` `i32` words): `[id, bx, by, bw, bh, scroll_w, scroll_h]`.
- **MSL Kernels:** `web_layout_boxes` (pass 1 fixed/flex/grid), `web_layout_absolute` (pass 2 absolute-sticky), `web_layout_overflow` (pass 3 overflow extent) in one MSL shader library; `web_line_break_latin` for resolved Latin text runs.
- **`WebLayoutManager` Wiring:** Because frozen `ExecutionProfile` (`contracts.spl`) exposes `mode: text` rather than `candidate_backend`, `manager.spl` provides `web_layout_run_full_metal` / `web_layout_run_incremental_metal` and automatically selects Metal in `web_layout_run_full` / `web_layout_run_incremental` when `snapshot.execution.mode == "metal"` or (`snapshot.execution.mode == "hybrid_vector_gpu"` on Apple Metal when CUDA is absent). `"serial_cpu"` / `"cpu_reference"` callers remain unchanged so existing `web_layout_manager_spec.spl` contracts pass untouched.

## 4. GUI Column Arena V2 Offload (`src/lib/gc_async_mut/gpu/engine2d/gui_metal_scene_offload.spl`)

- Consumes `UiSceneColumnArenaV2` unmodified (`commit_copy_bytes == 0`).
- Preallocates resident `device_scene_buffer` (`total_words * 4` bytes), `device_dirty_words_buffer`, `device_dirty_meta_buffer`, and 4-byte `device_proof_buffer`.
- On dirty frames (`arena.dirty_len > 0` before `try_swap()`), packs ONLY the words inside `[dirty_start[i] .. dirty_start[i] + dirty_count[i])` for `dirty_table[i]`, uploads only those dirty bytes (`upload_bytes = dirty_words * 4`), runs `gui_column_patch_dirty_spans` to scatter them into `device_scene_buffer`, then runs `gui_column_scene_checksum` into `device_proof_buffer`.
- On clean frames (`arena.dirty_len == 0`), skips upload (`upload_bytes == 0`) and patch pass, running only `gui_column_scene_checksum` on the resident buffer and reading back the 4-byte proof word (`framebuffer_readback_bytes == 0`).
